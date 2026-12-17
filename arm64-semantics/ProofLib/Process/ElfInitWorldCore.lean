/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Elf64
public import AsmCore.Process.Assumptions
public import AsmCore.Process.Machine
public import AsmCore.Process.Semantics
public import ProofLib.Object.TypesCore
public import ProofLib.Object.ElfSliceCore
public import ProofLib.Process.ElfInitCore
public import ProofLib.IPM.Core
public import ProofLib.IPM.Memory
import ProofLib.Pure.Bytes

/-!
# Architecture-Neutral ELF64 Process-Init Spatial & World Infrastructure (`ProofLib.Process.ElfInitWorldCore`)

- **Layer / Role**: Untrusted, ISA-agnostic process-initialization and spatial infrastructure
  (`ProofLib.Process`, zero ISA-specific imports).
- **Purpose & Key Exports**:
  1. Abstract physical-memory shift simulation (`PhysMemShiftArch`, `validFor_with_physMemAvail`,
     `processRunsTo_of_physMem_shift_core`, `processRunsTo_of_physMem_add_core`,
     `processRunsTo_of_physMem_ge_core`, `elfRunsTo_oomTrue_of_budgeted_core`).
  2. Polymorphic `memPool` carving interface (`ElfInitWorldOps`, `addrRangeDomCore`, `sepBigCore`,
     `StackBelowCore`) and batch disjoint `memPool` carving / `PT_LOAD` slice conversion lemmas
     (`memPool_split_at_bound_core`, `memPool_carve_below_core`, `memPool_carve_ranges_core`,
     `memPool_carve_above_core`, `memPool_range_split_core`, `memPool_range_ro_or_rx_core`,
     `memPool_of_phdrMapsFileSlice_{rx,rw,ro}_core`, `memPool_of_phdrBssRange_core`).
  3. Generic `execve(2)` stack address/NUL bounds (`sxtw_w_lsl3_eq`,
     `execve{Random,Platform,Execfn,Argv,Envp}Addr_ne_zero_for`, `{argv,envp,execfn}_no_nul_for`)
     and polymorphic persistent `ExecveStackLayoutCore` with full `ptsTo` decomposition
     (`valid_and_sp`, `table_ptsTo`, `info_ptsTo`, `argc_ptsTo`, `argc_ptsToU32`,
     `argv_ptr_ptsTo`, `argv0_ptr_ptsTo`, `argv_null_ptsTo`, `envp_ptr_ptsTo`,
     `envp_null_ptsTo`, `auxv_entry_ptsTo`, `auxv_null_ptsTo`, `random_ptsTo`,
     `platform_ptsTo`, `argv_cstr_ptsTo`, `argv0_cstr_ptsTo`, `envp_cstr_ptsTo`,
     `execfn_ptsTo`).
  4. Generic initial-state stack extraction (`loadState_stack_extract_core`), upper-VA stack
     window unmappedness (`loadState_mem_unmapped_outside_stack_for`,
     `loadState_freeVaSlotsAtCore`), and generic world-init composition
     (`loadState_world_init_core`).
-/

set_option autoImplicit false

public section

namespace ElfInitWorldCore

open AsmCore AsmCore.Process ElfInitCore AtomSep AtomSep.IPM

/-! ## 1. Abstract Physical-Memory Shift Simulation (`PhysMemShiftArch`) -/

/-- Abstract interface capturing physical-memory shift invariance of an ELF64 machine `M`,
    enabling generic proofs of `processRunsTo_of_physMem_{add,ge,shift}_core` and
    `elfRunsTo_oomTrue_of_budgeted_core`. -/
structure PhysMemShiftArch where
  M : AsmCore.Process.Machine
  prog : M.Program := M.defaultProg
  stepEffects : M.Program → M.State → M.State → List M.Effect
  physMemOf : M.State → Nat
  setPhysMemAvail : M.State → Nat → M.State
  setPhysMemAvail_idem : ∀ s m n, setPhysMemAvail (setPhysMemAvail s m) n = setPhysMemAvail s n
  setPhysMemAvail_self : ∀ s, setPhysMemAvail s (physMemOf s) = s
  physMemOf_setPhysMemAvail : ∀ s n, physMemOf (setPhysMemAvail s n) = n
  statusOf_setPhysMemAvail : ∀ s n, M.statusOf (setPhysMemAvail s n) = M.statusOf s
  outcome_ofOsState_setPhysMemAvail : ∀ code s n,
    ProcessOutcome.ofOsState code (M.osOf (setPhysMemAvail s n)) =
      ProcessOutcome.ofOsState code (M.osOf s)
  outcome_ofOsSignal_setPhysMemAvail : ∀ sig s n,
    ProcessOutcome.ofOsSignal sig (M.osOf (setPhysMemAvail s n)) =
      ProcessOutcome.ofOsSignal sig (M.osOf s)
  loadState_with_physMemAvail : ∀ img inputs m,
    M.loadState img { inputs with init := { inputs.init with physMemAvail := m } } =
      (M.loadState img inputs).map (fun s0 => setPhysMemAvail s0 m)
  stepReachesTrace_here : ∀ {done : M.State → List M.Effect → Prop} {s tr},
    done s tr → M.StepReachesTrace prog done s tr
  stepReachesTrace_step : ∀ {done : M.State → List M.Effect → Prop} {s tr},
    M.statusOf s = .Running →
    (∃ s', M.Step prog s s') →
    (∀ s', M.Step prog s s' → M.StepReachesTrace prog done s' (tr ++ stepEffects prog s s')) →
    M.StepReachesTrace prog done s tr
  stepReachesTrace_rec : ∀ {done : M.State → List M.Effect → Prop}
    {motive : M.State → List M.Effect → Prop},
    (∀ {s tr}, done s tr → motive s tr) →
    (∀ {s tr}, M.statusOf s = .Running →
      (∃ s', M.Step prog s s') →
      (∀ s', M.Step prog s s' → M.StepReachesTrace prog done s' (tr ++ stepEffects prog s s')) →
      (∀ s', M.Step prog s s' → motive s' (tr ++ stepEffects prog s s')) →
      motive s tr) →
    ∀ {s tr}, M.StepReachesTrace prog done s tr → motive s tr
  step_physMem_sim : ∀ {s1 s1'} (m2 : Nat), M.Step prog s1 s1' →
    (M.statusOf s1' = .OutOfMemory ∧
      (m2 ≤ physMemOf s1 →
        ∃ s2', M.Step prog (setPhysMemAvail s1 m2) s2' ∧ M.statusOf s2' = .OutOfMemory)) ∨
    ∃ s2', M.Step prog (setPhysMemAvail s1 m2) s2' ∧
      (M.statusOf s2' = .OutOfMemory ∨
        ∃ m2', s2' = setPhysMemAvail s1' m2' ∧
          ∀ delta, physMemOf s1 = m2 + delta → physMemOf s1' = m2' + delta)

/-- `ProcessInputs.ValidFor assump` is independent of `inputs.init.physMemAvail`. -/
@[simp] theorem validFor_with_physMemAvail (assump : ArchAssumptions)
    (inputs : ProcessInputs) (m : Nat) :
    ProcessInputs.ValidFor assump
      { inputs with init := { inputs.init with physMemAvail := m } } ↔
    ProcessInputs.ValidFor assump inputs := by
  constructor <;>
    rintro ⟨⟨h1, h2, h3, h4, h5⟩, ⟨haux, ⟨s1, s2, s3, s4, s5, s6⟩, ⟨r1, r2, r3⟩⟩, ⟨f1, f2, f3, f4, f5⟩⟩ <;>
    exact ⟨⟨h1, h2, h3, h4, h5⟩, ⟨haux, ⟨s1, s2, s3, s4, s5, s6⟩, ⟨r1, r2, r3⟩⟩, ⟨f1, f2, f3, f4, f5⟩⟩

private theorem terminated_setPhysMemAvail (A : PhysMemShiftArch)
    {s : A.M.State} {out : ProcessOutcome} {n : Nat}
    (h : ProcessTerminatedOutcome A.M s out) :
    ProcessTerminatedOutcome A.M (A.setPhysMemAvail s n) out := by
  rcases h with ⟨code, hst, hout⟩ | ⟨sig, hst, hout⟩
  · exact Or.inl ⟨code, by rw [A.statusOf_setPhysMemAvail, hst],
      by rw [A.outcome_ofOsState_setPhysMemAvail, hout]⟩
  · exact Or.inr ⟨sig, by rw [A.statusOf_setPhysMemAvail, hst],
      by rw [A.outcome_ofOsSignal_setPhysMemAvail, hout]⟩

private theorem terminated_of_setPhysMemAvail (A : PhysMemShiftArch)
    {s : A.M.State} {out : ProcessOutcome} {n : Nat}
    (h : ProcessTerminatedOutcome A.M (A.setPhysMemAvail s n) out) :
    ProcessTerminatedOutcome A.M s out := by
  rcases h with ⟨code, hst, hout⟩ | ⟨sig, hst, hout⟩
  · rw [A.statusOf_setPhysMemAvail] at hst
    rw [A.outcome_ofOsState_setPhysMemAvail] at hout
    exact Or.inl ⟨code, hst, hout⟩
  · rw [A.statusOf_setPhysMemAvail] at hst
    rw [A.outcome_ofOsSignal_setPhysMemAvail] at hout
    exact Or.inr ⟨sig, hst, hout⟩

private theorem stepReachesTrace_not_oom_core (A : PhysMemShiftArch)
    {post : ProcessOutcome → Prop} {s : A.M.State} {tr : List A.M.Effect}
    (h : A.M.StepReachesTrace A.prog (fun sf _ =>
      (∃ out, ProcessTerminatedOutcome A.M sf out ∧ post out ∧ True) ∨
      (A.M.statusOf sf = .OutOfMemory ∧ False)) s tr) :
    A.M.statusOf s ≠ .OutOfMemory := by
  refine A.stepReachesTrace_rec
    (motive := fun s _ => A.M.statusOf s ≠ .OutOfMemory) ?_ ?_ h
  · intro s _ hdone hoom
    rcases hdone with ⟨_, hterm, _, _⟩ | ⟨_, hfalse⟩
    · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (rw [hst] at hoom; cases hoom)
    · exact False.elim hfalse
  · intro s _ hrun _ _ _ hoom
    rw [hrun] at hoom; cases hoom

private theorem processRunsTo_of_physMem_shift_aux_core (A : PhysMemShiftArch)
    {post : ProcessOutcome → Prop} {sB : A.M.State} {trB : List A.M.Effect}
    (h : A.M.StepReachesTrace A.prog (fun sf _ =>
      (∃ out, ProcessTerminatedOutcome A.M sf out ∧ post out ∧ True) ∨
      (A.M.statusOf sf = .OutOfMemory ∧ False)) sB trB) :
    ∀ (s : A.M.State) (mB : Nat) (tr : List A.M.Effect), sB = A.setPhysMemAvail s mB →
      A.M.StepReachesTrace A.prog (fun sf _ =>
        (∃ out, ProcessTerminatedOutcome A.M sf out ∧ post out ∧ True) ∨
        (A.M.statusOf sf = .OutOfMemory ∧ True)) s tr := by
  refine A.stepReachesTrace_rec
    (motive := fun sB _ =>
      ∀ (s : A.M.State) (mB : Nat) (tr : List A.M.Effect), sB = A.setPhysMemAvail s mB →
        A.M.StepReachesTrace A.prog (fun sf _ =>
          (∃ out, ProcessTerminatedOutcome A.M sf out ∧ post out ∧ True) ∨
          (A.M.statusOf sf = .OutOfMemory ∧ True)) s tr)
    ?_ ?_ h
  · intro sB _ hdone s mB tr heq
    subst heq
    rcases hdone with ⟨out, hterm, hpost, _⟩ | ⟨_, hfalse⟩
    · exact A.stepReachesTrace_here (Or.inl ⟨out, terminated_of_setPhysMemAvail A hterm, hpost, trivial⟩)
    · exact False.elim hfalse
  · intro sB _ hrunB hprogB hnextB ih s mB tr heq
    subst heq
    have hrun : A.M.statusOf s = .Running := by
      rwa [A.statusOf_setPhysMemAvail] at hrunB
    refine A.stepReachesTrace_step hrun ?_ ?_
    · obtain ⟨sB', hstepB⟩ := hprogB
      have hsim := A.step_physMem_sim (A.physMemOf s) hstepB
      rw [A.setPhysMemAvail_idem, A.setPhysMemAvail_self] at hsim
      rcases hsim with ⟨hoomB, _⟩ | ⟨s', hstep, _⟩
      · exact absurd hoomB (stepReachesTrace_not_oom_core A (hnextB sB' hstepB))
      · exact ⟨s', hstep⟩
    · intro s' hstep
      rcases A.step_physMem_sim mB hstep with
        ⟨hoom, _⟩ | ⟨sB', hstepB, hoomB | ⟨mB', heqB, _⟩⟩
      · exact A.stepReachesTrace_here (Or.inr ⟨hoom, trivial⟩)
      · exact absurd hoomB (stepReachesTrace_not_oom_core A (hnextB sB' hstepB))
      · exact ih sB' hstepB s' mB' _ heqB

private theorem processRunsTo_of_physMem_add_aux_core (A : PhysMemShiftArch)
    {post : ProcessOutcome → Prop} (delta : Nat)
    {s : A.M.State} {trLo : List A.M.Effect}
    (h : A.M.StepReachesTrace A.prog (fun sf _ =>
      (∃ out, ProcessTerminatedOutcome A.M sf out ∧ post out ∧ True) ∨
      (A.M.statusOf sf = .OutOfMemory ∧ False)) s trLo) :
    ∀ trHi : List A.M.Effect,
      A.M.StepReachesTrace A.prog (fun sf _ =>
        (∃ out, ProcessTerminatedOutcome A.M sf out ∧ post out ∧ True) ∨
        (A.M.statusOf sf = .OutOfMemory ∧ False))
        (A.setPhysMemAvail s (A.physMemOf s + delta)) trHi := by
  refine A.stepReachesTrace_rec
    (motive := fun s _ =>
      ∀ trHi : List A.M.Effect,
        A.M.StepReachesTrace A.prog (fun sf _ =>
          (∃ out, ProcessTerminatedOutcome A.M sf out ∧ post out ∧ True) ∨
          (A.M.statusOf sf = .OutOfMemory ∧ False))
          (A.setPhysMemAvail s (A.physMemOf s + delta)) trHi)
    ?_ ?_ h
  · intro s _ hdone trHi
    rcases hdone with ⟨out, hterm, hpost, _⟩ | ⟨_, hfalse⟩
    · exact A.stepReachesTrace_here (Or.inl ⟨out, terminated_setPhysMemAvail A hterm, hpost, trivial⟩)
    · exact False.elim hfalse
  · intro s _ hrun hprog hnext ih trHi
    refine A.stepReachesTrace_step (by rw [A.statusOf_setPhysMemAvail, hrun]) ?_ ?_
    · obtain ⟨s', hstep⟩ := hprog
      rcases A.step_physMem_sim (A.physMemOf s + delta) hstep with
        ⟨hoom, _⟩ | ⟨sHi', hstepHi, _⟩
      · exact absurd hoom (stepReachesTrace_not_oom_core A (hnext s' hstep))
      · exact ⟨sHi', hstepHi⟩
    · intro sHi' hstepHi
      have hback := A.step_physMem_sim (A.physMemOf s) hstepHi
      rw [A.setPhysMemAvail_idem, A.setPhysMemAvail_self] at hback
      rcases hback with ⟨_, hoomBack⟩ | ⟨sLo', hstepLo, hoomLo | ⟨mLo', heqLo, hpm⟩⟩
      · obtain ⟨sLo', hstepLo, hoomLo⟩ :=
          hoomBack (by rw [A.physMemOf_setPhysMemAvail]; omega)
        exact absurd hoomLo (stepReachesTrace_not_oom_core A (hnext sLo' hstepLo))
      · exact absurd hoomLo (stepReachesTrace_not_oom_core A (hnext sLo' hstepLo))
      · have hpm' : A.physMemOf sHi' = mLo' + delta :=
          hpm delta (A.physMemOf_setPhysMemAvail s (A.physMemOf s + delta))
        have hsLo'_pm : A.physMemOf sLo' = mLo' := by
          rw [heqLo, A.physMemOf_setPhysMemAvail]
        have hsHi'_eq : sHi' = A.setPhysMemAvail sLo' (A.physMemOf sLo' + delta) := by
          rw [hsLo'_pm, heqLo, A.setPhysMemAvail_idem, ← hpm', A.setPhysMemAvail_self]
        rw [hsHi'_eq]
        exact ih sLo' hstepLo _

/-- Upward physical-memory monotonicity (`+ delta`) for any `PhysMemShiftArch`. -/
theorem processRunsTo_of_physMem_add_core (A : PhysMemShiftArch)
    {s : A.M.State} {post : ProcessOutcome → Prop} (delta : Nat)
    (h : ProcessRunsTo A.M A.prog s post (fun _ => False)) :
    ProcessRunsTo A.M A.prog (A.setPhysMemAvail s (A.physMemOf s + delta)) post
      (fun _ => False) :=
  processRunsTo_of_physMem_add_aux_core A delta h []

/-- Upward physical-memory monotonicity (`physMemOf s ≤ m`) for any `PhysMemShiftArch`. -/
theorem processRunsTo_of_physMem_ge_core (A : PhysMemShiftArch)
    {s : A.M.State} {post : ProcessOutcome → Prop} {m : Nat}
    (hle : A.physMemOf s ≤ m)
    (h : ProcessRunsTo A.M A.prog s post (fun _ => False)) :
    ProcessRunsTo A.M A.prog (A.setPhysMemAvail s m) post (fun _ => False) := by
  have hm : m = A.physMemOf s + (m - A.physMemOf s) := by omega
  rw [hm]
  exact processRunsTo_of_physMem_add_core A (m - A.physMemOf s) h

/-- Bidirectional physical-memory shift simulation for any `PhysMemShiftArch`. -/
theorem processRunsTo_of_physMem_shift_core (A : PhysMemShiftArch)
    {s : A.M.State} {post : ProcessOutcome → Prop} (B : Nat)
    (h : ProcessRunsTo A.M A.prog (A.setPhysMemAvail s B) post (fun _ => False)) :
    ProcessRunsTo A.M A.prog s post (fun _ => True) :=
  processRunsTo_of_physMem_shift_aux_core A h s B [] rfl

/-- Generic lift of a budgeted OOM-free whole-binary `ElfRunsTo` theorem to an
    unconditional-memory (`oom := fun _ _ => True`) `ElfRunsTo` theorem. -/
theorem elfRunsTo_oomTrue_of_budgeted_core (A : PhysMemShiftArch)
    {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hbud : ElfRunsTo A.M elfBytes
      (fun inputs => pre inputs ∧ minPhysMem inputs ≤ inputs.init.physMemAvail)
      post (fun _ _ => False) A.prog)
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } })
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs) :
    ElfRunsTo A.M elfBytes pre post (fun _ _ => True) A.prog := by
  obtain ⟨img, hparse, hrun⟩ := hbud
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  let B := minPhysMem inputs
  let inputsB : ProcessInputs := { inputs with init := { inputs.init with physMemAvail := B } }
  have hpreB : pre inputsB := hpre_shift inputs B hpre
  have hminB : minPhysMem inputsB ≤ inputsB.init.physMemAvail := by
    change minPhysMem inputsB ≤ B
    rw [hmin_eq inputs B]
    exact Nat.le_refl B
  obtain ⟨sB, hsB, hrunsB⟩ := hrun inputsB ⟨hpreB, hminB⟩
  rw [A.loadState_with_physMemAvail] at hsB
  cases hs0 : A.M.loadState img inputs with
  | error _ =>
    rw [hs0] at hsB
    simp only [Except.map] at hsB
    cases hsB
  | ok s0 =>
    rw [hs0] at hsB
    simp only [Except.map] at hsB
    injection hsB with hsB_eq
    subst hsB_eq
    rw [hpost_eq inputs B] at hrunsB
    exact ⟨s0, rfl, processRunsTo_of_physMem_shift_core A B hrunsB⟩

/-! ## 2. Polymorphic `memPool` Carving Interface (`ElfInitWorldOps`) & Disjoint Range Carving -/

/-- Characteristic predicate of the contiguous address range `[addr, addr + len)` mod `2 ^ 64`. -/
@[expose] def addrRangeDomCore (addr : BitVec 64) (len : Nat) : BitVec 64 → Bool :=
  fun a => decide ((a - addr).toNat < len)

/-- Right-associated separating conjunction over a list of `Prop_`s in any `IpmLogic`. -/
@[expose] def sepBigCore {Prop_ : Type} [L : IpmLogic Prop_] : List Prop_ → Prop_
  | [] => L.emp
  | P :: ps => L.sepConj P (sepBigCore ps)

@[simp] theorem sepBigCore_nil {Prop_ : Type} [L : IpmLogic Prop_] :
    sepBigCore (Prop_ := Prop_) [] = L.emp := rfl

@[simp] theorem sepBigCore_cons {Prop_ : Type} [L : IpmLogic Prop_] (P : Prop_) (ps : List Prop_) :
    sepBigCore (P :: ps) = L.sepConj P (sepBigCore ps) := rfl

/-- Polymorphic downward-growing uninitialized stack ownership `[sp - cap, sp)` without 64-bit
    underflow (`cap ≤ sp.toNat`). -/
@[expose] def StackBelowCore {Prop_ : Type} [L : IpmLogic Prop_]
    (sp : BitVec 64) (cap : Nat) : Prop_ :=
  L.sepConj (L.pure (cap ≤ sp.toNat)) (L.ptsToUninit (sp - BitVec.ofNat 64 cap) cap)

/-- Minimal initial-memory-pool & executable-byte algebra over any `IpmLogic Prop_`. -/
structure ElfInitWorldOps (Prop_ : Type) [L : IpmLogic Prop_] where
  memPool : AsmCore.Memory → (BitVec 64 → Bool) → Prop_
  codeAt : BitVec 64 → List (BitVec 8) → Prop_
  memPool_false : ∀ m, memPool m (fun _ => false) = L.emp
  memPool_disjoint : ∀ m {d1 d2 : BitVec 64 → Bool},
    (∀ a, !(d1 a && d2 a) = true) →
    memPool m (fun a => d1 a || d2 a) = L.sepConj (memPool m d1) (memPool m d2)
  memPool_carve : ∀ m {dom sub : BitVec 64 → Bool},
    (∀ a, sub a = true → dom a = true) →
    memPool m dom = L.sepConj (memPool m sub) (memPool m (fun a => dom a && !sub a))
  memPool_range_rx : ∀ m addr bs, bs.length ≤ 2 ^ 64 →
    (∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some .rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
    memPool m (addrRangeDomCore addr bs.length) =
      L.sepConj (codeAt addr bs) (L.ptsTo addr .discarded bs)
  memPool_range_ro : ∀ m addr bs, bs.length ≤ 2 ^ 64 →
    (∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some .ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
    memPool m (addrRangeDomCore addr bs.length) = L.ptsTo addr .discarded bs
  memPool_range_rw : ∀ m addr bs, bs.length ≤ 2 ^ 64 →
    (∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some .rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
    memPool m (addrRangeDomCore addr bs.length) = L.ptsTo addr .full bs

theorem addrRangeDomCore_iff {base : BitVec 64} {len : Nat} {a : BitVec 64}
    (hbound : base.toNat + len ≤ 2 ^ 64) :
    addrRangeDomCore base len a = true ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  unfold addrRangeDomCore
  rw [decide_eq_true_eq, BitVec.toNat_sub]
  have ha := a.isLt
  have hb := base.isLt
  omega

/-- Split the full 64-bit `memPool` into addresses `< bound` and addresses `≥ bound`. -/
theorem memPool_split_at_bound_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) (m : Memory) (bound : Nat) :
    W.memPool m (fun _ => true) =
      L.sepConj
        (W.memPool m (fun a => decide (a.toNat < bound)))
        (W.memPool m (fun a => decide (bound ≤ a.toNat))) := by
  have hcarve := W.memPool_carve m (dom := fun _ => true) (sub := fun a => decide (a.toNat < bound))
    (fun _ _ => rfl)
  have hdom : (fun a : BitVec 64 => true && !decide (a.toNat < bound)) =
      (fun a : BitVec 64 => decide (bound ≤ a.toNat)) := by
    funext a
    by_cases hlt : a.toNat < bound
    · have hle : ¬ (bound ≤ a.toNat) := by omega
      simp [hlt, hle]
    · have hle : bound ≤ a.toNat := by omega
      simp [hlt, hle]
  rw [hdom] at hcarve
  exact hcarve

private def DomDisjointCore (x y : BitVec 64 × Nat) : Prop :=
  ∀ a : BitVec 64, addrRangeDomCore x.1 x.2 a = true → addrRangeDomCore y.1 y.2 a = false

private theorem memPool_carve_pairwise_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) (m : Memory)
    (ivs : List (BitVec 64 × Nat)) (dom : BitVec 64 → Bool)
    (hpair : ivs.Pairwise DomDisjointCore)
    (hsub : ∀ iv ∈ ivs, ∀ a : BitVec 64, addrRangeDomCore iv.1 iv.2 a = true → dom a = true) :
    L.Entails (W.memPool m dom)
      (sepBigCore (ivs.map fun iv => W.memPool m (addrRangeDomCore iv.1 iv.2))) := by
  induction ivs generalizing dom with
  | nil =>
    simp only [List.map_nil, sepBigCore_nil]
    exact IpmLogic.affine_elim _
  | cons iv rest ih =>
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨hhead_disj, hrest_pair⟩
    have hiv_sub : ∀ a : BitVec 64, addrRangeDomCore iv.1 iv.2 a = true → dom a = true :=
      hsub iv (List.mem_cons_self ..)
    rw [W.memPool_carve m hiv_sub, List.map_cons, sepBigCore_cons]
    apply IpmLogic.sepConj_mono_right
    apply ih (fun a => dom a && !addrRangeDomCore iv.1 iv.2 a) hrest_pair
    intro iv' hiv' a ha'
    have hdom_a : dom a = true := hsub iv' (List.mem_cons_of_mem iv hiv') a ha'
    have hnot_iv : addrRangeDomCore iv.1 iv.2 a = false := by
      cases h : addrRangeDomCore iv.1 iv.2 a
      · rfl
      · have hf := hhead_disj iv' hiv' a h
        rw [ha'] at hf
        cases hf
    rw [hdom_a, hnot_iv]
    rfl

/-- Batch-carve pairwise-disjoint intervals checked by `ObjLink.rangesDisjointIn ivs bound = true`
    out of `W.memPool m (fun a => decide (a.toNat < bound))`. -/
theorem memPool_carve_below_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {ivs : List (BitVec 64 × Nat)} {bound : Nat}
    (hbound : bound ≤ 2 ^ 64)
    (hdisj : ObjLink.rangesDisjointIn ivs bound = true) :
    L.Entails (W.memPool m (fun a => decide (a.toNat < bound)))
      (sepBigCore (ivs.map fun iv => W.memPool m (addrRangeDomCore iv.1 iv.2))) := by
  obtain ⟨hall_le, _⟩ := ObjLink.rangesDisjointIn_sound hdisj
  apply memPool_carve_pairwise_core W
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt a ha_i
    cases ha_j : addrRangeDomCore ivs[j].1 ivs[j].2 a
    · rfl
    · exfalso
      have hk1 : (a - ivs[i].1).toNat < ivs[i].2 := of_decide_eq_true ha_i
      have hk2 : (a - ivs[j].1).toNat < ivs[j].2 := of_decide_eq_true ha_j
      have hne := ObjLink.rangesDisjointIn_addr_ne hdisj hbound hi hj (Nat.ne_of_lt hlt) hk1 hk2
      have heq1 : ivs[i].1 + BitVec.ofNat 64 (a - ivs[i].1).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have heq2 : ivs[j].1 + BitVec.ofNat 64 (a - ivs[j].1).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      exact hne (heq1.trans heq2.symm)
  · intro iv hiv a ha
    have hb_iv : iv.1.toNat + iv.2 ≤ bound := hall_le iv hiv
    have ha_range := (addrRangeDomCore_iff (Nat.le_trans hb_iv hbound)).mp ha
    exact decide_eq_true (by omega)

/-- Batch-carve pairwise-disjoint intervals across the full 64-bit address space
    (`ObjLink.rangesDisjointIn ivs (2 ^ 64) = true`) from `W.memPool m (fun _ => true)`. -/
theorem memPool_carve_ranges_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {ivs : List (BitVec 64 × Nat)}
    (hdisj : ObjLink.rangesDisjointIn ivs (2 ^ 64) = true) :
    L.Entails (W.memPool m (fun _ => true))
      (sepBigCore (ivs.map fun (base, len) => W.memPool m (addrRangeDomCore base len))) := by
  have hdom : (fun _ : BitVec 64 => true) = (fun a : BitVec 64 => decide (a.toNat < 2 ^ 64)) := by
    funext a
    exact (decide_eq_true a.isLt).symm
  rw [hdom]
  exact memPool_carve_below_core W (Nat.le_refl _) hdisj

/-- Carve a single interval `[base, base + len)` at or above `lo` from the upper `memPool`. -/
theorem memPool_carve_above_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {m : Memory} {lo : Nat} {base : BitVec 64} {len : Nat}
    (hlo : lo ≤ base.toNat)
    (hhi : base.toNat + len ≤ 2 ^ 64) :
    L.Entails (W.memPool m (fun a => decide (lo ≤ a.toNat)))
      (W.memPool m (addrRangeDomCore base len)) := by
  have hsub : ∀ a : BitVec 64, addrRangeDomCore base len a = true → decide (lo ≤ a.toNat) = true := by
    intro a ha
    have hr := (addrRangeDomCore_iff hhi).mp ha
    exact decide_eq_true (by omega)
  rw [W.memPool_carve m hsub]
  exact L.sepConj_elim_left _ _

/-- Split a contiguous `addrRangeDomCore addr (n1 + n2)` `memPool` into two adjacent slices. -/
theorem memPool_range_split_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) (m : Memory) (addr : BitVec 64) {n1 n2 : Nat}
    (h : n1 + n2 ≤ 2 ^ 64) :
    W.memPool m (addrRangeDomCore addr (n1 + n2)) =
      L.sepConj
        (W.memPool m (addrRangeDomCore addr n1))
        (W.memPool m (addrRangeDomCore (addr + BitVec.ofNat 64 n1) n2)) := by
  by_cases hn2 : n2 = 0
  · subst hn2
    have hf : addrRangeDomCore (addr + BitVec.ofNat 64 n1) 0 = (fun _ => false) := by
      funext a; unfold addrRangeDomCore; simp
    rw [Nat.add_zero, hf, W.memPool_false, IpmLogic.sepConj_emp]
  · have hn1_lt : n1 < 2 ^ 64 := by omega
    have hsub_eq : ∀ a : BitVec 64,
        (a - (addr + BitVec.ofNat 64 n1)).toNat =
          (2 ^ 64 + (a - addr).toNat - n1) % 2 ^ 64 := by
      intro a
      have heq : a - (addr + BitVec.ofNat 64 n1) = (a - addr) - BitVec.ofNat 64 n1 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [heq, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt]
      congr 1
      omega
    have hdisj : ∀ a : BitVec 64,
        !(addrRangeDomCore addr n1 a && addrRangeDomCore (addr + BitVec.ofNat 64 n1) n2 a) = true := by
      intro a
      unfold addrRangeDomCore
      rw [hsub_eq a]
      have hd := (a - addr).isLt
      by_cases hlt : (a - addr).toNat < n1
      · have hmod : (2 ^ 64 + (a - addr).toNat - n1) % 2 ^ 64 = 2 ^ 64 + (a - addr).toNat - n1 :=
          Nat.mod_eq_of_lt (by omega)
        have hge : ¬ (2 ^ 64 + (a - addr).toNat - n1 < n2) := by omega
        rw [decide_eq_true hlt, hmod, decide_eq_false hge]
        rfl
      · rw [decide_eq_false hlt]
        rfl
    have hunion : addrRangeDomCore addr (n1 + n2) =
        (fun a => addrRangeDomCore addr n1 a || addrRangeDomCore (addr + BitVec.ofNat 64 n1) n2 a) := by
      funext a
      unfold addrRangeDomCore
      rw [hsub_eq a]
      have hd := (a - addr).isLt
      by_cases hlt : (a - addr).toNat < n1
      · have hlt2 : (a - addr).toNat < n1 + n2 := by omega
        rw [decide_eq_true hlt2, decide_eq_true hlt, Bool.true_or]
      · have hmod : (2 ^ 64 + (a - addr).toNat - n1) % 2 ^ 64 = (a - addr).toNat - n1 := by
          have : 2 ^ 64 + (a - addr).toNat - n1 = 2 ^ 64 + ((a - addr).toNat - n1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, decide_eq_false hlt, Bool.false_or]
        by_cases hlt2 : (a - addr).toNat < n1 + n2
        · rw [decide_eq_true hlt2, decide_eq_true (by omega)]
        · rw [decide_eq_false hlt2, decide_eq_false (by omega)]
    rw [hunion, W.memPool_disjoint m hdisj]

/-- Convert a carved `memPool` range whose bytes are each `Perm.ro` or `Perm.rx` into persistent
    `L.ptsTo addr .discarded bs`. -/
theorem memPool_range_ro_or_rx_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) (m : Memory) :
    ∀ (bs : List (BitVec 8)) (addr : BitVec 64),
      bs.length ≤ 2 ^ 64 →
      (∀ i (hi : i < bs.length),
        (m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∨
         m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx) ∧
        m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
      L.Entails (W.memPool m (addrRangeDomCore addr bs.length)) (L.ptsTo addr .discarded bs)
  | [], addr, _, _ => by
    have hf : addrRangeDomCore addr 0 = (fun _ => false) := by
      funext a; unfold addrRangeDomCore; simp
    simp only [List.length_nil, hf, W.memPool_false, L.ptsTo_nil]
    exact L.entails_refl _
  | b :: rest, addr, hlen, hcells => by
    have hsplit := memPool_range_split_core W m addr (n1 := 1) (n2 := rest.length)
      (by simp at hlen; omega)
    have hhead : L.Entails (W.memPool m (addrRangeDomCore addr 1)) (L.ptsTo addr .discarded [b]) := by
      have hc0 := hcells 0 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_zero] at hc0
      rcases hc0.1 with hro | hrx
      · have heq := W.memPool_range_ro m addr [b] (by simp) fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simpa using ⟨hro, hc0.2⟩
        exact IpmLogic.entails_of_eq (by simpa only [List.length_singleton] using heq)
      · have heq := W.memPool_range_rx m addr [b] (by simp) fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simpa using ⟨hrx, hc0.2⟩
        have heq' : W.memPool m (addrRangeDomCore addr 1) =
            L.sepConj (W.codeAt addr [b]) (L.ptsTo addr .discarded [b]) := by
          simpa only [List.length_singleton] using heq
        rw [heq']
        exact IpmLogic.sepConj_elim_right _ _
    have htail :
        L.Entails (W.memPool m (addrRangeDomCore (addr + BitVec.ofNat 64 1) rest.length))
          (L.ptsTo (addr + BitVec.ofNat 64 1) .discarded rest) := by
      apply memPool_range_ro_or_rx_core W m rest (addr + BitVec.ofNat 64 1) (by simp at hlen; omega)
      intro i hi
      have hci := hcells (1 + i) (by simp; omega)
      have hadd : (addr + BitVec.ofNat 64 1) + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (1 + i) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
        omega
      rw [hadd]
      simpa [Nat.add_comm 1 i] using hci
    have happ : L.ptsTo addr .discarded (b :: rest) =
        L.sepConj (L.ptsTo addr .discarded [b]) (L.ptsTo (addr + BitVec.ofNat 64 1) .discarded rest) :=
      L.ptsTo_append (addr := addr) (dq := .discarded) (bs1 := [b]) (bs2 := rest)
        (by simp at hlen ⊢; omega)
    have hlen_cons : (b :: rest).length = 1 + rest.length := by simp [Nat.add_comm]
    rw [hlen_cons, hsplit, happ]
    exact L.sepConj_mono hhead htail

/-- Architecture-neutral `memPool` conversion for `phdrMapsFileSliceFor ... 5 2 = true` (`PF_R | PF_X`). -/
theorem memPool_of_phdrMapsFileSlice_rx_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ObjLink.ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len 5 2 = true) :
    W.memPool m (addrRangeDomCore vaddr len) =
      L.sepConj (W.codeAt vaddr slice) (L.ptsTo vaddr .discarded slice) := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_rx_sound_for hparse hmem hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact W.memPool_range_rx m vaddr slice (by omega) fun i hi => hcells i (hlen_eq ▸ hi)

/-- Architecture-neutral `memPool` conversion for `phdrMapsFileSliceFor ... 6 1 = true` (`PF_R | PF_W`). -/
theorem memPool_of_phdrMapsFileSlice_rw_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ObjLink.ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len 6 1 = true) :
    W.memPool m (addrRangeDomCore vaddr len) = L.ptsTo vaddr .full slice := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_rw_sound_for hparse hmem hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact W.memPool_range_rw m vaddr slice (by omega) fun i hi => hcells i (hlen_eq ▸ hi)

/-- Architecture-neutral `memPool` conversion for `phdrMapsFileSliceFor ... 4 2 = true` (`PF_R`, not `PF_W`). -/
theorem memPool_of_phdrMapsFileSlice_ro_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ObjLink.ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len 4 2 = true) :
    L.Entails (W.memPool m (addrRangeDomCore vaddr len)) (L.ptsTo vaddr .discarded slice) := by
  obtain ⟨hbrk_le, hlen_eq, _, pFlags, hwant, hforb, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_sound_for hparse hmem hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  have hr : ((pFlags &&& 4) != 0) = true := by rw [hwant]; rfl
  have hw : ((pFlags &&& 2) != 0) = false := by rw [hforb]; rfl
  rw [← hlen_eq]
  exact memPool_range_ro_or_rx_core W m slice vaddr (by omega) fun i hi => by
    have hc := hcells i (hlen_eq ▸ hi)
    refine ⟨?_, hc.2⟩
    cases hx : ((pFlags &&& 1) != 0)
    · left; rw [hr, hw, hx] at hc; exact hc.1
    · right; rw [hr, hw, hx] at hc; exact hc.1

/-- Architecture-neutral `memPool` conversion for zero-initialized `.bss` regions. -/
theorem memPool_of_phdrBssRange_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes : List (BitVec 8)} {ePhnum nHdr : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ObjLink.ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hhok : ObjLink.elf64HeaderOkFor eMachine hdrBytes nHdr = true)
    (hany : ObjLink.anyProgramHeader (ObjLink.phdrEntryMapsBssRange vaddr len) nHdr (hdrBytes.drop 64) = true) :
    W.memPool m (addrRangeDomCore vaddr len) = L.ptsTo vaddr .full (List.replicate len 0#8) := by
  obtain ⟨hbrk_le, _, hcells⟩ :=
    ObjLink.phdrBssRange_sound_for hparse hmem hhdr hhok hany
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  have hrep_len : (List.replicate len (0#8)).length = len := List.length_replicate
  conv => lhs; rw [← hrep_len]
  apply W.memPool_range_rw m vaddr (List.replicate len 0#8) (by omega)
  intro i hi
  have hc := hcells i (hrep_len ▸ hi)
  simpa [List.getElem_replicate] using hc

/-! ## 3. `execve(2)` Stack Bounds & Polymorphic `ExecveStackLayoutCore` -/

/-- Sign-extended 32-bit left-shift by 3 equals `BitVec.ofNat 64 (8 * n)` whenever `n < 2 ^ 31`. -/
theorem sxtw_w_lsl3_eq {n : Nat} (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 3 = BitVec.ofNat 64 (8 * n) := by
  let w : BitVec 32 := (BitVec.ofNat 64 n).truncate 32
  have hw_nat : w.toNat = n := by
    dsimp only [w]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hmsb : w.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  change w.signExtend 64 <<< 3 = BitVec.ofNat 64 (8 * n)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hw_nat, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

theorem execve_info_addrs_toNat_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs}
    (hplat : cfg.platformBytes.length ≤ 8)
    (_htask : assump.taskSize < 2 ^ 64)
    (hv : ProcessInputs.ValidFor assump inputs) :
    let strLen := execveStrBlockLen inputs
    let padBelow := execveInfoPadBelowFor cfg inputs
    let padAbove := execveInfoPadAboveFor cfg inputs
    let plen := cfg.platformBytes.length
    strLen = 8 + (inputs.execfn.length + 1) + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp ∧
    execveInfoLenFor cfg inputs = 16 + padBelow + plen + padAbove + strLen ∧
    (execvePlatformAddrFor cfg inputs).toNat = execveInfoBaseNatFor cfg inputs + (16 + padBelow) ∧
    (execveArgvStrBaseFor cfg inputs).toNat =
      execveInfoBaseNatFor cfg inputs + (16 + padBelow + plen + padAbove) ∧
    (execveEnvpStrBaseFor cfg inputs).toNat =
      execveInfoBaseNatFor cfg inputs + (16 + padBelow + plen + padAbove + cstrTotalBytes inputs.argv) ∧
    (execveExecfnAddrFor cfg inputs).toNat =
      execveInfoBaseNatFor cfg inputs +
        (16 + padBelow + plen + padAbove + cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp) := by
  have hb := execve_nat_bounds_for hplat hv
  have hstr : execveStrBlockLen inputs =
      8 + (inputs.execfn.length + 1) +
        cstrTotalBytes inputs.argv + cstrTotalBytes inputs.envp := by
    unfold execveStrBlockLen
    rw [foldl_cstr_len_flat, foldl_cstr_len_flat]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hinfo : execveInfoLenFor cfg inputs =
      16 + execveInfoPadBelowFor cfg inputs + cfg.platformBytes.length +
        execveInfoPadAboveFor cfg inputs + execveStrBlockLen inputs := rfl
  have hplat_addr : (execvePlatformAddrFor cfg inputs).toNat =
      execveInfoBaseNatFor cfg inputs + (16 + execveInfoPadBelowFor cfg inputs) := by
    unfold execvePlatformAddrFor
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.2.2, bv_toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hargv_b : (execveArgvStrBaseFor cfg inputs).toNat =
      execveInfoBaseNatFor cfg inputs +
        (16 + execveInfoPadBelowFor cfg inputs + cfg.platformBytes.length +
          execveInfoPadAboveFor cfg inputs) := by
    unfold execveArgvStrBaseFor
    rw [BitVec.toNat_add, hplat_addr, bv_toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have henvp_b : (execveEnvpStrBaseFor cfg inputs).toNat =
      execveInfoBaseNatFor cfg inputs +
        (16 + execveInfoPadBelowFor cfg inputs + cfg.platformBytes.length +
          execveInfoPadAboveFor cfg inputs + cstrTotalBytes inputs.argv) := by
    unfold execveEnvpStrBaseFor
    rw [packCStringList_eq, BitVec.toNat_add, hargv_b, bv_toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    dsimp only; omega
  have hexec_b : (execveExecfnAddrFor cfg inputs).toNat =
      execveInfoBaseNatFor cfg inputs +
        (16 + execveInfoPadBelowFor cfg inputs + cfg.platformBytes.length +
          execveInfoPadAboveFor cfg inputs + cstrTotalBytes inputs.argv +
          cstrTotalBytes inputs.envp) := by
    unfold execveExecfnAddrFor
    rw [packCStringList_eq, BitVec.toNat_add, henvp_b, bv_toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    dsimp only; omega
  exact ⟨hstr, hinfo, hplat_addr, hargv_b, henvp_b, hexec_b⟩

theorem execveRandomAddr_ne_zero_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs} (hplat : cfg.platformBytes.length ≤ 8)
    (hv : ProcessInputs.ValidFor assump inputs) :
    execveRandomAddrFor cfg inputs ≠ 0#64 := by
  have hb := execve_nat_bounds_for hplat hv
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl
  intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega

theorem execvePlatformAddr_ne_zero_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64)
    (hv : ProcessInputs.ValidFor assump inputs) :
    execvePlatformAddrFor cfg inputs ≠ 0#64 := by
  have hb := execve_nat_bounds_for hplat hv
  have hi := execve_info_addrs_toNat_for hplat htask hv
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl
  intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega

theorem execveExecfnAddr_ne_zero_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64)
    (hv : ProcessInputs.ValidFor assump inputs) :
    execveExecfnAddrFor cfg inputs ≠ 0#64 := by
  have hb := execve_nat_bounds_for hplat hv
  have hi := execve_info_addrs_toNat_for hplat htask hv
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl
  intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega

private theorem add_ofNat_ne_zero_of_bounds_for {taskSize : Nat} (htask : taskSize < 2 ^ 64)
    {base : BitVec 64} {off : Nat}
    (hge : STACK_BASE_MIN ≤ base.toNat) (hle : base.toNat + off ≤ taskSize) :
    base + BitVec.ofNat 64 off ≠ 0#64 := by
  have hpos : 0 < STACK_BASE_MIN := by decide
  have hlt : base.toNat + off < 2 ^ 64 := Nat.lt_of_le_of_lt hle htask
  intro hz
  have hnat := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, bv_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt),
    Nat.mod_eq_of_lt hlt] at hnat
  change base.toNat + off = 0 at hnat
  omega

theorem execveArgvAddr_ne_zero_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64)
    (hv : ProcessInputs.ValidFor assump inputs)
    {i : Nat} (hi : i < inputs.argv.length) :
    (execveArgvAddrsFor cfg inputs)[i]'(by simp [hi]) ≠ 0#64 := by
  obtain ⟨hb1, _, hb3, hb4, hb5, hb6, _, _, _⟩ := execve_nat_bounds_for hplat hv
  obtain ⟨hraw, hlen_info, _, hargv, _, _⟩ := execve_info_addrs_toNat_for hplat htask hv
  obtain ⟨pre, post, _, haddr, hlen⟩ :=
    cstrFlatBytes_split_getElem (execveArgvStrBaseFor cfg inputs) 0 inputs.argv hi
  have hget : (execveArgvAddrsFor cfg inputs)[i]'(by simp [hi]) =
      execveArgvStrBaseFor cfg inputs + BitVec.ofNat 64 pre.length := by
    unfold execveArgvAddrsFor
    simp only [packCStringList_eq, Nat.zero_add] at haddr ⊢
    exact haddr
  rw [hget]
  exact add_ofNat_ne_zero_of_bounds_for htask
    (by clear hraw hlen_info hb3 hb6 hlen haddr hget; omega)
    (by clear hb1 hb4 hb5 haddr hget; omega)

theorem execveEnvpAddr_ne_zero_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64)
    (hv : ProcessInputs.ValidFor assump inputs)
    {j : Nat} (hj : j < inputs.envp.length) :
    (execveEnvpAddrsFor cfg inputs)[j]'(by simp [hj]) ≠ 0#64 := by
  obtain ⟨hb1, _, hb3, hb4, hb5, hb6, _, _, _⟩ := execve_nat_bounds_for hplat hv
  obtain ⟨hraw, hlen_info, _, _, henvp, _⟩ := execve_info_addrs_toNat_for hplat htask hv
  obtain ⟨pre, post, _, haddr, hlen⟩ :=
    cstrFlatBytes_split_getElem (execveEnvpStrBaseFor cfg inputs) 0 inputs.envp hj
  have hget : (execveEnvpAddrsFor cfg inputs)[j]'(by simp [hj]) =
      execveEnvpStrBaseFor cfg inputs + BitVec.ofNat 64 pre.length := by
    unfold execveEnvpAddrsFor
    simp only [packCStringList_eq, Nat.zero_add] at haddr ⊢
    exact haddr
  rw [hget]
  exact add_ofNat_ne_zero_of_bounds_for htask
    (by clear hraw hlen_info hb3 hb6 hlen haddr hget; omega)
    (by clear hb1 hb4 hb5 haddr hget; omega)

theorem argv_no_nul_for {assump : ArchAssumptions} {inputs : ProcessInputs}
    (hv : ProcessInputs.ValidFor assump inputs) {i : Nat} (hi : i < inputs.argv.length) :
    0#8 ∉ inputs.argv[i] :=
  hv.1.no_nul.1 inputs.argv[i] (List.getElem_mem hi)

theorem envp_no_nul_for {assump : ArchAssumptions} {inputs : ProcessInputs}
    (hv : ProcessInputs.ValidFor assump inputs) {j : Nat} (hj : j < inputs.envp.length) :
    0#8 ∉ inputs.envp[j] :=
  hv.1.no_nul.2.1 inputs.envp[j] (List.getElem_mem hj)

theorem execfn_no_nul_for {assump : ArchAssumptions} {inputs : ProcessInputs}
    (hv : ProcessInputs.ValidFor assump inputs) :
    0#8 ∉ inputs.execfn :=
  hv.1.no_nul.2.2

private theorem ptsTo_mid_core {Prop_ : Type} [L : IpmLogic Prop_]
    (base : BitVec 64) (dq : Dfrac)
    {bs pre mid post : List (BitVec 8)}
    (hbs : bs = pre ++ mid ++ post)
    (hlen : bs.length ≤ 2 ^ 64) :
    L.Entails (L.ptsTo base dq bs) (L.ptsTo (base + BitVec.ofNat 64 pre.length) dq mid) := by
  subst hbs
  simp only [List.length_append] at hlen
  rw [List.append_assoc, L.ptsTo_append (by simp only [List.length_append]; omega),
    L.ptsTo_append (by omega)]
  exact L.entails_trans (IpmLogic.sepConj_elim_right _ _) (L.sepConj_elim_left _ _)

private theorem ptsTo_flatMap_word_core {Prop_ : Type} [L : IpmLogic Prop_]
    {base : BitVec 64} {dq : Dfrac}
    {ws : List (BitVec 64)} {idx : Nat} (hidx : idx < ws.length)
    (hlen : 8 * ws.length ≤ 2 ^ 64) :
    L.Entails (L.ptsTo base dq (ws.flatMap (Obj.bytesLE 8)))
      (ptsToU64G (base + BitVec.ofNat 64 (8 * idx)) dq ws[idx]) := by
  have hsplit : ws.flatMap (Obj.bytesLE 8) =
      (ws.take idx).flatMap (Obj.bytesLE 8) ++ leBytes64 ws[idx] ++
        (ws.drop (idx + 1)).flatMap (Obj.bytesLE 8) := by
    conv => lhs; rw [← List.take_append_drop idx ws]
    rw [List.drop_eq_getElem_cons hidx, List.flatMap_append, List.flatMap_cons,
      AtomSep.Pure.leBytes64_eq_bytesLE, List.append_assoc]
  have hpre_len : ((ws.take idx).flatMap (Obj.bytesLE 8)).length = 8 * idx := by
    rw [length_flatMap_bytesLE8, List.length_take_of_le (Nat.le_of_lt hidx)]
  have htot_len : (ws.flatMap (Obj.bytesLE 8)).length ≤ 2 ^ 64 := by
    rw [length_flatMap_bytesLE8]; exact hlen
  have hmid := ptsTo_mid_core (L := L) base dq hsplit htot_len
  rwa [hpre_len] at hmid

private theorem leBytes64_eq_append_leBytes32_local (v : BitVec 64) :
    leBytes64 v = leBytes32 (v.extractLsb' 0 32) ++ leBytes32 (v.extractLsb' 32 32) := by
  unfold leBytes64 leBytes32
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i hi
     simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb',
       decide_eq_true (by omega : i < 32), decide_eq_true (by omega : 8 + i < 32),
       decide_eq_true (by omega : 16 + i < 32), decide_eq_true (by omega : 24 + i < 32),
       Bool.true_and, Nat.zero_add]
     try (congr 1; omega))

private theorem ptsToU64G_split32 {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64G (L := L) addr dq v =
      L.sepConj
        (ptsToU32G (L := L) addr dq (v.extractLsb' 0 32))
        (ptsToU32G (L := L) (addr + 4#64) dq (v.extractLsb' 32 32)) := by
  unfold ptsToU64G ptsToU32G
  rw [leBytes64_eq_append_leBytes32_local v,
    L.ptsTo_append (by simp [AtomSep.Pure.leBytes32_length])]
  rfl

private theorem flatMap_pair_getElem (ps : List (BitVec 64 × BitVec 64)) {m : Nat}
    (hm : m < ps.length) :
    (ps.flatMap fun (t, v) => [t, v])[2 * m]'(by rw [length_flatMap_pair_words]; omega) =
      ps[m].1 ∧
    (ps.flatMap fun (t, v) => [t, v])[2 * m + 1]'(by rw [length_flatMap_pair_words]; omega) =
      ps[m].2 := by
  induction ps generalizing m with
  | nil => cases hm
  | cons p rest ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hm' : m' < rest.length := Nat.lt_of_succ_lt_succ hm
      obtain ⟨h1, h2⟩ := ih hm'
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen2 : ([p.1, p.2] : List (BitVec 64)).length = 2 := rfl
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simpa [hlen2, show 2 * (m' + 1) - 2 = 2 * m' by omega] using h1
      · rw [List.getElem_append_right (by omega)]
        simpa [hlen2, show 2 * (m' + 1) + 1 - 2 = 2 * m' + 1 by omega] using h2

private theorem execveTableWordsFor_unpadded_prefix (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    let hdr := [BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrsFor cfg inputs ++ [0#64] ++
      execveEnvpAddrsFor cfg inputs ++ [0#64]
    let auxPairs := execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++ [(AuxvTag.null, 0#64)]
    let unpadded := hdr ++ auxPairs.flatMap (fun (t, v) => [t, v])
    ∃ padWs, execveTableWordsFor cfg inputs phdrAddr phent phnum entryAddr = unpadded ++ padWs :=
  ⟨[], by unfold execveTableWordsFor; simp⟩

/-- Architecture-neutral persistent separation-logic layout of the initial Linux `execve(2)`
    user stack frame `[sp, stackTop)` parameterized by `cfg : ElfArchConfig`,
    `assump : ArchAssumptions`, and `[L : IpmLogic Prop_]`. -/
@[expose] def ExecveStackLayoutCore {Prop_ : Type} [L : IpmLogic Prop_]
    (cfg : ElfArchConfig) (assump : ArchAssumptions)
    (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : Prop_ :=
  L.sepConj
    (L.pure (ProcessInputs.ValidFor assump inputs ∧ sp = execveInitialSpFor cfg inputs))
    (L.ptsTo sp .discarded (execveFrameBytesFor cfg inputs phdrAddr phent phnum entryAddr))

instance instIsPersistentExecveStackLayoutCore {Prop_ : Type} [L : IpmLogic Prop_]
    (cfg : ElfArchConfig) (assump : ArchAssumptions)
    (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    IsPersistent (L := L)
      (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr) := by
  unfold ExecveStackLayoutCore
  have h1 : IsPersistent (L := L)
      (L.pure (ProcessInputs.ValidFor assump inputs ∧ sp = execveInitialSpFor cfg inputs)) :=
    inferInstance
  have h2 : IsPersistent (L := L)
      (L.ptsTo sp .discarded (execveFrameBytesFor cfg inputs phdrAddr phent phnum entryAddr)) :=
    ⟨L.ptsTo_discarded_pers _ _⟩
  exact instIsPersistentSepConj _ _

namespace ExecveStackLayoutCore

theorem valid_and_sp {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.pure (ProcessInputs.ValidFor assump inputs ∧ sp = execveInitialSpFor cfg inputs ∧
        sp.toNat % 16 = 0)) := by
  unfold ExecveStackLayoutCore
  refine L.pure_sepConj_elim_left fun ⟨hv, hsp⟩ => ?_
  have hal : sp.toNat % 16 = 0 := hsp ▸ execveInitialSp_aligned16_for hplat hv
  exact L.entails_trans (IpmLogic.affine_elim _) (L.pure_intro ⟨hv, hsp, hal⟩)

theorem table_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (_htask : assump.taskSize ≤ 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.ptsTo sp .discarded
        ((execveTableWordsFor cfg inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8))) := by
  unfold ExecveStackLayoutCore execveFrameBytesFor execveTableBytesFor
  refine L.pure_sepConj_elim_left fun ⟨hv, _⟩ => ?_
  have hbud := execve_frame_budget_for hplat hv
  have hstk_le : inputs.init.stackSize ≤ assump.taskSize :=
    Nat.le_trans hv.2.1.2.1.size_aligned.2 hv.2.1.2.1.top_aligned.2
  rw [List.append_assoc]
  have hlen :
      ((execveTableWordsFor cfg inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8)).length +
        (List.replicate (execveTablePadLenFor cfg inputs) 0#8 ++ execveInfoBytesFor cfg inputs).length ≤ 2 ^ 64 := by
    rw [List.length_append, List.length_replicate, length_flatMap_bytesLE8,
      length_execveTableWordsFor, length_execveInfoBytesFor cfg hv.2.1.1.random16]
    unfold execveTableBytesLenFor at hbud
    omega
  rw [L.ptsTo_append hlen]
  exact L.sepConj_elim_left _ _

theorem info_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (_htask : assump.taskSize < 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.ptsTo (execveRandomAddrFor cfg inputs) .discarded (execveInfoBytesFor cfg inputs)) := by
  unfold ExecveStackLayoutCore execveFrameBytesFor
  refine L.pure_sepConj_elim_left fun ⟨hv, hsp⟩ => ?_
  subst hsp
  have hb := execve_nat_bounds_for hplat hv
  have htbl_len :
      (execveTableBytesFor cfg inputs phdrAddr phent phnum entryAddr).length =
        execveTableBytesLenFor cfg inputs :=
    length_execveTableBytesFor cfg inputs phdrAddr phent phnum entryAddr
  have hlen :
      (execveTableBytesFor cfg inputs phdrAddr phent phnum entryAddr).length +
        (execveInfoBytesFor cfg inputs).length ≤ 2 ^ 64 := by
    rw [htbl_len, length_execveInfoBytesFor cfg hv.2.1.1.random16]
    omega
  have haddr :
      execveInitialSpFor cfg inputs + BitVec.ofNat 64 (execveTableBytesLenFor cfg inputs) =
        execveRandomAddrFor cfg inputs := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2,
      bv_toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hb.2.2.2.2.1
  rw [L.ptsTo_append hlen, htbl_len, haddr]
  exact IpmLogic.sepConj_elim_right _ _

private abbrev unpaddedWordsFor (cfg : ElfArchConfig) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 64) :=
  BitVec.ofNat 64 inputs.argv.length ::
    (execveArgvAddrsFor cfg inputs ++
      (0#64 :: (execveEnvpAddrsFor cfg inputs ++
        (0#64 :: (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++
          [(AuxvTag.null, 0#64)]).flatMap (fun (t, v) => [t, v])))))

private theorem unpadded_word_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64)
    {idx : Nat} (hidx : idx < (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr).length) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (ptsToU64G (sp + BitVec.ofNat 64 (8 * idx)) .discarded
        ((unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr)[idx]'hidx)) := by
  refine L.entails_trans (L.assert_pure_left (valid_and_sp hplat)) ?_
  refine L.pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  refine L.entails_trans (table_ptsTo hplat htask) ?_
  have hbud := execve_frame_budget_for hplat hv
  have hstk_le : inputs.init.stackSize ≤ assump.taskSize :=
    Nat.le_trans hv.2.1.2.1.size_aligned.2 hv.2.1.2.1.top_aligned.2
  obtain ⟨padWs, hws_raw⟩ :=
    execveTableWordsFor_unpadded_prefix cfg inputs phdrAddr phent phnum entryAddr
  have hws : execveTableWordsFor cfg inputs phdrAddr phent phnum entryAddr =
      unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr ++ padWs := by
    simpa [unpaddedWordsFor, List.append_assoc] using hws_raw
  have hidx_ws : idx < (execveTableWordsFor cfg inputs phdrAddr phent phnum entryAddr).length := by
    rw [hws, List.length_append]; omega
  have h8len : 8 * (execveTableWordsFor cfg inputs phdrAddr phent phnum entryAddr).length ≤ 2 ^ 64 := by
    rw [length_execveTableWordsFor]; unfold execveTableBytesLenFor at hbud; omega
  have hget : (execveTableWordsFor cfg inputs phdrAddr phent phnum entryAddr)[idx]'hidx_ws =
      (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr)[idx]'hidx := by
    simp only [hws]
    exact List.getElem_append_left hidx
  rw [← hget]
  exact ptsTo_flatMap_word_core hidx_ws h8len

theorem argc_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (ptsToU64G sp .discarded (BitVec.ofNat 64 inputs.argv.length)) := by
  have h := unpadded_word_ptsTo (L := L) (cfg := cfg) (assump := assump)
    (sp := sp) (inputs := inputs) (phdrAddr := phdrAddr) (phent := phent)
    (phnum := phnum) (entryAddr := entryAddr) hplat htask (idx := 0) (by simp [unpaddedWordsFor])
  simpa [unpaddedWordsFor] using h

theorem argc_ptsToU32 {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (ptsToU32G sp .discarded (BitVec.ofNat 32 inputs.argv.length)) := by
  refine L.entails_trans (L.assert_pure_left (valid_and_sp hplat)) ?_
  refine L.pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  have hlt := (argv_envp_count_bounds_for hv).2.2.1
  have hextr : (BitVec.ofNat 64 inputs.argv.length).extractLsb' 0 32 =
      BitVec.ofNat 32 inputs.argv.length := by
    change BitVec.ofNat 32 ((BitVec.ofNat 64 inputs.argv.length).toNat >>> 0) =
      BitVec.ofNat 32 inputs.argv.length
    rw [Nat.shiftRight_zero, bv_toNat_ofNat_lt (by omega)]
  refine L.entails_trans (argc_ptsTo hplat htask) ?_
  rw [ptsToU64G_split32, hextr]
  exact L.sepConj_elim_left _ _

theorem argv_ptr_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64)
    {i : Nat} (hi : i < inputs.argv.length) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (ptsToU64G (execveArgvPtr sp + BitVec.ofNat 64 (8 * i)) .discarded
        ((execveArgvAddrsFor cfg inputs)[i]'(by simp [hi]))) := by
  have hidx : i + 1 < (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr).length := by
    simp [unpaddedWordsFor]; omega
  have h := unpadded_word_ptsTo (L := L) (cfg := cfg) (assump := assump)
    (sp := sp) hplat htask hidx
  have haddr : sp + BitVec.ofNat 64 (8 * (i + 1)) =
      execveArgvPtr sp + BitVec.ofNat 64 (8 * i) := by
    unfold execveArgvPtr
    rw [BitVec.add_assoc]
    congr 1
    change _ = BitVec.ofNat 64 8 + _
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hval : (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr)[i + 1]'hidx =
      (execveArgvAddrsFor cfg inputs)[i]'(by simp [hi]) := by
    dsimp only [unpaddedWordsFor]
    rw [List.getElem_cons_succ, List.getElem_append_left (by simp [hi])]
  rwa [haddr, hval] at h

private theorem cstrAddrsFrom_zero (base : BitVec 64) (strs : List (List (BitVec 8)))
    (h0 : 0 < strs.length) :
    (cstrAddrsFrom base 0 strs)[0]'(by simp [h0]) = base := by
  cases strs with
  | nil => simp at h0
  | cons _ _ => simp [cstrAddrsFrom]

private theorem execveArgvAddrsFor_zero (cfg : ElfArchConfig) {inputs : ProcessInputs}
    (h0 : 0 < inputs.argv.length) :
    (execveArgvAddrsFor cfg inputs)[0]'(by simp [h0]) = execveArgvStrBaseFor cfg inputs := by
  have heq : execveArgvAddrsFor cfg inputs =
      cstrAddrsFrom (execveArgvStrBaseFor cfg inputs) 0 inputs.argv := by
    unfold execveArgvAddrsFor
    rw [packCStringList_eq]
  simp only [heq]
  exact cstrAddrsFrom_zero (execveArgvStrBaseFor cfg inputs) inputs.argv h0

private theorem head?_eq_some_getElem_zero {α : Type} (xs : List α) (h0 : 0 < xs.length) :
    xs.head? = some (xs[0]'h0) := by
  cases xs with
  | nil => simp at h0
  | cons _ _ => rfl

theorem argv0_ptr_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (ptsToU64G (execveArgvPtr sp) .discarded (execveArgvStrBaseFor cfg inputs)) := by
  refine L.entails_trans (L.assert_pure_left (valid_and_sp hplat)) ?_
  refine L.pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  have h0 : 0 < inputs.argv.length := (argv_envp_count_bounds_for hv).1
  have h := argv_ptr_ptsTo (L := L) (cfg := cfg) (assump := assump)
    (sp := sp) (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum)
    (entryAddr := entryAddr) hplat htask h0
  have hbase := execveArgvAddrsFor_zero cfg h0
  simpa [hbase] using h

theorem argv_null_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (ptsToU64G (execveArgvPtr sp + BitVec.ofNat 64 (8 * inputs.argv.length)) .discarded 0#64) := by
  let idx := inputs.argv.length + 1
  have hidx : idx < (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr).length := by
    simp [idx, unpaddedWordsFor]
  have h := unpadded_word_ptsTo (L := L) (cfg := cfg) (assump := assump)
    (sp := sp) hplat htask hidx
  have haddr : sp + BitVec.ofNat 64 (8 * idx) =
      execveArgvPtr sp + BitVec.ofNat 64 (8 * inputs.argv.length) := by
    unfold execveArgvPtr
    rw [BitVec.add_assoc]
    congr 1
    change _ = BitVec.ofNat 64 8 + _
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hval : (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr)[idx]'hidx = 0#64 := by
    dsimp only [idx, unpaddedWordsFor]
    rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
    simp
  rwa [haddr, hval] at h

theorem envp_ptr_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64)
    {j : Nat} (hj : j < inputs.envp.length) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (ptsToU64G (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * j)) .discarded
        ((execveEnvpAddrsFor cfg inputs)[j]'(by simp [hj]))) := by
  let idx := (inputs.argv.length + 1 + j) + 1
  have hidx : idx < (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr).length := by
    simp [idx, unpaddedWordsFor]; omega
  have h := unpadded_word_ptsTo (L := L) (cfg := cfg) (assump := assump)
    (sp := sp) hplat htask hidx
  have haddr : sp + BitVec.ofNat 64 (8 * idx) =
      execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * j) := by
    unfold execveEnvpPtr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
  have hval : (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr)[idx]'hidx =
      (execveEnvpAddrsFor cfg inputs)[j]'(by simp [hj]) := by
    dsimp only [idx, unpaddedWordsFor]
    rw [List.getElem_cons_succ, List.getElem_append_right (by simp; omega)]
    have hsub : inputs.argv.length + 1 + j - (execveArgvAddrsFor cfg inputs).length = j + 1 := by
      simp; omega
    simp only [hsub, List.getElem_cons_succ]
    exact List.getElem_append_left (by simp [hj])
  rwa [haddr, hval] at h

theorem envp_null_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (ptsToU64G (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length))
        .discarded 0#64) := by
  let idx := (inputs.argv.length + 1 + inputs.envp.length) + 1
  have hidx : idx < (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr).length := by
    simp [idx, unpaddedWordsFor]; omega
  have h := unpadded_word_ptsTo (L := L) (cfg := cfg) (assump := assump)
    (sp := sp) hplat htask hidx
  have haddr : sp + BitVec.ofNat 64 (8 * idx) =
      execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length) := by
    unfold execveEnvpPtr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
  have hval : (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr)[idx]'hidx = 0#64 := by
    dsimp only [idx, unpaddedWordsFor]
    rw [List.getElem_cons_succ, List.getElem_append_right (by simp; omega)]
    have hsub : inputs.argv.length + 1 + inputs.envp.length -
        (execveArgvAddrsFor cfg inputs).length = inputs.envp.length + 1 := by
      simp; omega
    simp only [hsub, List.getElem_cons_succ,
      List.getElem_append_right (show (execveEnvpAddrsFor cfg inputs).length ≤ inputs.envp.length by simp)]
    simp
  rwa [haddr, hval] at h

private theorem pers_dup_self {Prop_ : Type} [L : IpmLogic Prop_] (P : Prop_) [hP : IsPersistent (L := L) P] :
    P = L.sepConj P P := by
  have heq : L.pers P = P := L.pers_eq_self P hP.persistent
  conv => lhs; rw [← heq]
  rw [L.pers_dup_box P, heq]

private theorem auxv_pair_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64)
    {m : Nat}
    (hm : m < (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++
      [(AuxvTag.null, 0#64)]).length) :
    let auxPairs := execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++
      [(AuxvTag.null, 0#64)]
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.sepConj
        (ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * m)) .discarded auxPairs[m].1)
        (ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * m + 8)) .discarded auxPairs[m].2)) := by
  intro auxPairs
  have hm' : m < auxPairs.length := hm
  have hword : ∀ (w : Nat) (hw : w < (auxPairs.flatMap fun (t, v) => [t, v]).length),
      L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
        (ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (8 * w)) .discarded
          ((auxPairs.flatMap fun (t, v) => [t, v])[w]'hw)) := by
    intro w hw
    have hw_len : w < 2 * auxPairs.length := by
      rwa [length_flatMap_pair_words] at hw
    let idx := (inputs.argv.length + 2 + inputs.envp.length + w) + 1
    have hidx : idx < (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr).length := by
      dsimp only [idx, unpaddedWordsFor]
      simp only [List.length_cons, List.length_append, List.length_nil,
        length_execveArgvAddrsFor, length_execveEnvpAddrsFor, length_flatMap_pair_words]
      dsimp only [auxPairs] at hw_len
      simp only [List.length_append, List.length_cons, List.length_nil] at hw_len
      omega
    have h := unpadded_word_ptsTo (L := L) (cfg := cfg) (assump := assump)
      (sp := sp) hplat htask hidx
    have haddr : sp + BitVec.ofNat 64 (8 * idx) =
        execveAuxvPtr sp inputs + BitVec.ofNat 64 (8 * w) := by
      unfold execveAuxvPtr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
    have hval : (unpaddedWordsFor cfg inputs phdrAddr phent phnum entryAddr)[idx]'hidx =
        (auxPairs.flatMap fun (t, v) => [t, v])[w]'hw := by
      dsimp only [idx, unpaddedWordsFor]
      rw [List.getElem_cons_succ, List.getElem_append_right (by simp; omega)]
      have hs1 : inputs.argv.length + 2 + inputs.envp.length + w -
          (execveArgvAddrsFor cfg inputs).length = (inputs.envp.length + 1 + w) + 1 := by
        simp; omega
      simp only [hs1, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      have hs2 : inputs.envp.length + 1 + w - (execveEnvpAddrsFor cfg inputs).length = w + 1 := by
        simp; omega
      simp only [hs2, List.getElem_cons_succ]
      rfl
    rwa [haddr, hval] at h
  obtain ⟨hfst, hsnd⟩ := flatMap_pair_getElem auxPairs hm'
  have hw0 : 2 * m < (auxPairs.flatMap fun (t, v) => [t, v]).length := by
    rw [length_flatMap_pair_words]; omega
  have hw1 : 2 * m + 1 < (auxPairs.flatMap fun (t, v) => [t, v]).length := by
    rw [length_flatMap_pair_words]; omega
  have h0 := hword (2 * m) hw0
  have h1 := hword (2 * m + 1) hw1
  rw [hfst, show 8 * (2 * m) = 16 * m by omega] at h0
  rw [hsnd, show 8 * (2 * m + 1) = 16 * m + 8 by omega] at h1
  exact L.entails_trans
    (IpmLogic.entails_of_eq
      (pers_dup_self (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)))
    (L.sepConj_mono h0 h1)

theorem auxv_entry_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64)
    {k : Nat} (hk : k < (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr).length) :
    let e := (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr)[k]'hk
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.sepConj
        (ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded e.1)
        (ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded e.2)) := by
  have hm : k < (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++
      [(AuxvTag.null, 0#64)]).length := by
    rw [List.length_append]; omega
  have h := auxv_pair_ptsTo (L := L) (cfg := cfg) (assump := assump) (sp := sp) hplat htask hm
  dsimp only at h ⊢
  rwa [List.getElem_append_left hk] at h

theorem auxv_null_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize ≤ 2 ^ 64) :
    let n := (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr).length
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.sepConj
        (ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n)) .discarded 0#64)
        (ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n + 8)) .discarded 0#64)) := by
  intro n
  have hm : n < (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++
      [(AuxvTag.null, 0#64)]).length := by
    dsimp only [n]; rw [List.length_append]; simp
  have h := auxv_pair_ptsTo (L := L) (cfg := cfg) (assump := assump) (sp := sp) hplat htask hm
  dsimp only at h
  have hget : (execveAuxvEntriesFor cfg inputs phdrAddr phent phnum entryAddr ++
      [(AuxvTag.null, 0#64)])[n]'hm = (0#64, 0#64) := by
    rw [List.getElem_append_right (Nat.le_refl n)]
    simp [n, AuxvTag.null]
  rwa [hget] at h

private theorem execveInfoBytesFor_eq (cfg : ElfArchConfig) (inputs : ProcessInputs) :
    let padBelow := execveInfoPadBelowFor cfg inputs
    let padAbove := execveInfoPadAboveFor cfg inputs
    execveInfoBytesFor cfg inputs =
      inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
        cfg.platformBytes ++ List.replicate padAbove 0#8 ++
        cstrFlatBytes inputs.argv ++ cstrFlatBytes inputs.envp ++
        (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8 := by
  dsimp only
  unfold execveInfoBytesFor
  rw [packCStringList_eq, packCStringList_eq]

private theorem execveInfoBytesFor_len_le {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {inputs : ProcessInputs}
    (hplat : cfg.platformBytes.length ≤ 8) (_htask : assump.taskSize ≤ 2 ^ 64)
    (hv : ProcessInputs.ValidFor assump inputs) :
    (execveInfoBytesFor cfg inputs).length ≤ 2 ^ 64 := by
  have hb := execve_nat_bounds_for hplat hv
  rw [length_execveInfoBytesFor cfg hv.2.1.1.random16]
  omega

theorem random_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.ptsTo (execveRandomAddrFor cfg inputs) .discarded inputs.init.auxv.randomBytes) := by
  refine L.entails_trans (L.assert_pure_left (valid_and_sp hplat)) ?_
  refine L.pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  refine L.entails_trans (info_ptsTo hplat htask) ?_
  have hsplit : execveInfoBytesFor cfg inputs =
      [] ++ inputs.init.auxv.randomBytes ++
        (List.replicate (execveInfoPadBelowFor cfg inputs) 0#8 ++
          cfg.platformBytes ++ List.replicate (execveInfoPadAboveFor cfg inputs) 0#8 ++
          cstrFlatBytes inputs.argv ++ cstrFlatBytes inputs.envp ++
          (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8) := by
    simp [execveInfoBytesFor_eq, List.append_assoc]
  simpa using ptsTo_mid_core (L := L) (execveRandomAddrFor cfg inputs) .discarded hsplit
    (execveInfoBytesFor_len_le hplat (Nat.le_of_lt htask) hv)

theorem platform_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.ptsTo (execvePlatformAddrFor cfg inputs) .discarded cfg.platformBytes) := by
  refine L.entails_trans (L.assert_pure_left (valid_and_sp hplat)) ?_
  refine L.pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  refine L.entails_trans (info_ptsTo hplat htask) ?_
  let padBelow := execveInfoPadBelowFor cfg inputs
  let padAbove := execveInfoPadAboveFor cfg inputs
  have hsplit : execveInfoBytesFor cfg inputs =
      (inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8) ++ cfg.platformBytes ++
        (List.replicate padAbove 0#8 ++ cstrFlatBytes inputs.argv ++ cstrFlatBytes inputs.envp ++
          (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8) := by
    simp [execveInfoBytesFor_eq, padBelow, padAbove, List.append_assoc]
  have hpre : (inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8).length = 16 + padBelow := by
    simp [hv.2.1.1.random16]
  have hmid := ptsTo_mid_core (L := L) (execveRandomAddrFor cfg inputs) .discarded hsplit
    (execveInfoBytesFor_len_le hplat (Nat.le_of_lt htask) hv)
  rwa [hpre] at hmid

theorem argv_cstr_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64)
    {i : Nat} (hi : i < inputs.argv.length) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.ptsTo ((execveArgvAddrsFor cfg inputs)[i]'(by simp [hi])) .discarded
        (inputs.argv[i] ++ [0#8])) := by
  refine L.entails_trans (L.assert_pure_left (valid_and_sp hplat)) ?_
  refine L.pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  refine L.entails_trans (info_ptsTo hplat htask) ?_
  let padBelow := execveInfoPadBelowFor cfg inputs
  let padAbove := execveInfoPadAboveFor cfg inputs
  have hsplit1 : execveInfoBytesFor cfg inputs =
      (inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
        cfg.platformBytes ++ List.replicate padAbove 0#8) ++
        cstrFlatBytes inputs.argv ++
        (cstrFlatBytes inputs.envp ++ (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8) := by
    simp [execveInfoBytesFor_eq, padBelow, padAbove, List.append_assoc]
  have hpre1 : (inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
      cfg.platformBytes ++ List.replicate padAbove 0#8).length =
      (16 + padBelow) + (cfg.platformBytes.length + padAbove) := by
    simp [hv.2.1.1.random16]; omega
  have haddr1 : execveRandomAddrFor cfg inputs +
      BitVec.ofNat 64 ((16 + padBelow) + (cfg.platformBytes.length + padAbove)) =
      execveArgvStrBaseFor cfg inputs := by
    unfold execveArgvStrBaseFor execvePlatformAddrFor
    rw [BitVec.add_assoc]; congr 1
    rw [← BitVec.ofNat_add]
  have hblk := ptsTo_mid_core (L := L) (execveRandomAddrFor cfg inputs) .discarded hsplit1
    (execveInfoBytesFor_len_le hplat (Nat.le_of_lt htask) hv)
  rw [hpre1, haddr1] at hblk
  obtain ⟨pre, post, hflat, haddr2, _⟩ :=
    cstrFlatBytes_split_getElem (execveArgvStrBaseFor cfg inputs) 0 inputs.argv hi
  have hget : (execveArgvAddrsFor cfg inputs)[i]'(by simp [hi]) =
      execveArgvStrBaseFor cfg inputs + BitVec.ofNat 64 pre.length := by
    unfold execveArgvAddrsFor
    simp only [packCStringList_eq, Nat.zero_add] at haddr2 ⊢
    exact haddr2
  have htot_le : (cstrFlatBytes inputs.argv).length ≤ 2 ^ 64 := by
    have h1 := execveInfoBytesFor_len_le hplat (Nat.le_of_lt htask) hv
    rw [hsplit1, List.length_append, List.length_append] at h1
    omega
  rw [hget]
  exact L.entails_trans hblk
    (ptsTo_mid_core (L := L) (execveArgvStrBaseFor cfg inputs) .discarded hflat htot_le)

theorem argv0_cstr_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.sepExistsT fun s0 : List (BitVec 8) =>
        L.sepConj
          (L.pure (inputs.argv.head? = some s0 ∧ 0#8 ∉ s0 ∧ execveArgvStrBaseFor cfg inputs ≠ 0#64))
          (L.ptsTo (execveArgvStrBaseFor cfg inputs) .discarded (s0 ++ [0#8]))) := by
  refine L.entails_trans (L.assert_pure_left (valid_and_sp hplat)) ?_
  refine L.pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  have h0 : 0 < inputs.argv.length := (argv_envp_count_bounds_for hv).1
  let s0 := inputs.argv[0]'h0
  have hc := argv_cstr_ptsTo (L := L) (cfg := cfg) (assump := assump)
    (sp := sp) (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum)
    (entryAddr := entryAddr) hplat htask h0
  have hnn : 0#8 ∉ s0 := argv_no_nul_for hv h0
  have hnz := execveArgvAddr_ne_zero_for hplat htask hv h0
  have hbase := execveArgvAddrsFor_zero cfg h0
  rw [hbase] at hc hnz
  have hpure : inputs.argv.head? = some s0 ∧ 0#8 ∉ s0 ∧ execveArgvStrBaseFor cfg inputs ≠ 0#64 :=
    ⟨head?_eq_some_getElem_zero inputs.argv h0, hnn, hnz⟩
  refine L.entails_trans hc ?_
  refine L.entails_trans (L.pure_sepConj_intro_left hpure IpmLogic.entails_rfl) ?_
  exact L.sepExistsT_intro
    (fun s => L.sepConj
      (L.pure (inputs.argv.head? = some s ∧ 0#8 ∉ s ∧ execveArgvStrBaseFor cfg inputs ≠ 0#64))
      (L.ptsTo (execveArgvStrBaseFor cfg inputs) .discarded (s ++ [0#8])))
    s0

theorem envp_cstr_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64)
    {j : Nat} (hj : j < inputs.envp.length) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.ptsTo ((execveEnvpAddrsFor cfg inputs)[j]'(by simp [hj])) .discarded
        (inputs.envp[j] ++ [0#8])) := by
  refine L.entails_trans (L.assert_pure_left (valid_and_sp hplat)) ?_
  refine L.pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  refine L.entails_trans (info_ptsTo hplat htask) ?_
  let padBelow := execveInfoPadBelowFor cfg inputs
  let padAbove := execveInfoPadAboveFor cfg inputs
  have hsplit1 : execveInfoBytesFor cfg inputs =
      (inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
        cfg.platformBytes ++ List.replicate padAbove 0#8 ++ cstrFlatBytes inputs.argv) ++
        cstrFlatBytes inputs.envp ++
        ((inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8) := by
    simp [execveInfoBytesFor_eq, padBelow, padAbove, List.append_assoc]
  have hpre1 : (inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
      cfg.platformBytes ++ List.replicate padAbove 0#8 ++ cstrFlatBytes inputs.argv).length =
      ((16 + padBelow) + (cfg.platformBytes.length + padAbove)) + cstrTotalBytes inputs.argv := by
    simp [hv.2.1.1.random16, length_cstrFlatBytes]; omega
  have haddr1 : execveRandomAddrFor cfg inputs +
      BitVec.ofNat 64 (((16 + padBelow) + (cfg.platformBytes.length + padAbove)) + cstrTotalBytes inputs.argv) =
      execveEnvpStrBaseFor cfg inputs := by
    unfold execveEnvpStrBaseFor execveArgvStrBaseFor execvePlatformAddrFor
    rw [packCStringList_eq]
    dsimp only
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only [padBelow, padAbove]; omega)
  have hblk := ptsTo_mid_core (L := L) (execveRandomAddrFor cfg inputs) .discarded hsplit1
    (execveInfoBytesFor_len_le hplat (Nat.le_of_lt htask) hv)
  rw [hpre1, haddr1] at hblk
  obtain ⟨pre, post, hflat, haddr2, _⟩ :=
    cstrFlatBytes_split_getElem (execveEnvpStrBaseFor cfg inputs) 0 inputs.envp hj
  have hget : (execveEnvpAddrsFor cfg inputs)[j]'(by simp [hj]) =
      execveEnvpStrBaseFor cfg inputs + BitVec.ofNat 64 pre.length := by
    unfold execveEnvpAddrsFor
    simp only [packCStringList_eq, Nat.zero_add] at haddr2 ⊢
    exact haddr2
  have htot_le : (cstrFlatBytes inputs.envp).length ≤ 2 ^ 64 := by
    have h1 := execveInfoBytesFor_len_le hplat (Nat.le_of_lt htask) hv
    rw [hsplit1, List.length_append, List.length_append] at h1
    omega
  rw [hget]
  exact L.entails_trans hblk
    (ptsTo_mid_core (L := L) (execveEnvpStrBaseFor cfg inputs) .discarded hflat htot_le)

theorem execfn_ptsTo {Prop_ : Type} [L : IpmLogic Prop_]
    {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8) (htask : assump.taskSize < 2 ^ 64) :
    L.Entails (ExecveStackLayoutCore cfg assump sp inputs phdrAddr phent phnum entryAddr)
      (L.ptsTo (execveExecfnAddrFor cfg inputs) .discarded (inputs.execfn ++ [0#8])) := by
  refine L.entails_trans (L.assert_pure_left (valid_and_sp hplat)) ?_
  refine L.pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  refine L.entails_trans (info_ptsTo hplat htask) ?_
  let padBelow := execveInfoPadBelowFor cfg inputs
  let padAbove := execveInfoPadAboveFor cfg inputs
  have hsplit : execveInfoBytesFor cfg inputs =
      (inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
        cfg.platformBytes ++ List.replicate padAbove 0#8 ++
        cstrFlatBytes inputs.argv ++ cstrFlatBytes inputs.envp) ++
        (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8 := by
    simp [execveInfoBytesFor_eq, padBelow, padAbove, List.append_assoc]
  have hpre : (inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
      cfg.platformBytes ++ List.replicate padAbove 0#8 ++
      cstrFlatBytes inputs.argv ++ cstrFlatBytes inputs.envp).length =
      (((16 + padBelow) + (cfg.platformBytes.length + padAbove)) + cstrTotalBytes inputs.argv) +
        cstrTotalBytes inputs.envp := by
    simp [hv.2.1.1.random16, length_cstrFlatBytes]; omega
  have haddr : execveRandomAddrFor cfg inputs +
      BitVec.ofNat 64 ((((16 + padBelow) + (cfg.platformBytes.length + padAbove)) +
        cstrTotalBytes inputs.argv) + cstrTotalBytes inputs.envp) =
      execveExecfnAddrFor cfg inputs := by
    unfold execveExecfnAddrFor execveEnvpStrBaseFor execveArgvStrBaseFor execvePlatformAddrFor
    rw [packCStringList_eq, packCStringList_eq]
    dsimp only
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only [padBelow, padAbove]; omega)
  have hmid := ptsTo_mid_core (L := L) (execveRandomAddrFor cfg inputs) .discarded hsplit
    (execveInfoBytesFor_len_le hplat (Nat.le_of_lt htask) hv)
  rwa [hpre, haddr] at hmid

end ExecveStackLayoutCore

/-! ## 4. Generic Initial-State Stack Extraction, Upper-VA Window, & World Init -/

/-- Extract uninitialized downward-growing `StackBelowCore` headroom and persistent
    `ExecveStackLayoutCore` from the upper initial memory pool
    `W.memPool m (fun a => decide (STACK_BASE_MIN ≤ a.toNat))`. -/
theorem loadState_stack_extract_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {img : ElfImage} {inputs : ProcessInputs} {m : Memory} {sp : BitVec 64}
    (hplat : cfg.platformBytes.length ≤ 8)
    (htask : assump.taskSize < 2 ^ 64)
    (hvalid : ProcessInputs.ValidFor assump inputs)
    (hwf : img.WellFormedFor cfg = true)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hsp : sp = execveInitialSpFor cfg inputs)
    (hmem : m = (⟨Snapshot.loadCellAt (img.segments ++
        [{ start := execveInitialSpFor cfg inputs
           perm  := Perm.rw
           bytes := execveFrameBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry }])⟩ : Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize) :
    L.Entails (W.memPool m (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))
      (L.bupd (L.sepConj
        (StackBelowCore sp (sp.toNat - execveStackBaseNat inputs))
        (ExecveStackLayoutCore cfg assump sp inputs img.phdrVaddr img.phent img.phnum img.entry))) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩ := execve_nat_bounds_for hplat hvalid
  have hframe_len :
      (execveFrameBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).length =
        execveTableBytesLenFor cfg inputs + execveInfoLenFor cfg inputs :=
    length_execveFrameBytesFor cfg _ _ _ _ hvalid.2.1.1.random16
  generalize hframe_eq :
      execveFrameBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry = frame
    at hmem hframe_len
  let cap := execveStackCapFor cfg inputs
  let stackRegion : Snapshot.Region :=
    { start := execveInitialSpFor cfg inputs, perm := Perm.rw, bytes := frame }
  let baseMem : Memory := ⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩
  have hmem' : m = baseMem.mapZero (execveStackBase inputs) inputs.init.stackSize := hmem
  have hcap_def : cap = execveInitialSpNatFor cfg inputs - execveStackBaseNat inputs := by
    unfold cap execveStackCapFor; rw [hb7]
  have hcap_add : cap + frame.length = inputs.init.stackSize := by
    clear hmem hmem' hwf hbrk hsp hvalid hframe_eq htask
    omega
  have hbase_add_cap : execveStackBase inputs + BitVec.ofNat 64 cap = execveInitialSpFor cfg inputs := by
    apply BitVec.eq_of_toNat_eq
    have hcap_lt : cap < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) htask
    have hsum_lt : execveStackBaseNat inputs + cap < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) htask
    rw [BitVec.toNat_add, hb8, hb7, bv_toNat_ofNat_lt hcap_lt, Nat.mod_eq_of_lt hsum_lt]
    omega
  have hsp_sub_cap : execveInitialSpFor cfg inputs - BitVec.ofNat 64 cap = execveStackBase inputs := by
    rw [← hbase_add_cap, BitVec.add_sub_cancel]
  have hlow_rw' :
      W.memPool m (addrRangeDomCore (execveStackBase inputs) (List.replicate cap (0#8)).length) =
        L.ptsTo (execveStackBase inputs) .full (List.replicate cap 0#8) := by
    apply W.memPool_range_rw m (execveStackBase inputs) (List.replicate cap 0#8)
      (by rw [List.length_replicate]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) htask))
    intro i hi
    rw [List.length_replicate] at hi
    let a := execveStackBase inputs + BitVec.ofNat 64 i
    have hi_lt : i < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) htask
    have ha_sum_lt : execveStackBaseNat inputs + i < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) htask
    have ha_nat : a.toNat = execveStackBaseNat inputs + i := by
      dsimp only [a]
      rw [BitVec.toNat_add, hb8, bv_toNat_ofNat_lt hi_lt, Nat.mod_eq_of_lt ha_sum_lt]
    have hbase_cell : baseMem.cells a = none := by
      show Snapshot.loadCellAt (img.segments ++ [stackRegion]) a = none
      rw [loadCellAt_above_brk_for [stackRegion] hwf hbrk (by omega)]
      unfold Snapshot.loadCellAt
      have hlt_sp : a.toNat < stackRegion.start.toNat := by
        show a.toNat < (execveInitialSpFor cfg inputs).toNat; omega
      have hwrap : (a - stackRegion.start).toNat =
          2 ^ 64 + a.toNat - (execveInitialSpFor cfg inputs).toNat := bv_sub_toNat_of_lt hlt_sp
      have hnlt : ¬ ((a - stackRegion.start).toNat < stackRegion.bytes.length) := by
        show ¬ ((a - stackRegion.start).toNat < frame.length)
        have hfl_le : frame.length ≤ (execveInitialSpFor cfg inputs).toNat - a.toNat + frame.length :=
          Nat.le_add_left _ _
        have : (execveInitialSpFor cfg inputs).toNat + frame.length ≤ assump.taskSize := by omega
        omega
      simp only [List.findSome?_cons, List.findSome?_nil, hnlt, ↓reduceDIte]
    have hbase_unmap : (baseMem.perm a).mapped = false := by
      simp [Mem.perm, hbase_cell, Option.mapped]
    have ha_off : decide ((a - execveStackBase inputs).toNat < inputs.init.stackSize) = true := by
      have hsub : a - execveStackBase inputs = BitVec.ofNat 64 i := by
        dsimp only [a]; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub, bv_toNat_ofNat_lt hi_lt]
      exact decide_eq_true (by omega)
    have hs0_cell : m.cells a = some (some (Perm.rw, { lazyFree := false, anon := true }), 0#8) := by
      rw [hmem']
      dsimp only [Mem.mapZero]
      rw [ha_off, hbase_unmap]
      rfl
    show m.perm a = some Perm.rw ∧ m.isLazyFree a = false ∧
      m.read8 a = (List.replicate cap (0#8))[i]'(by rw [List.length_replicate]; exact hi)
    simp [Mem.perm, Mem.isLazyFree, Mem.read8, hs0_cell]
  have hlow_rw : W.memPool m (addrRangeDomCore (execveStackBase inputs) cap) =
      L.ptsTo (execveStackBase inputs) .full (List.replicate cap 0#8) := by
    simpa only [List.length_replicate] using hlow_rw'
  have hhigh_rw : W.memPool m (addrRangeDomCore (execveInitialSpFor cfg inputs) frame.length) =
      L.ptsTo (execveInitialSpFor cfg inputs) .full frame := by
    apply W.memPool_range_rw m (execveInitialSpFor cfg inputs) frame
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) htask))
    intro i hi
    let a := execveInitialSpFor cfg inputs + BitVec.ofNat 64 i
    have hi_lt : i < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) htask
    have ha_sum_lt : execveInitialSpNatFor cfg inputs + i < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) htask
    have ha_nat : a.toNat = execveInitialSpNatFor cfg inputs + i := by
      dsimp only [a]
      rw [BitVec.toNat_add, hb7, bv_toNat_ofNat_lt hi_lt, Nat.mod_eq_of_lt ha_sum_lt]
    have hbase_cell : baseMem.cells a =
        some (some (Perm.rw, { lazyFree := false, anon := true }), frame[i]'hi) := by
      show Snapshot.loadCellAt (img.segments ++ [stackRegion]) a = _
      rw [loadCellAt_above_brk_for [stackRegion] hwf hbrk (by omega)]
      unfold Snapshot.loadCellAt
      rw [List.findSome?_cons, List.findSome?_nil]
      dsimp only [stackRegion]
      have hsub : a - execveInitialSpFor cfg inputs = BitVec.ofNat 64 i := by
        dsimp only [a]; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hi_nat : (a - execveInitialSpFor cfg inputs).toNat = i := by
        rw [hsub, bv_toNat_ofNat_lt hi_lt]
      simp only [hi_nat, hi, ↓reduceDIte, Nat.not_lt_zero, ↓reduceIte]
    have hbase_map : (baseMem.perm a).mapped = true := by
      simp [Mem.perm, hbase_cell, Option.mapped]
    have hs0_cell : m.cells a =
        some (some (Perm.rw, { lazyFree := false, anon := true }), frame[i]'hi) := by
      rw [hmem']
      dsimp only [Mem.mapZero]
      rw [hbase_map, Bool.not_true, Bool.and_false]
      exact hbase_cell
    show m.perm a = some Perm.rw ∧ m.isLazyFree a = false ∧ m.read8 a = frame[i]'hi
    simp [Mem.perm, Mem.isLazyFree, Mem.read8, hs0_cell]
  have hcarve := memPool_carve_above_core W (m := m) (lo := STACK_BASE_MIN)
    (base := execveStackBase inputs) (len := inputs.init.stackSize)
    (by rw [hb8]; exact hb1)
    (by rw [hb8]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) htask))
  refine L.entails_trans hcarve ?_
  rw [← hcap_add,
    memPool_range_split_core W m (execveStackBase inputs) (n1 := cap) (n2 := frame.length)
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) htask)),
    hbase_add_cap, hlow_rw, hhigh_rw]
  have h1 : L.Entails (L.ptsTo (execveStackBase inputs) .full (List.replicate cap 0#8))
      (L.bupd (StackBelowCore sp (sp.toNat - execveStackBaseNat inputs))) := by
    refine L.entails_trans (L.ptsTo_uninit_of_full (execveStackBase inputs) (List.replicate cap 0#8))
      (L.bupd_mono ?_)
    have hcap_eq : sp.toNat - execveStackBaseNat inputs = cap := by
      rw [hsp]; rfl
    rw [List.length_replicate, hcap_eq, hsp, ← hsp_sub_cap]
    exact L.pure_sepConj_intro_left (by omega) IpmLogic.entails_rfl
  have h2 : L.Entails (L.ptsTo (execveInitialSpFor cfg inputs) .full frame)
      (L.bupd (ExecveStackLayoutCore cfg assump sp inputs img.phdrVaddr img.phent img.phnum img.entry)) := by
    refine L.entails_trans (L.ptsTo_persist (execveInitialSpFor cfg inputs) .full frame)
      (L.bupd_mono ?_)
    unfold ExecveStackLayoutCore
    rw [hsp, ← hframe_eq]
    exact L.pure_sepConj_intro_left ⟨hvalid, rfl⟩ IpmLogic.entails_rfl
  exact L.entails_trans (L.sepConj_mono h1 h2) (L.bupd_sepConj _ _)

/-- Every address `≥ STACK_BASE_MIN` outside `[execveStackBaseNat inputs, stackTop)` is unmapped in
    the post-`execve(2)` initial memory image `m`. -/
theorem loadState_mem_unmapped_outside_stack_for {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    (hplat : cfg.platformBytes.length ≤ 8)
    (h2task : 2 * assump.taskSize ≤ 2 ^ 64)
    (hvalid : ProcessInputs.ValidFor assump inputs)
    (hwf : img.WellFormedFor cfg = true)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hmem : m = (⟨Snapshot.loadCellAt (img.segments ++
        [{ start := execveInitialSpFor cfg inputs
           perm  := Perm.rw
           bytes := execveFrameBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry }])⟩ : Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize) :
    ∀ a : BitVec 64, STACK_BASE_MIN ≤ a.toNat →
      (a.toNat < execveStackBaseNat inputs ∨
        execveStackBaseNat inputs + inputs.init.stackSize ≤ a.toNat) →
      m.perm a = none := by
  obtain ⟨_, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩ := execve_nat_bounds_for hplat hvalid
  have hframe_len :
      (execveFrameBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry).length =
        execveTableBytesLenFor cfg inputs + execveInfoLenFor cfg inputs :=
    length_execveFrameBytesFor cfg _ _ _ _ hvalid.2.1.1.random16
  generalize execveFrameBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry = frame
    at hmem hframe_len
  let stackRegion : Snapshot.Region :=
    { start := execveInitialSpFor cfg inputs, perm := Perm.rw, bytes := frame }
  let baseMem : Memory := ⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩
  have hmem' : m = baseMem.mapZero (execveStackBase inputs) inputs.init.stackSize := hmem
  have hsp_ge : execveStackBaseNat inputs ≤ (execveInitialSpFor cfg inputs).toNat := by
    rw [hb7]; exact Nat.le_trans (Nat.le_add_right _ _) hb4
  have hsp_end : (execveInitialSpFor cfg inputs).toNat + frame.length =
      execveStackBaseNat inputs + inputs.init.stackSize := by
    rw [hb7, hb2, hframe_len, ← hb6, ← hb5, Nat.add_assoc]
  have htop_le : execveStackBaseNat inputs + inputs.init.stackSize ≤ assump.taskSize := by
    rw [hb2]; exact hb3
  intro a ha38 hout
  have hbase_cell : baseMem.cells a = none := by
    show Snapshot.loadCellAt (img.segments ++ [stackRegion]) a = none
    rw [loadCellAt_above_brk_for [stackRegion] hwf hbrk ha38]
    unfold Snapshot.loadCellAt
    have hnlt : ¬ ((a - stackRegion.start).toNat < stackRegion.bytes.length) := by
      show ¬ ((a - execveInitialSpFor cfg inputs).toNat < frame.length)
      rcases hout with hlt | hge
      · have hlt_sp : a.toNat < (execveInitialSpFor cfg inputs).toNat := Nat.lt_of_lt_of_le hlt hsp_ge
        have hwrap := bv_sub_toNat_of_lt hlt_sp
        have hsp_le : (execveInitialSpFor cfg inputs).toNat + frame.length ≤ assump.taskSize :=
          hsp_end ▸ htop_le
        clear hwf hbrk hmem hmem' hb2 hb3 hb4 hb5 hb6 hb7 hb8 hframe_len
          hsp_ge hsp_end htop_le ha38 hlt
        omega
      · have hle_sp : (execveInitialSpFor cfg inputs).toNat ≤ a.toNat :=
          Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hsp_end)) hge
        have hsub := bv_sub_toNat_of_le hle_sp
        clear hwf hbrk hmem hmem' hb2 hb3 hb4 hb5 hb6 hb7 hb8 hframe_len
          hsp_ge htop_le ha38 h2task
        omega
    simp only [List.findSome?_cons, List.findSome?_nil, hnlt, ↓reduceDIte]
  have ha_off : decide ((a - execveStackBase inputs).toNat < inputs.init.stackSize) = false := by
    apply decide_eq_false
    rcases hout with hlt | hge
    · have hlt_b : a.toNat < (execveStackBase inputs).toNat := hb8.symm ▸ hlt
      have hwrap := bv_sub_toNat_of_lt hlt_b
      clear hwf hbrk hmem hmem' hb2 hb3 hb4 hb5 hb6 hb7 hframe_len
        hsp_ge hsp_end ha38 hlt
      omega
    · have hle_b : (execveStackBase inputs).toNat ≤ a.toNat :=
        hb8.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hge
      have hsub := bv_sub_toNat_of_le hle_b
      clear hwf hbrk hmem hmem' hb2 hb3 hb4 hb5 hb6 hb7 hframe_len
        hsp_ge hsp_end htop_le ha38 h2task
      omega
  have hs0_cell : m.cells a = none := by
    rw [hmem']
    dsimp only [Mem.mapZero]
    rw [ha_off, Bool.false_and]
    exact hbase_cell
  simp [Mem.perm, hs0_cell]

/-- Generic world-init composition: given any initial world `FullWorld` factoring into
    `Extra ∗ (Wpre ∗ W.memPool m (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))`, drop `Extra`
    and extract `StackBelowCore` + `ExecveStackLayoutCore` via `|==>`. -/
theorem loadState_world_init_core {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {assump : ArchAssumptions}
    {img : ElfImage} {inputs : ProcessInputs} {m : Memory} {sp : BitVec 64}
    {FullWorld Extra Wpre : Prop_}
    (hplat : cfg.platformBytes.length ≤ 8)
    (htask : assump.taskSize < 2 ^ 64)
    (hvalid : ProcessInputs.ValidFor assump inputs)
    (hwf : img.WellFormedFor cfg = true)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hsp : sp = execveInitialSpFor cfg inputs)
    (hmem : m = (⟨Snapshot.loadCellAt (img.segments ++
        [{ start := execveInitialSpFor cfg inputs
           perm  := Perm.rw
           bytes := execveFrameBytesFor cfg inputs img.phdrVaddr img.phent img.phnum img.entry }])⟩ : Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize)
    (hworld : FullWorld =
      L.sepConj Extra
        (L.sepConj Wpre (W.memPool m (fun a => decide (STACK_BASE_MIN ≤ a.toNat))))) :
    L.Entails FullWorld
      (L.bupd (L.sepConj Wpre
        (L.sepConj
          (StackBelowCore sp (sp.toNat - execveStackBaseNat inputs))
          (ExecveStackLayoutCore cfg assump sp inputs img.phdrVaddr img.phent img.phnum img.entry)))) := by
  rw [hworld]
  refine L.entails_trans (IpmLogic.sepConj_elim_right Extra _) ?_
  exact L.entails_trans
    (IpmLogic.sepConj_mono_right Wpre
      (loadState_stack_extract_core W hplat htask hvalid hwf hbrk hsp hmem))
    (IpmLogic.bupd_frame_l Wpre _)

end ElfInitWorldCore

end
