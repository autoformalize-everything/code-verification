/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import AsmCore.Linux.Effects
public import ProofLib.Effects.TheoryCore
public import ProofLib.Effects.HoareCore

/-!
# ISA-Agnostic Whole-Binary Adequacy Bridges (`ProofLib.Effects.ProcessCore`)

- **Layer / Role**: Untrusted ISA-agnostic verification infrastructure (`ProofLib:Effects`,
  zero ISA-specific imports).
- **Purpose**: Extracts mode-specialized whole-ELF adequacy bridges over any `AsmCore.Process.Machine`
  and `EffProcessArch M Prop_`:
  - `elf_adequacy_ct_memBound_atG` / `elf_adequacy_ct_memBoundG`
  - `elf_adequacy_ct_unbounded_atG` / `elf_adequacy_ct_unboundedG`
  - `elf_adequacy_memBound_atG` / `elf_adequacy_memBoundG`
  - `elf_adequacy_sysc_atG` / `elf_adequacy_syscG`
  - `elfConstantTimeFor_of_exec_ctG`, `elfRunsTo_memBound_of_execG`,
    `elfRunsTo_memExact_of_execG`, and `elfSyscallEquivFor_of_execG`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open AsmCore AsmCore.Process AtomSep AtomSep.IPM

/-! ## 1. Architecture-Neutral Process Adequacy Descriptor (`EffProcessArch`) -/

/-- Architecture-neutral extension of `EffHoareArch Prop_ M.Effect` packaging the initial-state
    world assertion and base budgeted/unbounded ELF load-state adequacy bridges for machine `M`. -/
structure EffProcessArch (M : Machine) (Prop_ : Type) extends EffHoareArch Prop_ M.Effect where
  VaGranularity : Type
  defaultGranularity : VaGranularity
  vaLimit : Nat
  fullStateWorldAt : VaGranularity → M.State → Prop_
  fullStateWorld : M.State → Prop_
  fullStateWorldAt_default : ∀ s0, fullStateWorldAt defaultGranularity s0 = fullStateWorld s0
  loadState_adequacy_eff_budget_at :
    ∀ (g : VaGranularity) (B : Nat) {img : ElfImage} {inputs : ProcessInputs} {s0 : M.State}
      {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
      {tracePost : ProcessOutcome → List M.Effect → Prop},
      inputs.init.stackTop.toNat ≤ vaLimit →
      inputs.init.rlimits = {} →
      M.loadState img inputs = .ok s0 →
      logic.Entails
        (logic.sepConj (fullStateWorldAt g s0)
          (logic.sepConj (effectsOwn [])
            (logic.sepConj (ctTraceOwn [])
              (logic.sepConj (syscallTraceOwn [])
                (logic.sepConj (ditOwn .full false)
                  (logic.sepConj (memBoundCap B) (memCredits B)))))))
        (ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) →
      ProcessRunsTo M M.defaultProg s0 onExit oom tracePost
  loadState_adequacy_eff_unbounded_at :
    ∀ (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {s0 : M.State}
      {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
      {tracePost : ProcessOutcome → List M.Effect → Prop},
      inputs.init.stackTop.toNat ≤ vaLimit →
      inputs.init.rlimits = {} →
      M.loadState img inputs = .ok s0 →
      logic.Entails
        (logic.sepConj (fullStateWorldAt g s0)
          (logic.sepConj (effectsOwn [])
            (logic.sepConj (ctTraceOwn [])
              (logic.sepConj (syscallTraceOwn [])
                (logic.sepConj (ditOwn .full false) memCreditsUnbounded)))))
        (ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) →
      ProcessRunsTo M M.defaultProg s0 onExit oom tracePost

/-! ## 2. Mode-Specialized Adequacy Wrappers -/

section Adequacy

variable {M : Machine} {Prop_ : Type} (A : EffProcessArch M Prop_)

/-- Adequacy specialized for CT + finite memory-access budget `B` at granularity `g`. -/
theorem elf_adequacy_ct_memBound_atG (g : A.VaGranularity) (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : M.State}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : inputs.init.rlimits = {})
    (hload : M.loadState img inputs = .ok s0)
    (hexec :
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorldAt g s0)
          (A.logic.sepConj (ctModeCtxG A.toEffHoareArch)
            (A.logic.sepConj (A.ctTraceOwn [])
              (A.logic.sepConj (A.ditOwn .full false)
                (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))))))
        (A.ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom tracePost := by
  letI : IpmLogic Prop_ := A.logic
  refine A.loadState_adequacy_eff_budget_at g B htop hrlim hload ?_
  exact execAtEffG_bupd_left (A := A.toEffHoareArch)
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right _ (enter_ctModeCtxG A.toEffHoareArch))
      (IpmLogic.bupd_frame_l _ _))
    hexec

/-- Adequacy specialized for CT + finite memory-access budget `B` (default granularity). -/
theorem elf_adequacy_ct_memBoundG (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : M.State}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : inputs.init.rlimits = {})
    (hload : M.loadState img inputs = .ok s0)
    (hexec :
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorld s0)
          (A.logic.sepConj (ctModeCtxG A.toEffHoareArch)
            (A.logic.sepConj (A.ctTraceOwn [])
              (A.logic.sepConj (A.ditOwn .full false)
                (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))))))
        (A.ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom tracePost := by
  apply elf_adequacy_ct_memBound_atG A A.defaultGranularity B htop hrlim hload
  rwa [A.fullStateWorldAt_default]

/-- Adequacy specialized for CT-only proofs (unbounded memory credits) at granularity `g`. -/
theorem elf_adequacy_ct_unbounded_atG (g : A.VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : M.State}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : inputs.init.rlimits = {})
    (hload : M.loadState img inputs = .ok s0)
    (hexec :
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorldAt g s0)
          (A.logic.sepConj (ctUnboundedCtxG A.toEffHoareArch)
            (A.logic.sepConj (A.ctTraceOwn []) (A.ditOwn .full false))))
        (A.ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom tracePost := by
  letI : IpmLogic Prop_ := A.logic
  refine A.loadState_adequacy_eff_unbounded_at g htop hrlim hload ?_
  exact execAtEffG_bupd_left (A := A.toEffHoareArch)
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right _ (enter_ctUnboundedCtxG A.toEffHoareArch))
      (IpmLogic.bupd_frame_l _ _))
    hexec

/-- Adequacy specialized for CT-only proofs (default granularity). -/
theorem elf_adequacy_ct_unboundedG {img : ElfImage}
    {inputs : ProcessInputs} {s0 : M.State}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : inputs.init.rlimits = {})
    (hload : M.loadState img inputs = .ok s0)
    (hexec :
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorld s0)
          (A.logic.sepConj (ctUnboundedCtxG A.toEffHoareArch)
            (A.logic.sepConj (A.ctTraceOwn []) (A.ditOwn .full false))))
        (A.ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom tracePost := by
  apply elf_adequacy_ct_unbounded_atG A A.defaultGranularity htop hrlim hload
  rwa [A.fullStateWorldAt_default]

/-- Adequacy specialized for memory-access-bound-only proofs at granularity `g`. -/
theorem elf_adequacy_memBound_atG (g : A.VaGranularity) (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : M.State}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : inputs.init.rlimits = {})
    (hload : M.loadState img inputs = .ok s0)
    (hexec :
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorldAt g s0)
          (A.logic.sepConj (memOnlyCtxG A.toEffHoareArch)
            (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))))
        (A.ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom tracePost := by
  letI : IpmLogic Prop_ := A.logic
  refine A.loadState_adequacy_eff_budget_at g B htop hrlim hload ?_
  exact execAtEffG_bupd_left (A := A.toEffHoareArch)
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right _ (enter_memOnlyCtxG A.toEffHoareArch))
      (IpmLogic.bupd_frame_l _ _))
    hexec

/-- Adequacy specialized for memory-access-bound-only proofs (default granularity). -/
theorem elf_adequacy_memBoundG (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : M.State}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : inputs.init.rlimits = {})
    (hload : M.loadState img inputs = .ok s0)
    (hexec :
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorld s0)
          (A.logic.sepConj (memOnlyCtxG A.toEffHoareArch)
            (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))))
        (A.ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom tracePost := by
  apply elf_adequacy_memBound_atG A A.defaultGranularity B htop hrlim hload
  rwa [A.fullStateWorldAt_default]

/-- Adequacy specialized for syscall-equivalence proofs at granularity `g`. -/
theorem elf_adequacy_sysc_atG (g : A.VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : M.State}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : inputs.init.rlimits = {})
    (hload : M.loadState img inputs = .ok s0)
    (hexec :
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorldAt g s0)
          (A.logic.sepConj (syscOnlyCtxG A.toEffHoareArch) (A.syscallTraceOwn [])))
        (A.ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom tracePost := by
  letI : IpmLogic Prop_ := A.logic
  refine A.loadState_adequacy_eff_unbounded_at g htop hrlim hload ?_
  exact execAtEffG_bupd_left (A := A.toEffHoareArch)
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right _ (enter_syscOnlyCtxG A.toEffHoareArch))
      (IpmLogic.bupd_frame_l _ _))
    hexec

/-- Adequacy specialized for syscall-equivalence proofs (default granularity). -/
theorem elf_adequacy_syscG {img : ElfImage}
    {inputs : ProcessInputs} {s0 : M.State}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : inputs.init.rlimits = {})
    (hload : M.loadState img inputs = .ok s0)
    (hexec :
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorld s0)
          (A.logic.sepConj (syscOnlyCtxG A.toEffHoareArch) (A.syscallTraceOwn [])))
        (A.ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom tracePost := by
  apply elf_adequacy_sysc_atG A A.defaultGranularity htop hrlim hload
  rwa [A.fullStateWorldAt_default]

/-! ## 3. Direct Whole-Binary Statement Bridges (`ElfConstantTimeFor`, `ElfRunsTo`, `ElfSyscallEquivFor`) -/

/-- Direct bridge from an existential CT `ExecAtEff` proof to `ElfConstantTimeFor`. -/
theorem elfConstantTimeFor_of_exec_ctG {DivW β : Type} [MachineTraceLaws M]
    (hEff : M.Effect = AsmCore.Effect DivW)
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop} {pubView : ProcessInputs → β}
    {img : ElfImage}
    (hparse : M.parseElf elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, M.loadState img inputs = .ok s0)
    (hexec : ∀ p : β, ∃ ct : List (AsmCore.Effect DivW),
      ∀ inputs s0, valid inputs → pubView inputs = p → M.loadState img inputs = .ok s0 →
        A.logic.Entails
          (A.logic.sepConj (A.fullStateWorld s0)
            (A.logic.sepConj (ctUnboundedCtxG A.toEffHoareArch)
              (A.logic.sepConj (A.ctTraceOwn []) (A.ditOwn .full false))))
          (A.ExecAtEff (fun _ tr => True ∧ ctTrace? (hEff ▸ tr) = some ct) img.entry)) :
    ElfConstantTimeFor M hEff elfBytes valid pubView M.defaultProg :=
  elfConstantTimeFor_of_exists_ctTrace hEff hparse hload_ex fun p =>
    let ⟨ct, hct⟩ := hexec p
    ⟨ct, fun inputs s0 hv hpub hl =>
      elf_adequacy_ct_unboundedG A (htop inputs hv) (hrlim inputs hv) hl (hct inputs s0 hv hpub hl)⟩

/-- Direct bridge from a memory-bound `ExecAtEff` proof to `ElfRunsTo` with
    `memAccessBytes (hEff ▸ tr) ≤ B inputs`. -/
theorem elfRunsTo_memBound_of_execG {DivW : Type}
    (hEff : M.Effect = AsmCore.Effect DivW)
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {B : ProcessInputs → Nat} {img : ElfImage}
    (hparse : M.parseElf elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, M.loadState img inputs = .ok s0)
    (hexec : ∀ inputs s0, valid inputs → M.loadState img inputs = .ok s0 →
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorld s0)
          (A.logic.sepConj (memOnlyCtxG A.toEffHoareArch)
            (A.logic.sepConj (A.memBoundCap (B inputs)) (A.memCredits (B inputs)))))
        (A.ExecAtEff (fun out tr => post inputs out ∧ memAccessBytes (hEff ▸ tr) ≤ B inputs) img.entry)) :
    ElfRunsTo M elfBytes valid post (fun _ _ => False) M.defaultProg
      (fun inputs _ tr => memAccessBytes (hEff ▸ tr) ≤ B inputs) := by
  refine ⟨img, hparse, fun inputs hv => ?_⟩
  obtain ⟨s0, hl⟩ := hload_ex inputs hv
  exact ⟨s0, hl, elf_adequacy_memBoundG A (B inputs) (htop inputs hv) (hrlim inputs hv) hl (hexec inputs s0 hv hl)⟩

/-- Direct bridge from an exact memory-access `ExecAtEff` proof to `ElfRunsTo` with
    `memAccessBytes (hEff ▸ tr) = B inputs`. -/
theorem elfRunsTo_memExact_of_execG {DivW : Type}
    (hEff : M.Effect = AsmCore.Effect DivW)
    {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {B : ProcessInputs → Nat} {img : ElfImage}
    (hparse : M.parseElf elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, M.loadState img inputs = .ok s0)
    (hexec : ∀ inputs s0, valid inputs → M.loadState img inputs = .ok s0 →
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorld s0)
          (A.logic.sepConj (memOnlyCtxG A.toEffHoareArch)
            (A.logic.sepConj (A.memBoundCap (B inputs)) (A.memCredits (B inputs)))))
        (A.ExecAtEff (fun out tr => post inputs out ∧ memAccessBytes (hEff ▸ tr) = B inputs) img.entry)) :
    ElfRunsTo M elfBytes valid post (fun _ _ => False) M.defaultProg
      (fun inputs _ tr => memAccessBytes (hEff ▸ tr) = B inputs) := by
  refine ⟨img, hparse, fun inputs hv => ?_⟩
  obtain ⟨s0, hl⟩ := hload_ex inputs hv
  exact ⟨s0, hl, elf_adequacy_memBoundG A (B inputs) (htop inputs hv) (hrlim inputs hv) hl (hexec inputs s0 hv hl)⟩

/-- Direct bridge from two `syscOnlyCtxG` `ExecAtEff` proofs to `ElfSyscallEquivFor`. -/
theorem elfSyscallEquivFor_of_execG {DivW : Type} [MachineTraceLaws M]
    (hEff : M.Effect = AsmCore.Effect DivW)
    {elf₁ elf₂ : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {img₁ img₂ : ElfImage}
    {outPost : ProcessInputs → ProcessOutcome → Prop}
    {syscOf : ProcessInputs → List SyscallEvent}
    (hparse₁ : M.parseElf elf₁ = .ok img₁)
    (hparse₂ : M.parseElf elf₂ = .ok img₂)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ A.vaLimit)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload₁ : ∀ inputs, valid inputs → ∃ s0, M.loadState img₁ inputs = .ok s0)
    (hload₂ : ∀ inputs, valid inputs → ∃ s0, M.loadState img₂ inputs = .ok s0)
    (hexec₁ : ∀ inputs s0, valid inputs → M.loadState img₁ inputs = .ok s0 →
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorld s0)
          (A.logic.sepConj (syscOnlyCtxG A.toEffHoareArch) (A.syscallTraceOwn [])))
        (A.ExecAtEff (fun out tr => outPost inputs out ∧ syscallTrace (hEff ▸ tr) = syscOf inputs) img₁.entry))
    (hexec₂ : ∀ inputs s0, valid inputs → M.loadState img₂ inputs = .ok s0 →
      A.logic.Entails
        (A.logic.sepConj (A.fullStateWorld s0)
          (A.logic.sepConj (syscOnlyCtxG A.toEffHoareArch) (A.syscallTraceOwn [])))
        (A.ExecAtEff (fun out tr => outPost inputs out ∧ syscallTrace (hEff ▸ tr) = syscOf inputs) img₂.entry))
    (hobs_eq : ∀ inputs out₁ out₂, valid inputs → outPost inputs out₁ → outPost inputs out₂ →
      out₁.exitCode = out₂.exitCode ∧
      out₁.signal = out₂.signal ∧
      out₁.stdout = out₂.stdout ∧
      out₁.stderr = out₂.stderr ∧
      out₁.fs.entries = out₂.fs.entries) :
    ElfSyscallEquivFor M hEff elf₁ elf₂ valid M.defaultProg :=
  elfSyscallEquivFor_of_runsTo hEff hparse₁ hparse₂ hload₁ hload₂
    (fun inputs s0 hv hl => elf_adequacy_syscG A (htop inputs hv) (hrlim inputs hv) hl (hexec₁ inputs s0 hv hl))
    (fun inputs s0 hv hl => elf_adequacy_syscG A (htop inputs hv) (hrlim inputs hv) hl (hexec₂ inputs s0 hv hl))
    hobs_eq

end Adequacy

end AtomSep.Effects

end
