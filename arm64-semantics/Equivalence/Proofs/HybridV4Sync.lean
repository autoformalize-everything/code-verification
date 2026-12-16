/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Proofs.UnaryInRel
public import Equivalence.Proofs.V4RelBridge

import ProofLib.Sep.Tactics

/-!
# `Equivalence.Proofs.HybridV4Sync`: Mode-3 Bridge from `RelV4Sim` to `BigStepHybridSim`

- **Layer / Role**: `Equivalence` untrusted proof theory (`Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - `abiCallOk_stepReaches` / `abiCallOk_steps_angelic`: execute any `AtomSep.AbiCallOk`
    subroutine specification from a ground `Arm64.State` via `bigStep_stepB_reaches` (demonic
    `StepReaches` on `B`) or `stepReaches_to_angelic` (existential `Steps` on `A`).
  - `bigStep_syncKernel_v4_noTpidr` / `bigStep_syncKernel_v4`: Mode-3 lockstep / `k:1` bridge
    connecting a ProofLib V4 IR-level `RelV4SimUniform` / `RelV4Sim` kernel coupling directly into
    ground `Steps Program.pureMem` (on `A`) + `StepReaches Program.pureMem` (on `B`) with zero
    intermediate mathematical specification.
-/

set_option autoImplicit false

namespace Equivalence.Proofs

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4

private theorem stepReaches_mono {prog : Program} {P Q : State → Prop}
    (hPQ : ∀ s, P s → Q s) {s : State} (h : StepReaches prog P s) :
    StepReaches prog Q s := by
  induction h with
  | @here s hp => exact .here (hPQ s hp)
  | @step s hrun hprog _ ih => exact .step hrun hprog ih

private theorem reaches_of_abiCallOk {entry : BitVec 64} {ctx : SepProp}
    {spec : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk (fun _ => False) entry ctx spec flavor)
    {rb : MachineRegs} {cap : Nat}
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap) :
    Reaches (fun _ => False) entry
      (ctx ∗ regsOwn rb ∗ (StackBelow rb.sp cap ∗ spec.pre rb))
      (fun pc' => ∃ₛ rb',
        ⌜pc' = rb.x30 ∧ CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ (StackBelow rb.sp cap ∗ spec.post rb rb')) := by
  have h1 := (AbiCallOk.def_iff.mp hok) rb cap hsp hcap
  refine Reaches.conseq (by sep_perm) ?_ h1
  intro pc'
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _)) ?_
  refine sepExists_elim fun rb' => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact Entails.trans (by sep_perm :
      ⌜pc' = rb.x30⌝ ∗ (⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') ⊢
      (⌜pc' = rb.x30⌝ ∗ ⌜CalleeSavedPreservedFor flavor rb rb'⌝) ∗
        regsOwn rb' ∗ (StackBelow rb.sp cap ∗ spec.post rb rb'))
    (sepConj_mono
      (pure_sepConj_elim_left fun hpc => pure_elim fun hcs => pure_intro ⟨hpc, hcs⟩)
      Entails.rfl)

/-- Execute a single `AbiCallOk` subroutine contract on a ground state `s0`, yielding demonic
    `StepReaches Program.pureMem` (Mode 1 / Mode 3 on candidate `B`). -/
public theorem abiCallOk_stepReaches {s0 : State} {entry : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor} {cap : Nat}
    [∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running) (hpc : s0.pc = entry)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hsp : (MachineRegs.ofState s0).sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre (StackBelow (MachineRegs.ofState s0).sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hok : AbiCallOk (fun _ => False) entry ctx spec flavor) :
    StepReaches Program.pureMem (fun sf =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        sf.pc = (MachineRegs.ofState s0).x30 ∧
        CalleeSavedPreservedFor flavor (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post
          (StackBelow (MachineRegs.ofState s0).sp cap ∗
            spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf))) s0 := by
  have hSR := bigStep_stepB_reaches
    (R_post := fun _ rb' => StackBelow (MachineRegs.ofState s0).sp cap ∗ spec.post (MachineRegs.ofState s0) rb')
    hrun hpc hva hsig hd hm hfrozen hctx hpre
    (reaches_of_abiCallOk hok hsp hcap)
  exact stepReaches_mono (fun sf ⟨h_post, hrun', ⟨hpc', hcs⟩, hd', hm', hpost⟩ =>
    ⟨h_post, hrun', hpc', hcs, hd', hm', hpost⟩) hSR

/-- Angelic variant of `abiCallOk_stepReaches`: execute an `AbiCallOk` contract on reference
    state `s0`, yielding existential `Steps Program.pureMem` (Mode 2 / Mode 3 on reference `A`). -/
public theorem abiCallOk_steps_angelic {s0 : State} {entry : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor} {cap : Nat}
    [∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running) (hpc : s0.pc = entry)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hsp : (MachineRegs.ofState s0).sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre (StackBelow (MachineRegs.ofState s0).sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hok : AbiCallOk (fun _ => False) entry ctx spec flavor) :
    ∃ (sf : State) (h_post : GroundHeap),
      Steps Program.pureMem s0 sf ∧
      sf.status = .Running ∧
      sf.pc = (MachineRegs.ofState s0).x30 ∧
      CalleeSavedPreservedFor flavor (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sf.mem ∧
      GroundHoldsAt sf h_post
        (StackBelow (MachineRegs.ofState s0).sp cap ∗
          spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)) := by
  rcases stepReaches_to_angelic
    (abiCallOk_stepReaches hrun hpc hva hsig hsp hcap hd hm hfrozen hctx hpre hok) with
    ⟨sf, hSteps, h_post, hrun', hpc', hcs, hd', hm', hpost⟩
  exact ⟨sf, h_post, hSteps, hrun', hpc', hcs, hd', hm', hpost⟩

private theorem groundHoldsAt_stack_pure_sep {s : State} {h : GroundHeap}
    {sp : BitVec 64} {cap : Nat} {φ : Prop} {P : SepProp}
    (hp : GroundHoldsAt s h (StackBelow sp cap ∗ (⌜φ⌝ ∗ P))) :
    φ ∧ GroundHoldsAt s h (StackBelow sp cap ∗ P) :=
  GroundHoldsAt.pure_sep_elim (GroundHoldsAt.entails (by sep_perm) hp)

private theorem groundHoldsAt_stack_exists_pure {α : Sort _} {s : State} {h : GroundHeap}
    {sp : BitVec 64} {cap : Nat} {φ : α → Prop} {P : α → SepProp}
    (hp : GroundHoldsAt s h (StackBelow sp cap ∗ ∃ₛ x, ⌜φ x⌝ ∗ P x)) :
    ∃ x, φ x ∧ GroundHoldsAt s h (StackBelow sp cap ∗ P x) := by
  have h1 : GroundHoldsAt s h (∃ₛ x, ⌜φ x⌝ ∗ (StackBelow sp cap ∗ P x)) :=
    GroundHoldsAt.entails
      (Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _))
        (sepExists_elim fun x => Entails.trans (by sep_perm) (sepExists_intro _ x)))
      hp
  rcases GroundHoldsAt.exists_elim h1 with ⟨x, hx⟩
  exact ⟨x, GroundHoldsAt.pure_sep_elim hx⟩

/-- **Mode 3 (`bigStep_syncKernel_v4_noTpidr`)**: couple two compiled AArch64 kernels directly at
    the ProofLib V4 SSA IR level via `RelV4SimUniform` (no functional math spec!) and lift both
    into ground machine-level transitions (`Steps Program.pureMem` on reference `A` and demonic
    `StepReaches Program.pureMem` on candidate `B`) ready for `BigStepHybridSim`. -/
public theorem bigStep_syncKernel_v4_noTpidr
    {s0A s0B : State} {entryA entryB : BitVec 64}
    {hA_pre hA_frame hB_pre hB_frame : GroundHeap}
    {frozenDomA frozenDomB : BitVec 64 → Bool}
    {ctxA ctxB : SepProp} {envCtxA envCtxB : Arm64EnvCtx}
    {ccA ccB : CallConv Arm64Loc} {stackNeedA stackNeedB capA capB : Nat}
    {flavorA flavorB : AbiFlavor}
    {calleesA : V4CalleeEval arm64V4Arch envCtxA}
    {rawsA : V4RawEval arm64V4Arch { tlsBase := 0#64 }}
    {fnA fnB : V4Fn}
    {R_in R_out : List Val → MemState → List Val → MemState → Prop}
    {memA0 memB0 : MemState}
    (hrunA : s0A.status = .Running) (hpcA : s0A.pc = entryA)
    (hvaA : UserVaMappedMem s0A.mem) (hsigA : SigStateInvState s0A)
    (hspA : (MachineRegs.ofState s0A).sp.toNat % 16 = 0) (hcapA : stackNeedA ≤ capA)
    (hdA : hA_pre.Disjoint hA_frame) (hmA : (hA_pre.union hA_frame).Matches s0A.mem)
    (hfrozenA : ∀ a, frozenDomA a = true →
      (s0A.mem.perm a = some Perm.rx ∨ s0A.mem.perm a = some Perm.ro) ∧
      s0A.mem.isLazyFree a = false)
    (hctxA : memPool s0A.mem frozenDomA ⊢ |==> ctxA)
    (hpreA : GroundHoldsAt s0A hA_pre
      (StackBelow (MachineRegs.ofState s0A).sp capA ∗ interp (L := arm64V4Arch.logic) memA0))
    (hrunB : s0B.status = .Running) (hpcB : s0B.pc = entryB)
    (hvaB : UserVaMappedMem s0B.mem) (hsigB : SigStateInvState s0B)
    (hspB : (MachineRegs.ofState s0B).sp.toNat % 16 = 0) (hcapB : stackNeedB ≤ capB)
    (hdB : hB_pre.Disjoint hB_frame) (hmB : (hB_pre.union hB_frame).Matches s0B.mem)
    (hfrozenB : ∀ a, frozenDomB a = true →
      (s0B.mem.perm a = some Perm.rx ∨ s0B.mem.perm a = some Perm.ro) ∧
      s0B.mem.isLazyFree a = false)
    (hctxB : memPool s0B.mem frozenDomB ⊢ |==> ctxB)
    (hpreB : GroundHoldsAt s0B hB_pre
      (StackBelow (MachineRegs.ofState s0B).sp capB ∗ interp (L := arm64V4Arch.logic) memB0))
    (hLowerA : Arm64AbiLowerSoundTermNoTpidr (fun _ => False) entryA ctxA envCtxA ccA stackNeedA flavorA fnA)
    (hLowerB : Arm64AbiLowerSoundTermNoTpidr (fun _ => False) entryB ctxB envCtxB ccB stackNeedB flavorB fnB)
    (hSim : RelV4SimUniform arm64V4Arch envCtxA envCtxB { tlsBase := 0#64 } { tlsBase := 0#64 }
      calleesA rawsA fnA fnB (allocaRes fnB.allocas) (fun _ _ => False) R_in R_out)
    (hIn : R_in (readCallConvArgs ccA (MachineRegs.ofState s0A)) memA0
                (readCallConvArgs ccB (MachineRegs.ofState s0B)) memB0) :
    ∃ (retsA : List Val) (memA' : MemState) (sA' : State) (hA_post : GroundHeap),
      Steps Program.pureMem s0A sA' ∧
      sA'.status = .Running ∧
      sA'.pc = (MachineRegs.ofState s0A).x30 ∧
      CalleeSavedPreservedFor flavorA (MachineRegs.ofState s0A) (MachineRegs.ofState sA') ∧
      readCallConvRets ccA (MachineRegs.ofState sA') = retsA ∧
      hA_post.Disjoint hA_frame ∧
      (hA_post.union hA_frame).Matches sA'.mem ∧
      GroundHoldsAt sA' hA_post
        (StackBelow (MachineRegs.ofState s0A).sp capA ∗ interp (L := arm64V4Arch.logic) memA') ∧
      StepReaches Program.pureMem (fun sB' =>
        ∃ (hB_post : GroundHeap) (memB' : MemState),
          sB'.status = .Running ∧
          sB'.pc = (MachineRegs.ofState s0B).x30 ∧
          CalleeSavedPreservedFor flavorB (MachineRegs.ofState s0B) (MachineRegs.ofState sB') ∧
          R_out retsA memA' (readCallConvRets ccB (MachineRegs.ofState sB')) memB' ∧
          hB_post.Disjoint hB_frame ∧
          (hB_post.union hB_frame).Matches sB'.mem ∧
          GroundHoldsAt sB' hB_post
            (StackBelow (MachineRegs.ofState s0B).sp capB ∗ interp (L := arm64V4Arch.logic) memB')) s0B := by
  obtain ⟨retsA, memA', hOkA, hOkB⟩ :=
    relV4SimUniform_to_abiCallOk_pair_noTpidr hLowerA hLowerB hSim hIn
  haveI : ∀ rb', SepNoStop ((V4CallSpec.toAbiSpec ccA stackNeedA
      (singletonV4Spec fnA.cc (readCallConvArgs ccA (MachineRegs.ofState s0A)) memA0 retsA memA')).post
      (MachineRegs.ofState s0A) rb') := by
    intro _; dsimp only [V4CallSpec.toAbiSpec, singletonV4Spec]
    haveI := sepNoStop_interp memA'; infer_instance
  haveI : ∀ rb', SepNoStop ((V4CallSpec.toAbiSpec ccB stackNeedB
      (relOutV4Spec fnB.cc (readCallConvArgs ccB (MachineRegs.ofState s0B)) memB0 R_out retsA memA')).post
      (MachineRegs.ofState s0B) rb') := by
    intro _; dsimp only [V4CallSpec.toAbiSpec, relOutV4Spec]
    haveI := fun m => sepNoStop_interp m; infer_instance
  have hPreA' : GroundHoldsAt s0A hA_pre
      (StackBelow (MachineRegs.ofState s0A).sp capA ∗
        (V4CallSpec.toAbiSpec ccA stackNeedA
          (singletonV4Spec fnA.cc (readCallConvArgs ccA (MachineRegs.ofState s0A)) memA0 retsA memA')).pre
          (MachineRegs.ofState s0A)) := by
    dsimp only [V4CallSpec.toAbiSpec, singletonV4Spec]
    exact GroundHoldsAt.entails (sepConj_mono Entails.rfl (pure_sepConj_intro_left rfl Entails.rfl)) hpreA
  have hPreB' : GroundHoldsAt s0B hB_pre
      (StackBelow (MachineRegs.ofState s0B).sp capB ∗
        (V4CallSpec.toAbiSpec ccB stackNeedB
          (relOutV4Spec fnB.cc (readCallConvArgs ccB (MachineRegs.ofState s0B)) memB0 R_out retsA memA')).pre
          (MachineRegs.ofState s0B)) := by
    dsimp only [V4CallSpec.toAbiSpec, relOutV4Spec]
    exact GroundHoldsAt.entails (sepConj_mono Entails.rfl (pure_sepConj_intro_left rfl Entails.rfl)) hpreB
  obtain ⟨sA', hA_post, hStepsA, hrunA', hpcA', hcsA, hdA', hmA', hpostA⟩ :=
    abiCallOk_steps_angelic hrunA hpcA hvaA hsigA hspA hcapA hdA hmA hfrozenA hctxA hPreA' hOkA
  dsimp only [V4CallSpec.toAbiSpec, singletonV4Spec] at hpostA
  obtain ⟨hRetsA, hMemA'⟩ := groundHoldsAt_stack_pure_sep hpostA
  have hSRB := abiCallOk_stepReaches hrunB hpcB hvaB hsigB hspB hcapB hdB hmB hfrozenB hctxB hPreB' hOkB
  refine ⟨retsA, memA', sA', hA_post, hStepsA, hrunA', hpcA', hcsA, hRetsA, hdA', hmA', hMemA', ?_⟩
  refine stepReaches_mono ?_ hSRB
  intro sB' ⟨hB_post, hrunB', hpcB', hcsB, hdB', hmB', hpostB⟩
  dsimp only [V4CallSpec.toAbiSpec, relOutV4Spec] at hpostB
  obtain ⟨memB', hROut, hMemB'⟩ := groundHoldsAt_stack_exists_pure hpostB
  exact ⟨hB_post, memB', hrunB', hpcB', hcsB, hROut, hdB', hmB', hMemB'⟩

end Equivalence.Proofs
