/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import ProofLib.Core.ModelCore
import ProofLib.Core.LinuxMemHelpers
import Iris.BI.DerivedLaws

/-!
# Interactive Diverging-Loop Adequacy (`ProofLib.Core.ModelInteractiveDiverge`)

- **Layer / Role**: Internal engine adequacy model (`ProofLib:Proof`, imported privately by
  `ProofLib.Logic.Core`).
- **Purpose**: Proves ISA-neutral `SafeRunTraceCore`-based adequacy for interactive diverging
  loops over `fullStateInteractiveFragAtCore`: given a loop invariant `Inv r` carrying
  `fragChannelTraceCore (evsAt r)` and strictly progressing iterations `pc_hdr → pc_mid r ≠ pc_hdr → pc_hdr`,
  extracts simultaneous step safety (`ProcessPartialRunsTo`), perpetual execution
  (`∀ sf, Steps s0 sf → statusOf sf = .Running`), finite-prefix channel-trace soundness
  (`∀ sf, Steps s0 sf → ∃ n u, Steps sf u ∧ stdioChannelTrace u.trace = evsAt n`), and
  channel-trace progress (`∀ n, ∃ u, Steps s0 u ∧ stdioChannelTrace u.trace = evsAt n`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process Iris Iris.BI

/-! ## Private `UPred` & `SafeRunTraceCore` Helpers -/

private theorem upred_use_pure {U : Type} [Iris.UCMRA U] {P Q : Iris.UPred U} {φ : Prop}
    (hφ : P ⊢ ⌜φ⌝) (hQ : φ → P ⊢ Q) : P ⊢ Q :=
  fun n x hp => hQ (hφ n x hp) n x hp

private theorem upred_sep_elim_l {U : Type} [Iris.UCMRA U] {P Q : Iris.UPred U} :
    iprop(P ∗ Q) ⊢ P :=
  Entails.trans (sep_mono .rfl (Affine.affine)) sep_emp.1

private theorem upred_sep_elim_r {U : Type} [Iris.UCMRA U] {P Q : Iris.UPred U} :
    iprop(P ∗ Q) ⊢ Q :=
  Entails.trans (sep_mono (Affine.affine) .rfl) emp_sep.1

private theorem upred_sep_drop_left {U : Type} [Iris.UCMRA U] {P Q R : Iris.UPred U}
    (h : Q ⊢ R) : iprop(P ∗ Q) ⊢ R :=
  Entails.trans upred_sep_elim_r h

private theorem upred_sep_drop_right {U : Type} [Iris.UCMRA U] {P Q R : Iris.UPred U}
    (h : P ⊢ R) : iprop(P ∗ Q) ⊢ R :=
  Entails.trans upred_sep_elim_l h

private theorem upred_sep_pure_elim_r {U : Type} [Iris.UCMRA U] {P Q : Iris.UPred U} {φ : Prop}
    (h : φ → P ⊢ Q) : iprop(P ∗ ⌜φ⌝) ⊢ Q :=
  upred_use_pure upred_sep_elim_r fun hφ => upred_sep_drop_right (h hφ)

private theorem safeRunTraceCore_reaches_stop {M : Machine} (L : MachineOpLaws M)
    {onStop : StopPredCore M.State} {tr : List M.State} {s : M.State}
    (h : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStop tr s) :
    ∃ tr' u, M.Steps M.defaultProg s u ∧ M.statusOf u = .Running ∧ onStop tr' u := by
  induction h with
  | exited _ hf => exact False.elim hf
  | signaled _ hf => exact False.elim hf
  | stop hrun hstop => exact ⟨_, _, L.steps_refl _, hrun, hstop⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨tr', u, hrest, hrun, hstop⟩ := ih s' hstep
    exact ⟨tr', u, L.steps_step hstep hrest, hrun, hstop⟩

private theorem safeRunTraceCore_stepReachesTrace_stop {M : Machine} (L : MachineOpLaws M)
    {onStop : StopPredCore M.State} {tr : List M.State} {s : M.State}
    (h : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStop tr s) :
    ∀ etr : List M.Effect,
      M.StepReachesTrace M.defaultProg (fun u _ => ∃ tr' : List M.State, M.statusOf u = .Running ∧ onStop tr' u) s etr := by
  induction h with
  | exited _ hf => intro _; exact False.elim hf
  | signaled _ hf => intro _; exact False.elim hf
  | stop hrun hstop => intro _; exact L.stepReachesTrace_here ⟨_, hrun, hstop⟩
  | step hrun hprog _ ih =>
    intro etr
    exact L.stepReachesTrace_step hrun hprog fun s' hstep =>
      ih s' hstep (etr ++ L.stepEffects M.defaultProg _ s')

private theorem safeRunTraceCore_stepsN_advance {M : Machine}
    {H : Nat} {P : M.State → Prop} {tr : List M.State} {u sf : M.State} {k : Nat}
    (hsafe : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
      (fun _ => False) (fun tr' s => H ≤ tr'.length ∧ P s) tr u)
    (hsteps : StepsNCore M M.defaultProg k u sf)
    (hlen : tr.length + k < H) :
    ∃ tr', SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
      (fun _ => False) (fun tr'' s => H ≤ tr''.length ∧ P s) tr' sf ∧
      M.statusOf sf = .Running ∧ ∃ sf', M.Step M.defaultProg sf sf' := by
  induction k generalizing tr u with
  | zero =>
    cases hsteps
    cases hsafe with
    | exited _ hf => exact False.elim hf
    | signaled _ hf => exact False.elim hf
    | stop _ hstop => exact False.elim (Nat.not_le.mpr (by omega) hstop.1)
    | step hrun hprog hnext =>
      exact ⟨tr, SafeRunTraceCore.step hrun hprog hnext, hrun, hprog⟩
  | succ k' ih =>
    cases hsteps with
    | succ h1 hrest =>
      rename_i s2
      cases hsafe with
      | exited _ hf => exact False.elim hf
      | signaled _ hf => exact False.elim hf
      | stop _ hstop => exact False.elim (Nat.not_le.mpr (by omega) hstop.1)
      | step _ _ hnext =>
        have hlen' : (tr ++ [s2]).length + k' < H := by simp; omega
        exact ih (hnext s2 h1) hrest hlen'

private theorem list_getLast?_eq_getElem? {α : Type} {l : List α} {x : α}
    (h : l.getLast? = some x) :
    0 < l.length ∧ l[l.length - 1]? = some x := by
  cases l with
  | nil => simp at h
  | cons a t =>
    constructor
    · simp
    · rw [List.getLast?_eq_getElem?] at h
      exact h

private theorem reachesRawCore_bind_eq {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {pc pc_tgt : BitVec 64}
    {R P Q : Iris.UPred (WorldURCore A.view DivW)}
    (hreach : ReachesRawCore A onExit pc P (fun pc' => iprop(⌜pc' = pc_tgt⌝ ∗ Q)))
    (hcont : iprop(R ∗ Q) ⊢ ExecAtRawCore A onExit pc_tgt) :
    iprop(R ∗ P) ⊢ ExecAtRawCore A onExit pc := by
  have h1 : R ⊢ iprop(∀ pc' : BitVec 64, (⌜pc' = pc_tgt⌝ ∗ Q) -∗ ExecAtRawCore A onExit pc') :=
    Entails.trans (wand_intro hcont) (cont_eq_elim_core A)
  have h2 : iprop(R ∗ P) ⊢
      iprop(P ∗ (∀ pc' : BitVec 64, (⌜pc' = pc_tgt⌝ ∗ Q) -∗ ExecAtRawCore A onExit pc')) :=
    Entails.trans sep_comm.1 (sep_mono .rfl h1)
  exact Entails.trans h2 hreach

private theorem execAtRawCore_apply {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {box : DiscreteVal (StopPredCore M.State)} {horizon : Option Nat}
    {tr : List M.State} {s : M.State}
    (hcond : M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s) :
    iprop(ExecAtRawCore A onExit pc ∗ StateInterpTraceHCore A.view DivW box.val horizon tr s) ⊢
      |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
        (addHorizonCore box.val horizon) tr s⌝ := by
  have h1 : ExecAtRawCore A onExit pc ⊢
      iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
        StateInterpTraceHCore A.view DivW box.val horizon tr s -∗
        |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
          (addHorizonCore box.val horizon) tr s⌝) := by
    refine and_elim_l.trans ?_
    unfold ExecAtStrictRawCore
    exact Entails.trans (forall_elim box)
      (Entails.trans (forall_elim horizon)
        (Entails.trans (forall_elim tr) (forall_elim s)))
  have h2 : ExecAtRawCore A onExit pc ⊢
      iprop(StateInterpTraceHCore A.view DivW box.val horizon tr s -∗
        |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
          (addHorizonCore box.val horizon) tr s⌝) :=
    Entails.trans (Entails.trans sep_emp.2 (sep_mono h1 (pure_intro hcond))) wand_elim_left
  exact Entails.trans (sep_mono h2 .rfl) wand_elim_left

private theorem stateInterpCore_channelTrace_eq {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (s : State) (evs : List StdioChannelEvent) :
    iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW (fragChannelTraceCore evs)) ⊢
      ⌜stdioChannelTrace (V.stateOs s).trace = evs⌝ := by
  refine Entails.trans (stateInterpCore_ownFragCore_rel V DivW s (fragChannelTraceCore evs)) ?_
  refine pure_elim' fun hrel => pure_intro ?_
  exact linuxMemRel_channelTrace_eq ((machineRelPropCore_iff_linux V s _).mp hrel).2.2.2

private theorem execAtOomBoth_of_strictMode {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)}
    (hstrict : P ⊢ ownFragCore A.view DivW fragStrictModeCore) :
    P ⊢ iprop(ExecAtOomRawCore A onExit pc ∧ ExecAtOomPartialRawCore A onExit pc) := by
  refine and_intro ?_ ?_
  · unfold ExecAtOomRawCore
    refine forall_intro fun oomBox => forall_intro fun s => wand_intro (wand_intro (wand_intro ?_))
    refine Entails.trans (sep_mono (sep_mono (upred_sep_drop_right hstrict) .rfl) .rfl) ?_
    refine Entails.trans (upred_sep_drop_right .rfl) ?_
    exact Entails.trans sep_comm.1 (Entails.trans (stateInterpOomCore_true_strictMode_false A.view DivW s) false_elim)
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
    refine forall_intro fun box => forall_intro fun horizon => forall_intro fun tr => forall_intro fun s =>
      wand_intro (wand_intro ?_)
    refine Entails.trans (sep_mono (upred_sep_drop_right hstrict) (upred_sep_drop_right .rfl)) ?_
    exact Entails.trans sep_comm.1 (Entails.trans (stateInterpOomCore_true_strictMode_false A.view DivW s) false_elim)

private theorem diverge_loop_iter_execAtRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    {evsAt : Nat → List StdioChannelEvent}
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hInvTrace : ∀ r, Inv r ⊢ ownFragCore A.view DivW (fragChannelTraceCore (evsAt r)))
    (H : Nat) :
    let onStopH : StopPredCore M.State :=
      fun tr s => H ≤ tr.length ∧ stdioChannelTrace (A.view.stateOs s).trace = evsAt H
    let tok : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(ownFragCore A.view DivW fragStrictModeCore ∗ ownStopTraceCore A.view DivW onStopH)
    ∀ k : Nat, ∀ r : Nat, r + k = H →
      ∀ idx : Nat, ∀ st : M.State, r ≤ idx + 1 →
        iprop((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ⊢
          ExecAtRawCore A (fun _ => False) pc_hdr := by
  intro onStopH tok k
  induction k with
  | zero =>
    intro r hr idx st hidx
    have hrH : r = H := by omega
    subst hrH
    refine and_intro ?_ (execAtOomBoth_of_strictMode A
      (upred_sep_drop_right (upred_sep_drop_right (upred_sep_drop_right .rfl))))
    unfold ExecAtStrictRawCore
    refine forall_intro fun box => forall_intro fun horizon =>
      forall_intro fun tr => forall_intro fun s => ?_
    refine wand_intro (upred_sep_pure_elim_r fun ⟨hrun, _hpc, _hlast⟩ => ?_)
    refine wand_intro ?_
    unfold StateInterpTraceHCore
    have hagree :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
          ⌜box.val = onStopH⌝ := by
      refine Entails.trans (sep_mono (upred_sep_drop_right (upred_sep_drop_right (upred_sep_drop_left .rfl)))
        (upred_sep_drop_left .rfl)) ?_
      exact Entails.trans sep_comm.1
        (stopTraceInterpHCore_ownStopTrace_agree A.view DivW box.val onStopH horizon tr)
    have hlook :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
          ⌜tr[idx]? = some st⌝ := by
      refine Entails.trans (sep_mono (upred_sep_drop_right (upred_sep_drop_left .rfl))
        (upred_sep_drop_left .rfl)) ?_
      exact Entails.trans sep_comm.1
        (stopTraceInterpHCore_ownTraceAt_lookup A.view DivW box.val horizon tr idx st)
    have hch :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
          ⌜stdioChannelTrace (A.view.stateOs s).trace = evsAt r⌝ := by
      refine Entails.trans (sep_mono (upred_sep_drop_left (hInvTrace r))
        (upred_sep_drop_right .rfl)) ?_
      exact Entails.trans sep_comm.1 (stateInterpCore_channelTrace_eq A.view DivW s (evsAt r))
    refine upred_use_pure hagree fun hbox => ?_
    refine upred_use_pure hlook fun htrIdx => ?_
    refine upred_use_pure hch fun hchEq => ?_
    refine Entails.trans (pure_intro ?_) bupd_intro
    refine SafeRunTraceCore.stop hrun ?_
    left
    rw [hbox]
    have hlt : idx < tr.length := (List.getElem?_eq_some_iff.mp htrIdx).1
    exact ⟨by omega, hchEq⟩
  | succ k ih =>
    intro r hr idx st hidx
    refine and_intro ?_ (execAtOomBoth_of_strictMode A
      (upred_sep_drop_right (upred_sep_drop_right (upred_sep_drop_right .rfl))))
    unfold ExecAtStrictRawCore
    refine forall_intro fun box => forall_intro fun horizon =>
      forall_intro fun tr => forall_intro fun s => ?_
    refine wand_intro (upred_sep_pure_elim_r fun ⟨hrun, hpc, hlast⟩ => ?_)
    refine wand_intro ?_
    unfold StateInterpTraceHCore
    have hlook0 :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
          ⌜tr[idx]? = some st⌝ := by
      refine Entails.trans (sep_mono (upred_sep_drop_right (upred_sep_drop_left .rfl))
        (upred_sep_drop_left .rfl)) ?_
      exact Entails.trans sep_comm.1
        (stopTraceInterpHCore_ownTraceAt_lookup A.view DivW box.val horizon tr idx st)
    refine upred_use_pure hlook0 fun htrIdx => ?_
    have ⟨hpos, hgetLast⟩ := list_getLast?_eq_getElem? hlast
    have hidx0 : idx < tr.length := (List.getElem?_eq_some_iff.mp htrIdx).1
    have hMidCont :
        iprop((tok ∗ ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
          Mid r) ⊢ ExecAtRawCore A (fun _ => False) (pc_mid r) := by
      refine and_intro ?_ (execAtOomBoth_of_strictMode A
        (upred_sep_drop_right (upred_sep_drop_right (upred_sep_drop_right .rfl))))
      unfold ExecAtStrictRawCore
      refine forall_intro fun box1 => forall_intro fun horizon1 =>
        forall_intro fun tr1 => forall_intro fun s1 => ?_
      refine wand_intro (upred_sep_pure_elim_r fun ⟨hrun1, hpc1, hlast1⟩ => ?_)
      refine wand_intro ?_
      unfold StateInterpTraceHCore
      have hlook1 :
          iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Mid r) ∗
            (StateInterpCore A.view DivW s1 ∗
              StopTraceInterpHCore A.view DivW box1.val horizon1 tr1)) ⊢
            ⌜tr1[tr.length - 1]? = some s⌝ := by
        refine Entails.trans (sep_mono (upred_sep_drop_right (upred_sep_drop_left .rfl))
          (upred_sep_drop_left .rfl)) ?_
        exact Entails.trans sep_comm.1
          (stopTraceInterpHCore_ownTraceAt_lookup A.view DivW box1.val horizon1 tr1
            (tr.length - 1) s)
      refine upred_use_pure hlook1 fun htr1 => ?_
      have ⟨hpos1, hgetLast1⟩ := list_getLast?_eq_getElem? hlast1
      have hlt1 : tr.length - 1 < tr1.length := (List.getElem?_eq_some_iff.mp htr1).1
      have hstrict : tr.length - 1 < tr1.length - 1 := by
        cases Nat.lt_or_ge (tr.length - 1) (tr1.length - 1) with
        | inl h => exact h
        | inr hge =>
          exfalso
          have heqIdx : tr1.length - 1 = tr.length - 1 := by omega
          rw [heqIdx] at hgetLast1
          rw [htr1] at hgetLast1
          cases hgetLast1
          exact hne r (hpc1.symm.trans hpc)
      have hnextIdx : r + 1 ≤ (tr1.length - 1) + 1 := by omega
      have hBackExec :
          iprop((tok ∗
              ownTraceAtCore A.view DivW (tr1.length - 1) s1) ∗ Mid r) ⊢
            ExecAtRawCore A (fun _ => False) (pc_mid r) :=
        reachesRawCore_bind_eq A (hBack r) (ih (r + 1) (by omega) (tr1.length - 1) s1 hnextIdx)
      have hStep1 :
          iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Mid r) ∗
            (StateInterpCore A.view DivW s1 ∗
              StopTraceInterpHCore A.view DivW box1.val horizon1 tr1)) ⊢
          |==> iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr1.length - 1) s1) ∗ Mid r) ∗
            StateInterpTraceHCore A.view DivW box1.val horizon1 tr1 s1) := by
        have hdrop :
            iprop(((tok ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Mid r) ∗
              (StateInterpCore A.view DivW s1 ∗
                StopTraceInterpHCore A.view DivW box1.val horizon1 tr1)) ⊢
            iprop((tok ∗ Mid r) ∗
              (StateInterpCore A.view DivW s1 ∗
                StopTraceInterpHCore A.view DivW box1.val horizon1 tr1)) :=
          sep_mono (sep_mono upred_sep_elim_l .rfl) .rfl
        have halloc :
            iprop((tok ∗ Mid r) ∗
              (StateInterpCore A.view DivW s1 ∗
                StopTraceInterpHCore A.view DivW box1.val horizon1 tr1)) ⊢
            |==> iprop((tok ∗ Mid r) ∗
              (StateInterpCore A.view DivW s1 ∗
                (StopTraceInterpHCore A.view DivW box1.val horizon1 tr1 ∗
                  ownTraceAtCore A.view DivW (tr1.length - 1) s1))) :=
          Entails.trans
            (sep_mono .rfl (Entails.trans (sep_mono .rfl (stopTraceInterpHCore_alloc_traceAt A.view DivW hgetLast1)) bupd_frame_left))
            bupd_frame_left
        have hrearr :
            iprop((tok ∗ Mid r) ∗
              (StateInterpCore A.view DivW s1 ∗
                (StopTraceInterpHCore A.view DivW box1.val horizon1 tr1 ∗
                  ownTraceAtCore A.view DivW (tr1.length - 1) s1))) ⊢
            iprop(((tok ∗
                ownTraceAtCore A.view DivW (tr1.length - 1) s1) ∗ Mid r) ∗
              StateInterpTraceHCore A.view DivW box1.val horizon1 tr1 s1) := by
          unfold StateInterpTraceHCore
          refine Entails.trans (sep_mono .rfl sep_assoc.2) ?_
          refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
          refine Entails.trans sep_assoc.2 ?_
          refine sep_mono ?_ .rfl
          refine Entails.trans sep_assoc.1 ?_
          refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
          exact sep_assoc.2
        exact Entails.trans hdrop (Entails.trans halloc (bupd_mono hrearr))
      have hStep2 :
          iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr1.length - 1) s1) ∗ Mid r) ∗
            StateInterpTraceHCore A.view DivW box1.val horizon1 tr1 s1) ⊢
          |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
            (addHorizonCore box1.val horizon1) tr1 s1⌝ :=
        Entails.trans (sep_mono hBackExec .rfl) (execAtRawCore_apply A ⟨hrun1, hpc1, hlast1⟩)
      exact Entails.trans (Entails.trans hStep1 (bupd_mono hStep2)) bupd_trans
    have hHdrExec :
        iprop((tok ∗ ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
          Inv r) ⊢ ExecAtRawCore A (fun _ => False) pc_hdr :=
      reachesRawCore_bind_eq A (hMid r) hMidCont
    have hStep1 :
        iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        |==> iprop(((tok ∗
            ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Inv r) ∗
          StateInterpTraceHCore A.view DivW box.val horizon tr s) := by
      have hdrop :
          iprop(((tok ∗ ownTraceAtCore A.view DivW idx st) ∗ Inv r) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
          iprop((tok ∗ Inv r) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) :=
        sep_mono (sep_mono upred_sep_elim_l .rfl) .rfl
      have halloc :
          iprop((tok ∗ Inv r) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
          |==> iprop((tok ∗ Inv r) ∗
            (StateInterpCore A.view DivW s ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s))) :=
        Entails.trans
          (sep_mono .rfl (Entails.trans (sep_mono .rfl (stopTraceInterpHCore_alloc_traceAt A.view DivW hgetLast)) bupd_frame_left))
          bupd_frame_left
      have hrearr :
          iprop((tok ∗ Inv r) ∗
            (StateInterpCore A.view DivW s ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s))) ⊢
          iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Inv r) ∗
            StateInterpTraceHCore A.view DivW box.val horizon tr s) := by
        unfold StateInterpTraceHCore
        refine Entails.trans (sep_mono .rfl sep_assoc.2) ?_
        refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
        refine Entails.trans sep_assoc.2 ?_
        refine sep_mono ?_ .rfl
        refine Entails.trans sep_assoc.1 ?_
        refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
        exact sep_assoc.2
      exact Entails.trans hdrop (Entails.trans halloc (bupd_mono hrearr))
    have hStep2 :
        iprop(((tok ∗
            ownTraceAtCore A.view DivW (tr.length - 1) s) ∗ Inv r) ∗
          StateInterpTraceHCore A.view DivW box.val horizon tr s) ⊢
        |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
          (addHorizonCore box.val horizon) tr s⌝ :=
      Entails.trans (sep_mono hHdrExec .rfl) (execAtRawCore_apply A ⟨hrun, hpc, hlast⟩)
    exact Entails.trans (Entails.trans hStep1 (bupd_mono hStep2)) bupd_trans

private theorem adequacy_safeRunTrace_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore M.State}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗ ownStopTraceCore A.view DivW onStop) ⊢
      ExecAtStrictRawCore A onExit entryPc) :
    SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop [s0] s0 := by
  have hstep :
      iprop((ownFragCore A.view DivW f0 ∗ ownStopTraceCore A.view DivW onStop) ∗
        StateInterpTraceHCore A.view DivW onStop none [s0] s0) ⊢
      |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
        (addHorizonCore onStop none) [s0] s0⌝ := by
    have h1 : ExecAtStrictRawCore A onExit entryPc ⊢
        iprop(⌜M.statusOf s0 = .Running ∧ A.statePc s0 = entryPc ∧ ([s0] : List M.State).getLast? = some s0⌝ -∗
          StateInterpTraceHCore A.view DivW onStop none [s0] s0 -∗
          |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
            (addHorizonCore onStop none) [s0] s0⌝) := by
      unfold ExecAtStrictRawCore
      exact Entails.trans (forall_elim ⟨onStop⟩)
        (Entails.trans (forall_elim none) (Entails.trans (forall_elim [s0]) (forall_elim s0)))
    have h2 : ExecAtStrictRawCore A onExit entryPc ⊢
        iprop(StateInterpTraceHCore A.view DivW onStop none [s0] s0 -∗
          |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
            (addHorizonCore onStop none) [s0] s0⌝) :=
      Entails.trans (Entails.trans sep_emp.2 (sep_mono h1 (pure_intro ⟨hrun, hpc, rfl⟩))) wand_elim_left
    exact Entails.trans (sep_mono (hexec.trans h2) .rfl) wand_elim_left
  have hpure :
      iprop((ownFragCore A.view DivW f0 ∗ ownStopTraceCore A.view DivW onStop) ∗
        StateInterpTraceHCore A.view DivW onStop none [s0] s0) ⊢
      ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
        (addHorizonCore onStop none) [s0] s0⌝ :=
    Entails.trans hstep bupd_pure_elim_core
  let wMach : MachineURCore A.view := authStateCore A.view s0 • ◯V f0
  let wStop : StopTraceURCore M.State DivW :=
    authStopTraceHCore onStop none [s0] • fragStopTraceCore onStop
  let w0 : WorldURCore A.view DivW := (wMach, (wStop, UORA.unit))
  have hwMach : ✓{0} wMach := by
    refine ⟨?_, ?_⟩
    · exact rfl
    · refine ⟨DiscreteVal.mk (s0, false), OFE.Dist.rfl, hva, hsig, ?_⟩
      change MachineRelPropCore A.view s0 (UORA.unit • f0)
      rw [UORA.unit_left_id]
      exact hrel
  have hwStop : ✓{0} wStop := by
    refine ⟨?_, ?_⟩
    · exact rfl
    · refine ⟨DiscreteVal.mk (((Sum.inl onStop, none), [s0]), (false, ⟨[], false, none⟩)), OFE.Dist.rfl,
        ?_, ?_, ?_, ?_⟩
      · intro ag hag
        cases hag
        exact OFE.Dist.rfl
      · intro ag hag
        cases hag
      · intro idx ag hag
        cases hag
      · exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩
  have hw0 : ✓{0} w0 := ⟨hwMach, hwStop, UORA.unit_valid.validN⟩
  have hholds :
      (iprop((ownFragCore A.view DivW f0 ∗ ownStopTraceCore A.view DivW onStop) ∗
        StateInterpTraceHCore A.view DivW onStop none [s0] s0) :
        Iris.UPred (WorldURCore A.view DivW)).holds 0 ⟨w0, hw0⟩ := by
    unfold StateInterpTraceHCore
    have hrid : ∀ {M : Type _} [Iris.UORA M] (x : M), x • UORA.unit = x :=
      fun x => ORA.comm.trans UORA.unit_left_id
    refine ⟨(◯V f0, (fragStopTraceCore onStop, UORA.unit)),
      (authStateCore A.view s0, (authStopTraceHCore onStop none [s0], UORA.unit)), ?_, ?_, ?_⟩
    · have heq : ((◯V f0, (fragStopTraceCore onStop, UORA.unit)) : WorldURCore A.view DivW) •
          ((authStateCore A.view s0, (authStopTraceHCore onStop none [s0], UORA.unit)) : WorldURCore A.view DivW) = w0 :=
        Prod.ext ORA.comm (Prod.ext ORA.comm UORA.unit_left_id)
      show _ ≼ₒ{0} w0; rw [heq]
    · refine ⟨(◯V f0, (UORA.unit, UORA.unit)),
        (UORA.unit, (fragStopTraceCore onStop, UORA.unit)), ?_, ?_, ?_⟩
      · have heq : ((◯V f0, (UORA.unit, UORA.unit)) : WorldURCore A.view DivW) •
            ((UORA.unit, (fragStopTraceCore onStop, UORA.unit)) : WorldURCore A.view DivW) =
            (◯V f0, (fragStopTraceCore onStop, UORA.unit)) :=
          Prod.ext (hrid _) (Prod.ext UORA.unit_left_id UORA.unit_left_id)
        show _ ≼ₒ{0} _; rw [heq]
      · exact ORA.ordN_refl _
      · exact ORA.ordN_refl _
    · refine ⟨(authStateCore A.view s0, (UORA.unit, UORA.unit)),
        (UORA.unit, (authStopTraceHCore onStop none [s0], UORA.unit)), ?_, ?_, ?_⟩
      · have heq : ((authStateCore A.view s0, (UORA.unit, UORA.unit)) : WorldURCore A.view DivW) •
            ((UORA.unit, (authStopTraceHCore onStop none [s0], UORA.unit)) : WorldURCore A.view DivW) =
            (authStateCore A.view s0, (authStopTraceHCore onStop none [s0], UORA.unit)) :=
          Prod.ext (hrid _) (Prod.ext UORA.unit_left_id UORA.unit_left_id)
        show _ ≼ₒ{0} _; rw [heq]
      · exact ORA.ordN_refl _
      · exact ORA.ordN_refl _
  exact SafeRunTraceCore.mono_stop
    (fun _ _ h => h.elim id fun ⟨_, hnone, _⟩ => by cases hnone)
    (hpure 0 ⟨w0, hw0⟩ hholds)

/-! ## Public Interactive Diverging-Loop Adequacy -/

/-- ISA-neutral demonic diverging-loop adequacy for interactive full-state executions:
    given an entry transition from `fullStateInteractiveFragAtCore` to loop header `pc_hdr`
    with `Inv 0`, and strictly progressing loop iterations `pc_hdr → pc_mid r ≠ pc_hdr → pc_hdr`
    preserving `fragChannelTraceCore (evsAt r)`, concludes:
    1. step safety along every finite prefix (`ProcessPartialRunsTo`),
    2. perpetual execution (`∀ sf, Steps s0 sf → statusOf sf = .Running`),
    3. finite-prefix channel-trace soundness (`∀ sf, Steps s0 sf → ∃ n u, Steps sf u ∧ stdioChannelTrace u.trace = evsAt n`),
    4. demonic channel-trace progress (`∀ n, M.StepReachesTrace M.defaultProg (fun u _ => stdioChannelTrace u.trace = evsAt n) s0 []`). -/
public theorem fullStateInteractive_diverge_loop_adequacy_demonic_core
    {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (g : VaGranularity)
    {s0 : M.State} {entryPc pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    {evsAt : Nat → List StdioChannelEvent}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hfd0 : (A.view.stateOs s0).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (A.view.stateOs s0).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (A.view.stateOs s0).fs.fds 2#64 = some stdioOutFd)
    (hpos0 : (A.view.stateOs s0).fs.stdinPos = 0)
    (hclosed0 : (A.view.stateOs s0).fs.stdioClosed = 0#3)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry : ReachesRawCore A (fun _ => False) entryPc
      (ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0))
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hInvTrace : ∀ r, Inv r ⊢ ownFragCore A.view DivW (fragChannelTraceCore (evsAt r))) :
    ProcessPartialRunsTo M M.defaultProg s0 (fun _ => True) (fun _ => False) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf → M.statusOf sf = .Running) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf →
      ∃ n u, M.Steps M.defaultProg sf u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n) ∧
    (∀ n, M.StepReachesTrace M.defaultProg
      (fun u _ => stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s0 []) := by
  have hrel : MachineRelPropCore A.view s0 (fullStateInteractiveFragAtCore A.view g s0) :=
    machineRelPropCore_fullStateInteractiveFragAt A.view g hfd0 hfd1 hfd2 hpos0 hclosed0
  have hSR : ∀ H : Nat,
      SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
        (fun tr s => H ≤ tr.length ∧ stdioChannelTrace (A.view.stateOs s).trace = evsAt H)
        [s0] s0 := by
    intro H
    let onStopH : StopPredCore M.State :=
      fun tr s => H ≤ tr.length ∧ stdioChannelTrace (A.view.stateOs s).trace = evsAt H
    let tok : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(ownFragCore A.view DivW fragStrictModeCore ∗ ownStopTraceCore A.view DivW onStopH)
    refine adequacy_safeRunTrace_raw_core A hrun hpc hva hsig hrel ?_
    have hIter := diverge_loop_iter_execAtRawCore A hMid hBack hne hInvTrace H H 0 (Nat.zero_add H)
    unfold ExecAtStrictRawCore
    refine forall_intro fun box => forall_intro fun horizon =>
      forall_intro fun tr => forall_intro fun s => ?_
    refine wand_intro (upred_sep_pure_elim_r fun ⟨hrunS, hpcS, hlastS⟩ => ?_)
    refine wand_intro ?_
    have ⟨_, hgetLastS⟩ := list_getLast?_eq_getElem? hlastS
    have hEntryExec :
        iprop((tok ∗ ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
          ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0)) ⊢
          ExecAtRawCore A (fun _ => False) entryPc :=
      reachesRawCore_bind_eq A hEntry (hIter (tr.length - 1) s (Nat.zero_le _))
    have hStep1 :
        iprop((ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0) ∗
            ownStopTraceCore A.view DivW onStopH) ∗
          StateInterpTraceHCore A.view DivW box.val horizon tr s) ⊢
        |==> iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
            ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0)) ∗
          StateInterpTraceHCore A.view DivW box.val horizon tr s) := by
      unfold StateInterpTraceHCore
      have halloc :
          iprop((ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0) ∗
              ownStopTraceCore A.view DivW onStopH) ∗
            (StateInterpCore A.view DivW s ∗
              StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
          |==> iprop((ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0) ∗
              ownStopTraceCore A.view DivW onStopH) ∗
            ((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW fragStrictModeCore) ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s))) := by
        have hsi' :
            iprop(StateInterpCore A.view DivW s ∗
              StopTraceInterpHCore A.view DivW box.val horizon tr) ⊢
            |==> iprop((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW fragStrictModeCore) ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s)) := by
          refine Entails.trans (sep_mono (stateInterpCore_mint_strictMode A.view DivW s)
            (stopTraceInterpHCore_alloc_traceAt A.view DivW (onStop := box.val) (horizon := horizon) hgetLastS)) ?_
          exact Entails.trans bupd_frame_right (Entails.trans (bupd_mono bupd_frame_left) bupd_trans)
        exact Entails.trans (sep_mono .rfl hsi') bupd_frame_left
      have hrearr :
          iprop((ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0) ∗
              ownStopTraceCore A.view DivW onStopH) ∗
            ((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW fragStrictModeCore) ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s))) ⊢
          iprop(((tok ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
              ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0)) ∗
            (StateInterpCore A.view DivW s ∗
              StopTraceInterpHCore A.view DivW box.val horizon tr)) := by
        dsimp only [tok]
        have h1 :
            iprop((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW fragStrictModeCore) ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗
                ownTraceAtCore A.view DivW (tr.length - 1) s)) ⊢
            iprop((ownFragCore A.view DivW fragStrictModeCore ∗ ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
              (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) := by
          -- (A ∗ B) ∗ (C ∗ D) -> (B ∗ D) ∗ (A ∗ C)
          refine Entails.trans (sep_mono sep_comm.1 sep_comm.1) ?_
          -- (B ∗ A) ∗ (D ∗ C)
          refine Entails.trans sep_assoc.1 ?_
          -- B ∗ (A ∗ (D ∗ C))
          refine Entails.trans (sep_mono .rfl (Entails.trans sep_assoc.2 (Entails.trans (sep_mono sep_comm.1 .rfl) sep_assoc.1))) ?_
          -- B ∗ (D ∗ (A ∗ C))
          exact sep_assoc.2
        refine Entails.trans (sep_mono .rfl h1) ?_
        -- (F ∗ S) ∗ ((M ∗ T) ∗ SI)
        refine Entails.trans sep_assoc.2 ?_
        -- ((F ∗ S) ∗ (M ∗ T)) ∗ SI
        refine sep_mono ?_ .rfl
        -- (F ∗ S) ∗ (M ∗ T) -> ((M ∗ S) ∗ T) ∗ F
        refine Entails.trans sep_comm.1 ?_
        -- (M ∗ T) ∗ (F ∗ S)
        refine Entails.trans (sep_mono .rfl sep_comm.1) ?_
        -- (M ∗ T) ∗ (S ∗ F)
        refine Entails.trans sep_assoc.2 ?_
        -- ((M ∗ T) ∗ S) ∗ F
        refine sep_mono ?_ .rfl
        -- (M ∗ T) ∗ S -> (M ∗ S) ∗ T
        exact Entails.trans sep_assoc.1 (Entails.trans (sep_mono .rfl sep_comm.1) sep_assoc.2)
      exact Entails.trans halloc (bupd_mono hrearr)
    have hStep2 :
        iprop(((tok ∗
              ownTraceAtCore A.view DivW (tr.length - 1) s) ∗
            ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0)) ∗
          StateInterpTraceHCore A.view DivW box.val horizon tr s) ⊢
        |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
          (addHorizonCore box.val horizon) tr s⌝ :=
      Entails.trans (sep_mono hEntryExec .rfl) (execAtRawCore_apply A ⟨hrunS, hpcS, hlastS⟩)
    exact Entails.trans (Entails.trans hStep1 (bupd_mono hStep2)) bupd_trans
  have hStepFrom : ∀ sf, M.Steps M.defaultProg s0 sf →
      M.statusOf sf = .Running ∧ (∃ sf', M.Step M.defaultProg sf sf') ∧
      ∃ n u, M.Steps M.defaultProg sf u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n := by
    intro sf hsteps
    obtain ⟨k, hk⟩ := A.opLaws.steps_to_stepsN hsteps
    have hlen : ([s0] : List M.State).length + k < k + 2 := by simp; omega
    obtain ⟨tr', hsafe', hrunSf, hprogSf⟩ := safeRunTraceCore_stepsN_advance (hSR (k + 2)) hk hlen
    obtain ⟨_, u, hrest, _, _, hchU⟩ := safeRunTraceCore_reaches_stop A.opLaws hsafe'
    exact ⟨hrunSf, hprogSf, k + 2, u, hrest, hchU⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' tr hst
    have hsteps : M.Steps M.defaultProg s0 s' := stepsTrace_to_steps_core A.opLaws hst
    obtain ⟨hrunSf, hprogSf, _⟩ := hStepFrom s' hsteps
    exact ⟨trivial, Or.inr (Or.inr ⟨hrunSf, hprogSf⟩)⟩
  · intro sf hsteps
    exact (hStepFrom sf hsteps).1
  · intro sf hsteps
    exact (hStepFrom sf hsteps).2.2
  · intro n
    have hsr : M.StepReachesTrace M.defaultProg
        (fun u _ => ∃ tr' : List M.State, M.statusOf u = .Running ∧ n ≤ tr'.length ∧
          stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s0 [] :=
      safeRunTraceCore_stepReachesTrace_stop A.opLaws (hSR n) []
    refine A.opLaws.stepReachesTrace_ind
      (P := fun s tr => M.StepReachesTrace M.defaultProg
        (fun u _ => stdioChannelTrace (A.view.stateOs u).trace = evsAt n) s tr)
      (fun u _ h => by rcases h with ⟨_, _, _, hch⟩; exact A.opLaws.stepReachesTrace_here hch)
      (fun _ _ hrun hprog _ ih => A.opLaws.stepReachesTrace_step hrun hprog ih) hsr

/-- ISA-neutral diverging-loop adequacy for interactive full-state executions:
    forgets the demonic `StepReachesTrace` progress of
    `fullStateInteractive_diverge_loop_adequacy_demonic_core` to existential reachability. -/
public theorem fullStateInteractive_diverge_loop_adequacy_core
    {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (g : VaGranularity)
    {s0 : M.State} {entryPc pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    {evsAt : Nat → List StdioChannelEvent}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hfd0 : (A.view.stateOs s0).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (A.view.stateOs s0).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (A.view.stateOs s0).fs.fds 2#64 = some stdioOutFd)
    (hpos0 : (A.view.stateOs s0).fs.stdinPos = 0)
    (hclosed0 : (A.view.stateOs s0).fs.stdioClosed = 0#3)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry : ReachesRawCore A (fun _ => False) entryPc
      (ownFragCore A.view DivW (fullStateInteractiveFragAtCore A.view g s0))
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hInvTrace : ∀ r, Inv r ⊢ ownFragCore A.view DivW (fragChannelTraceCore (evsAt r))) :
    ProcessPartialRunsTo M M.defaultProg s0 (fun _ => True) (fun _ => False) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf → M.statusOf sf = .Running) ∧
    (∀ sf, M.Steps M.defaultProg s0 sf →
      ∃ n u, M.Steps M.defaultProg sf u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n) ∧
    (∀ n, ∃ u, M.Steps M.defaultProg s0 u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n) := by
  obtain ⟨hpart, hdiv, hsound, hdem⟩ :=
    fullStateInteractive_diverge_loop_adequacy_demonic_core A g
      hrun hpc hva hsig hfd0 hfd1 hfd2 hpos0 hclosed0 hne hEntry hMid hBack hInvTrace
  refine ⟨hpart, hdiv, hsound, fun n => ?_⟩
  refine A.opLaws.stepReachesTrace_ind
    (P := fun s _ => ∃ u, M.Steps M.defaultProg s u ∧ stdioChannelTrace (A.view.stateOs u).trace = evsAt n)
    (fun u _ h => ⟨u, A.opLaws.steps_refl _, h⟩)
    (fun _ _ _ hprog _ ih => by
      obtain ⟨s', hstep⟩ := hprog
      obtain ⟨u, hrest, hu⟩ := ih s' hstep
      exact ⟨u, A.opLaws.steps_step hstep hrest, hu⟩) (hdem n)

end AtomSep
