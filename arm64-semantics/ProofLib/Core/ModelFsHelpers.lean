/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ModelSyscalls
public import ProofLib.Core.ModelSyscallsPpoll
import ProofLib.Core.Model

/-!
# Shared `MachineRelProp` & VFS Frame-Update Helpers (`ProofLib.Core.ModelFsHelpers`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Core.ModelOracleSyscalls`, `ProofLib.Core.ModelFileSyscalls`, and `ProofLib.Logic.Core`
  with zero `Iris` or `Model` leakage into public `ProofLib.Logic`).
- **Purpose**: Provides reusable `MachineRelProp` extraction and frame-update lemmas for
  `fragFsEntries`, `fragFdOwn`, non-stdio `appendTrace`, and `RawStepAt4` `bupd` precondition
  weakening.
-/

set_option autoImplicit false

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

local infixr:65 " ⊙ " => Iris.ORA.op

private local instance : Std.Associative (α := MachineFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := MachineFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

theorem readReg32_x2 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg32 Reg.x2 = rb.x2.truncate 32 := by
  change (s.readReg64 Reg.x2).truncate 32 = _; rw [readReg64_x2 h]

theorem bupd_frame_left_raw_fs {P Q : Iris.UPred WorldUR} :
    iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
  Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))

theorem rawStepAt4_bupd_pre {word : BitVec 32} {pc : BitVec 64}
    {P' P Q : Iris.UPred WorldUR}
    (hpre : P' ⊢ |==> P)
    (hstep : RawStepAt4 word pc P Q) :
    RawStepAt4 word pc P' Q := by
  obtain ⟨halign, inst, hdec, hs⟩ := hstep
  refine ⟨halign, inst, hdec, fun s hrun hpc hfetch s' hmstep => ?_⟩
  have h1 :
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P') ⊢
        |==> iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) := by
    refine (Iris.BI.sep_mono .rfl
      ((Iris.BI.sep_mono .rfl hpre).trans bupd_frame_left_raw_fs)).trans ?_
    exact bupd_frame_left_raw_fs
  exact h1.trans ((Iris.BIUpdate.mono (hs s hrun hpc hfetch s' hmstep)).trans Iris.BIUpdate.trans)

theorem entries_of_fragFsEntries {s : State} {dq : Iris.DFrac}
    {entries : FsPath → Option FsEntry} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragFsEntries dq entries ⊙ bf)) :
    s.fs.entries = entries := by
  have hr : MachineRelProp s (fragFsEntries dq entries) := machineRelProp_mono hrel ⟨bf, rfl⟩
  have hv : Iris.toAgree (⟨entries⟩ : DiscreteVal (FsPath → Option FsEntry)) =
      Iris.toAgree ⟨s.fs.entries⟩ :=
    hr.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hv.symm))

theorem fdEntry_of_fragFdOwn {s : State} {fd : BitVec 64} {dq : Iris.DFrac}
    {desc : FdEntry} {bf : MachineFrag}
    (hne0 : fd ≠ 0#64)
    (hrel : MachineRelProp s (fragFdOwn fd dq desc ⊙ bf)) :
    s.fs.fds fd = some desc := by
  have hr : MachineRelProp s (fragFdOwn fd dq desc) := machineRelProp_mono hrel ⟨bf, rfl⟩
  have hbeq0 : (fd == 0#64) = false := beq_eq_false_iff_ne.mpr hne0
  have hf : (fragFdOwn fd dq desc).fds fd = some (dq, Iris.toAgree ⟨desc⟩) := by
    simp [fragFdOwn, hbeq0]
  obtain ⟨_, _, e0, he0, hs0⟩ := hr.2.2.2.2.2.2.2.1 fd _ hf
  have heq : (⟨desc⟩ : DiscreteVal FdEntry) = ⟨e0⟩ :=
    Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) he0)
  cases heq; exact hs0

theorem machineRelProp_update_fdOwn {s : State} {fd : BitVec 64}
    {desc desc' : FdEntry} {bf : MachineFrag}
    (hne0 : fd ≠ 0#64)
    (hrel : MachineRelProp s (fragFdOwn fd (.own 1) desc ⊙ bf))
    (hkind : desc'.kind = desc.kind := by rfl)
    (hacc : desc'.accMode = desc.accMode := by rfl) :
    MachineRelProp (s.setFs (s.fs.setFd fd (some desc'))) (fragFdOwn fd (.own 1) desc' ⊙ bf) := by
  have hsfd : s.fs.fds fd = some desc := fdEntry_of_fragFdOwn hne0 hrel
  have hbeq0 : (fd == 0#64) = false := beq_eq_false_iff_ne.mpr hne0
  have hfrag_fd : (fragFdOwn fd (.own 1) desc).fds fd = some (.own 1, Iris.toAgree ⟨desc⟩) := by
    simp [fragFdOwn, hbeq0]
  have hpres_w : ∀ k : BitVec 64,
      (∃ d : FdEntry, s.fs.fds k = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true) →
      ∃ d : FdEntry, (s.fs.setFd fd (some desc')).fds k = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
    intro k ⟨d, hget, hk, ha⟩
    by_cases hkf : k = fd
    · subst hkf
      rw [hsfd] at hget; injection hget with hd; subst hd
      exact ⟨desc', by simp [FsState.setFd], hkind.trans hk, by rw [hacc]; exact ha⟩
    · exact ⟨d, by simp [FsState.setFd, hkf, hget], hk, ha⟩
  have hpres_n : ∀ k : BitVec 64, s.fs.fds k = none → (s.fs.setFd fd (some desc')).fds k = none := by
    intro k hnone
    have hkf : k ≠ fd := fun h => by subst h; rw [hsfd] at hnone; cases hnone
    simp [FsState.setFd, hkf, hnone]
  rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si,
                    hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  have hbf_fd_none : bf.fds fd = none := by
    cases hbff : bf.fds fd with
    | none => rfl
    | some p2 =>
      rcases p2 with ⟨dq2, ag2⟩
      have hl : (fragFdOwn fd (.own 1) desc ⊙ bf).fds fd =
          some (Iris.DFrac.own 1 • dq2, Iris.ORA.op (Iris.toAgree ⟨desc⟩) ag2) := by
        change (fragFdOwn fd (.own 1) desc).fds fd • bf.fds fd = _
        rw [hfrag_fd, hbff]; rfl
      obtain ⟨_, hdq_op, _⟩ := hr_f fd _ hl
      exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hdq_op.validN)
  refine ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ?_, ?_, ?_,
          ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  · intro k x hk_x
    by_cases hk : k = fd
    · subst hk
      have hfrag_fd' : (fragFdOwn k (.own 1) desc').fds k = some (.own 1, Iris.toAgree ⟨desc'⟩) := by
        simp [fragFdOwn, hbeq0]
      change (fragFdOwn k (.own 1) desc').fds k • bf.fds k = some x at hk_x
      rw [hfrag_fd', hbf_fd_none] at hk_x
      injection hk_x with hx; subst hx
      exact ⟨hne0, Iris.DFrac.valid_own_one, desc', rfl, by
        show ((s.setFs (s.fs.setFd k (some desc'))).os.fs).fds k = some desc'
        simp [CpuState.fs, CpuState.setFs, FsState.setFd]⟩
    · have hprev : (fragFdOwn fd (.own 1) desc ⊙ bf).fds k = some x := by
        change (fragFdOwn fd (.own 1) desc').fds k • bf.fds k = some x at hk_x
        change (fragFdOwn fd (.own 1) desc).fds k • bf.fds k = some x
        simp [fragFdOwn, hne0, hk] at hk_x ⊢
        exact hk_x
      obtain ⟨hne0_k, hdq_x, e0, hag_x, hs0⟩ := hr_f k x hprev
      refine ⟨hne0_k, hdq_x, e0, hag_x, ?_⟩
      show (s.fs.setFd fd (some desc')).fds k = some e0
      simp only [FsState.setFd, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
      exact hs0
  · show (fragFdOwn fd (.own 1) desc' ⊙ bf).fdCredit.val ≤
        freeDynamicFds (s.fs.setFd fd (some desc'))
    have hcnt : freeDynamicFds (s.fs.setFd fd (some desc')) = freeDynamicFds s.fs := by
      unfold freeDynamicFds
      refine List.countP_congr fun i _ => ?_
      by_cases hi : BitVec.ofNat 64 (i + 3) = fd
      · simp [FsState.setFd, hi, hsfd]
      · simp [FsState.setFd, hi]
    rw [hcnt]; exact hr_fc
  · cases hbf_si : (fragFdOwn fd (.own 1) desc' ⊙ bf).stdin with
    | none => trivial
    | some v =>
      cases v with
      | invalid => exact False.elim (by change (fragFdOwn fd (.own 1) desc ⊙ bf).stdin = some .invalid at *; rw [hbf_si] at hr_si; exact hr_si)
      | excl dv =>
        have hsi0 : (fragFdOwn fd (.own 1) desc ⊙ bf).stdin = some (.excl dv) := hbf_si
        rw [hsi0] at hr_si
        rcases dv with ⟨dv⟩
        cases dv with
        | batch _ =>
          obtain ⟨hnoCh, hstd0, pos0, hfd0, hple, hq, hdrop0⟩ := hr_si
          refine ⟨hnoCh, hstd0, pos0, ?_, hple, hq, hdrop0⟩
          show (s.fs.setFd fd (some desc')).fds 0#64 = some (stdioStdinFd pos0)
          simp only [FsState.setFd, beq_eq_false_iff_ne.mpr (Ne.symm hne0), Bool.false_eq_true, ↓reduceIte]
          exact hfd0
        | interactive _ _ _ _ _ _ _ =>
          obtain ⟨hk1, hk2, hk3, hcl, hfd0, hfd0_cl, hfd1, hfd1_cl, hfd2, hfd2_cl, hpos, hplen, hdrop0, hq⟩ := hr_si
          refine ⟨hk1, hk2, hk3, hcl,
            (fun ho => by
              obtain ⟨off0, hoff0, hget0⟩ := hfd0 ho
              exact ⟨off0, hoff0, by
                show (s.fs.setFd fd (some desc')).fds 0#64 = some (stdioStdinFd off0)
                simp only [FsState.setFd, beq_eq_false_iff_ne.mpr (Ne.symm hne0), Bool.false_eq_true, ↓reduceIte]
                exact hget0⟩),
            (fun hcl0 => by
              show (s.fs.setFd fd (some desc')).fds 0#64 = none
              simp only [FsState.setFd, beq_eq_false_iff_ne.mpr (Ne.symm hne0), Bool.false_eq_true, ↓reduceIte]
              exact hfd0_cl hcl0),
            (fun ho1 => hpres_w 1#64 (hfd1 ho1)),
            (fun hc1 => hpres_n 1#64 (hfd1_cl hc1)),
            (fun ho2 => hpres_w 2#64 (hfd2 ho2)),
            (fun hc2 => hpres_n 2#64 (hfd2_cl hc2)),
            hpos, hplen, hdrop0, hq⟩
  · cases hbf_so : (fragFdOwn fd (.own 1) desc' ⊙ bf).stdout with
    | none => trivial
    | some v =>
      have hso0 : (fragFdOwn fd (.own 1) desc ⊙ bf).stdout = some v := hbf_so
      rw [hso0] at hr_so
      cases v with
      | invalid => exact False.elim hr_so
      | excl dv =>
        rcases dv with ⟨dv⟩
        cases dv with
        | batch _ => exact ⟨hr_so.1, hpres_w 1#64 hr_so.2.1, hr_so.2.2⟩
        | channel _ => exact hr_so
  · cases hbf_se : (fragFdOwn fd (.own 1) desc' ⊙ bf).stderr with
    | none => trivial
    | some v =>
      have hse0 : (fragFdOwn fd (.own 1) desc ⊙ bf).stderr = some v := hbf_se
      rw [hse0] at hr_se
      cases v with
      | invalid => exact False.elim hr_se
      | excl dv =>
        rcases dv with ⟨dv⟩
        cases dv with
        | inChannel => trivial
        | batch _ => exact ⟨hr_se.1, hpres_w 2#64 hr_se.2.1, hr_se.2.2⟩

theorem machineRelProp_update_fsEntries {s : State}
    {entries entries' : FsPath → Option FsEntry} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragFsEntries (.own 1) entries ⊙ bf)) :
    MachineRelProp (s.setFs { s.fs with entries := entries' })
      (fragFsEntries (.own 1) entries' ⊙ bf) := by
  rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si,
                    hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  have hbf_fs_none : bf.fsEntries = none := by
    cases hbff : bf.fsEntries with
    | none => rfl
    | some p2 =>
      rcases p2 with ⟨dq2, ag2⟩
      have hl : (fragFsEntries (.own 1) entries ⊙ bf).fsEntries =
          some (Iris.DFrac.own 1 • dq2, Iris.ORA.op (Iris.toAgree ⟨entries⟩) ag2) := by
        change (fragFsEntries (.own 1) entries).fsEntries • bf.fsEntries = _
        simp [fragFsEntries, hbff]; rfl
      rw [hl] at hr_fs
      exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hr_fs.1.validN)
  refine ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si,
          hr_so, hr_se, ?_, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  change DfracAgreeOptRel entries' ((fragFsEntries (.own 1) entries').fsEntries • bf.fsEntries)
  rw [hbf_fs_none]
  exact ⟨Iris.DFrac.valid_own_one, rfl⟩

theorem machineRelProp_appendTrace_nonstdio {s : State} {evs : List TraceEvent} {f : MachineFrag}
    (hout : ProcessOutcome.traceStreamBytes .stdout evs = [])
    (herr : ProcessOutcome.traceStreamBytes .stderr evs = [])
    (hrel : MachineRelProp s f)
    (hch : stdioChannelTrace evs = [] := by rfl) :
    MachineRelProp (s.appendTrace evs) f := by
  rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si,
                    hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  refine ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si,
          ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  · cases hf : f.stdout with
    | none => trivial
    | some e =>
      rw [hf] at hr_so
      cases e with
      | invalid => exact False.elim hr_so
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch _ =>
          refine ⟨hr_so.1, hr_so.2.1, ?_⟩
          show ProcessOutcome.traceStreamBytes .stdout (s.trace ++ evs) = _
          rw [traceStreamBytes_append, hout, List.append_nil]; exact hr_so.2.2
        | channel _ =>
          refine ⟨hr_so.1, ?_⟩
          show stdioChannelTrace (s.trace ++ evs) = _
          unfold stdioChannelTrace at hch ⊢
          rw [List.filterMap_append, hch, List.append_nil]; exact hr_so.2
  · cases hf : f.stderr with
    | none => trivial
    | some e =>
      rw [hf] at hr_se
      cases e with
      | invalid => exact False.elim hr_se
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | inChannel => trivial
        | batch _ =>
          refine ⟨hr_se.1, hr_se.2.1, ?_⟩
          show ProcessOutcome.traceStreamBytes .stderr (s.trace ++ evs) = _
          rw [traceStreamBytes_append, herr, List.append_nil]; exact hr_se.2.2

end AtomSep
