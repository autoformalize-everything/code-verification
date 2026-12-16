/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Proofs.InteractiveEquiv
public import ProofLib.Logic.Core
import ProofLib.Process.ElfInit

/-!
# AtomSep Interactive Adequacy Bridge (`Equivalence.Proofs.AtomSepInteractive`)

- **Layer / Role**: Untrusted proof infrastructure (`Role::Proof`, zero TCB cost).
- **Purpose**: Bridges `ProofLib.Logic.Core`'s interactive channel-observer separation logic
  (`stdinInteractive`, `channelTrace`, `fullStateWorldInteractiveAt`, `stop_interactive_exit`,
  `elf_loadState_setStdinQueue_adequacy_interactive_stop_at`) directly into
  `Equivalence.ElfRefinesInteractive` and `Equivalence.ElfRefinesInteractiveBehavior` (both
  terminating and diverging runs) without modifying `Arm64/Trusted/Process/Types.lean`.
- **Key Exports**:
  - `toChannelEvent` / `ofChannelEvent` and `map_toChannelEvent_stdioChannelTrace`
  - `ExitReadyFor`: running state poised at `SVC #0` (`SYS_EXIT`/`SYS_EXIT_GROUP`) matching an
    `InteractiveModel`
  - `execAt_stop_exitReadyFor` & `reaches_stop_exitReadyFor`: 1-call proof closure at exit
  - `elfRefinesInteractive_of_execAt` & `elfRefinesInteractive_of_reaches_exit`: whole-ELF
    terminating adequacy producing `Equivalence.ElfRefinesInteractive`
  - `processRefinesDiverging_of_reaches_loop`: per-input diverging-loop adequacy establishing
    step safety, non-termination, trace soundness, and trace progress against `divPrefix chunks`
  - `elfRefinesInteractiveBehavior_of_reaches_cases`: unified whole-ELF adequacy handling both
    `.terminates m` and `.diverges chunks` cases for `Equivalence.ElfRefinesInteractiveBehavior`
-/

set_option autoImplicit false

public section

namespace Equivalence

open Arm64 Arm64.Process

/-- Convert an internal `ProofLib` standard-channel event into an `Equivalence.ChannelEvent`. -/
@[expose] public def toChannelEvent : AtomSep.StdioChannelEvent → ChannelEvent
  | .stdinByte b  => .stdinByte b
  | .stdoutByte b => .stdoutByte b
  | .stderrByte b => .stderrByte b

/-- Convert an `Equivalence.ChannelEvent` into an internal `ProofLib` standard-channel event. -/
@[expose] public def ofChannelEvent : ChannelEvent → AtomSep.StdioChannelEvent
  | .stdinByte b  => .stdinByte b
  | .stdoutByte b => .stdoutByte b
  | .stderrByte b => .stderrByte b

@[simp] public theorem toChannelEvent_ofChannelEvent (e : ChannelEvent) :
    toChannelEvent (ofChannelEvent e) = e := by
  cases e <;> rfl

@[simp] public theorem ofChannelEvent_toChannelEvent (e : AtomSep.StdioChannelEvent) :
    ofChannelEvent (toChannelEvent e) = e := by
  cases e <;> rfl

/-- `AtomSep.stdioChannelTrace` mapped through `toChannelEvent` equals `Equivalence.channelTrace`. -/
public theorem map_toChannelEvent_stdioChannelTrace (tr : List TraceEvent) :
    (AtomSep.stdioChannelTrace tr).map toChannelEvent = channelTrace tr := by
  induction tr with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | readStdinByte b =>
      change ChannelEvent.stdinByte b :: (AtomSep.stdioChannelTrace rest).map toChannelEvent =
        ChannelEvent.stdinByte b :: channelTrace rest
      rw [ih]
    | writeByte stream b =>
      cases stream with
      | stdout =>
        change ChannelEvent.stdoutByte b :: (AtomSep.stdioChannelTrace rest).map toChannelEvent =
          ChannelEvent.stdoutByte b :: channelTrace rest
        rw [ih]
      | stderr =>
        change ChannelEvent.stderrByte b :: (AtomSep.stdioChannelTrace rest).map toChannelEvent =
          ChannelEvent.stderrByte b :: channelTrace rest
        rw [ih]
      | fd _ =>
        change (AtomSep.stdioChannelTrace rest).map toChannelEvent = channelTrace rest
        exact ih
    | fileChanged _ =>
      change (AtomSep.stdioChannelTrace rest).map toChannelEvent = channelTrace rest
      exact ih

/-- Running state poised directly at an aligned executable `SVC #0` (`SYS_EXIT` or
    `SYS_EXIT_GROUP`) whose exit code, final filesystem entries, remaining unread `stdin`, and
    individual-byte visible channel trace match `m : InteractiveModel` (with `m.signal = none`). -/
@[expose] public def ExitReadyFor (m : InteractiveModel) (u : State) : Prop :=
  u.status = .Running ∧
  u.pc.toNat % 4 = 0 ∧
  u.mem.canExec u.pc 4 = true ∧
  u.mem.read32 u.pc = 0xd4000001#32 ∧
  (u.readReg64 .x8 = SYS_EXIT ∨ u.readReg64 .x8 = SYS_EXIT_GROUP) ∧
  (u.readReg64 .x0 &&& 0xff#64) = m.exitCode ∧
  m.signal = none ∧
  u.os.fs.entries = m.fsEntries ∧
  u.os.fs.unreadStdin = m.unreadStdin ∧
  channelTrace u.trace = m.channels

private theorem wrapSvcState_exited (u : State) (code : BitVec 64) :
    Arm64.wrapSvcState u (u.setStatus (.Exited code)) = u.setStatus (.Exited code) := by
  rcases u with ⟨gprs, vregs, sp, pc, pstate, mem, tpidr, fpsr, dit, excl, sve, status, os⟩
  rcases mem with ⟨cells⟩
  simp only [Arm64.wrapSvcState, CpuState.setStatus]
  congr 1
  congr 1
  funext a
  split <;> rfl

private theorem syscall_standard_exit_iff {u sRaw : State}
    (hnr : u.readReg64 .x8 = SYS_EXIT ∨ u.readReg64 .x8 = SYS_EXIT_GROUP) :
    Arm64.Syscall.standard u sRaw ↔ sRaw = u.setStatus (.Exited (u.readReg64 .x0 &&& 0xff#64)) := by
  rcases hnr with h93 | h94
  · unfold Arm64.Syscall.standard Arm64.Syscall.dispatch
    rw [h93]
    change sRaw = u.setStatus (.Exited (u.readReg64 .x0 &&& 0xff#64)) ↔ _
    exact Iff.rfl
  · unfold Arm64.Syscall.standard Arm64.Syscall.dispatch
    rw [h94]
    change sRaw = u.setStatus (.Exited (u.readReg64 .x0 &&& 0xff#64)) ↔ _
    exact Iff.rfl

/-- Any `ExitReadyFor m` state takes a `Step Program.pureMem` transition to a `.Exited m.exitCode`
    state whose terminal outcome, final filesystem, remaining `unreadStdin`, and `channelTrace`
    exactly match `m`. -/
private theorem exitReadyFor_step {m : InteractiveModel} {u : State}
    (hu : ExitReadyFor m u) :
    (∃ s', Step Program.pureMem u s') ∧
    (∀ s', Step Program.pureMem u s' →
      ∃ out, ProcessTerminatedOutcome s' out ∧
        out.exitCode = m.exitCode ∧
        out.signal = m.signal ∧
        out.fs.entries = m.fsEntries ∧
        s'.os.fs.unreadStdin = m.unreadStdin ∧
        channelTrace s'.trace = m.channels) := by
  obtain ⟨hrun, halign, hexec, hword, hnr, hx0, hsig, hfs, hunread, hch⟩ := hu
  have hfetch : Program.pureMem.fetchMem u.mem u.pc = some (.system false 0#16) := by
    unfold CpuProgram.fetchMem
    simp only [halign, hexec, hword]
    decide
  have hstepEx : Step Program.pureMem u (u.setStatus (.Exited m.exitCode)) := by
    refine Step.exec_svc hrun hfetch ⟨u.setStatus (.Exited m.exitCode), u.sve, ?_, rfl, ?_⟩
    · change Arm64.Syscall.standard u (u.setStatus (.Exited m.exitCode))
      rw [syscall_standard_exit_iff hnr, hx0]
    · rw [wrapSvcState_exited]; rfl
  refine ⟨⟨_, hstepEx⟩, fun s' hstep => ?_⟩
  cases hstep with
  | exec _ hfetch' hnot =>
    rw [hfetch] at hfetch'; cases hfetch'; exact False.elim (hnot rfl)
  | halt_unmapped _ hfetch' =>
    rw [hfetch] at hfetch'; nomatch hfetch'
  | exec_svc _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hstd, _hvl, hs'⟩
    change Arm64.Syscall.standard u sRaw at hstd
    rw [syscall_standard_exit_iff hnr, hx0] at hstd
    subst hstd
    rw [wrapSvcState_exited] at hs'
    subst hs'
    refine ⟨ProcessOutcome.ofOsState m.exitCode u.os, Or.inl ⟨m.exitCode, rfl, rfl⟩,
      rfl, hsig.symm, hfs, hunread, hch⟩

/-- Close an `AtomSep.ExecAt` goal at an aligned `SVC #0` exit instruction in interactive mode
    directly into `ExitReadyFor m`. -/
public theorem execAt_stop_exitReadyFor {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {m : InteractiveModel} {rb : AtomSep.MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {evs : List AtomSep.StdioChannelEvent} {dq : AtomSep.Dfrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hcode : (rb.x0 &&& 0xff#64) = m.exitCode)
    (hsig : m.signal = none)
    (hfs : entries = m.fsEntries)
    (hunread : avail ++ queue.flatten = m.unreadStdin)
    (hch : evs.map toChannelEvent = m.channels) :
    (AtomSep.stopAllowed (ExitReadyFor m) ∗
      AtomSep.regsOwn rb ∗ AtomSep.codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗
      AtomSep.stdinInteractive pos avail queue kIn kOut kErr closed ∗
      AtomSep.channelTrace evs ∗ AtomSep.fsEntries dq entries) ⊢
      AtomSep.ExecAt onExit pc := by
  refine AtomSep.ExecAt.stop_interactive_exit fun u hrun hpc hrb hexec hword huUnread huCh huFs => ?_
  have hx8 : u.readReg64 .x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0 : u.readReg64 .x0 = rb.x0 := by rw [← hrb]; rfl
  refine ⟨hrun, hpc ▸ halign, hpc ▸ hexec, hpc ▸ hword, hx8 ▸ hnr, hx0 ▸ hcode, hsig,
    huFs.trans hfs, huUnread.trans hunread, ?_⟩
  rw [← map_toChannelEvent_stdioChannelTrace, huCh, hch]

/-- Close an `AtomSep.Reaches` goal at an aligned `SVC #0` exit instruction in interactive mode
    directly into `ExitReadyFor m`. -/
public theorem reaches_stop_exitReadyFor {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {m : InteractiveModel} {rb : AtomSep.MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {evs : List AtomSep.StdioChannelEvent} {dq : AtomSep.Dfrac} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → AtomSep.SepProp)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hcode : (rb.x0 &&& 0xff#64) = m.exitCode)
    (hsig : m.signal = none)
    (hfs : entries = m.fsEntries)
    (hunread : avail ++ queue.flatten = m.unreadStdin)
    (hch : evs.map toChannelEvent = m.channels) :
    AtomSep.Reaches onExit pc
      (AtomSep.stopAllowed (ExitReadyFor m) ∗
        AtomSep.regsOwn rb ∗ AtomSep.codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗
        AtomSep.stdinInteractive pos avail queue kIn kOut kErr closed ∗
        AtomSep.channelTrace evs ∗ AtomSep.fsEntries dq entries) post :=
  AtomSep.Reaches.of_execAt post
    (execAt_stop_exitReadyFor halign hnr hcode hsig hfs hunread hch)

/-- Whole-ELF AtomSep interactive adequacy: if `elf` parses to `img` and, for every
    `(inputs, stdinChunks)` satisfying `pre`, loads cleanly and satisfies the interactive
    `ExecAt (fun _ => False) img.entry` judgment stopping at `ExitReadyFor (model inputs stdinChunks)`,
    then `ElfRefinesInteractive elf pre model Program.pureMem` holds. -/
public theorem elfRefinesInteractive_of_execAt
    {elf : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {model : ProcessInputs → List (List (BitVec 8)) → InteractiveModel}
    {img : ElfImage} (g : AtomSep.VaGranularity := .gib64)
    (hparse : ElfImage.parse elf = .ok img)
    (hrun : ∀ inputs stdinChunks, pre inputs stdinChunks →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0, img.loadState { inputs with stdin := stdinChunks.headD [] } = .ok s0 ∧
        let s0' : State :=
          { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
        (AtomSep.fullStateWorldInteractiveAt g s0' ∗
          AtomSep.stopAllowed (ExitReadyFor (model inputs stdinChunks))) ⊢
          AtomSep.ExecAt (fun _ => False) img.entry) :
    ElfRefinesInteractive elf pre model Program.pureMem := by
  refine ⟨img, hparse, fun inputs stdinChunks hpre => ?_⟩
  obtain ⟨htop, hrlim, s0, hload, hexec⟩ := hrun inputs stdinChunks hpre
  let s0' : State :=
    { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
  have hloadI : loadStateQueued img inputs stdinChunks = .ok s0' := by
    unfold loadStateQueued
    rw [hload]
  have hadeq := AtomSep.elf_loadState_setStdinQueue_adequacy_interactive_stop_at g
    (inputs := { inputs with stdin := stdinChunks.headD [] })
    (queue := stdinChunks.drop 1)
    (onStop := ExitReadyFor (model inputs stdinChunks))
    (P := fun sf out =>
      out.exitCode = (model inputs stdinChunks).exitCode ∧
      out.signal = (model inputs stdinChunks).signal ∧
      out.fs.entries = (model inputs stdinChunks).fsEntries ∧
      sf.os.fs.unreadStdin = (model inputs stdinChunks).unreadStdin ∧
      channelTrace sf.trace = (model inputs stdinChunks).channels)
    htop hrlim hload hexec (fun _ _ hu => exitReadyFor_step hu)
  exact ⟨s0', hloadI, hadeq.1, hadeq.2⟩

/-- `Reaches`-flavored wrapper around `elfRefinesInteractive_of_execAt` for proofs written as
    `Reaches (fun _ => False) img.entry (...) (fun _ => ⌜False⌝)`. -/
public theorem elfRefinesInteractive_of_reaches_exit
    {elf : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {model : ProcessInputs → List (List (BitVec 8)) → InteractiveModel}
    {img : ElfImage} (g : AtomSep.VaGranularity := .gib64)
    (hparse : ElfImage.parse elf = .ok img)
    (hrun : ∀ inputs stdinChunks, pre inputs stdinChunks →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0, img.loadState { inputs with stdin := stdinChunks.headD [] } = .ok s0 ∧
        let s0' : State :=
          { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
        AtomSep.Reaches (fun _ => False) img.entry
          (AtomSep.fullStateWorldInteractiveAt g s0' ∗
            AtomSep.stopAllowed (ExitReadyFor (model inputs stdinChunks)))
          (fun _ => ⌜False⌝)) :
    ElfRefinesInteractive elf pre model Program.pureMem := by
  refine elfRefinesInteractive_of_execAt g hparse fun inputs stdinChunks hpre => ?_
  obtain ⟨htop, hrlim, s0, hload, hreaches⟩ := hrun inputs stdinChunks hpre
  refine ⟨htop, hrlim, s0, hload, ?_⟩
  exact AtomSep.Reaches.to_execAt hreaches (fun _ => AtomSep.pure_elim False.elim)

/-! ## Diverging-Loop Adequacy & Unified `InteractiveBehavior` Bridge -/

private theorem map_toChannelEvent_map_ofChannelEvent (evs : List ChannelEvent) :
    (evs.map ofChannelEvent).map toChannelEvent = evs := by
  rw [List.map_map]
  simp [Function.comp_def, toChannelEvent_ofChannelEvent]

private theorem eq_map_ofChannelEvent_of_map_toChannelEvent
    {evs : List AtomSep.StdioChannelEvent} {target : List ChannelEvent}
    (h : evs.map toChannelEvent = target) :
    evs = target.map ofChannelEvent := by
  rw [← h, List.map_map]
  simp [Function.comp_def, ofChannelEvent_toChannelEvent]

private theorem stepReaches_mono_aux {prog : Program} {P Q : State → Prop}
    (hPQ : ∀ u, P u → Q u) {s : State} (h : StepReaches prog P s) :
    StepReaches prog Q s := by
  induction h with
  | here hp => exact StepReaches.here (hPQ _ hp)
  | step hrun hprog _ ih => exact StepReaches.step hrun hprog ih

/-- Per-input AtomSep **demonic** diverging-loop adequacy (`StepReaches`-returning) for
    interactive channel-observer proofs. -/
public theorem reaches_loop_to_processRefinesDiverging
    {img : ElfImage} {inputs : ProcessInputs} {stdinChunks : List (List (BitVec 8))} {s0 : State}
    (g : AtomSep.VaGranularity := .gib64)
    {chunks : Nat → List ChannelEvent}
    {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → AtomSep.SepProp}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState { inputs with stdin := stdinChunks.headD [] } = .ok s0)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry :
      let s0' : State :=
        { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
      AtomSep.Reaches (fun _ => False) img.entry
        (AtomSep.fullStateWorldInteractiveAt g s0')
        (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, AtomSep.Reaches (fun _ => False) pc_hdr (Inv r)
      (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, AtomSep.Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hInvTrace : ∀ r, Inv r ⊢ ∃ₛ evs, ⌜evs.map toChannelEvent = divPrefix chunks r⌝ ∗
      AtomSep.channelTrace evs) :
    let s0' : State :=
      { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
    ProcessPartialRunsTo Program.pureMem s0' (fun _ => True) ∧
    (∀ sf, Steps Program.pureMem s0' sf → sf.status = .Running) ∧
    (∀ s, Steps Program.pureMem s0' s → ∃ n, channelTrace s.trace <+: divPrefix chunks n) ∧
    (∀ n, StepReaches Program.pureMem (fun s => divPrefix chunks n <+: channelTrace s.trace) s0') := by
  have hInvTrace' : ∀ r, Inv r ⊢ AtomSep.channelTrace ((divPrefix chunks r).map ofChannelEvent) := by
    intro r
    refine AtomSep.Entails.trans (hInvTrace r) (AtomSep.sepExists_elim fun evs => ?_)
    refine AtomSep.pure_sepConj_elim_left fun heq => ?_
    rw [eq_map_ofChannelEvent_of_map_toChannelEvent heq]
    exact AtomSep.Entails.rfl
  obtain ⟨hpart, hrun, hsound, hdem⟩ :=
    AtomSep.elf_loadState_setStdinQueue_adequacy_interactive_diverge_demonic_at g
      (inputs := { inputs with stdin := stdinChunks.headD [] })
      (queue := stdinChunks.drop 1)
      (evsAt := fun r => (divPrefix chunks r).map ofChannelEvent)
      htop hrlim hload hne hEntry hMid hBack hInvTrace'
  refine ⟨hpart, hrun, ?_, ?_⟩
  · intro s hsteps
    obtain ⟨n, u, hrest, hchU⟩ := hsound s hsteps
    refine ⟨n, ?_⟩
    have hchEq : channelTrace u.trace = divPrefix chunks n := by
      rw [← map_toChannelEvent_stdioChannelTrace, hchU, map_toChannelEvent_map_ofChannelEvent]
    rw [← hchEq]
    exact steps_channelTrace_prefix hrest
  · intro n
    refine stepReaches_mono_aux (fun u hchU => ?_) (hdem n)
    have hchEq : channelTrace u.trace = divPrefix chunks n := by
      rw [← map_toChannelEvent_stdioChannelTrace, hchU, map_toChannelEvent_map_ofChannelEvent]
    rw [hchEq]
    exact List.prefix_refl _

/-- Shifted-index demonic diverging-loop adequacy: when entry enters header `pc_hdr` at
    iteration index `r0` (`Inv r0`) with `channelTrace = divPrefix chunks r` for `r ≥ r0`,
    still achieves demonic `StepReaches` to `divPrefix chunks n` for every `n : Nat`. -/
public theorem reaches_loop_to_processRefinesDiverging_shifted
    {img : ElfImage} {inputs : ProcessInputs} {stdinChunks : List (List (BitVec 8))} {s0 : State}
    (g : AtomSep.VaGranularity := .gib64)
    {chunks : Nat → List ChannelEvent}
    {r0 : Nat} {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → AtomSep.SepProp}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState { inputs with stdin := stdinChunks.headD [] } = .ok s0)
    (hne : ∀ r, r0 ≤ r → pc_mid r ≠ pc_hdr)
    (hEntry :
      let s0' : State :=
        { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
      AtomSep.Reaches (fun _ => False) img.entry
        (AtomSep.fullStateWorldInteractiveAt g s0')
        (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv r0))
    (hMid : ∀ r, r0 ≤ r → AtomSep.Reaches (fun _ => False) pc_hdr (Inv r)
      (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, r0 ≤ r → AtomSep.Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hInvTrace : ∀ r, r0 ≤ r → Inv r ⊢ ∃ₛ evs, ⌜evs.map toChannelEvent = divPrefix chunks r⌝ ∗
      AtomSep.channelTrace evs) :
    let s0' : State :=
      { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
    ProcessPartialRunsTo Program.pureMem s0' (fun _ => True) ∧
    (∀ sf, Steps Program.pureMem s0' sf → sf.status = .Running) ∧
    (∀ s, Steps Program.pureMem s0' s → ∃ n, channelTrace s.trace <+: divPrefix chunks n) ∧
    (∀ n, StepReaches Program.pureMem (fun s => divPrefix chunks n <+: channelTrace s.trace) s0') := by
  have hInvTrace' : ∀ r, r0 ≤ r → Inv r ⊢ AtomSep.channelTrace ((divPrefix chunks r).map ofChannelEvent) := by
    intro r hr
    refine AtomSep.Entails.trans (hInvTrace r hr) (AtomSep.sepExists_elim fun evs => ?_)
    refine AtomSep.pure_sepConj_elim_left fun heq => ?_
    rw [eq_map_ofChannelEvent_of_map_toChannelEvent heq]
    exact AtomSep.Entails.rfl
  obtain ⟨hpart, hrun, hsound, hdem⟩ :=
    AtomSep.elf_loadState_setStdinQueue_adequacy_interactive_diverge_demonic_at_shifted g
      (inputs := { inputs with stdin := stdinChunks.headD [] })
      (queue := stdinChunks.drop 1)
      (evsAt := fun r => (divPrefix chunks r).map ofChannelEvent)
      htop hrlim hload hne hEntry hMid hBack hInvTrace'
  refine ⟨hpart, hrun, ?_, ?_⟩
  · intro s hsteps
    obtain ⟨n, u, hrest, hchU⟩ := hsound s hsteps
    refine ⟨r0 + n, ?_⟩
    have hchEq : channelTrace u.trace = divPrefix chunks (r0 + n) := by
      rw [← map_toChannelEvent_stdioChannelTrace, hchU, map_toChannelEvent_map_ofChannelEvent]
    rw [← hchEq]
    exact steps_channelTrace_prefix hrest
  · intro n
    refine stepReaches_mono_aux (fun u hchU => ?_) (hdem n)
    have hchEq : channelTrace u.trace = divPrefix chunks (r0 + n) := by
      rw [← map_toChannelEvent_stdioChannelTrace, hchU, map_toChannelEvent_map_ofChannelEvent]
    rw [hchEq]
    exact divPrefix_mono chunks (Nat.le_add_left n r0)

/-- Per-input AtomSep diverging-loop adequacy for interactive channel-observer proofs
    (existential progress corollary of `reaches_loop_to_processRefinesDiverging`). -/
public theorem processRefinesDiverging_of_reaches_loop
    {img : ElfImage} {inputs : ProcessInputs} {stdinChunks : List (List (BitVec 8))} {s0 : State}
    (g : AtomSep.VaGranularity := .gib64)
    {chunks : Nat → List ChannelEvent}
    {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → AtomSep.SepProp}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState { inputs with stdin := stdinChunks.headD [] } = .ok s0)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry :
      let s0' : State :=
        { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
      AtomSep.Reaches (fun _ => False) img.entry
        (AtomSep.fullStateWorldInteractiveAt g s0')
        (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, AtomSep.Reaches (fun _ => False) pc_hdr (Inv r)
      (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, AtomSep.Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hInvTrace : ∀ r, Inv r ⊢ ∃ₛ evs, ⌜evs.map toChannelEvent = divPrefix chunks r⌝ ∗
      AtomSep.channelTrace evs) :
    let s0' : State :=
      { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
    ProcessPartialRunsTo Program.pureMem s0' (fun _ => True) ∧
    (∀ sf, Steps Program.pureMem s0' sf → sf.status = .Running) ∧
    (∀ s, Steps Program.pureMem s0' s → ∃ n, channelTrace s.trace <+: divPrefix chunks n) ∧
    (∀ n, ∃ s, Steps Program.pureMem s0' s ∧ divPrefix chunks n <+: channelTrace s.trace) := by
  obtain ⟨hpart, hrun, hsound, hdem⟩ :=
    reaches_loop_to_processRefinesDiverging g htop hrlim hload hne hEntry hMid hBack hInvTrace
  refine ⟨hpart, hrun, hsound, fun n => ?_⟩
  have aux : ∀ {s : State},
      StepReaches Program.pureMem (fun u => divPrefix chunks n <+: channelTrace u.trace) s →
      ∃ u, Steps Program.pureMem s u ∧ divPrefix chunks n <+: channelTrace u.trace := by
    intro s hr
    induction hr with
    | here hp => exact ⟨_, Steps.refl _, hp⟩
    | step _ hprog _ ih =>
      obtain ⟨s', hstep⟩ := hprog
      obtain ⟨u, hrest, hp⟩ := ih s' hstep
      exact ⟨u, Steps.step hstep hrest, hp⟩
  exact aux (hdem n)

/-- Unified whole-ELF AtomSep interactive adequacy supporting both terminating (`.terminates m`)
    and diverging (`.diverges chunks`) inputs against a shared `InteractiveBehavior`. -/
public theorem elfRefinesInteractiveBehavior_of_reaches_cases
    {elf : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {beh : ProcessInputs → List (List (BitVec 8)) → InteractiveBehavior}
    {img : ElfImage} (g : AtomSep.VaGranularity := .gib64)
    (hparse : ElfImage.parse elf = .ok img)
    (hrun : ∀ inputs stdinChunks, pre inputs stdinChunks →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0, img.loadState { inputs with stdin := stdinChunks.headD [] } = .ok s0 ∧
        let s0' : State :=
          { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
        match beh inputs stdinChunks with
        | .terminates m =>
          AtomSep.Reaches (fun _ => False) img.entry
            (AtomSep.fullStateWorldInteractiveAt g s0' ∗
              AtomSep.stopAllowed (ExitReadyFor m))
            (fun _ => ⌜False⌝)
        | .diverges chunks =>
          ∃ (pc_hdr : BitVec 64) (pc_mid : Nat → BitVec 64)
            (Inv Mid : Nat → AtomSep.SepProp),
            (∀ r, pc_mid r ≠ pc_hdr) ∧
            AtomSep.Reaches (fun _ => False) img.entry
              (AtomSep.fullStateWorldInteractiveAt g s0')
              (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0) ∧
            (∀ r, AtomSep.Reaches (fun _ => False) pc_hdr (Inv r)
              (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r)) ∧
            (∀ r, AtomSep.Reaches (fun _ => False) (pc_mid r) (Mid r)
              (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1))) ∧
            (∀ r, Inv r ⊢ ∃ₛ evs, ⌜evs.map toChannelEvent = divPrefix chunks r⌝ ∗
              AtomSep.channelTrace evs)) :
    ElfRefinesInteractiveBehavior elf pre beh Program.pureMem := by
  refine ⟨img, hparse, fun inputs stdinChunks hpre => ?_⟩
  obtain ⟨htop, hrlim, s0, hload, hcase⟩ := hrun inputs stdinChunks hpre
  let s0' : State :=
    { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
  have hloadI : loadStateQueued img inputs stdinChunks = .ok s0' := by
    unfold loadStateQueued
    rw [hload]
  refine ⟨s0', hloadI, ?_⟩
  cases hbeh : beh inputs stdinChunks with
  | terminates m =>
    rw [hbeh] at hcase
    have hexec : (AtomSep.fullStateWorldInteractiveAt g s0' ∗
        AtomSep.stopAllowed (ExitReadyFor m)) ⊢ AtomSep.ExecAt (fun _ => False) img.entry :=
      AtomSep.Reaches.to_execAt hcase (fun _ => AtomSep.pure_elim False.elim)
    have hadeq := AtomSep.elf_loadState_setStdinQueue_adequacy_interactive_stop_at g
      (inputs := { inputs with stdin := stdinChunks.headD [] })
      (queue := stdinChunks.drop 1)
      (onStop := ExitReadyFor m)
      (P := fun sf out =>
        out.exitCode = m.exitCode ∧
        out.signal = m.signal ∧
        out.fs.entries = m.fsEntries ∧
        sf.os.fs.unreadStdin = m.unreadStdin ∧
        channelTrace sf.trace = m.channels)
      htop hrlim hload hexec (fun _ _ hu => exitReadyFor_step hu)
    exact ⟨processRunsTo_to_partial hadeq.1, fun _ => ⟨hadeq.1, hadeq.2⟩⟩
  | diverges chunks =>
    rw [hbeh] at hcase
    obtain ⟨pc_hdr, pc_mid, Inv, Mid, hne, hEntry, hMid, hBack, hInvTrace⟩ := hcase
    obtain ⟨hpart, hdiv, hsound, hprog⟩ :=
      processRefinesDiverging_of_reaches_loop g htop hrlim hload hne hEntry hMid hBack hInvTrace
    exact ⟨hpart, fun _ => ⟨hdiv, hsound, hprog⟩⟩

/-- Unified whole-ELF AtomSep interactive adequacy under `oom := fun _ _ _ => True`: each
    `(inputs, stdinChunks)` satisfying `pre` may either satisfy the zero-OOM `.terminates m` /
    `.diverges chunks` derivation or cleanly reach `.OutOfMemory` while remaining fault-free. -/
public theorem elfRefinesInteractiveBehavior_oomTrue_of_reaches_cases
    {elf : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {beh : ProcessInputs → List (List (BitVec 8)) → InteractiveBehavior}
    {img : ElfImage} (g : AtomSep.VaGranularity := .gib64)
    (hparse : ElfImage.parse elf = .ok img)
    (hrun : ∀ inputs stdinChunks, pre inputs stdinChunks →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0, img.loadState { inputs with stdin := stdinChunks.headD [] } = .ok s0 ∧
        let s0' : State :=
          { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
        (ProcessPartialRunsTo Program.pureMem s0' (fun _ => True) (fun _ => True) ∧
          ∃ s, Steps Program.pureMem s0' s ∧ s.status = .OutOfMemory) ∨
        match beh inputs stdinChunks with
        | .terminates m =>
          AtomSep.Reaches (fun _ => False) img.entry
            (AtomSep.fullStateWorldInteractiveAt g s0' ∗
              AtomSep.stopAllowed (ExitReadyFor m))
            (fun _ => ⌜False⌝)
        | .diverges chunks =>
          ∃ (pc_hdr : BitVec 64) (pc_mid : Nat → BitVec 64)
            (Inv Mid : Nat → AtomSep.SepProp),
            (∀ r, pc_mid r ≠ pc_hdr) ∧
            AtomSep.Reaches (fun _ => False) img.entry
              (AtomSep.fullStateWorldInteractiveAt g s0')
              (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0) ∧
            (∀ r, AtomSep.Reaches (fun _ => False) pc_hdr (Inv r)
              (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r)) ∧
            (∀ r, AtomSep.Reaches (fun _ => False) (pc_mid r) (Mid r)
              (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1))) ∧
            (∀ r, Inv r ⊢ ∃ₛ evs, ⌜evs.map toChannelEvent = divPrefix chunks r⌝ ∗
              AtomSep.channelTrace evs)) :
    ElfRefinesInteractiveBehavior elf pre beh Program.pureMem (fun _ _ _ => True) := by
  refine ⟨img, hparse, fun inputs stdinChunks hpre => ?_⟩
  obtain ⟨htop, hrlim, s0, hload, hcase⟩ := hrun inputs stdinChunks hpre
  let s0' : State :=
    { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
  have hloadI : loadStateQueued img inputs stdinChunks = .ok s0' := by
    unfold loadStateQueued
    rw [hload]
  refine ⟨s0', hloadI, ?_⟩
  rcases hcase with ⟨hpart, sOom, hstepsOom, hstOom⟩ | hnoOom
  · exact ⟨hpart, fun hno => False.elim (hno sOom hstepsOom hstOom)⟩
  · cases hbeh : beh inputs stdinChunks with
    | terminates m =>
      rw [hbeh] at hnoOom
      have hexec : (AtomSep.fullStateWorldInteractiveAt g s0' ∗
          AtomSep.stopAllowed (ExitReadyFor m)) ⊢ AtomSep.ExecAt (fun _ => False) img.entry :=
        AtomSep.Reaches.to_execAt hnoOom (fun _ => AtomSep.pure_elim False.elim)
      have hadeq := AtomSep.elf_loadState_setStdinQueue_adequacy_interactive_stop_at g
        (inputs := { inputs with stdin := stdinChunks.headD [] })
        (queue := stdinChunks.drop 1)
        (onStop := ExitReadyFor m)
        (P := fun sf out =>
          out.exitCode = m.exitCode ∧
          out.signal = m.signal ∧
          out.fs.entries = m.fsEntries ∧
          sf.os.fs.unreadStdin = m.unreadStdin ∧
          channelTrace sf.trace = m.channels)
        htop hrlim hload hexec (fun _ _ hu => exitReadyFor_step hu)
      exact ⟨processPartialRunsTo_mono_oom (fun _ hf => False.elim hf)
          (processRunsTo_to_partial hadeq.1),
        fun _ => ⟨hadeq.1, hadeq.2⟩⟩
    | diverges chunks =>
      rw [hbeh] at hnoOom
      obtain ⟨pc_hdr, pc_mid, Inv, Mid, hne, hEntry, hMid, hBack, hInvTrace⟩ := hnoOom
      obtain ⟨hpart, hdiv, hsound, hprog⟩ :=
        processRefinesDiverging_of_reaches_loop g htop hrlim hload hne hEntry hMid hBack hInvTrace
      exact ⟨processPartialRunsTo_mono_oom (fun _ hf => False.elim hf) hpart,
        fun _ => ⟨hdiv, hsound, hprog⟩⟩

/-! ## Demonic Diverging Adequacy, Physical-Memory Shift, & `ElfInteractiveRefines` Lifting -/

/-- Single-binary interactive refinement strengthening `.diverges chunks` with **demonic**
    progress (`StepReaches`), ensuring every infinite run visits every `divPrefix chunks n`. -/
@[expose] public def ElfRefinesInteractiveBehaviorDemonic
    (elf : List (BitVec 8))
    (pre : ProcessInputs → List (List (BitVec 8)) → Prop)
    (beh : ProcessInputs → List (List (BitVec 8)) → InteractiveBehavior)
    (prog : Program := Program.pureMem)
    (oom : ProcessInputs → List (List (BitVec 8)) → State → Prop := fun _ _ _ => False) : Prop :=
  ∃ img,
    ElfImage.parse elf = .ok img ∧
    ∀ inputs stdinChunks, pre inputs stdinChunks →
      ∃ s0,
        loadStateQueued img inputs stdinChunks = .ok s0 ∧
        ProcessPartialRunsTo prog s0 (fun _ => True) (oom inputs stdinChunks) ∧
        ((∀ s, Steps prog s0 s → s.status ≠ .OutOfMemory) →
          match beh inputs stdinChunks with
          | .terminates m =>
            ProcessRunsTo prog s0 (fun _ => True) ∧
            ∀ sf out,
              Steps prog s0 sf → ProcessTerminatedOutcome sf out →
              out.exitCode = m.exitCode ∧
              out.signal = m.signal ∧
              out.fs.entries = m.fsEntries ∧
              sf.os.fs.unreadStdin = m.unreadStdin ∧
              channelTrace sf.trace = m.channels
          | .diverges chunks =>
            (∀ sf, Steps prog s0 sf → sf.status = .Running) ∧
            (∀ s, Steps prog s0 s → ∃ n, channelTrace s.trace <+: divPrefix chunks n) ∧
            (∀ n, StepReaches prog (fun s => divPrefix chunks n <+: channelTrace s.trace) s0))

/-- Unified whole-ELF AtomSep **demonic** interactive adequacy supporting both terminating
    (`.terminates m`) and diverging (`.diverges chunks`) inputs against a shared
    `InteractiveBehavior` (returning `ElfRefinesInteractiveBehaviorDemonic`). -/
public theorem elfRefinesInteractiveBehaviorDemonic_of_reaches_cases
    {elf : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {beh : ProcessInputs → List (List (BitVec 8)) → InteractiveBehavior}
    {img : ElfImage} (g : AtomSep.VaGranularity := .gib64)
    (hparse : ElfImage.parse elf = .ok img)
    (hrun : ∀ inputs stdinChunks, pre inputs stdinChunks →
      inputs.init.stackTop.toNat ≤ USER_VA_LIMIT ∧
      inputs.init.rlimits = {} ∧
      ∃ s0, img.loadState { inputs with stdin := stdinChunks.headD [] } = .ok s0 ∧
        let s0' : State :=
          { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
        match beh inputs stdinChunks with
        | .terminates m =>
          AtomSep.Reaches (fun _ => False) img.entry
            (AtomSep.fullStateWorldInteractiveAt g s0' ∗
              AtomSep.stopAllowed (ExitReadyFor m))
            (fun _ => ⌜False⌝)
        | .diverges chunks =>
          ∃ (pc_hdr : BitVec 64) (pc_mid : Nat → BitVec 64)
            (Inv Mid : Nat → AtomSep.SepProp),
            (∀ r, pc_mid r ≠ pc_hdr) ∧
            AtomSep.Reaches (fun _ => False) img.entry
              (AtomSep.fullStateWorldInteractiveAt g s0')
              (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0) ∧
            (∀ r, AtomSep.Reaches (fun _ => False) pc_hdr (Inv r)
              (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r)) ∧
            (∀ r, AtomSep.Reaches (fun _ => False) (pc_mid r) (Mid r)
              (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1))) ∧
            (∀ r, Inv r ⊢ ∃ₛ evs, ⌜evs.map toChannelEvent = divPrefix chunks r⌝ ∗
              AtomSep.channelTrace evs)) :
    ElfRefinesInteractiveBehaviorDemonic elf pre beh Program.pureMem := by
  refine ⟨img, hparse, fun inputs stdinChunks hpre => ?_⟩
  obtain ⟨htop, hrlim, s0, hload, hcase⟩ := hrun inputs stdinChunks hpre
  let s0' : State :=
    { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }
  have hloadI : loadStateQueued img inputs stdinChunks = .ok s0' := by
    unfold loadStateQueued
    rw [hload]
  refine ⟨s0', hloadI, ?_⟩
  cases hbeh : beh inputs stdinChunks with
  | terminates m =>
    rw [hbeh] at hcase
    have hexec : (AtomSep.fullStateWorldInteractiveAt g s0' ∗
        AtomSep.stopAllowed (ExitReadyFor m)) ⊢ AtomSep.ExecAt (fun _ => False) img.entry :=
      AtomSep.Reaches.to_execAt hcase (fun _ => AtomSep.pure_elim False.elim)
    have hadeq := AtomSep.elf_loadState_setStdinQueue_adequacy_interactive_stop_at g
      (inputs := { inputs with stdin := stdinChunks.headD [] })
      (queue := stdinChunks.drop 1)
      (onStop := ExitReadyFor m)
      (P := fun sf out =>
        out.exitCode = m.exitCode ∧
        out.signal = m.signal ∧
        out.fs.entries = m.fsEntries ∧
        sf.os.fs.unreadStdin = m.unreadStdin ∧
        channelTrace sf.trace = m.channels)
      htop hrlim hload hexec (fun _ _ hu => exitReadyFor_step hu)
    exact ⟨processRunsTo_to_partial hadeq.1, fun _ => ⟨hadeq.1, hadeq.2⟩⟩
  | diverges chunks =>
    rw [hbeh] at hcase
    obtain ⟨pc_hdr, pc_mid, Inv, Mid, hne, hEntry, hMid, hBack, hInvTrace⟩ := hcase
    obtain ⟨hpart, hdiv, hsound, hdem⟩ :=
      reaches_loop_to_processRefinesDiverging g htop hrlim hload hne hEntry hMid hBack hInvTrace
    exact ⟨hpart, fun _ => ⟨hdiv, hsound, hdem⟩⟩

/-- Demonic `StepReaches` implies existential reachability along some finite path. -/
public theorem stepReaches_to_exists {prog : Program} {P : State → Prop} {s0 : State}
    (h : StepReaches prog P s0) : ∃ s, Steps prog s0 s ∧ P s := by
  induction h with
  | here hp => exact ⟨_, Steps.refl _, hp⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨sf, hrest, hp⟩ := ih s' hstep
    exact ⟨sf, Steps.step hstep hrest, hp⟩

/-- Demonic `StepReaches` guarantees every infinite run from `s0` hits `P` in finitely many steps. -/
public theorem stepReaches_on_run {prog : Program} {P : State → Prop} {s0 : State}
    (h : StepReaches prog P s0) :
    ∀ run : Nat → State, run 0 = s0 → (∀ k, Step prog (run k) (run (k + 1))) →
      ∃ k, P (run k) := by
  induction h with
  | here hp =>
    intro run h0 _
    exact ⟨0, h0 ▸ hp⟩
  | step _ _ _ ih =>
    intro run h0 hstep
    have h1 : Step prog _ (run 1) := h0 ▸ hstep 0
    obtain ⟨k, hk⟩ := ih (run 1) h1 (fun j => run (j + 1)) rfl (fun j => hstep (j + 1))
    exact ⟨k + 1, hk⟩

/-- Forget demonic diverging progress back to `ElfRefinesInteractiveBehavior`. -/
public theorem elfRefinesInteractiveBehavior_of_demonic
    {elf : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {beh : ProcessInputs → List (List (BitVec 8)) → InteractiveBehavior}
    {prog : Program}
    {oom : ProcessInputs → List (List (BitVec 8)) → State → Prop}
    (h : ElfRefinesInteractiveBehaviorDemonic elf pre beh prog oom) :
    ElfRefinesInteractiveBehavior elf pre beh prog oom := by
  rcases h with ⟨img, hparse, hrun⟩
  refine ⟨img, hparse, fun inputs chunks hpre => ?_⟩
  obtain ⟨s0, hload, hpart, hbody⟩ := hrun inputs chunks hpre
  refine ⟨s0, hload, hpart, fun hno => ?_⟩
  have hb := hbody hno
  cases hcase : beh inputs chunks with
  | terminates m => rw [hcase] at hb; exact hb
  | diverges chunks =>
    rw [hcase] at hb
    exact ⟨hb.1, hb.2.1, fun n => stepReaches_to_exists (hb.2.2 n)⟩

/-- Embed terminating-only `ElfRefinesInteractive` into `ElfRefinesInteractiveBehaviorDemonic`. -/
public theorem elfRefinesInteractiveBehaviorDemonic_of_refines
    {elf : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {model : ProcessInputs → List (List (BitVec 8)) → InteractiveModel}
    {prog : Program}
    (h : ElfRefinesInteractive elf pre model prog) :
    ElfRefinesInteractiveBehaviorDemonic elf pre (fun i c => .terminates (model i c)) prog := by
  rcases h with ⟨img, hparse, hrun⟩
  refine ⟨img, hparse, fun inputs chunks hpre => ?_⟩
  obtain ⟨s0, hload, hsafe, hout⟩ := hrun inputs chunks hpre
  exact ⟨s0, hload, processRunsTo_to_partial hsafe, fun _ => ⟨hsafe, hout⟩⟩

/-- On a single `stdin` chunk `[inputs.stdin]`, `loadStateQueued` equals `ElfImage.loadState`. -/
public theorem loadStateQueued_singleton (img : ElfImage) (inputs : ProcessInputs) :
    loadStateQueued img inputs [inputs.stdin] = img.loadState inputs := by
  unfold loadStateQueued
  change (match img.loadState inputs with
    | .error e => .error e
    | .ok s0 => .ok { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := [] } }) =
    img.loadState inputs
  cases hload : img.loadState inputs with
  | error e => rfl
  | ok s0 =>
    have hfs : s0.fs = AsmCore.Process.initFsState inputs :=
      (AtomSep.elf_loadState_props hload).2.2.1
    have hq : s0.os.fs.stdinQueue = [] := by
      change s0.fs.stdinQueue = []; rw [hfs]; rfl
    have hfsEq : { s0.os.fs with stdinQueue := [] } = s0.os.fs := by
      rcases h : s0.os.fs with ⟨_, _, sq, _, _, _, _, _, _⟩
      rw [h] at hq
      simp only at hq
      subst hq
      rfl
    dsimp only
    congr 1
    rw [hfsEq]
    cases s0 with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ os => cases os; rfl

private theorem steps_trans_aux {prog : Program} {s1 s2 s3 : State}
    (h12 : Steps prog s1 s2) (h23 : Steps prog s2 s3) : Steps prog s1 s3 := by
  induction h12 with
  | refl _ => exact h23
  | step h _ ih => exact Steps.step h (ih h23)

private theorem steps_to_stepsTrace_aux {prog : Program} {s1 s2 : State}
    (h : Steps prog s1 s2) : ∃ tr, StepsTrace prog s1 s2 tr := by
  induction h with
  | refl _ => exact ⟨[], StepsTrace.refl _⟩
  | step h1 _ ih =>
    obtain ⟨tr, htr⟩ := ih
    exact ⟨_, StepsTrace.step h1 htr⟩

private theorem stepsTrace_to_steps_aux {prog : Program} {s1 s2 : State} {tr : List Effect}
    (h : StepsTrace prog s1 s2 tr) : Steps prog s1 s2 := by
  induction h with
  | refl _ => exact Steps.refl _
  | step h1 _ ih => exact Steps.step h1 ih

private theorem step_running_aux {prog : Program} {s1 s2 : State}
    (h : Step prog s1 s2) : s1.status = .Running := by
  cases h <;> assumption

private theorem terminated_not_running_aux {sf : State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.status ≠ .Running := by
  rcases h with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;>
    (change sf.status = _ at hst; rw [hst]; intro hc; cases hc)

private theorem setPhysMemAvail_self_aux (s : State) :
    s.setPhysMemAvail s.physMemAvail = s := by
  cases s; rfl

private theorem setPhysMemAvail_idem_aux (s : State) (m n : Nat) :
    (s.setPhysMemAvail m).setPhysMemAvail n = s.setPhysMemAvail n := by
  cases s; rfl

private theorem setPhysMemAvail_trace_aux (s : State) (m : Nat) :
    (s.setPhysMemAvail m).trace = s.trace := by
  cases s; rfl

private theorem setPhysMemAvail_terminatedOutcome {s : State} {m : Nat} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome s out) :
    ProcessTerminatedOutcome (s.setPhysMemAvail m) out := by
  cases s
  rcases h with ⟨code, hst, hout⟩ | ⟨sig, hst, hout⟩
  · exact Or.inl ⟨code, hst, hout⟩
  · exact Or.inr ⟨sig, hst, hout⟩

private theorem step_physMem_noOom_lift {prog : Program}
    (hShift : StepPhysMemShift prog)
    {s1 s1' s2 : State} {m2 : Nat}
    (hs2 : s2 = s1.setPhysMemAvail m2)
    (hstep : Step prog s1 s1')
    (hNoOom1 : s1'.status ≠ .OutOfMemory)
    (hNoOom2 : ∀ s2', Step prog s2 s2' → s2'.status ≠ .OutOfMemory) :
    ∃ s2' m2', Step prog s2 s2' ∧ s2' = s1'.setPhysMemAvail m2' := by
  rcases hShift m2 hstep with ⟨hoom1, _⟩ | ⟨s2', hstep2, hoom2 | ⟨m2', heq2, _⟩⟩
  · exact absurd hoom1 hNoOom1
  · rw [← hs2] at hstep2
    exact absurd hoom2 (hNoOom2 s2' hstep2)
  · rw [← hs2] at hstep2
    exact ⟨s2', m2', hstep2, heq2⟩

private theorem steps_physMem_noOom_lift {prog : Program}
    (hShift : StepPhysMemShift prog)
    {s0A s0B : State}
    (hNoOomA : ∀ s, Steps prog s0A s → s.status ≠ .OutOfMemory)
    (hNoOomB : ∀ s, Steps prog s0B s → s.status ≠ .OutOfMemory)
    {sB sfB : State} (hreachB : Steps prog s0B sB) (hsteps : Steps prog sB sfB) :
    ∀ {sA : State} {m : Nat}, Steps prog s0A sA → sA = sB.setPhysMemAvail m →
      ∃ sfA m', Steps prog sA sfA ∧ sfA = sfB.setPhysMemAvail m' := by
  induction hsteps with
  | refl _ =>
    intro sA m _ hsA
    exact ⟨sA, m, Steps.refl _, hsA⟩
  | @step u v w h1 hrest ih =>
    intro sA m hreachA hsA
    have hreachV : Steps prog s0B v := steps_trans_aux hreachB (Steps.step h1 (Steps.refl _))
    obtain ⟨sA1, m1, hstepA, hsA1⟩ := step_physMem_noOom_lift hShift hsA h1
      (hNoOomB v hreachV)
      (fun s2' hs2' => hNoOomA s2' (steps_trans_aux hreachA (Steps.step hs2' (Steps.refl _))))
    have hreachA1 : Steps prog s0A sA1 := steps_trans_aux hreachA (Steps.step hstepA (Steps.refl _))
    obtain ⟨sfA, m', hrestA, hsfA⟩ := ih hreachV hreachA1 hsA1
    exact ⟨sfA, m', Steps.step hstepA hrestA, hsfA⟩

private theorem steps_of_run {prog : Program} {s0 : State} {run : Nat → State}
    (h0 : run 0 = s0) (hstep : ∀ k, Step prog (run k) (run (k + 1))) :
    ∀ k, Steps prog s0 (run k)
  | 0 => h0 ▸ Steps.refl _
  | k + 1 => steps_trans_aux (steps_of_run h0 hstep k) (Steps.step (hstep k) (Steps.refl _))

private theorem steps_of_run_le {prog : Program} {run : Nat → State}
    (hstep : ∀ k, Step prog (run k) (run (k + 1))) {i j : Nat} (hij : i ≤ j) :
    Steps prog (run i) (run j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact Steps.refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact steps_trans_aux ih (Steps.step (hstep (i + d)) (Steps.refl _))

/-- Bidirectional physical-memory shift transport for non-OOM, non-wrong behaviors under
    `Program.linux` (`= Program.pureMem`): if `s0A = s0B.setPhysMemAvail m0` and neither `s0A`
    nor `s0B` can reach `.OutOfMemory`, then every terminating, reactive, or silently diverging
    behavior of `s0B` is also a behavior of `s0A` under any `Observer Ev Out`. -/
public theorem hasBehavior_of_physMem_shift_noOom {Ev Out : Type}
    {obs : Observer Ev Out}
    (hShift : StepPhysMemShift Program.linux)
    {s0A s0B : State} {m0 : Nat}
    (hs0 : s0A = s0B.setPhysMemAvail m0)
    (hNoOomA : ∀ s, Steps Program.linux s0A s → s.status ≠ .OutOfMemory)
    (hNoOomB : ∀ s, Steps Program.linux s0B s → s.status ≠ .OutOfMemory)
    {beh : ProcessBehavior Ev Out}
    (hNotOom : ∀ tr, beh ≠ .oom tr)
    (hNotWrong : ∀ tr, beh ≠ .wrong tr)
    (hBeh : HasBehavior obs s0B beh) :
    HasBehavior obs s0A beh := by
  have hLiftRun : ∀ (runB : Nat → State), runB 0 = s0B →
      (∀ k, Step Program.linux (runB k) (runB (k + 1))) →
      ∃ runA : Nat → State, runA 0 = s0A ∧
        (∀ k, Step Program.linux (runA k) (runA (k + 1))) ∧
        (∀ k, (runA k).trace = (runB k).trace) := by
    intro runB h0 hstepB
    let P (k : Nat) (p : State × Nat) : Prop :=
      Steps Program.linux s0A p.1 ∧ p.1 = (runB k).setPhysMemAvail p.2
    have hnext : ∀ k (p : State × Nat), P k p →
        ∃ p' : State × Nat, Step Program.linux p.1 p'.1 ∧ P (k + 1) p' := by
      intro k ⟨sA, m⟩ ⟨hreachA, heq⟩
      have hreachBk1 : Steps Program.linux s0B (runB (k + 1)) := steps_of_run h0 hstepB (k + 1)
      obtain ⟨sA', m', hstepA, heq'⟩ := step_physMem_noOom_lift hShift heq (hstepB k)
        (hNoOomB _ hreachBk1)
        (fun s2' hs2' => hNoOomA s2' (steps_trans_aux hreachA (Steps.step hs2' (Steps.refl _))))
      exact ⟨(sA', m'), hstepA, steps_trans_aux hreachA (Steps.step hstepA (Steps.refl _)), heq'⟩
    let seq : (k : Nat) → { p : State × Nat // P k p } :=
      Nat.rec
        ⟨(s0A, m0), Steps.refl _, by rw [h0]; exact hs0⟩
        (fun k prev =>
          ⟨Classical.choose (hnext k prev.1 prev.2),
            (Classical.choose_spec (hnext k prev.1 prev.2)).2⟩)
    refine ⟨fun k => (seq k).1.1, rfl, fun k => ?_, fun k => ?_⟩
    · exact (Classical.choose_spec (hnext k (seq k).1 (seq k).2)).1
    · exact (congrArg CpuState.trace (seq k).2.2).trans (setPhysMemAvail_trace_aux _ _)
  cases beh with
  | terminates tr out =>
    rcases hBeh with ⟨sfB, rawOut, hstepsB, htermB, htrB, houtB⟩
    obtain ⟨sfA, m', hstepsA, hsfA⟩ :=
      steps_physMem_noOom_lift hShift hNoOomA hNoOomB (Steps.refl _) hstepsB (Steps.refl _) hs0
    refine ⟨sfA, rawOut, hstepsA, ?_, ?_, houtB⟩
    · rw [hsfA]; exact setPhysMemAvail_terminatedOutcome htermB
    · rw [hsfA, setPhysMemAvail_trace_aux]; exact htrB
  | reacts stream =>
    rcases hBeh with ⟨runB, h0, hstepB, hpref, hunb⟩
    obtain ⟨runA, h0A, hstepA, htrA⟩ := hLiftRun runB h0 hstepB
    refine ⟨runA, h0A, hstepA, fun n => ?_, fun k => ?_⟩
    · rw [htrA n]; exact hpref n
    · obtain ⟨n, hn⟩ := hunb k
      exact ⟨n, by rw [htrA n]; exact hn⟩
  | diverges tr =>
    rcases hBeh with ⟨runB, h0, hstepB, N, hstab⟩
    obtain ⟨runA, h0A, hstepA, htrA⟩ := hLiftRun runB h0 hstepB
    refine ⟨runA, h0A, hstepA, N, fun n hn => ?_⟩
    rw [htrA n]; exact hstab n hn
  | oom tr => exact absurd rfl (hNotOom tr)
  | wrong tr => exact absurd rfl (hNotWrong tr)

private theorem steps_physMem_ge_sim
    (hShift : StepPhysMemShift Program.linux)
    {s0Lo : State} {delta : Nat}
    (hNoOomLo : ∀ s, Steps Program.linux s0Lo s → s.status ≠ .OutOfMemory)
    {sHi sfHi : State} (hsteps : Steps Program.linux sHi sfHi) :
    ∀ {sLo : State} {mLo : Nat},
      Steps Program.linux s0Lo sLo →
      sLo = sHi.setPhysMemAvail mLo →
      sHi.physMemAvail = mLo + delta →
      ∃ sfLo mLo', Steps Program.linux s0Lo sfLo ∧
        sfLo = sfHi.setPhysMemAvail mLo' ∧
        sfHi.physMemAvail = mLo' + delta := by
  induction hsteps with
  | refl s =>
    intro sLo mLo hreach hEq hPm
    exact ⟨sLo, mLo, hreach, hEq, hPm⟩
  | @step s1 _ _ hst _ ih =>
    intro sLo mLo hreach hEq hPm
    have hle : mLo ≤ s1.physMemAvail := by omega
    rcases hShift mLo hst with ⟨_, hback⟩ | ⟨sLo', hstepLo', hrest⟩
    · obtain ⟨sLo', hstepLo', hoomLo⟩ := hback hle
      rw [← hEq] at hstepLo'
      exact False.elim (hNoOomLo sLo' (steps_trans_aux hreach (Steps.step hstepLo' (Steps.refl _))) hoomLo)
    · rw [← hEq] at hstepLo'
      have hreach' : Steps Program.linux s0Lo sLo' :=
        steps_trans_aux hreach (Steps.step hstepLo' (Steps.refl _))
      rcases hrest with hoomLo | ⟨mLo', hEq', hPm'⟩
      · exact False.elim (hNoOomLo sLo' hreach' hoomLo)
      · exact ih hreach' hEq' (hPm' delta hPm)

private theorem noOom_and_noWrong_of_physMem_ge
    (hShift : StepPhysMemShift Program.linux)
    {s0Lo s0Hi : State} {mLo : Nat}
    (hs0 : s0Lo = s0Hi.setPhysMemAvail mLo)
    (hle : mLo ≤ s0Hi.physMemAvail)
    (hNoWrongLo : ∀ s, Steps Program.linux s0Lo s → ¬ IsWrongState s)
    (hNoOomLo : ∀ s, Steps Program.linux s0Lo s → s.status ≠ .OutOfMemory) :
    (∀ s, Steps Program.linux s0Hi s → s.status ≠ .OutOfMemory) ∧
    (∀ s, Steps Program.linux s0Hi s → ¬ IsWrongState s) := by
  have hPm0 : s0Hi.physMemAvail = mLo + (s0Hi.physMemAvail - mLo) := by omega
  have hNoOomHi : ∀ s, Steps Program.linux s0Hi s → s.status ≠ .OutOfMemory := by
    intro s hsteps hoom
    obtain ⟨sLo, mLo', hreachLo, hEq, _⟩ :=
      steps_physMem_ge_sim hShift hNoOomLo hsteps (Steps.refl _) hs0 hPm0
    have hst : sLo.status = s.status := by rw [hEq]; rfl
    exact hNoOomLo sLo hreachLo (hst.trans hoom)
  refine ⟨hNoOomHi, fun s hsteps hwrong => ?_⟩
  obtain ⟨sLo, mLo', hreachLo, hEq, _⟩ :=
    steps_physMem_ge_sim hShift hNoOomLo hsteps (Steps.refl _) hs0 hPm0
  have hst : sLo.status = s.status := by rw [hEq]; rfl
  rcases hwrong with h | h | ⟨msg, h⟩ | ⟨hrun, hstuck⟩
  · exact hNoWrongLo sLo hreachLo (Or.inl (hst.trans h))
  · exact hNoWrongLo sLo hreachLo (Or.inr (Or.inl (hst.trans h)))
  · exact hNoWrongLo sLo hreachLo (Or.inr (Or.inr (Or.inl ⟨msg, hst.trans h⟩)))
  · have hrunLo : sLo.status = .Running := hst.trans hrun
    have hcanStepLo : ∃ sLo', Step Program.linux sLo sLo' :=
      Classical.byContradiction fun hno =>
        hNoWrongLo sLo hreachLo (Or.inr (Or.inr (Or.inr ⟨hrunLo, hno⟩)))
    obtain ⟨sLo', hstepLo'⟩ := hcanStepLo
    have hreachLo' : Steps Program.linux s0Lo sLo' :=
      steps_trans_aux hreachLo (Steps.step hstepLo' (Steps.refl _))
    rcases hShift s.physMemAvail hstepLo' with ⟨hoomLo, _⟩ | ⟨s', hstep', _⟩
    · exact hNoOomLo sLo' hreachLo' hoomLo
    · have hsEq : sLo.setPhysMemAvail s.physMemAvail = s := by
        rw [hEq, setPhysMemAvail_idem_aux, setPhysMemAvail_self_aux]
      rw [hsEq] at hstep'
      exact hstuck ⟨s', hstep'⟩

/-- Exact `ProcessBehavior StdioEvent StdioOutcome` predicate induced by an `InteractiveBehavior`. -/
@[expose] public def ModelBehavior :
    InteractiveBehavior → ProcessBehavior StdioEvent StdioOutcome → Prop
  | .terminates m, b =>
      b = .terminates (channelToStdio m.channels)
        { exitCode    := m.exitCode
          signal      := m.signal
          fsEntries   := m.fsEntries
          unreadStdin := m.unreadStdin }
  | .diverges chunks, .reacts stream =>
      (∀ k, ∃ n, k ≤ (channelToStdio (divPrefix chunks n)).length) ∧
      (∀ n, channelToStdio (divPrefix chunks n) =
        (List.range (channelToStdio (divPrefix chunks n)).length).map stream)
  | .diverges chunks, .diverges tr =>
      (∀ n, channelToStdio (divPrefix chunks n) <+: tr) ∧
      (∃ n, tr = channelToStdio (divPrefix chunks n))
  | .diverges _, _ => False

private theorem prefix_antisymm {α : Type} {xs ys : List α}
    (h1 : xs <+: ys) (h2 : ys <+: xs) : xs = ys := by
  rcases h1 with ⟨s1, rfl⟩
  rcases h2 with ⟨s2, hs2⟩
  have hlen : s1.length = 0 := by
    have h := congrArg List.length hs2
    simp only [List.length_append] at h
    omega
  rw [List.eq_nil_of_length_eq_zero hlen, List.append_nil]

private theorem prefix_range_map {α : Type} {f : Nat → α} {xs : List α} {n : Nat}
    (h : xs <+: (List.range n).map f) : xs = (List.range xs.length).map f := by
  rcases h with ⟨suf, hsuf⟩
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < ((List.range n).map f).length := by
      rw [← hsuf, List.length_append]; omega
    have hget : xs[i]'hi = ((List.range n).map f)[i]'hi' := by
      have h1 : (xs ++ suf)[i]'(by rw [List.length_append]; omega) = xs[i]'hi :=
        List.getElem_append_left hi
      rw [← h1]
      congr 1
    rw [hget]
    simp

private theorem no_wrong_and_no_oom_of_partialRunsTo {s0 : State}
    (hpart : ProcessPartialRunsTo Program.linux s0 (fun _ => True) (fun _ => False)) :
    (∀ sf, Steps Program.linux s0 sf → ¬ IsWrongState sf) ∧
    (∀ sf, Steps Program.linux s0 sf → sf.status ≠ .OutOfMemory) := by
  constructor
  · intro sf hsteps hwrong
    obtain ⟨tr, hst⟩ := steps_to_stepsTrace_aux hsteps
    rcases (hpart sf tr hst).2 with ⟨out, hterm, _, _⟩ | ⟨_, hf⟩ | ⟨hrun, hprog⟩
    · rcases hterm with ⟨_, hstE, _⟩ | ⟨_, hstS, _⟩
      · change sf.status = _ at hstE
        rcases hwrong with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> rw [hstE] at h <;> cases h
      · change sf.status = _ at hstS
        rcases hwrong with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> rw [hstS] at h <;> cases h
    · exact False.elim hf
    · change sf.status = .Running at hrun
      rcases hwrong with h | h | ⟨_, h⟩ | ⟨_, hno⟩
      · rw [hrun] at h; cases h
      · rw [hrun] at h; cases h
      · rw [hrun] at h; cases h
      · exact hno hprog
  · intro sf hsteps hoom
    obtain ⟨tr, hst⟩ := steps_to_stepsTrace_aux hsteps
    rcases (hpart sf tr hst).2 with ⟨out, hterm, _, _⟩ | ⟨_, hf⟩ | ⟨hrun, _⟩
    · rcases hterm with ⟨_, hstE, _⟩ | ⟨_, hstS, _⟩
      · change sf.status = _ at hstE; rw [hstE] at hoom; cases hoom
      · change sf.status = _ at hstS; rw [hstS] at hoom; cases hoom
    · exact False.elim hf
    · change sf.status = .Running at hrun; rw [hrun] at hoom; cases hoom

private theorem not_infinite_run_of_processRunsTo {prog : Program} {s0 : State}
    (hruns : ProcessRunsTo prog s0 (fun _ => True)) :
    ∀ run : Nat → State, run 0 = s0 → (∀ k, Step prog (run k) (run (k + 1))) → False := by
  have aux : ∀ {s : State} {tr : List Effect}
      (hr : StepReachesTrace prog (fun sf _ =>
        (∃ out, ProcessTerminatedOutcome sf out ∧ True ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr),
      ∀ run : Nat → State, run 0 = s → (∀ k, Step prog (run k) (run (k + 1))) → False := by
    intro s tr hr
    induction hr with
    | here hdone =>
      intro run h0 hstep
      have hrun0 : (run 0).status = .Running := step_running_aux (hstep 0)
      rw [h0] at hrun0
      rcases hdone with ⟨out, hterm, _, _⟩ | ⟨_, hf⟩
      · exact terminated_not_running_aux hterm hrun0
      · exact False.elim hf
    | step _ _ _ ih =>
      intro run h0 hstep
      exact ih (run 1) (h0 ▸ hstep 0) (fun k => run (k + 1)) rfl (fun k => hstep (k + 1))
  exact aux hruns

private theorem processRunsTo_exists_terminated {prog : Program} {s0 : State}
    (hruns : ProcessRunsTo prog s0 (fun _ => True)) :
    ∃ sf out, Steps prog s0 sf ∧ ProcessTerminatedOutcome sf out := by
  have aux : ∀ {s : State} {tr : List Effect}
      (hr : StepReachesTrace prog (fun sf _ =>
        (∃ out, ProcessTerminatedOutcome sf out ∧ True ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr),
      ∃ sf out, Steps prog s sf ∧ ProcessTerminatedOutcome sf out := by
    intro s tr hr
    induction hr with
    | here hdone =>
      rcases hdone with ⟨out, hterm, _, _⟩ | ⟨_, hf⟩
      · exact ⟨_, out, Steps.refl _, hterm⟩
      · exact False.elim hf
    | step _ hprog _ ih =>
      obtain ⟨s', hstep⟩ := hprog
      obtain ⟨sf, out, hrest, hterm⟩ := ih s' hstep
      exact ⟨sf, out, Steps.step hstep hrest, hterm⟩
  exact aux hruns

private theorem exists_infinite_run_of_always_running {prog : Program} {s0 : State}
    (hpart : ProcessPartialRunsTo prog s0 (fun _ => True) (fun _ => False))
    (hdiv : ∀ sf, Steps prog s0 sf → sf.status = .Running) :
    ∃ run : Nat → State, run 0 = s0 ∧ ∀ k, Step prog (run k) (run (k + 1)) := by
  have hcanStep : ∀ s, Steps prog s0 s → ∃ s', Step prog s s' := by
    intro s hsteps
    obtain ⟨tr, hst⟩ := steps_to_stepsTrace_aux hsteps
    rcases (hpart s tr hst).2 with ⟨out, hterm, _, _⟩ | ⟨_, hf⟩ | ⟨_, hprog⟩
    · exact False.elim (terminated_not_running_aux hterm (hdiv s hsteps))
    · exact False.elim hf
    · exact hprog
  let seq : Nat → { s : State // Steps prog s0 s } :=
    Nat.rec
      ⟨s0, Steps.refl _⟩
      (fun _ prev =>
        ⟨Classical.choose (hcanStep prev.1 prev.2),
          steps_trans_aux prev.2 (Steps.step (Classical.choose_spec (hcanStep prev.1 prev.2)) (Steps.refl _))⟩)
  exact ⟨fun k => (seq k).1, rfl, fun k => Classical.choose_spec (hcanStep (seq k).1 (seq k).2)⟩

private theorem processTerminatedOutcome_os_fs_eq {sf : State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : out.fs = sf.os.fs := by
  rcases h with ⟨code, _, hout⟩ | ⟨sig, _, hout⟩ <;> rw [hout] <;> rfl

/-- Exact 5-case `HasBehavior` characterization under `Program.linux` for a single zero-OOM
    binary refining `beh` with demonic diverging progress under any `IsStdioFsObserver obs`. -/
public theorem hasBehavior_iff_of_refinesBehaviorDemonic
    {obs : Observer StdioEvent StdioOutcome}
    (hObs : IsStdioFsObserver obs)
    (hMono : ∀ s₁ s₂, Step Program.linux s₁ s₂ → channelTrace s₁.trace <+: channelTrace s₂.trace)
    {s0 : State} {beh : InteractiveBehavior}
    (hpart : ProcessPartialRunsTo Program.linux s0 (fun _ => True) (fun _ => False))
    (hbody :
      match beh with
      | .terminates m =>
        ProcessRunsTo Program.linux s0 (fun _ => True) ∧
        ∀ sf out,
          Steps Program.linux s0 sf → ProcessTerminatedOutcome sf out →
          out.exitCode = m.exitCode ∧
          out.signal = m.signal ∧
          out.fs.entries = m.fsEntries ∧
          sf.os.fs.unreadStdin = m.unreadStdin ∧
          channelTrace sf.trace = m.channels
      | .diverges chunks =>
        (∀ sf, Steps Program.linux s0 sf → sf.status = .Running) ∧
        (∀ s, Steps Program.linux s0 s → ∃ n, channelTrace s.trace <+: divPrefix chunks n) ∧
        (∀ n, StepReaches Program.linux (fun s => divPrefix chunks n <+: channelTrace s.trace) s0)) :
    (∀ tr, ¬ HasBehavior obs s0 (.wrong tr)) ∧
    (∀ tr, ¬ HasBehavior obs s0 (.oom tr)) ∧
    (∀ b, HasBehavior obs s0 b ↔ ModelBehavior beh b) := by
  have hstepsChMono : ∀ {s₁ s₂}, Steps Program.linux s₁ s₂ →
      channelTrace s₁.trace <+: channelTrace s₂.trace := by
    intro s₁ s₂ hs
    induction hs with
    | refl _ => exact List.prefix_refl _
    | step h1 _ ih => exact (hMono _ _ h1).trans ih
  have hstepsObsMono : ∀ {s₁ s₂}, Steps Program.linux s₁ s₂ →
      obs.projectTrace s₁.trace <+: obs.projectTrace s₂.trace := by
    intro s₁ s₂ hs
    rw [projectTrace_eq_channelToStdio hObs.1, projectTrace_eq_channelToStdio hObs.1]
    exact channelToStdio_prefix (hstepsChMono hs)
  obtain ⟨hNoWrongSt, hNoOomSt⟩ := no_wrong_and_no_oom_of_partialRunsTo hpart
  have hNoWrong : ∀ tr, ¬ HasBehavior obs s0 (.wrong tr) := by
    intro tr ⟨sf, hsteps, hwrong, _⟩
    exact hNoWrongSt sf hsteps hwrong
  have hNoOom : ∀ tr, ¬ HasBehavior obs s0 (.oom tr) := by
    intro tr ⟨sf, hsteps, hoom, _⟩
    exact hNoOomSt sf hsteps hoom
  refine ⟨hNoWrong, hNoOom, fun b => ?_⟩
  cases beh with
  | terminates m =>
    obtain ⟨hruns, hout⟩ := hbody
    constructor
    · intro hb
      cases b with
      | terminates tr out =>
        rcases hb with ⟨sf, rawOut, hsteps, hterm, htr, hprojOut⟩
        obtain ⟨he, hs, hfs, hun, hch⟩ := hout sf rawOut hsteps hterm
        unfold ModelBehavior
        congr 1
        · rw [← htr, projectTrace_eq_channelToStdio hObs.1, hch]
        · rw [← hprojOut, hObs.2]
          dsimp only
          have hfsEq : rawOut.fs = sf.os.fs := processTerminatedOutcome_os_fs_eq hterm
          rw [he, hs, hfs, hfsEq, hun]
      | reacts stream =>
        rcases hb with ⟨run, h0, hstep, _, _⟩
        exact False.elim (not_infinite_run_of_processRunsTo hruns run h0 hstep)
      | diverges tr =>
        rcases hb with ⟨run, h0, hstep, _, _⟩
        exact False.elim (not_infinite_run_of_processRunsTo hruns run h0 hstep)
      | oom tr => exact False.elim (hNoOom tr hb)
      | wrong tr => exact False.elim (hNoWrong tr hb)
    · intro hmb
      unfold ModelBehavior at hmb
      subst hmb
      obtain ⟨sf, rawOut, hsteps, hterm⟩ := processRunsTo_exists_terminated hruns
      obtain ⟨he, hs, hfs, hun, hch⟩ := hout sf rawOut hsteps hterm
      refine ⟨sf, rawOut, hsteps, hterm, ?_, ?_⟩
      · rw [projectTrace_eq_channelToStdio hObs.1, hch]
      · rw [hObs.2]
        dsimp only
        have hfsEq : rawOut.fs = sf.os.fs := processTerminatedOutcome_os_fs_eq hterm
        rw [he, hs, hfs, hfsEq, hun]
  | diverges chunks =>
    obtain ⟨hdiv, hsound, hdem⟩ := hbody
    constructor
    · intro hb
      cases b with
      | terminates tr out =>
        rcases hb with ⟨sf, rawOut, hsteps, hterm, _, _⟩
        exact False.elim (terminated_not_running_aux hterm (hdiv sf hsteps))
      | reacts stream =>
        rcases hb with ⟨run, h0, hstep, hpref, hunb⟩
        refine ⟨fun k => ?_, fun n => ?_⟩
        · obtain ⟨t, ht⟩ := hunb k
          obtain ⟨n, hn⟩ := hsound (run t) (steps_of_run h0 hstep t)
          have hpo : obs.projectTrace (run t).trace <+: channelToStdio (divPrefix chunks n) := by
            rw [projectTrace_eq_channelToStdio hObs.1]
            exact channelToStdio_prefix hn
          exact ⟨n, Nat.le_trans ht hpo.length_le⟩
        · obtain ⟨t, ht⟩ := stepReaches_on_run (hdem n) run h0 hstep
          have hpo : channelToStdio (divPrefix chunks n) <+: obs.projectTrace (run t).trace := by
            rw [projectTrace_eq_channelToStdio hObs.1]
            exact channelToStdio_prefix ht
          rw [hpref t] at hpo
          exact prefix_range_map hpo
      | diverges tr =>
        rcases hb with ⟨run, h0, hstep, N, hstab⟩
        have hall : ∀ n, channelToStdio (divPrefix chunks n) <+: tr := by
          intro n
          obtain ⟨t, ht⟩ := stepReaches_on_run (hdem n) run h0 hstep
          have hpo : channelToStdio (divPrefix chunks n) <+: obs.projectTrace (run t).trace := by
            rw [projectTrace_eq_channelToStdio hObs.1]
            exact channelToStdio_prefix ht
          have hle : obs.projectTrace (run t).trace <+: obs.projectTrace (run (max t N)).trace :=
            hstepsObsMono (steps_of_run_le hstep (Nat.le_max_left t N))
          rw [hstab (max t N) (Nat.le_max_right t N)] at hle
          exact hpo.trans hle
        obtain ⟨nN, hnN⟩ := hsound (run N) (steps_of_run h0 hstep N)
        have htrLe : tr <+: channelToStdio (divPrefix chunks nN) := by
          rw [← hstab N (Nat.le_refl N), projectTrace_eq_channelToStdio hObs.1]
          exact channelToStdio_prefix hnN
        exact ⟨hall, nN, prefix_antisymm htrLe (hall nN)⟩
      | oom tr => exact False.elim (hNoOom tr hb)
      | wrong tr => exact False.elim (hNoWrong tr hb)
    · intro hmb
      cases b with
      | terminates _ _ => exact False.elim hmb
      | oom _ => exact False.elim hmb
      | wrong _ => exact False.elim hmb
      | reacts stream =>
        obtain ⟨hunb, hmap⟩ := hmb
        obtain ⟨run, h0, hstep⟩ := exists_infinite_run_of_always_running hpart hdiv
        refine ⟨run, h0, hstep, fun t => ?_, fun k => ?_⟩
        · obtain ⟨n, hn⟩ := hsound (run t) (steps_of_run h0 hstep t)
          have hpo : obs.projectTrace (run t).trace <+: channelToStdio (divPrefix chunks n) := by
            rw [projectTrace_eq_channelToStdio hObs.1]
            exact channelToStdio_prefix hn
          rw [hmap n] at hpo
          exact prefix_range_map hpo
        · obtain ⟨n, hn⟩ := hunb k
          obtain ⟨t, ht⟩ := stepReaches_on_run (hdem n) run h0 hstep
          have hpo : channelToStdio (divPrefix chunks n) <+: obs.projectTrace (run t).trace := by
            rw [projectTrace_eq_channelToStdio hObs.1]
            exact channelToStdio_prefix ht
          exact ⟨t, Nat.le_trans hn hpo.length_le⟩
      | diverges tr =>
        obtain ⟨hall, n0, htr0⟩ := hmb
        obtain ⟨run, h0, hstep⟩ := exists_infinite_run_of_always_running hpart hdiv
        obtain ⟨N, hN⟩ := stepReaches_on_run (hdem n0) run h0 hstep
        refine ⟨run, h0, hstep, N, fun t ht => ?_⟩
        have hlo : tr <+: obs.projectTrace (run t).trace := by
          have h1 : tr <+: obs.projectTrace (run N).trace := by
            rw [htr0, projectTrace_eq_channelToStdio hObs.1]
            exact channelToStdio_prefix hN
          exact h1.trans (hstepsObsMono (steps_of_run_le hstep ht))
        obtain ⟨m, hm⟩ := hsound (run t) (steps_of_run h0 hstep t)
        have hhi : obs.projectTrace (run t).trace <+: tr := by
          have h1 : obs.projectTrace (run t).trace <+: channelToStdio (divPrefix chunks m) := by
            rw [projectTrace_eq_channelToStdio hObs.1]
            exact channelToStdio_prefix hm
          exact h1.trans (hall m)
        exact prefix_antisymm hhi hlo

/-- Top-level model-mediated adequacy theorem lifting independent budgeted
    `ElfRefinesInteractiveBehaviorDemonic` proofs of `elfA` and `elfB` into whole-binary
    `ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit` with zero
    `physMemAvail` lower bound in `pre`. -/
public theorem elfInteractiveRefines_of_budgeted_refinesBehavior
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {beh : ProcessInputs → InteractiveBehavior}
    {obs : Observer StdioEvent StdioOutcome}
    (budgetA budgetB : ProcessInputs → Nat)
    (hObs : IsStdioFsObserver obs)
    (hStepShift : StepPhysMemShift Program.linux)
    (hA : ElfRefinesInteractiveBehaviorDemonic elfA
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetA inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => False))
    (hB : ElfRefinesInteractiveBehaviorDemonic elfB
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetB inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => beh inputs) Program.linux (fun _ _ _ => False))
    (hbeh_mem : ∀ inp0 m, pre inp0 → beh (withPhysMem m inp0) = beh inp0) :
    ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit := by
  have hMono : ∀ s₁ s₂, Step Program.linux s₁ s₂ →
      channelTrace s₁.trace <+: channelTrace s₂.trace :=
    fun _ _ h => channelTrace_prefix_of_prefix (step_pureMem_trace_prefix h)
  rcases hA with ⟨imgA, hparseA, hrunA⟩
  rcases hB with ⟨imgB, hparseB, hrunB⟩
  refine ⟨imgA, imgB, hparseA, hparseB, fun inputs hpre => ?_⟩
  obtain ⟨s0A_bud, hloadA_bud_I, hpartA_bud, hbodyA_bud⟩ :=
    hrunA (withPhysMem (budgetA inputs) inputs) [inputs.stdin] ⟨inputs, hpre, rfl, rfl⟩
  have hloadA_bud : imgA.loadState (withPhysMem (budgetA inputs) inputs) = .ok s0A_bud := by
    have hsin : (withPhysMem (budgetA inputs) inputs).stdin = inputs.stdin := rfl
    rw [← hsin, loadStateQueued_singleton] at hloadA_bud_I
    exact hloadA_bud_I
  have hmapA := AtomSep.Process.loadState_with_physMemAvail imgA inputs (budgetA inputs)
  change imgA.loadState (withPhysMem (budgetA inputs) inputs) =
      (imgA.loadState inputs).map (fun s0 => s0.setPhysMemAvail (budgetA inputs)) at hmapA
  rw [hloadA_bud] at hmapA
  cases hloadA : imgA.loadState inputs with
  | error e =>
    rw [hloadA] at hmapA
    cases hmapA
  | ok s0A =>
    rw [hloadA] at hmapA
    have hs0A_bud_eq : s0A_bud = s0A.setPhysMemAvail (budgetA inputs) := by
      simpa [Except.map] using hmapA
    obtain ⟨s0B_min, hloadB_I, hpartB_min, hbodyB_min⟩ :=
      hrunB (withPhysMem (budgetB inputs) inputs) [inputs.stdin] ⟨inputs, hpre, rfl, rfl⟩
    have hloadB_min : imgB.loadState (withPhysMem (budgetB inputs) inputs) = .ok s0B_min := by
      have hsin : (withPhysMem (budgetB inputs) inputs).stdin = inputs.stdin := rfl
      rw [← hsin, loadStateQueued_singleton] at hloadB_I
      exact hloadB_I
    have hNoOomA_bud : ∀ s, Steps Program.linux s0A_bud s → s.status ≠ .OutOfMemory :=
      (no_wrong_and_no_oom_of_partialRunsTo hpartA_bud).2
    obtain ⟨hNoWrongB_min_st, hNoOomB_min_st⟩ := no_wrong_and_no_oom_of_partialRunsTo hpartB_min
    have hbodyA' := hbodyA_bud hNoOomA_bud
    have hbodyB' := hbodyB_min hNoOomB_min_st
    dsimp only at hbodyA' hbodyB'
    rw [hbeh_mem inputs (budgetA inputs) hpre] at hbodyA'
    rw [hbeh_mem inputs (budgetB inputs) hpre] at hbodyB'
    obtain ⟨_, _, hIffA_bud⟩ :=
      hasBehavior_iff_of_refinesBehaviorDemonic hObs hMono hpartA_bud hbodyA'
    obtain ⟨_, _, hIffB_min⟩ :=
      hasBehavior_iff_of_refinesBehaviorDemonic hObs hMono hpartB_min hbodyB'
    refine ⟨s0A, rfl, budgetB inputs, trivial, fun mB hmB => ?_⟩
    have hmapB := AtomSep.Process.loadState_with_physMemAvail imgB (withPhysMem (budgetB inputs) inputs) mB
    have hwpEq : { withPhysMem (budgetB inputs) inputs with
        init := { (withPhysMem (budgetB inputs) inputs).init with physMemAvail := mB } } =
        withPhysMem mB inputs := rfl
    rw [hwpEq, hloadB_min] at hmapB
    let s0B := s0B_min.setPhysMemAvail mB
    have hloadB : imgB.loadState (withPhysMem mB inputs) = .ok s0B := hmapB
    have hs0B_min_eq : s0B_min = s0B.setPhysMemAvail (budgetB inputs) := by
      have hmapSelf := AtomSep.Process.loadState_with_physMemAvail imgB
        (withPhysMem (budgetB inputs) inputs) (budgetB inputs)
      have hwpSelf : { withPhysMem (budgetB inputs) inputs with
          init := { (withPhysMem (budgetB inputs) inputs).init with physMemAvail := budgetB inputs } } =
          withPhysMem (budgetB inputs) inputs := rfl
      rw [hwpSelf, hloadB_min] at hmapSelf
      have hminId : s0B_min = s0B_min.setPhysMemAvail (budgetB inputs) := by
        simpa [Except.map] using hmapSelf
      dsimp only [s0B]
      rw [setPhysMemAvail_idem_aux]
      exact hminId
    have hpmB : s0B.physMemAvail = mB := rfl
    obtain ⟨hNoOomB_st, hNoWrongB_st⟩ :=
      noOom_and_noWrong_of_physMem_ge hStepShift hs0B_min_eq (hpmB ▸ hmB)
        hNoWrongB_min_st hNoOomB_min_st
    have hNoWrongB : ∀ tr, ¬ HasBehavior obs s0B (.wrong tr) := by
      intro tr ⟨sf, hsteps, hwrong, _⟩
      exact hNoWrongB_st sf hsteps hwrong
    have hNoOomB : ∀ tr, ¬ HasBehavior obs s0B (.oom tr) := by
      intro tr ⟨sf, hsteps, hoom, _⟩
      exact hNoOomB_st sf hsteps hoom
    refine ⟨s0B, hloadB, hNoWrongB, fun _ hNoOomA => ⟨hNoOomB, fun behObs hBehB => ?_⟩⟩
    have hNoOomA_st : ∀ s, Steps Program.linux s0A s → s.status ≠ .OutOfMemory := by
      intro s hsteps hoom
      exact hNoOomA (obs.projectTrace s.trace) ⟨s, hsteps, hoom, rfl⟩
    have hNotOom : ∀ tr, behObs ≠ .oom tr := fun tr heq => hNoOomB tr (heq ▸ hBehB)
    have hNotWrong : ∀ tr, behObs ≠ .wrong tr := fun tr heq => hNoWrongB tr (heq ▸ hBehB)
    have hBehB_min : HasBehavior obs s0B_min behObs :=
      hasBehavior_of_physMem_shift_noOom hStepShift hs0B_min_eq hNoOomB_min_st hNoOomB_st
        hNotOom hNotWrong hBehB
    have hBehA_bud : HasBehavior obs s0A_bud behObs :=
      (hIffA_bud behObs).mpr ((hIffB_min behObs).mp hBehB_min)
    have hs0A_eq : s0A = s0A_bud.setPhysMemAvail s0A.physMemAvail := by
      rw [hs0A_bud_eq, setPhysMemAvail_idem_aux, setPhysMemAvail_self_aux]
    exact hasBehavior_of_physMem_shift_noOom hStepShift hs0A_eq hNoOomA_st hNoOomA_bud
      hNotOom hNotWrong hBehA_bud

/-- Terminating-only corollary lifting independent budgeted `ElfRefinesInteractive` proofs directly
    into `ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit`. -/
public theorem elfInteractiveRefines_of_budgeted_refines
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {model : ProcessInputs → InteractiveModel}
    {obs : Observer StdioEvent StdioOutcome}
    (budgetA budgetB : ProcessInputs → Nat)
    (hObs : IsStdioFsObserver obs)
    (hStepShift : StepPhysMemShift Program.linux)
    (hA : ElfRefinesInteractive elfA
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetA inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => model inputs) Program.linux)
    (hB : ElfRefinesInteractive elfB
      (fun inputs chunks => ∃ inp0, pre inp0 ∧ inputs = withPhysMem (budgetB inp0) inp0 ∧ chunks = [inp0.stdin])
      (fun inputs _ => model inputs) Program.linux)
    (hmodel_mem : ∀ inp0 m, pre inp0 → model (withPhysMem m inp0) = model inp0) :
    ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit :=
  elfInteractiveRefines_of_budgeted_refinesBehavior
    (beh := fun i => .terminates (model i)) budgetA budgetB hObs hStepShift
    (elfRefinesInteractiveBehaviorDemonic_of_refines hA)
    (elfRefinesInteractiveBehaviorDemonic_of_refines hB)
    (fun inp0 m hpre => congrArg InteractiveBehavior.terminates (hmodel_mem inp0 m hpre))

end Equivalence
