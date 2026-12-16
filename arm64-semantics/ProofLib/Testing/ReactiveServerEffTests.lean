/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Effects

/-!
# Regression Tests for Effect-Traced Server Bridges (`ProofLib.Testing.ReactiveServerEffTests`)

Uses only the public `ProofLib.Effects` API (zero `ProofLib.Core.Model*` or `Iris` imports).
Covers:
1. Positive unit tests for traced invariants, conjunction, prefix-shifted `StepReachesTrace`,
   traced `Responsive`, `ProcessRunsTo` / `elf_adequacy_sysc` → `Responsive`, and whole-binary
   `ElfPartialRunsTo` bridges (`elfPartialRunsTo_{of_inv_eff,always_of_inv_eff,
   always_and_inv_eff,responsive_of_reaches_eff}`).
2. Negative (`#guard_msgs`) tests rejecting untraced step hypotheses and mismatched trace-dependent
   predicates, plus non-vacuity of `eofSeen`.
3. End-to-end concrete AArch64 hangup-aware server loop (`MOVZ`/`SVC`/`CBZ`/`B`/`MOVZ`/`SVC`)
   under `Program.pureWithSvc`, proving via `processPartialRunsTo_of_inv_eff`,
   `responsive_of_processRunsTo`, and the `syscallTrace (Arm64.stepEffects …)` lemmas that the
   server never exits before client hangup (`eofSeen tr` over `syscallTrace tr`) and exits cleanly
   with status `0` once hangup is observed.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.ReactiveServerEff

open Arm64 Arm64.Process AtomSep AtomSep.Effects

/-! ## 1. Positive Unit Tests for Effect-Traced Bridges -/

/-- Positive: traced invariant lifts to `ProcessPartialRunsTo` with a trace-dependent `always`,
    and `processPartialRunsTo_always_and` conjoins a second traced property. -/
example {prog : Program} {s0 : State} {post : ProcessOutcome → Prop}
    {Inv always₁ always₂ : State → List Effect → Prop}
    (h : ProcessPartialRunsTo prog s0 post)
    (h0 : Inv s0 [])
    (hstep : ∀ s tr s', Inv s tr → Step prog s s' → Inv s' (tr ++ stepEffects prog s s'))
    (h1 : ∀ s tr, Inv s tr → always₁ s tr)
    (h2 : ∀ s tr, Inv s tr → always₂ s tr) :
    ProcessPartialRunsTo prog s0 post (always := fun s tr => always₁ s tr ∧ always₂ s tr) :=
  processPartialRunsTo_always_and
    (processPartialRunsTo_and_inv_eff h h0 hstep h1)
    fun _ _ hs => h2 _ _ (inv_of_stepsTrace_eff hstep hs h0)

/-- Positive: `responsive_of_reaches_eff` lifts delta reachability from `[]` to any prefix `tr`. -/
example {prog : Program} {s : State} {tr : List Effect}
    {requestReady : State → List Effect → Nat → Prop}
    {requestHandled : State → List Effect → Nat → State → List Effect → Prop}
    (hdelta : ∀ req, requestReady s tr req →
      StepReachesTrace prog (fun s' delta => requestHandled s tr req s' (tr ++ delta)) s []) :
    Responsive prog requestReady requestHandled s tr :=
  responsive_of_reaches_eff hdelta

/-- Positive: `elf_adequacy_sysc` (`ExecAtEff` + `syscOnlyCtx` + `syscallTraceOwn []`) composes
    with `responsive_of_processRunsTo` to discharge a trace-dependent `Responsive` obligation. -/
example {img : ElfImage} {inputs : ProcessInputs} {s0 : State} {tr : List Effect}
    {requestReady : State → List Effect → Unit → Prop}
    {syscDelta : List SyscallEvent}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
      ExecAtEff (fun out delta => out.exitCode = 0#64 ∧ syscallTrace delta = syscDelta) img.entry) :
    Responsive Program.pureMem requestReady
      (fun _ tr0 _ sf tr' =>
        ∃ out, ProcessTerminatedOutcome sf out ∧ out.exitCode = 0#64 ∧
          syscallTrace tr' = syscallTrace tr0 ++ syscDelta)
      s0 tr :=
  responsive_of_processRunsTo
    (fun _ _ => elf_adequacy_sysc htop hrlim hload hexec)
    (fun _ _ out delta _ hterm hout htr =>
      ⟨out, hterm, hout, by rw [syscallTrace_append, htr]⟩)

/-- Positive: whole-binary AArch64 effect-traced bridges compose (`always_of_inv_eff`,
    `always_and_inv_eff`, and `responsive_of_reaches_eff`). -/
example {elfBytes : List (BitVec 8)} {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {Inv : ProcessInputs → State → List Effect → Prop}
    {requestReady : State → List Effect → Nat → Prop}
    {requestHandled : State → List Effect → Nat → State → List Effect → Prop}
    (h : ElfPartialRunsTo elfBytes pre post)
    (h0 : ∀ img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs = .ok s0 → Inv inputs s0 [])
    (hstep : ∀ inputs s tr s', Inv inputs s tr → Step Program.pureMem s s' →
      Inv inputs s' (tr ++ stepEffects Program.pureMem s s'))
    (hresp : ∀ inputs s tr, Inv inputs s tr → ∀ req, requestReady s tr req →
      StepReachesTrace Program.pureMem
        (fun s' delta => requestHandled s tr req s' (tr ++ delta)) s []) :
    ElfPartialRunsTo elfBytes pre post
      (always := fun inputs s tr =>
        Inv inputs s tr ∧ Responsive Program.pureMem requestReady requestHandled s tr) :=
  elfPartialRunsTo_always_and_inv_eff
    (elfPartialRunsTo_always_of_inv_eff h h0 hstep fun _ _ _ hinv => hinv)
    h0 hstep fun inputs _ _ hinv => responsive_of_reaches_eff (hresp inputs _ _ hinv)

/-! ## 2. Negative (`#guard_msgs`) Tests -/

-- Negative 1: an invariant step hypothesis that ignores `stepEffects prog s s'` does not
-- typecheck as a traced invariant for `processPartialRunsTo_and_inv_eff`.
/-- error: Application type mismatch -/
#guard_msgs (error, substring := true) in
example {prog : Program} {s0 : State} {post : ProcessOutcome → Prop}
    {Inv : State → List Effect → Prop}
    (h : ProcessPartialRunsTo prog s0 post)
    (h0 : Inv s0 [])
    (hstep_bad : ∀ s tr s', Inv s tr → Step prog s s' → Inv s' tr) :
    ProcessPartialRunsTo prog s0 post (always := Inv) :=
  processPartialRunsTo_and_inv_eff h h0 hstep_bad fun _ _ hinv => hinv

-- Negative 2: an untraced reachability proof (`fun s' _ => ...`) cannot discharge a
-- trace-dependent `requestHandled` via `responsive_of_reaches_eff`.
/-- error: Application type mismatch -/
#guard_msgs (error, substring := true) in
example {prog : Program} {s : State} {tr : List Effect}
    {requestReady : State → List Effect → Nat → Prop}
    {requestHandled : State → List Effect → Nat → State → List Effect → Prop}
    (hbad : ∀ req, requestReady s tr req →
      StepReachesTrace prog (fun s' _ => requestHandled s tr req s' tr) s []) :
    Responsive prog requestReady requestHandled s tr :=
  responsive_of_reaches_eff hbad

/-! ## 3. Concrete AArch64 Hangup-Aware Server Example over `syscallTrace tr` -/

/-- Client hangup predicate over the external syscall trace: a `stdin` (`fd = 0`) `read` with a
    positive requested count returned `0` (EOF). -/
def eofSeen (tr : List Effect) : Prop :=
  ∃ count, 0 < count ∧ (.read 0#32 count 0#64 : SyscallEvent) ∈ syscallTrace tr

/-- Non-vacuity: `eofSeen` is false on the empty trace, so requiring `eofSeen` at every step of
    `ProcessPartialRunsTo` is refutable. -/
theorem not_eofSeen_nil : ¬ eofSeen [] := by
  rintro ⟨_, _, hmem⟩
  simp [syscallTrace] at hmem

theorem not_processPartialRunsTo_always_eof (prog : Program) (s0 : State)
    (post : ProcessOutcome → Prop) :
    ¬ ProcessPartialRunsTo prog s0 post (always := fun _ tr => eofSeen tr) :=
  fun h => not_eofSeen_nil (h s0 [] (StepsTrace.refl s0)).1

private theorem eofSeen_append_left {tr₁ tr₂ : List Effect} (h : eofSeen tr₁) :
    eofSeen (tr₁ ++ tr₂) := by
  rcases h with ⟨c, hc, hmem⟩
  exact ⟨c, hc, by rw [syscallTrace_append]; exact List.mem_append_left _ hmem⟩

private theorem eofSeen_append_nil_sysc {tr₁ tr₂ : List Effect}
    (hnil : syscallTrace tr₂ = []) : eofSeen (tr₁ ++ tr₂) ↔ eofSeen tr₁ := by
  unfold eofSeen
  rw [syscallTrace_append, hnil, List.append_nil]

/-- Minimal interactive `read` syscall relation: either delivers 1 byte (`x0 := 1`) or signals
    client hangup (`x0 := 0`), advancing `pc` by 4. `Arm64.linuxSvcEffects` logs both in
    `syscallTrace`. -/
def hangupRead : Syscall.SyscallRel := fun s s' =>
  s' = (s.writeReg64 Reg.x0 1#64).setPC (s.pc + 4#64) ∨
  s' = (s.writeReg64 Reg.x0 0#64).setPC (s.pc + 4#64)

/-- AArch64 `Program` running `hangupRead` on `SYS_READ` and standard `execExit` on `SYS_EXIT`. -/
def hangupProg : Program :=
  Program.pureWithSvc (Syscall.dispatch
    [(SYS_READ, hangupRead),
     (SYS_EXIT, SvcRel.ofFn execExit)])

/-- AArch64 machine words for the 6-instruction hangup-aware loop:
    - `+0x00`: `MOVZ X0, #0`    (`0xd2800000`)
    - `+0x04`: `SVC #0`         (`0xd4000001`)  -- `read(0, buf, 1)` → `1` (data) or `0` (EOF)
    - `+0x08`: `CBZ X0, +8`     (`0xb4000040`)  -- branch to `+0x10` on EOF
    - `+0x0c`: `B -12`          (`0x17fffffd`)  -- loop back to `+0x00`
    - `+0x10`: `MOVZ X8, #93`   (`0xd2800ba8`)  -- `SYS_EXIT = 93` (with `X0 = 0`)
    - `+0x14`: `SVC #0`         (`0xd4000001`)  -- `exit(0)` -/
private def wMovzX0Zero : BitVec 32 := 0xd2800000#32
private def wSvc0       : BitVec 32 := 0xd4000001#32
private def wCbzX0Plus8 : BitVec 32 := 0xb4000040#32
private def wBMinus12   : BitVec 32 := 0x17fffffd#32
private def wMovzX8Exit : BitVec 32 := 0xd2800ba8#32

private theorem dec_movzX0Zero :
    decode wMovzX0Zero = some (.moveWide .W64 .MOVZ .x0 0#16 0) := by decide
private theorem dec_svc0 :
    decode wSvc0 = some (.system false 0#16) := by decide
private theorem dec_cbzX0Plus8 :
    decode wCbzX0Plus8 = some (.cbz .W64 false .x0 8#64) := by decide
private theorem dec_bMinus12 :
    decode wBMinus12 = some (.b (-12#64)) := by decide
private theorem dec_movzX8Exit :
    decode wMovzX8Exit = some (.moveWide .W64 .MOVZ .x8 93#16 0) := by decide

/-- Code layout hypothesis: the 6 instructions are fetched at `pc0 + 0 .. pc0 + 20`. -/
structure HangupCodeLoaded (pc0 : BitVec 64) (m : Memory) : Prop where
  f0  : hangupProg.fetchMem m pc0 = some (.moveWide .W64 .MOVZ .x0 0#16 0)
  f4  : hangupProg.fetchMem m (pc0 + 4#64) = some (.system false 0#16)
  f8  : hangupProg.fetchMem m (pc0 + 8#64) = some (.cbz .W64 false .x0 8#64)
  f12 : hangupProg.fetchMem m (pc0 + 12#64) = some (.b (-12#64))
  f16 : hangupProg.fetchMem m (pc0 + 16#64) = some (.moveWide .W64 .MOVZ .x8 93#16 0)
  f20 : hangupProg.fetchMem m (pc0 + 20#64) = some (.system false 0#16)

private theorem wrapSvcState_mem_eq {s sRaw : State} (hm : sRaw.mem = s.mem) :
    (wrapSvcState s sRaw).mem = s.mem := by
  dsimp only [wrapSvcState]
  rw [hm]
  cases s.mem with
  | mk cells => simp

private theorem dispatch_hangup_read {s sRaw : State} (hnr : s.readReg64 Reg.x8 = SYS_READ) :
    hangupProg.svc s sRaw ↔ hangupRead s sRaw := by
  simp [hangupProg, Program.pureWithSvc, CpuProgram.ofSvc, Syscall.dispatch, hnr]

private theorem dispatch_hangup_exit {s sRaw : State} (hnr : s.readReg64 Reg.x8 = SYS_EXIT) :
    hangupProg.svc s sRaw ↔ sRaw = execExit s := by
  have hne : (SYS_READ == SYS_EXIT) = false := by decide
  simp [hangupProg, Program.pureWithSvc, CpuProgram.ofSvc, Syscall.dispatch, hnr, hne, SvcRel.ofFn]

private theorem evalSvc_hangupRead {s s' : State}
    (hnr : s.readReg64 Reg.x8 = SYS_READ)
    (hsvc : evalSvcRel hangupProg.svc s s') :
    ∃ (ret : BitVec 64) (sve' : SveState),
      (ret = 1#64 ∨ ret = 0#64) ∧ sve'.vlLen = s.sve.vlLen ∧
      s' = { (s.writeReg64 Reg.x0 ret).setPC (s.pc + 4#64) with sve := sve' } := by
  rcases hsvc with ⟨sRaw, sve', hrel, hvl, rfl⟩
  rw [dispatch_hangup_read hnr] at hrel
  rcases hrel with rfl | rfl
  · refine ⟨1#64, sve', Or.inl rfl, hvl, ?_⟩
    cases s; simp [wrapSvcState, CpuState.writeReg64, CpuState.setPC]
  · refine ⟨0#64, sve', Or.inr rfl, hvl, ?_⟩
    cases s; simp [wrapSvcState, CpuState.writeReg64, CpuState.setPC]

private theorem evalSvc_hangupExit {s s' : State}
    (hnr : s.readReg64 Reg.x8 = SYS_EXIT)
    (hsvc : evalSvcRel hangupProg.svc s s') :
    s'.status = .Exited (s.readReg64 Reg.x0 &&& 255#64) := by
  rcases hsvc with ⟨sRaw, sve', hrel, _, rfl⟩
  rw [dispatch_hangup_exit hnr] at hrel
  subst hrel
  simp [wrapSvcState, execExit, AsmCore.execExit, AsmCore.SyscallResult.halt]

/-- Traced inductive invariant for the 6-instruction hangup-aware loop. -/
private def HangupInv (pc0 : BitVec 64) (mem0 : Memory) (s : State) (tr : List Effect) : Prop :=
  s.mem = mem0 ∧
  s.readReg64 Reg.x2 = 1#64 ∧
  ( (s.status = .Running ∧ s.pc = pc0 ∧ s.readReg64 Reg.x8 = SYS_READ ∧ ¬ eofSeen tr) ∨
    (s.status = .Running ∧ s.pc = pc0 + 4#64 ∧ s.readReg64 Reg.x8 = SYS_READ ∧
      s.readReg64 Reg.x0 = 0#64 ∧ ¬ eofSeen tr) ∨
    (s.status = .Running ∧ s.pc = pc0 + 8#64 ∧ s.readReg64 Reg.x8 = SYS_READ ∧
      ((s.readReg64 Reg.x0 = 1#64 ∧ ¬ eofSeen tr) ∨
       (s.readReg64 Reg.x0 = 0#64 ∧ eofSeen tr))) ∨
    (s.status = .Running ∧ s.pc = pc0 + 12#64 ∧ s.readReg64 Reg.x8 = SYS_READ ∧ ¬ eofSeen tr) ∨
    (s.status = .Running ∧ s.pc = pc0 + 16#64 ∧ s.readReg64 Reg.x0 = 0#64 ∧ eofSeen tr) ∨
    (s.status = .Running ∧ s.pc = pc0 + 20#64 ∧ s.readReg64 Reg.x0 = 0#64 ∧
      s.readReg64 Reg.x8 = SYS_EXIT ∧ eofSeen tr) ∨
    (s.status = .Exited 0#64 ∧ eofSeen tr ∧ (.exit 0#64 : SyscallEvent) ∈ syscallTrace tr) )

private theorem hangup_step_ex_svc_read {pc0 : BitVec 64} {mem0 : Memory}
    (hcode : HangupCodeLoaded pc0 mem0) {s : State}
    (hrun : s.status = .Running) (hm : s.mem = mem0) (hpc : s.pc = pc0 + 4#64)
    (hnr : s.readReg64 Reg.x8 = SYS_READ) :
    ∃ s', Step hangupProg s s' := by
  refine ⟨{ wrapSvcState s ((s.writeReg64 Reg.x0 0#64).setPC (s.pc + 4#64)) with sve := s.sve },
    Step.exec_svc hrun (by rw [hm, hpc]; exact hcode.f4) ?_⟩
  refine ⟨(s.writeReg64 Reg.x0 0#64).setPC (s.pc + 4#64), s.sve, ?_, rfl, rfl⟩
  rw [dispatch_hangup_read hnr]
  exact Or.inr rfl

private theorem hangup_step_ex_svc_exit {pc0 : BitVec 64} {mem0 : Memory}
    (hcode : HangupCodeLoaded pc0 mem0) {s : State}
    (hrun : s.status = .Running) (hm : s.mem = mem0) (hpc : s.pc = pc0 + 20#64)
    (hnr : s.readReg64 Reg.x8 = SYS_EXIT) :
    ∃ s', Step hangupProg s s' := by
  refine ⟨{ wrapSvcState s (execExit s) with sve := s.sve },
    Step.exec_svc hrun (by rw [hm, hpc]; exact hcode.f20) ?_⟩
  refine ⟨execExit s, s.sve, ?_, rfl, rfl⟩
  rw [dispatch_hangup_exit hnr]

private theorem hangup_inv_step {pc0 : BitVec 64} {mem0 : Memory}
    (hcode : HangupCodeLoaded pc0 mem0) {s s' : State} {tr : List Effect}
    (hinv : HangupInv pc0 mem0 s tr) (hst : Step hangupProg s s') :
    HangupInv pc0 mem0 s' (tr ++ stepEffects hangupProg s s') := by
  rcases hinv with ⟨hm, hx2, hcases⟩
  rcases hcases with
    ⟨hrun, hpc, hx8, hneof⟩ | ⟨hrun, hpc, hx8, hx0, hneof⟩ |
    ⟨hrun, hpc, hx8, hx0case⟩ | ⟨hrun, hpc, hx8, hneof⟩ |
    ⟨hrun, hpc, hx0, heof⟩ | ⟨hrun, hpc, hx0, hx8, heof⟩ |
    ⟨hex, _, _⟩
  · -- pc0 + 0: MOVZ X0, #0
    have hfetch : hangupProg.fetchMem s.mem s.pc = some (.moveWide .W64 .MOVZ .x0 0#16 0) := by
      rw [hm, hpc]; exact hcode.f0
    have hsysc : syscallTrace (stepEffects hangupProg s s') = [] :=
      syscallTrace_stepEffects_of_fetch_ne_svc hfetch (by decide)
    cases hst with
    | exec _ hf _ =>
      rw [hfetch] at hf; injection hf with hi; subst hi
      refine ⟨hm, ?_, Or.inr (Or.inl ⟨hrun, ?_, ?_, ?_, ?_⟩)⟩
      · simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx2
      · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.advancePC, hpc]
      · simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx8
      · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg64, CpuState.advancePC, RegFile.read, RegFile.write]
      · rwa [eofSeen_append_nil_sysc hsysc]
    | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · -- pc0 + 4: SVC #0 (SYS_READ)
    have hfetch : hangupProg.fetchMem s.mem s.pc = some (.system false 0#16) := by
      rw [hm, hpc]; exact hcode.f4
    cases hst with
    | exec _ hf hne => rw [hfetch] at hf; injection hf with hi; exact absurd hi.symm hne
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
    | exec_svc _ _ hsvc =>
      obtain ⟨ret, sve', hret, _, rfl⟩ := evalSvc_hangupRead hx8 hsvc
      let sNext : State := { (s.writeReg64 Reg.x0 ret).setPC (s.pc + 4#64) with sve := sve' }
      have hrun' : sNext.status = .Running := hrun
      have hsysc : syscallTrace (stepEffects hangupProg s sNext) = [.read 0#32 1 ret] := by
        rw [syscallTrace_stepEffects_svc hfetch,
          syscallTrace_linuxSvcEffects_read hrun' hx8]
        have hw0 : s.readReg32 Reg.x0 = 0#32 := by
          simp [CpuState.readReg32, hx0]
        have hr0 : sNext.readReg64 Reg.x0 = ret := by
          simp [sNext, CpuState.readReg64, CpuState.writeReg64, CpuState.setPC,
            RegFile.read, RegFile.write]
        rw [hw0, hx2, hr0]; rfl
      have hpc' : s.pc + 4#64 = pc0 + 8#64 := by rw [hpc, BitVec.add_assoc]; rfl
      refine ⟨hm, ?_, Or.inr (Or.inr (Or.inl ⟨hrun, hpc', ?_, ?_⟩))⟩
      · simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setPC,
          RegFile.read, RegFile.write] using hx2
      · simpa [CpuState.readReg64, CpuState.writeReg64, CpuState.setPC,
          RegFile.read, RegFile.write] using hx8
      · rcases hret with rfl | rfl
        · left
          refine ⟨by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setPC,
            RegFile.read, RegFile.write], ?_⟩
          rintro ⟨c, _, hmem⟩
          rw [syscallTrace_append, hsysc, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | hEq
          · exact hneof ⟨c, ‹_›, hmem⟩
          · injection hEq with _ _ h01; cases h01
        · right
          refine ⟨by simp [CpuState.readReg64, CpuState.writeReg64, CpuState.setPC,
            RegFile.read, RegFile.write],
            ⟨1, Nat.zero_lt_one, ?_⟩⟩
          rw [syscallTrace_append, hsysc, List.mem_append, List.mem_singleton]
          exact Or.inr rfl
  · -- pc0 + 8: CBZ X0, +8
    have hfetch : hangupProg.fetchMem s.mem s.pc = some (.cbz .W64 false .x0 8#64) := by
      rw [hm, hpc]; exact hcode.f8
    have hsysc : syscallTrace (stepEffects hangupProg s s') = [] :=
      syscallTrace_stepEffects_of_fetch_ne_svc hfetch (by decide)
    cases hst with
    | exec _ hf _ =>
      rw [hfetch] at hf; injection hf with hi; subst hi
      rcases hx0case with ⟨hx0, hneof⟩ | ⟨hx0, heof⟩
      · -- x0 = 1 ≠ 0: fall through to pc0 + 12
        have hstep : execInstPure (.cbz .W64 false .x0 8#64) s = s.advancePC := by
          simp [execInstPure, CpuState.readReg, hx0]
        rw [hstep]
        refine ⟨hm, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨hrun, ?_, ?_, ?_⟩)))⟩
        · simpa [CpuState.advancePC, CpuState.readReg64] using hx2
        · simp [CpuState.advancePC, hpc, BitVec.add_assoc]
        · simpa [CpuState.advancePC, CpuState.readReg64] using hx8
        · rw [hstep] at hsysc; rwa [eofSeen_append_nil_sysc hsysc]
      · -- x0 = 0: branch to pc0 + 16
        have hstep : execInstPure (.cbz .W64 false .x0 8#64) s = s.setPC (s.pc + 8#64) := by
          simp [execInstPure, CpuState.readReg, hx0]
        rw [hstep]
        refine ⟨hm, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hrun, ?_, ?_, ?_⟩))))⟩
        · simpa [CpuState.setPC, CpuState.readReg64] using hx2
        · simp [CpuState.setPC, hpc, BitVec.add_assoc]
        · simpa [CpuState.setPC, CpuState.readReg64] using hx0
        · exact eofSeen_append_left heof
    | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · -- pc0 + 12: B -12 (jump back to pc0)
    have hfetch : hangupProg.fetchMem s.mem s.pc = some (.b (-12#64)) := by
      rw [hm, hpc]; exact hcode.f12
    have hsysc : syscallTrace (stepEffects hangupProg s s') = [] :=
      syscallTrace_stepEffects_of_fetch_ne_svc hfetch (by decide)
    cases hst with
    | exec _ hf _ =>
      rw [hfetch] at hf; injection hf with hi; subst hi
      have hpc' : s.pc + (-12#64) = pc0 := by
        rw [hpc, BitVec.add_assoc]
        exact BitVec.add_zero pc0
      have hstep : execInstPure (.b (-12#64)) s = s.setPC pc0 := by
        change s.setPC (s.pc + (-12#64)) = s.setPC pc0
        rw [hpc']
      rw [hstep]
      refine ⟨hm, ?_, Or.inl ⟨hrun, rfl, ?_, ?_⟩⟩
      · simpa [CpuState.setPC, CpuState.readReg64] using hx2
      · simpa [CpuState.setPC, CpuState.readReg64] using hx8
      · rw [hstep] at hsysc; rwa [eofSeen_append_nil_sysc hsysc]
    | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · -- pc0 + 16: MOVZ X8, #93 (SYS_EXIT)
    have hfetch : hangupProg.fetchMem s.mem s.pc = some (.moveWide .W64 .MOVZ .x8 93#16 0) := by
      rw [hm, hpc]; exact hcode.f16
    cases hst with
    | exec _ hf _ =>
      rw [hfetch] at hf; injection hf with hi; subst hi
      refine ⟨hm, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hrun, ?_, ?_, ?_, ?_⟩)))))⟩
      · simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx2
      · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.advancePC, hpc, BitVec.add_assoc]
      · simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0
      · simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg64, CpuState.advancePC, RegFile.read, RegFile.write, SYS_EXIT]
      · exact eofSeen_append_left heof
    | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · -- pc0 + 20: SVC #0 (SYS_EXIT with X0 = 0)
    have hfetch : hangupProg.fetchMem s.mem s.pc = some (.system false 0#16) := by
      rw [hm, hpc]; exact hcode.f20
    cases hst with
    | exec _ hf hne => rw [hfetch] at hf; injection hf with hi; exact absurd hi.symm hne
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
    | exec_svc _ _ hsvc =>
      have hex' : s'.status = .Exited 0#64 := by
        have h := evalSvc_hangupExit hx8 hsvc
        rw [hx0] at h; exact h
      have hsysc : syscallTrace (stepEffects hangupProg s s') = [.exit 0#64] := by
        rw [syscallTrace_stepEffects_svc hfetch, syscallTrace_linuxSvcEffects_exit hex']
      rcases hsvc with ⟨sRaw, sve', hrel, _, rfl⟩
      rw [dispatch_hangup_exit hx8] at hrel
      subst hrel
      refine ⟨by rw [← hm]; exact wrapSvcState_mem_eq rfl, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hex', eofSeen_append_left heof, ?_⟩)))))⟩
      · simpa [wrapSvcState, execExit, AsmCore.execExit, AsmCore.SyscallResult.halt,
          CpuState.readReg64] using hx2
      · rw [syscallTrace_append, hsysc, List.mem_append, List.mem_singleton]
        exact Or.inr rfl
  · -- Already exited: no step is possible
    have hrun := step_status_running hst
    rw [hex] at hrun; cases hrun

/-- Once `HangupInv` holds and `eofSeen tr` holds, `hangupProg` reaches a clean exit `0`
    (`ProcessRunsTo`) in at most 3 steps, logging `.exit 0#64` (if not already exited). -/
private theorem hangup_reaches_exit {pc0 : BitVec 64} {mem0 : Memory}
    (hcode : HangupCodeLoaded pc0 mem0) {s : State} {tr : List Effect}
    (hinv : HangupInv pc0 mem0 s tr) (heof : eofSeen tr) :
    ProcessRunsTo hangupProg s
      (fun out => out.exitCode = 0#64 ∧ out.signal = none)
      (fun _ => False)
      (fun _ delta => (.exit 0#64 : SyscallEvent) ∈ syscallTrace (tr ++ delta)) := by
  have step_exit : ∀ {u : State} {t : List Effect},
      u.status = .Running → u.mem = mem0 → u.pc = pc0 + 20#64 →
      u.readReg64 Reg.x0 = 0#64 → u.readReg64 Reg.x8 = SYS_EXIT →
      StepReachesTrace hangupProg (fun sf trf =>
        (∃ out, ProcessTerminatedOutcome sf out ∧
          (out.exitCode = 0#64 ∧ out.signal = none) ∧
          (.exit 0#64 : SyscallEvent) ∈ syscallTrace (tr ++ trf)) ∨
        (sf.status = .OutOfMemory ∧ False)) u t := by
    intro u t hrun hm hpc hx0 hx8
    refine StepReachesTrace.step hrun (hangup_step_ex_svc_exit hcode hrun hm hpc hx8) fun u' hst => ?_
    have hfetch : hangupProg.fetchMem u.mem u.pc = some (.system false 0#16) := by
      rw [hm, hpc]; exact hcode.f20
    cases hst with
    | exec _ hf hne => rw [hfetch] at hf; injection hf with hi; exact absurd hi.symm hne
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
    | exec_svc _ _ hsvc =>
      have hex' : u'.status = .Exited 0#64 := by
        have h := evalSvc_hangupExit hx8 hsvc
        rw [hx0] at h; exact h
      have hsysc : syscallTrace (stepEffects hangupProg u u') = [.exit 0#64] := by
        rw [syscallTrace_stepEffects_svc hfetch, syscallTrace_linuxSvcEffects_exit hex']
      refine StepReachesTrace.here (Or.inl ⟨ProcessOutcome.ofOsState 0#64 u'.os,
        Or.inl ⟨0#64, hex', rfl⟩, ⟨rfl, rfl⟩, ?_⟩)
      rw [syscallTrace_append, syscallTrace_append, hsysc]
      simp
  have step_movz_exit : ∀ {u : State} {t : List Effect},
      u.status = .Running → u.mem = mem0 → u.pc = pc0 + 16#64 →
      u.readReg64 Reg.x0 = 0#64 →
      StepReachesTrace hangupProg (fun sf trf =>
        (∃ out, ProcessTerminatedOutcome sf out ∧
          (out.exitCode = 0#64 ∧ out.signal = none) ∧
          (.exit 0#64 : SyscallEvent) ∈ syscallTrace (tr ++ trf)) ∨
        (sf.status = .OutOfMemory ∧ False)) u t := by
    intro u t hrun hm hpc hx0
    have hfetch : hangupProg.fetchMem u.mem u.pc = some (.moveWide .W64 .MOVZ .x8 93#16 0) := by
      rw [hm, hpc]; exact hcode.f16
    refine StepReachesTrace.step hrun ⟨_, Step.exec hrun hfetch (by decide)⟩ fun u' hst => ?_
    cases hst with
    | exec _ hf _ =>
      rw [hfetch] at hf; injection hf with hi; subst hi
      exact step_exit hrun hm
        (by simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.advancePC, hpc, BitVec.add_assoc])
        (by simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0)
        (by simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
          CpuState.readReg64, CpuState.advancePC, RegFile.read, RegFile.write, SYS_EXIT])
    | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  rcases hinv with ⟨hm, _, hcases⟩
  rcases hcases with
    ⟨_, _, _, hneof⟩ | ⟨_, _, _, _, hneof⟩ | ⟨hrun, hpc, _, hx0case⟩ | ⟨_, _, _, hneof⟩ |
    ⟨hrun, hpc, hx0, _⟩ | ⟨hrun, hpc, hx0, hx8, _⟩ | ⟨hex, _, hexTr⟩
  · exact absurd heof hneof
  · exact absurd heof hneof
  · rcases hx0case with ⟨_, hneof⟩ | ⟨hx0, _⟩
    · exact absurd heof hneof
    · have hfetch : hangupProg.fetchMem s.mem s.pc = some (.cbz .W64 false .x0 8#64) := by
        rw [hm, hpc]; exact hcode.f8
      refine StepReachesTrace.step hrun ⟨_, Step.exec hrun hfetch (by decide)⟩ fun s' hst => ?_
      cases hst with
      | exec _ hf _ =>
        rw [hfetch] at hf; injection hf with hi; subst hi
        have hstep : execInstPure (.cbz .W64 false .x0 8#64) s = s.setPC (s.pc + 8#64) := by
          simp [execInstPure, CpuState.readReg, hx0]
        rw [hstep]
        exact step_movz_exit hrun hm
          (by simp [CpuState.setPC, hpc, BitVec.add_assoc])
          (by simpa [CpuState.setPC, CpuState.readReg64] using hx0)
      | exec_svc _ hf _ => rw [hfetch] at hf; cases hf
      | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · exact absurd heof hneof
  · exact step_movz_exit hrun hm hpc hx0
  · exact step_exit hrun hm hpc hx0 hx8
  · exact StepReachesTrace.here (Or.inl ⟨ProcessOutcome.ofOsState 0#64 s.os,
      Or.inl ⟨0#64, hex, rfl⟩, ⟨rfl, rfl⟩, by simpa using hexTr⟩)

/-- End-to-end concrete hangup theorem proved through `processPartialRunsTo_of_inv_eff` and
    `responsive_of_processRunsTo`:
    1. Every exiting run exits cleanly with status `0` and has seen client hangup (`eofSeen tr`).
    2. At every reachable `(s, tr)`, the server never stops before `eofSeen tr`.
    3. At every reachable `(s, tr)`, once `eofSeen tr` holds, every execution branch reaches a
       clean exit `0` with `.exit 0#64 ∈ syscallTrace tr'` in finitely many steps (`Responsive`). -/
theorem hangup_server_partialRunsTo {pc0 : BitVec 64} {s0 : State}
    (hcode : HangupCodeLoaded pc0 s0.mem)
    (hrun0 : s0.status = .Running)
    (hpc0 : s0.pc = pc0)
    (hx2 : s0.readReg64 Reg.x2 = 1#64)
    (hx8 : s0.readReg64 Reg.x8 = SYS_READ) :
    ProcessPartialRunsTo hangupProg s0
      (post := fun out => out.exitCode = 0#64 ∧ out.signal = none)
      (oom := fun _ => False)
      (tracePost := fun _ tr => eofSeen tr)
      (always := fun s tr =>
        (s.status ≠ .Running → eofSeen tr) ∧
        Responsive hangupProg
          (fun _ tr (_ : Unit) => eofSeen tr)
          (fun _ _ _ s' tr' =>
            ∃ out, ProcessTerminatedOutcome s' out ∧
              out.exitCode = 0#64 ∧ out.signal = none ∧
              (.exit 0#64 : SyscallEvent) ∈ syscallTrace tr')
          s tr) := by
  refine processPartialRunsTo_of_inv_eff (Inv := HangupInv pc0 s0.mem)
    ⟨rfl, hx2, Or.inl ⟨hrun0, hpc0, hx8, not_eofSeen_nil⟩⟩
    (fun _ _ _ hinv hst => hangup_inv_step hcode hinv hst)
    (fun s tr hinv => ?_)
    (fun s tr hinv => ?_)
  · refine ⟨?_, ?_⟩
    · intro hnr
      rcases hinv with ⟨_, _, hcases⟩
      rcases hcases with
        ⟨hrun, _, _, _⟩ | ⟨hrun, _, _, _, _⟩ | ⟨hrun, _, _, _⟩ | ⟨hrun, _, _, _⟩ |
        ⟨hrun, _, _, _⟩ | ⟨hrun, _, _, _, _⟩ | ⟨_, heof, _⟩
      · exact absurd hrun hnr
      · exact absurd hrun hnr
      · exact absurd hrun hnr
      · exact absurd hrun hnr
      · exact absurd hrun hnr
      · exact absurd hrun hnr
      · exact heof
    · exact responsive_of_processRunsTo
        (fun _ heof => hangup_reaches_exit hcode hinv heof)
        (fun _ _ out _ _ hterm hout hexTr => ⟨out, hterm, hout.1, hout.2, hexTr⟩)
  · rcases hinv with ⟨hm, _, hcases⟩
    rcases hcases with
      ⟨hrun, hpc, _, _⟩ | ⟨hrun, hpc, hx8, _, _⟩ | ⟨hrun, hpc, _, _⟩ |
      ⟨hrun, hpc, _, _⟩ | ⟨hrun, hpc, _, _⟩ | ⟨hrun, hpc, _, hx8, _⟩ | ⟨hex, heof, _⟩
    · exact Or.inr (Or.inr ⟨hrun, _, Step.exec hrun (by rw [hm, hpc]; exact hcode.f0) (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hrun, hangup_step_ex_svc_read hcode hrun hm hpc hx8⟩)
    · exact Or.inr (Or.inr ⟨hrun, _, Step.exec hrun (by rw [hm, hpc]; exact hcode.f8) (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hrun, _, Step.exec hrun (by rw [hm, hpc]; exact hcode.f12) (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hrun, _, Step.exec hrun (by rw [hm, hpc]; exact hcode.f16) (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hrun, hangup_step_ex_svc_exit hcode hrun hm hpc hx8⟩)
    · exact Or.inl ⟨ProcessOutcome.ofOsState 0#64 s.os, Or.inl ⟨0#64, hex, rfl⟩, ⟨rfl, rfl⟩, heof⟩

end AtomSep.Testing.ReactiveServerEff
