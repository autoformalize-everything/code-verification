/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Process.ElfInit

/-!
# Generic `Arm64.Program` (`ExecAtProg`, `ReachesProg`, `AbiCallOkProg`) Regression Tests

- **Layer / Role**: Regression test suite (`ProofLib:Testing`, imports only `ProofLib.Logic` and
  `ProofLib.Process.ElfInit` — zero `Iris` imports).
- **Purpose**: Exercises:
  1. Negative sealing checks (`#guard_msgs`) confirming `SepProp`, `ExecAtProg`, and `ReachesProg`
     remain sealed against external unfolding.
  2. A synthetic `mprotect(RW → RX)` custom `Program` (`dynloadTestProg`) extending
     `Program.pureMem` only on states where `Program.pureMem` traps with `.Exception`.
  3. `ReachesProg.{refl, bind, frame, conseq, mono_exit}`, `AbiCallOkProg.{of_abiCallOk, frame,
     mono_exit, step_bl}`, `reaches_lift_prog`, and `execAt_lift_prog`.
  4. `reachesProg_of_stepReaches_bupd` (with ghost `|==>` update), `ReachesProg.step_mprotect_rw_to_rx`,
     `execAtProg_step_mprotect_rw_to_rx`, `ReachesProg.of_pure_stepReaches`, and
     `execAtProg_of_pure_stepReaches` (including dynamic codegen → `mprotect(RW → RX)` →
     executing the newly-frozen `codeAt` buffer → clean `SYS_exit`).
  5. `stateBaseWorld_adequacy_prog`, `elf_loadState_adequacy_prog`, and
     `elfRunsTo_of_loadState_reaches_prog` producing trusted `ProcessRunsTo` / `ElfRunsTo`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.ExecAtProg

open Arm64 Arm64.Process AsmCore

/-! ## 1. Negative Sealing Checks (`#guard_msgs`) -/

/--
error: Tactic `unfold` failed to unfold `ExecAtProg` in
  ExecAtProg prog hstep onExit pc = ExecAtProg prog hstep onExit pc
-/
#guard_msgs in
example (prog : Program) (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    ExecAtProg prog hstep onExit pc = ExecAtProg prog hstep onExit pc := by
  unfold ExecAtProg

/--
error: Tactic `unfold` failed to unfold `ReachesProg` in
  ReachesProg prog hstep onExit pc P post
-/
#guard_msgs in
example (prog : Program) (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp)
    (h : ReachesProg prog hstep onExit pc P post) :
    ReachesProg prog hstep onExit pc P post := by
  unfold ReachesProg
  exact h

/--
error: Unknown constant `AtomSep.SepProp.mk`
-/
#guard_msgs in
#check SepProp.mk

/-! ## 2. Synthetic Custom `Program` Supporting `mprotect(RW → RX)` -/

/-- Mark every byte in `[base, base + len)` as `Perm.rx` while preserving bytes, `isLazyFree`,
    `isAnon`, and all addresses outside `[base, base + len)`. -/
def markRangeRx (m : Memory) (base : BitVec 64) (len : Nat) : Memory where
  cells a :=
    if (a - base).toNat < len then
      match m.cells a with
      | some (some (_, v), b) => some (some (Perm.rx, v), b)
      | other => other
    else
      m.cells a

/-- Predicate for a custom `SYS_mprotect(base, len, PROT_READ | PROT_EXEC)` call on a state where
    `Syscall.standard` traps with `.Exception` and `[addr, addr + size)` is mapped `Perm.rw`. -/
def isMprotectRwToRx (s : State) : Prop :=
  (∀ s1, Syscall.standard s s1 → ∃ msg, s1.status = .Exception msg) ∧
  let addr := s.readReg64 .x0
  let len := (s.readReg64 .x1).toNat
  let size := AsmCore.pageAlignUp len
  s.readReg64 .x8 = SYS_MPROTECT ∧
  s.readReg64 .x2 = MMAP_PROT_RX ∧
  addr.toNat % PAGE_SIZE = 0 ∧
  0 < len ∧
  addr.toNat + size ≤ USER_VA_LIMIT ∧
  (∀ i, i < size →
    let a := addr + BitVec.ofNat 64 i
    s.mem.perm a = some Perm.rw ∧ s.mem.isLazyFree a = false)

/-- Next state produced by `mprotect(RW → RX)`: updates `[addr, addr + size)` to `Perm.rx`, sets
    `x0 := 0`, and advances `pc` by `4`. -/
def execMprotectRwToRxState (s : State) : State :=
  let addr := s.readReg64 .x0
  let size := AsmCore.pageAlignUp (s.readReg64 .x1).toNat
  let s1 := s.setMem (markRangeRx s.mem addr size)
  let s2 := s1.writeReg64 .x0 0#64
  { s2 with pc := s.pc + 4#64 }

/-- Custom `SyscallRel` that handles `mprotect(RW → RX)` on trapped RW ranges and otherwise
    delegates to `Syscall.standard`. -/
def dynloadTestSvc : Syscall.SyscallRel := fun s s' =>
  (isMprotectRwToRx s ∧ s' = execMprotectRwToRxState s) ∨
  (¬ isMprotectRwToRx s ∧ Syscall.standard s s')

/-- Custom `Arm64.Program` extending `Program.pureMem` with `mprotect(RW → RX)`. -/
def dynloadTestProg : Program := Program.pureWithSvc dynloadTestSvc

/-- `dynloadTestProg` can step from every `.Running` state. -/
theorem dynloadTestProg_total :
    ∀ s : State, s.status = .Running → ∃ s', Step dynloadTestProg s s' := by
  intro s hrun
  cases hfetch : dynloadTestProg.fetchMem s.mem s.pc with
  | none => exact ⟨_, Step.halt_unmapped hrun hfetch⟩
  | some inst =>
    by_cases hsvc : inst = .system false 0#16
    · subst hsvc
      by_cases hm : isMprotectRwToRx s
      · refine ⟨{ wrapSvcState s (execMprotectRwToRxState s) with sve := s.sve },
          Step.exec_svc hrun hfetch ⟨execMprotectRwToRxState s, s.sve, Or.inl ⟨hm, rfl⟩, rfl, rfl⟩⟩
      · obtain ⟨sRaw, hstd⟩ := syscall_standard_exists s
        exact ⟨{ wrapSvcState s sRaw with sve := s.sve },
          Step.exec_svc hrun hfetch ⟨sRaw, s.sve, Or.inr ⟨hm, hstd⟩, rfl, rfl⟩⟩
    · exact ⟨execInstPure inst s, Step.exec hrun hfetch hsvc⟩

/-- `Step dynloadTestProg` agrees with `Step Program.pureMem` on all states whose
    `Program.pureMem`-successors are non-`.Exception`. -/
theorem dynloadTestProg_agree_nonExc :
    ∀ s : State,
      (∀ s1, Step Program.pureMem s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', Step dynloadTestProg s s' → Step Program.pureMem s s' := by
  intro s hnoexc s' hs'
  cases hs' with
  | exec hrun hfetch hnot => exact Step.exec hrun hfetch hnot
  | halt_unmapped hrun hfetch => exact Step.halt_unmapped hrun hfetch
  | exec_svc hrun hfetch hsvc =>
    rcases hsvc with ⟨sRaw, sve, hrel, heq1, heq2⟩
    rcases hrel with ⟨hm, _⟩ | ⟨_, hstd⟩
    · obtain ⟨sStd, hstd⟩ := syscall_standard_exists s
      obtain ⟨msg, hmsg⟩ := hm.1 sStd hstd
      have hstep_std : Step Program.pureMem s { wrapSvcState s sStd with sve := s.sve } :=
        Step.exec_svc hrun hfetch ⟨sStd, s.sve, hstd, rfl, rfl⟩
      have hne := hnoexc _ hstep_std msg
      exact False.elim (hne (by simpa [wrapSvcState] using hmsg))
    · exact Step.exec_svc hrun hfetch ⟨sRaw, sve, hstd, heq1, heq2⟩

/-! ## 3. Core Combinators & `Reaches`/`AbiCallOk` Lifting Tests -/

/-- `ReachesProg.{refl, bind, frame, conseq, mono_exit}` compose cleanly over any `prog`. -/
theorem reachesProg_combinators_test (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (pc : BitVec 64) (P R : SepProp) [SepNoStop P] [SepNoStop R] :
    ReachesProg prog hstep (fun _ => True) pc (P ∗ R) (fun pc' => ⌜pc' = pc⌝ ∗ P ∗ R) := by
  have h1 : ReachesProg prog hstep (fun _ => False) pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) :=
    ReachesProg.refl (fun _ => False) pc P
  have h2 := ReachesProg.frame R h1
  have h3 : ReachesProg prog hstep (fun _ => False) pc (P ∗ R) (fun pc' => ⌜pc' = pc⌝ ∗ P ∗ R) :=
    ReachesProg.bind h2 fun pc1 =>
      ReachesProg.conseq (P' := (⌜pc1 = pc⌝ ∗ P) ∗ R)
        (post' := fun pc' => ⌜pc' = pc1⌝ ∗ ((⌜pc1 = pc⌝ ∗ P) ∗ R))
        (post := fun pc' => ⌜pc' = pc⌝ ∗ P ∗ R)
        Entails.rfl
        (fun pc' => by
          refine pure_sepConj_elim_left fun hpc' => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hpc1 => ?_
          subst hpc'; subst hpc1
          exact pure_sepConj_intro_left rfl Entails.rfl)
        (ReachesProg.refl (fun _ => False) pc1 ((⌜pc1 = pc⌝ ∗ P) ∗ R))
  exact ReachesProg.mono_exit (fun _ hf => False.elim hf) h3

/-- `ADD x0, x0, #1` (`0x91000400`) + `RET` (`0xd65f03c0`) proved in `Reaches` under
    `Program.pureMem`, lifted to `AbiCallOkProg` for `dynloadTestProg`. -/
@[expose] def add1Word : BitVec 32 := 0x91000400#32
@[expose] def retWord  : BitVec 32 := 0xd65f03c0#32

private theorem decode_add1Word :
    Arm64.decode add1Word = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) := by
  decide

private theorem decode_retWord :
    Arm64.decode retWord = some (.ret (.gpr 30#5)) := by
  decide

@[expose] def add1Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64 ∧ rb'.x8 = rb.x8⌝

instance (rb : MachineRegs) : SepNoStop (add1Spec.pre rb) := by
  dsimp only [add1Spec]; infer_instance

instance (rb rb' : MachineRegs) : SepNoStop (add1Spec.post rb rb') := by
  dsimp only [add1Spec]; infer_instance

private theorem add1_abiCallOk (entry : BitVec 64) (halign : entry.toNat % 4 = 0) :
    AbiCallOk (fun _ => False) entry
      (codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord))
      add1Spec .sysv := by
  refine AbiCallOk.of_exact_stack fun rb _ => ?_
  dsimp only [add1Spec]
  rw [stackBelow_zero, sepConj_emp, sepConj_emp]
  have hcode1 :
      (codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord)) ⊢
        codeAt entry (leBytes32 add1Word) := sepConj_elim_left _ _
  have hcode2 :
      (codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord)) ⊢
        codeAt (entry + 4#64) (leBytes32 retWord) := sepConj_elim_right _ _
  have hev1 : evalPureInstr? entry (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) rb =
      some (entry + 4#64, { rb with x0 := rb.x0 + 1#64 }) := rfl
  have halign4 : (entry + 4#64).toNat % 4 = 0 := by
    have : entry.toNat % 4 = 0 := halign
    bv_omega
  have hev2 : evalPureInstr? (entry + 4#64) (.ret (.gpr 30#5)) { rb with x0 := rb.x0 + 1#64 } =
      some (rb.x30, { rb with x0 := rb.x0 + 1#64 }) := rfl
  have hstep1 := Reaches.step_pure_in_ctx (R := emp) hcode1 halign decode_add1Word hev1
    (Reaches.step_pure_in_ctx (R := emp) hcode2 halign4 decode_retWord hev2
      (Reaches.refl (fun _ => False) rb.x30 _))
  refine Reaches.conseq (Entails.of_eq (by simp only [sepConj_emp])) (fun pc' => ?_) hstep1
  refine pure_sepConj_elim_left fun hpc' => pure_sepConj_intro_left hpc' ?_
  have hdrop :
      ((codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord)) ∗
        regsOwn { rb with x0 := rb.x0 + 1#64 } ∗ emp) ⊢
      regsOwn { rb with x0 := rb.x0 + 1#64 } := by
    simp only [sepConj_emp]; exact sepConj_elim_right _ _
  refine Entails.trans hdrop ?_
  let rb' : MachineRegs := { rb with x0 := rb.x0 + 1#64 }
  refine Entails.trans
    (pure_sepConj_intro_left (φ := CalleeSavedPreservedFor .sysv rb rb')
      (by simp only [CalleeSavedPreservedFor]; constructor <;> rfl) ?_)
    (sepExists_intro (fun r => ⌜CalleeSavedPreservedFor .sysv rb r⌝ ∗ regsOwn r ∗ emp ∗
      ⌜r.x0 = rb.x0 + 1#64 ∧ r.x8 = rb.x8⌝) rb')
  have hpost :
      regsOwn rb' ⊢ (regsOwn rb' ∗ emp ∗ ⌜rb'.x0 = rb.x0 + 1#64 ∧ rb'.x8 = rb.x8⌝) := by
    simp only [emp_sepConj]
    exact Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl) (Entails.of_eq (sepConj_comm _ _))
  exact hpost

/-- Lifting an `AbiCallOk` (`Program.pureMem`) leaf to `AbiCallOkProg` for `dynloadTestProg`,
    framing an invariant, and weakening `onExit`. -/
theorem add1_abiCallOkProg_lift (entry : BitVec 64) (halign : entry.toNat % 4 = 0)
    (onExit : ProcessOutcome → Prop) (R : SepProp) :
    AbiCallOkProg dynloadTestProg dynloadTestProg_total onExit entry
      (codeAt entry (leBytes32 add1Word) ∗ codeAt (entry + 4#64) (leBytes32 retWord))
      (add1Spec.frame R) .sysv := by
  have h1 : AbiCallOkProg dynloadTestProg dynloadTestProg_total (fun _ => False) entry _ add1Spec .sysv :=
    AbiCallOkProg.of_abiCallOk dynloadTestProg dynloadTestProg_total dynloadTestProg_agree_nonExc
      (add1_abiCallOk entry halign)
  have h2 := AbiCallOkProg.mono_exit (onExit2 := onExit) (fun _ hf => False.elim hf) h1
  exact AbiCallOkProg.frame R h2

/-! ## 4. End-to-End `mprotect(RW → RX)` + Pure `StepReaches` + Ghost `bupd` + Adequacy Tests -/

/-- Test exercising `reachesProg_of_stepReaches_bupd` with a ghost-state `|==>` allocation,
    chaining a `StepReaches` transition with dynamic ghost-state updates. -/
theorem reachesProg_of_stepReaches_bupd_ghost_test (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb : MachineRegs) :
    ReachesProg prog hstep onExit pc (regsOwn rb)
      (fun pc' => ⌜pc' = pc⌝ ∗ regsOwn rb ∗ ∃ₛ γ, ghostExclNat γ 42) := by
  have hmain := reachesProg_of_stepReaches_bupd (prog := prog) (hstep := hstep)
    (onExit := onExit) (pc := pc) (rb := rb)
    (codes := []) (ros := []) (rws := []) (freezeRws := [])
    (done := fun s' => s'.pc = pc ∧ MachineRegs.ofState s' = rb)
    (post := fun pc' => ⌜pc' = pc⌝ ∗ regsOwn rb ∗ ∃ₛ γ, ghostExclNat γ 42)
    (fun s hrun hpc hrb _ _ _ _ _ _ =>
      StepReaches.here ⟨⟨hpc, hrb⟩, hrun, rfl, rfl, rfl,
        (fun _ h => by rcases h with ⟨_, hm, _⟩; exact nomatch hm),
        (fun _ h => by rcases h with ⟨_, hm, _⟩; exact nomatch hm),
        fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩)
    (fun s' ⟨hpc', hrb'⟩ => by
      simp only [codeRangesSep_nil, roRangesSep_nil, rwRangesSep_nil, frozenCodeRangesSep_nil, List.map]
      rw [hpc', hrb']
      simp only [emp_sepConj, sepConj_emp]
      have halloc : regsOwn rb ⊢ |==> (regsOwn rb ∗ ∃ₛ γ, ghostExclNat γ 42) :=
        (Entails.of_eq (sepConj_emp (regsOwn rb)).symm).trans
          ((sepConj_mono_right (regsOwn rb) (ghostExclNat_alloc 42)).trans (bupd_frame_l _ _))
      exact halloc.trans (bupd_mono (pure_sepConj_intro_left trivial Entails.rfl)))
  refine ReachesProg.mono_pre ?_ hmain
  simp only [codeRangesSep_nil, roRangesSep_nil, rwRangesSep_nil, emp_sepConj, sepConj_emp]
  exact Entails.rfl

/-- End-to-end test chaining:
    1. Pure zero-syscall `StepReaches dynloadTestProg` (`execAtProg_of_pure_stepReaches`) writing
       `add1Word ++ retWord` into a writable buffer while framing a disjoint resource `Rframe`,
    2. `mprotect(RW → RX)` (`execAtProg_step_mprotect_rw_to_rx`) freezing `ptsTo jitBase .full jitBytes`
       into persistent `codeAt jitBase jitBytes ∗ ptsTo jitBase .discarded jitBytes`,
    3. Executing the freshly frozen `codeAt jitBase jitBytes` via `AbiCallOkProg.of_abiCallOk`,
    4. Clean `SYS_exit` (`ExecAt.step_sys_exit`) lifted via `execAt_lift_prog`. -/
theorem dynload_codegen_mprotect_exec_exit_test
    (codegenPc mprotPc jitBase exitPc : BitVec 64)
    (hjit_align : jitBase.toNat % 4 = 0)
    (hexit_align : exitPc.toNat % 4 = 0)
    (rb0 rbAfterCodegen rbAfterMprot : MachineRegs)
    (oldJitBuf : List (BitVec 8))
    (hold_len : oldJitBuf.length = 8)
    (hcg_x0 : rbAfterMprot.x0 = 41#64)
    (hcg_x30 : rbAfterMprot.x30 = exitPc)
    (hcg_x8 : rbAfterMprot.x8 = SYS_EXIT)
    (hcg_sp : rbAfterMprot.sp.toNat % 16 = 0)
    (outBytes errBytes : List (BitVec 8))
    (entries : FsPath → Option FsEntry)
    (hcodegen : ∀ s : State,
      s.status = .Running →
      s.pc = codegenPc →
      MachineRegs.ofState s = rb0 →
      UserVaMappedMem s.mem →
      SigStateInvState s →
      memMatchesCodeRanges s.mem [] →
      memMatchesRoRanges s.mem [] →
      memMatchesRwRanges s.mem [(jitBase, oldJitBuf)] →
      StepReaches dynloadTestProg (fun s' =>
        (s'.pc = mprotPc ∧ MachineRegs.ofState s' = rbAfterCodegen ∧
         s'.mem.readBytes jitBase 8 = leBytes32 add1Word ++ leBytes32 retWord) ∧
        s'.status = .Running ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧
        (∀ a, inByteRanges [(jitBase, oldJitBuf)] a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, ¬ inByteRanges [(jitBase, oldJitBuf)] a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a)) s)
    (hmprot : ∀ s s' : State,
      s.status = .Running →
      s.pc = mprotPc →
      MachineRegs.ofState s = rbAfterCodegen →
      UserVaMappedMem s.mem →
      SigStateInvState s →
      (∀ i (hi : i < 4),
        let a := mprotPc + BitVec.ofNat 64 i
        s.mem.perm a = some Perm.rx ∧ s.mem.isLazyFree a = false ∧
        s.mem.read8 a = (leBytes32 svc0InstrWord)[i]'(by simp [leBytes32]; omega)) →
      (∀ i (hi : i < (leBytes32 add1Word ++ leBytes32 retWord).length),
        let a := jitBase + BitVec.ofNat 64 i
        s.mem.perm a = some Perm.rw ∧ s.mem.isLazyFree a = false ∧
        s.mem.read8 a = (leBytes32 add1Word ++ leBytes32 retWord)[i]) →
      Step dynloadTestProg s s' →
      s'.status = .Running ∧
      s'.pc = jitBase ∧
      MachineRegs.ofState s' = rbAfterMprot ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.os = s.os ∧
      s'.exclFails = s.exclFails ∧
      (∀ a, (a - jitBase).toNat < (leBytes32 add1Word ++ leBytes32 retWord).length →
        s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
        s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ a, ¬ (a - jitBase).toNat < (leBytes32 add1Word ++ leBytes32 retWord).length →
        s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
        s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a))
    (Rframe : SepProp) :
    (codeAt mprotPc (leBytes32 svc0InstrWord) ∗
     codeAt exitPc (leBytes32 svc0InstrWord) ∗
     regsOwn rb0 ∗
     ptsTo jitBase .full oldJitBuf ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries .discarded entries ∗
     Rframe) ⊢
      ExecAtProg dynloadTestProg dynloadTestProg_total (fun out => out.exitCode = 42#64) codegenPc := by
  let jitBytes : List (BitVec 8) := leBytes32 add1Word ++ leBytes32 retWord
  let R1 := codeAt mprotPc (leBytes32 svc0InstrWord) ∗ codeAt exitPc (leBytes32 svc0InstrWord) ∗
    stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .discarded entries ∗ Rframe
  -- Step 1: Pure `StepReaches` codegen writing `jitBytes` into `jitBase`
  have hpre1 :
      (codeAt mprotPc (leBytes32 svc0InstrWord) ∗ codeAt exitPc (leBytes32 svc0InstrWord) ∗
       regsOwn rb0 ∗ ptsTo jitBase .full oldJitBuf ∗
       stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .discarded entries ∗ Rframe) =
      (codeRangesSep [] ∗ roRangesSep [] ∗ regsOwn rb0 ∗ rwRangesSep [(jitBase, oldJitBuf)] ∗ R1) := by
    dsimp only [R1]
    simp only [codeRangesSep_nil, roRangesSep_nil, rwRangesSep_cons, rwRangesSep_nil,
      emp_sepConj, sepConj_emp]
    ac_rfl
  rw [hpre1]
  refine execAtProg_of_pure_stepReaches (hstep := dynloadTestProg_total) hcodegen fun s1 ⟨hpc1, hrb1, hbytes1⟩ => ?_
  rw [hpc1, hrb1]
  simp only [codeRangesSep_nil, roRangesSep_nil, rwRangesSep_cons, rwRangesSep_nil, List.map]
  rw [hold_len, hbytes1]
  -- Step 2: `mprotect(RW → RX)` freezing `ptsTo jitBase .full jitBytes`
  let R2 := codeAt exitPc (leBytes32 svc0InstrWord) ∗ stdoutStream outBytes ∗
    stderrStream errBytes ∗ fsEntries .discarded entries ∗ Rframe
  have hpre2 :
      (emp ∗ emp ∗ regsOwn rbAfterCodegen ∗ (ptsTo jitBase .full jitBytes ∗ emp) ∗ R1) =
      (codeAt mprotPc (leBytes32 svc0InstrWord) ∗ regsOwn rbAfterCodegen ∗
       ptsTo jitBase .full jitBytes ∗ R2) := by
    dsimp only [R1, R2, jitBytes]
    simp only [emp_sepConj, sepConj_emp]; ac_rfl
  rw [hpre2]
  refine execAtProg_step_mprotect_rw_to_rx (hstep := dynloadTestProg_total) hmprot ?_
  -- Step 3: Execute newly frozen `codeAt jitBase jitBytes` via `AbiCallOkProg.of_abiCallOk`
  have hsplit_code : codeAt jitBase jitBytes =
      (codeAt jitBase (leBytes32 add1Word) ∗ codeAt (jitBase + 4#64) (leBytes32 retWord)) := by
    dsimp only [jitBytes]
    rw [codeAt_append (by decide)]
    rfl
  rw [hsplit_code]
  have hadd1 := AbiCallOkProg.of_abiCallOk dynloadTestProg dynloadTestProg_total
    dynloadTestProg_agree_nonExc (add1_abiCallOk jitBase hjit_align)
  have hadd1_run := AbiCallOkProg.def_iff.mp
    (AbiCallOkProg.mono_exit (onExit2 := fun out => out.exitCode = 42#64)
      (fun _ hf => False.elim hf) hadd1)
    rbAfterMprot 0 hcg_sp (Nat.le_refl 0)
  dsimp only [add1Spec] at hadd1_run
  rw [stackBelow_zero, sepConj_emp, sepConj_emp] at hadd1_run
  let R3 := codeAt mprotPc (leBytes32 svc0InstrWord) ∗ ptsTo jitBase .discarded jitBytes ∗ R2
  have hpre3 :
      (codeAt mprotPc (leBytes32 svc0InstrWord) ∗ regsOwn rbAfterMprot ∗
       (codeAt jitBase (leBytes32 add1Word) ∗ codeAt (jitBase + 4#64) (leBytes32 retWord)) ∗
       ptsTo jitBase .discarded jitBytes ∗ R2) =
      (((codeAt jitBase (leBytes32 add1Word) ∗ codeAt (jitBase + 4#64) (leBytes32 retWord)) ∗
        regsOwn rbAfterMprot) ∗ R3) := by
    dsimp only [R3]; ac_rfl
  rw [hpre3]
  refine (ReachesProg.frame R3 hadd1_run).to_execAt fun pc' => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun hpc' => ?_
  rw [hpc', hcg_x30, sepExists_sepConj_left]
  refine ExecAtProg.exists_left fun rbFin => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun _ => ?_
  have hre4 :
      ((regsOwn rbFin ∗ emp ∗ ⌜rbFin.x0 = rbAfterMprot.x0 + 1#64 ∧ rbFin.x8 = rbAfterMprot.x8⌝) ∗ R3) =
      (⌜rbFin.x0 = rbAfterMprot.x0 + 1#64 ∧ rbFin.x8 = rbAfterMprot.x8⌝ ∗ (regsOwn rbFin ∗ R3)) := by
    simp only [emp_sepConj]; ac_rfl
  rw [hre4]
  refine ExecAtProg.pure_left fun ⟨hx0, hx8⟩ => ?_
  -- Step 4: Clean `SYS_exit` lifted via `execAt_lift_prog`
  let Rdrop := codeAt mprotPc (leBytes32 svc0InstrWord) ∗ ptsTo jitBase .discarded jitBytes ∗ Rframe
  have hpre4 :
      (regsOwn rbFin ∗ R3) =
      ((codeAt exitPc (leBytes32 svc0InstrWord) ∗ regsOwn rbFin ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .discarded entries) ∗ Rdrop) := by
    dsimp only [R3, R2, Rdrop]; ac_rfl
  rw [hpre4]
  refine ExecAtProg.frame_drop Rdrop ?_
  refine Entails.trans ?_ (execAt_lift_prog dynloadTestProg dynloadTestProg_total dynloadTestProg_agree_nonExc _ _)
  exact ExecAt.step_sys_exit hexit_align (Or.inl (hx8.trans hcg_x8)) fun fs _ => by
    show (rbFin.x0 &&& 0xff#64) = 42#64
    rw [hx0, hcg_x0]; decide

/-- Adequacy tests: `stateBaseWorld_adequacy_prog`, `elf_loadState_adequacy_prog`, and
    `elfRunsTo_of_loadState_reaches_prog` connect `ExecAtProg` / `ReachesProg` to trusted
    `ProcessRunsTo` and `ElfRunsTo`. -/
theorem stateBaseWorld_adequacy_prog_test
    {onExit : ProcessOutcome → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : stateBaseWorld s0 ⊢ ExecAtProg dynloadTestProg dynloadTestProg_total onExit entryPc)
    (hsig : SigStateInvState s0)
    (hstd : s0.fs.stdioClosed = 0#3)
    (hfd1 : ∃ d : FdEntry, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true)
    (hfd2 : ∃ d : FdEntry, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true) :
    ProcessRunsTo dynloadTestProg s0 onExit oom :=
  stateBaseWorld_adequacy_prog dynloadTestProg dynloadTestProg_total hrun hpc hva hexec hsig hstd hfd1 hfd2

theorem elf_loadState_adequacy_prog_test
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : fullStateWorld s0 ⊢ ExecAtProg dynloadTestProg dynloadTestProg_total onExit img.entry) :
    ProcessRunsTo dynloadTestProg s0 onExit oom :=
  elf_loadState_adequacy_prog dynloadTestProg dynloadTestProg_total htop hrlim hload hexec

theorem elfRunsTo_of_loadState_reaches_prog_test
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ReachesProg dynloadTestProg dynloadTestProg_total (post inputs) img.entry
        (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom dynloadTestProg :=
  AtomSep.Process.elfRunsTo_of_loadState_reaches_prog dynloadTestProg dynloadTestProg_total
    hparse hbrk hvalid hrun

end AtomSep.Testing.ExecAtProg
