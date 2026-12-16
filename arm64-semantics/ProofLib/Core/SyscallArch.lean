/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Common
public import AsmCore.Process.Semantics
public import ProofLib.Core.LinuxWorld

/-!
# Architecture-Neutral Syscall Step Contract (`ProofLib.Core.SyscallArch`)

- **Layer / Role**: Internal engine syscall abstraction (`ProofLib:Core`, zero ISA-specific
  imports).
- **Purpose**: Defines `LinuxSyscallEnv`, `KeepsFrozen`, `ResTerminatedOutcome`,
  `LinuxSyscallStep`, and OOM-mode-parameterized `LinuxSyscallStepOom`: pure ISA-agnostic
  relational soundness specifications for any `AsmCore.SyscallHandlerRel` over `LinuxMemFrag` and
  `LinuxMemRel` / `LinuxMemRelOom`, lifted once by each ISA backend (e.g.,
  `ProofLib.Core.ModelSyscalls` on AArch64).
-/

@[expose] public section

set_option autoImplicit false

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## 1. Raw Model-Level Syscall Environment & Step Contract (`LinuxSyscallStep`) -/

/-- Architecture parameters needed to verify generic `AsmCore.Syscalls` handlers over
    `LinuxMemRel` without referencing any ISA-specific CPU state. -/
structure LinuxSyscallEnv where
  cfg : VaSlotConfig
  abi : AsmCore.SyscallAbi
  vaLimit_eq : abi.userVaLimit.toNat = cfg.vaLimit
  untag_of_le : ∀ x : BitVec 64, x.toNat ≤ cfg.vaLimit → abi.untagAddr x = x
  statLen : Nat
  length_encodeStat : ∀ e : FsEntry, (abi.encodeStat e).length = statLen

/-- Frozen-cell preservation between pre- and post-syscall memories, ensuring `wrapSvcState` across
    ISA backends leaves `r.mem` intact. -/
def KeepsFrozen (m m' : Memory) : Prop :=
  ∀ a : BitVec 64, (m.perm a).frozen = true → m'.cells a = m.cells a

theorem keepsFrozen_refl (m : Memory) : KeepsFrozen m m :=
  fun _ _ => rfl

theorem keepsFrozen_trans {m1 m2 m3 : Memory}
    (h12 : KeepsFrozen m1 m2) (h23 : KeepsFrozen m2 m3) :
    KeepsFrozen m1 m3 := by
  intro a hf
  have h1 := h12 a hf
  have hf2 : (m2.perm a).frozen = true := by
    unfold Mem.perm at hf ⊢
    rw [h1]
    exact hf
  rw [h23 a hf2, h1]

/-- Termination outcome directly on an `AsmCore.SyscallResult`, matching
    `AsmCore.Process.ProcessTerminatedOutcome` after `applySyscallResult`. -/
def ResTerminatedOutcome (r : SyscallResult) (out : ProcessOutcome) : Prop :=
  (∃ code, r.status = .Exited code ∧ out = ProcessOutcome.ofOsState code r.os) ∨
  (∃ sig, r.status = .Signaled sig ∧ out = ProcessOutcome.ofOsSignal sig r.os)

/-- Single-outcome soundness obligation for a `SyscallResult` `r` produced from `(m, os)`. -/
def LinuxSyscallOutcomeOk (env : LinuxSyscallEnv) (m : Memory) (os : LinuxOsState)
    (fPre : LinuxMemFrag)
    (onExit : ProcessOutcome → Prop)
    (onOom : Memory → LinuxOsState → Prop)
    (post : BitVec 64 → LinuxMemFrag → Prop)
    (r : SyscallResult) : Prop :=
  KeepsFrozen m r.mem ∧
  ((∃ out, ResTerminatedOutcome r out ∧ onExit out) ∨
   (r.status = .OutOfMemory ∧ onOom r.mem r.os) ∨
   (r.status = .Running ∧ r.writeRet = true ∧ r.advancePc = true ∧
     UserVaMappedCore env.cfg.vaLimit r.mem ∧
     SigStateInvCore r.os ∧
     ∃ fPost : LinuxMemFrag,
       (∀ frame : LinuxMemFrag,
         LinuxMemRel env.cfg m os (fPre • frame) →
         LinuxMemRel env.cfg r.mem r.os (fPost • frame)) ∧
       post r.ret fPost))

/-- Pure ISA-agnostic relational soundness of an `AsmCore.SyscallHandlerRel` over `LinuxMemFrag`:
    - **Totality**: from any `(m, os)` satisfying `UserVaMappedCore`, `SigStateInvCore`, and
      `LinuxMemRel env.cfg m os fPre`, there exists a witness result `r` accepted by `h` under any
      continuation `P` satisfied by `r`.
    - **Safety & Frame Preservation**: for any continuation `P` accepted by `h`, some result `r`
      satisfies `P r` and `LinuxSyscallOutcomeOk`. -/
def LinuxSyscallStep (env : LinuxSyscallEnv) (h : SyscallHandlerRel)
    (args : SyscallArgs) (fPre : LinuxMemFrag)
    (onExit : ProcessOutcome → Prop)
    (onOom : Memory → LinuxOsState → Prop)
    (post : BitVec 64 → LinuxMemFrag → Prop) : Prop :=
  ∀ (m : Memory) (os : LinuxOsState),
    UserVaMappedCore env.cfg.vaLimit m →
    SigStateInvCore os →
    LinuxMemRel env.cfg m os fPre →
    (∃ r, ∀ P : SyscallResult → Prop, P r → h env.abi args m os P) ∧
    (∀ P : SyscallResult → Prop, h env.abi args m os P →
      ∃ r, P r ∧ LinuxSyscallOutcomeOk env m os fPre onExit onOom post r)

namespace LinuxSyscallStep

/-- Construct `LinuxSyscallStep` for a deterministic `SyscallHandler`. -/
theorem ofDet {env : LinuxSyscallEnv} {h : SyscallHandler} {args : SyscallArgs}
    {fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} {post : BitVec 64 → LinuxMemFrag → Prop}
    (hok : ∀ (m : Memory) (os : LinuxOsState),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      LinuxMemRel env.cfg m os fPre →
      LinuxSyscallOutcomeOk env m os fPre onExit onOom post (h env.abi args m os)) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn h) args fPre onExit onOom post := by
  intro m os hva hsig hrel
  refine ⟨⟨h env.abi args m os, fun _ hP => hP⟩, fun P hP => ?_⟩
  exact ⟨h env.abi args m os, hP, hok m os hva hsig hrel⟩

/-- Construct `LinuxSyscallStep` for a deterministic normal-returning (`retVal`) `SyscallHandler`
    that never exits or OOMs. -/
theorem ofDetRunning {env : LinuxSyscallEnv} {h : SyscallHandler} {args : SyscallArgs}
    {fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} {post : BitVec 64 → LinuxMemFrag → Prop}
    (hok : ∀ (m : Memory) (os : LinuxOsState),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      LinuxMemRel env.cfg m os fPre →
      let r := h env.abi args m os
      KeepsFrozen m r.mem ∧
      r.status = .Running ∧ r.writeRet = true ∧ r.advancePc = true ∧
      UserVaMappedCore env.cfg.vaLimit r.mem ∧
      SigStateInvCore r.os ∧
      ∃ fPost : LinuxMemFrag,
        (∀ frame : LinuxMemFrag,
          LinuxMemRel env.cfg m os (fPre • frame) →
          LinuxMemRel env.cfg r.mem r.os (fPost • frame)) ∧
        post r.ret fPost) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn h) args fPre onExit onOom post := by
  refine ofDet fun m os hva hsig hrel => ?_
  obtain ⟨hf, hrun, hwr, hadv, hva', hsig', fPost, hupd, hpost⟩ := hok m os hva hsig hrel
  exact ⟨hf, Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hpost⟩)⟩

/-- Construct `LinuxSyscallStep` for a deterministic pure-register syscall that does not modify
    `mem` or `os`. -/
theorem ofPureRet {env : LinuxSyscallEnv} {h : SyscallHandler} {args : SyscallArgs}
    {ret : BitVec 64} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop}
    (heq : ∀ (m : Memory) (os : LinuxOsState),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      h env.abi args m os = SyscallResult.retVal m os ret) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn h) args {} onExit onOom
      (fun r f => r = ret ∧ f = {}) := by
  refine ofDetRunning fun m os hva hsig _ => ?_
  rw [heq m os hva hsig]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, {}, fun _ h => h, rfl, rfl⟩

/-- Weaken `onExit`, `onOom`, and `post` of a `LinuxSyscallStep`. -/
theorem mono {env : LinuxSyscallEnv} {h : SyscallHandlerRel} {args : SyscallArgs}
    {fPre : LinuxMemFrag}
    {onExit onExit' : ProcessOutcome → Prop}
    {onOom onOom' : Memory → LinuxOsState → Prop}
    {post post' : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStep env h args fPre onExit onOom post)
    (hexit : ∀ out, onExit out → onExit' out)
    (hoom : ∀ m os, onOom m os → onOom' m os)
    (hpost : ∀ ret f, post ret f → post' ret f) :
    LinuxSyscallStep env h args fPre onExit' onOom' post' := by
  intro m os hva hsig hrel
  obtain ⟨htot, hstep⟩ := hs m os hva hsig hrel
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hstep P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with ⟨out, hterm, he⟩ | ⟨ho, hoo⟩ | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
  · exact Or.inl ⟨out, hterm, hexit out he⟩
  · exact Or.inr (Or.inl ⟨ho, hoom r.mem r.os hoo⟩)
  · exact Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hpost r.ret fPost hp⟩)

end LinuxSyscallStep

/-! ## 2. OOM-Mode-Parameterized Syscall Step Contract (`LinuxSyscallStepOom`) -/

/-- OOM-mode-parameterized single-outcome soundness obligation for a `SyscallResult` `r` produced
    from `(m, os)`: `.OutOfMemory` is discharged whenever `allowOom = true ∨ onOom r.mem r.os`,
    and `.Running` transitions preserve `LinuxMemRelOom env.cfg allowOom`. -/
def LinuxSyscallOutcomeOkOom (env : LinuxSyscallEnv) (allowOom : Bool) (m : Memory)
    (os : LinuxOsState) (fPre : LinuxMemFrag)
    (onExit : ProcessOutcome → Prop)
    (onOom : Memory → LinuxOsState → Prop)
    (post : BitVec 64 → LinuxMemFrag → Prop)
    (r : SyscallResult) : Prop :=
  KeepsFrozen m r.mem ∧
  ((∃ out, ResTerminatedOutcome r out ∧ onExit out) ∨
   (r.status = .OutOfMemory ∧ (allowOom = true ∨ onOom r.mem r.os)) ∨
   (r.status = .Running ∧ r.writeRet = true ∧ r.advancePc = true ∧
     UserVaMappedCore env.cfg.vaLimit r.mem ∧
     SigStateInvCore r.os ∧
     ∃ fPost : LinuxMemFrag,
       (∀ frame : LinuxMemFrag,
         LinuxMemRelOom env.cfg allowOom m os (fPre • frame) →
         LinuxMemRelOom env.cfg allowOom r.mem r.os (fPost • frame)) ∧
       post r.ret fPost))

/-- OOM-mode-parameterized ISA-agnostic relational soundness of an `AsmCore.SyscallHandlerRel` over
    `LinuxMemFrag` and `LinuxMemRelOom env.cfg allowOom`. -/
def LinuxSyscallStepOom (env : LinuxSyscallEnv) (allowOom : Bool) (h : SyscallHandlerRel)
    (args : SyscallArgs) (fPre : LinuxMemFrag)
    (onExit : ProcessOutcome → Prop)
    (onOom : Memory → LinuxOsState → Prop)
    (post : BitVec 64 → LinuxMemFrag → Prop) : Prop :=
  ∀ (m : Memory) (os : LinuxOsState),
    UserVaMappedCore env.cfg.vaLimit m →
    SigStateInvCore os →
    LinuxMemRelOom env.cfg allowOom m os fPre →
    (∃ r, ∀ P : SyscallResult → Prop, P r → h env.abi args m os P) ∧
    (∀ P : SyscallResult → Prop, h env.abi args m os P →
      ∃ r, P r ∧ LinuxSyscallOutcomeOkOom env allowOom m os fPre onExit onOom post r)

namespace LinuxSyscallStepOom

/-- Construct `LinuxSyscallStepOom` for a deterministic `SyscallHandler`. -/
theorem ofDet {env : LinuxSyscallEnv} {allowOom : Bool} {h : SyscallHandler} {args : SyscallArgs}
    {fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} {post : BitVec 64 → LinuxMemFrag → Prop}
    (hok : ∀ (m : Memory) (os : LinuxOsState),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      LinuxMemRelOom env.cfg allowOom m os fPre →
      LinuxSyscallOutcomeOkOom env allowOom m os fPre onExit onOom post (h env.abi args m os)) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn h) args fPre onExit onOom post := by
  intro m os hva hsig hrel
  refine ⟨⟨h env.abi args m os, fun _ hP => hP⟩, fun P hP => ?_⟩
  exact ⟨h env.abi args m os, hP, hok m os hva hsig hrel⟩

/-- Construct `LinuxSyscallStepOom` for a deterministic normal-returning (`retVal`) `SyscallHandler`
    that never exits or OOMs. -/
theorem ofDetRunning {env : LinuxSyscallEnv} {allowOom : Bool} {h : SyscallHandler}
    {args : SyscallArgs} {fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} {post : BitVec 64 → LinuxMemFrag → Prop}
    (hok : ∀ (m : Memory) (os : LinuxOsState),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      LinuxMemRelOom env.cfg allowOom m os fPre →
      let r := h env.abi args m os
      KeepsFrozen m r.mem ∧
      r.status = .Running ∧ r.writeRet = true ∧ r.advancePc = true ∧
      UserVaMappedCore env.cfg.vaLimit r.mem ∧
      SigStateInvCore r.os ∧
      ∃ fPost : LinuxMemFrag,
        (∀ frame : LinuxMemFrag,
          LinuxMemRelOom env.cfg allowOom m os (fPre • frame) →
          LinuxMemRelOom env.cfg allowOom r.mem r.os (fPost • frame)) ∧
        post r.ret fPost) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn h) args fPre onExit onOom post := by
  refine ofDet fun m os hva hsig hrel => ?_
  obtain ⟨hf, hrun, hwr, hadv, hva', hsig', fPost, hupd, hpost⟩ := hok m os hva hsig hrel
  exact ⟨hf, Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hpost⟩)⟩

/-- Construct `LinuxSyscallStepOom` for a deterministic pure-register syscall that does not modify
    `mem` or `os`. -/
theorem ofPureRet {env : LinuxSyscallEnv} {allowOom : Bool} {h : SyscallHandler}
    {args : SyscallArgs} {ret : BitVec 64} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop}
    (heq : ∀ (m : Memory) (os : LinuxOsState),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      h env.abi args m os = SyscallResult.retVal m os ret) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn h) args {} onExit onOom
      (fun r f => r = ret ∧ f = {}) := by
  refine ofDetRunning fun m os hva hsig _ => ?_
  rw [heq m os hva hsig]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig, {}, fun _ h => h, rfl, rfl⟩

/-- Weaken `onExit`, `onOom`, and `post` of a `LinuxSyscallStepOom`. -/
theorem mono {env : LinuxSyscallEnv} {allowOom : Bool} {h : SyscallHandlerRel} {args : SyscallArgs}
    {fPre : LinuxMemFrag}
    {onExit onExit' : ProcessOutcome → Prop}
    {onOom onOom' : Memory → LinuxOsState → Prop}
    {post post' : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStepOom env allowOom h args fPre onExit onOom post)
    (hexit : ∀ out, onExit out → onExit' out)
    (hoom : ∀ m os, onOom m os → onOom' m os)
    (hpost : ∀ ret f, post ret f → post' ret f) :
    LinuxSyscallStepOom env allowOom h args fPre onExit' onOom' post' := by
  intro m os hva hsig hrel
  obtain ⟨htot, hstep⟩ := hs m os hva hsig hrel
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hstep P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with ⟨out, hterm, he⟩ | ⟨ho, hoo⟩ | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
  · exact Or.inl ⟨out, hterm, hexit out he⟩
  · exact Or.inr (Or.inl ⟨ho, hoo.elim Or.inl (fun h' => Or.inr (hoom r.mem r.os h'))⟩)
  · exact Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hpost r.ret fPost hp⟩)

/-- Frame an extra `LinuxMemFrag` across a `LinuxSyscallStepOom`. -/
theorem frame {env : LinuxSyscallEnv} {allowOom : Bool} {h : SyscallHandlerRel} {args : SyscallArgs}
    {fPre fExtra : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStepOom env allowOom h args fPre onExit onOom post) :
    LinuxSyscallStepOom env allowOom h args (fPre • fExtra) onExit onOom
      (fun ret fPost => ∃ f0, post ret f0 ∧ fPost = f0 • fExtra) := by
  intro m os hva hsig hrel
  obtain ⟨htot, hstep⟩ := hs m os hva hsig (linuxMemRelOom_mono_left hrel)
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hstep P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with ⟨out, hterm, he⟩ | ⟨ho, hoo⟩ | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
  · exact Or.inl ⟨out, hterm, he⟩
  · exact Or.inr (Or.inl ⟨ho, hoo⟩)
  · refine Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost • fExtra, fun fr hfr => ?_,
      ⟨fPost, hp, rfl⟩⟩)
    rw [← Iris.ORA.assoc] at hfr ⊢
    exact hupd (fExtra • fr) hfr

/-- Project a strict (`allowOom = false`) `LinuxSyscallStepOom` back to `LinuxSyscallStep`. -/
theorem toStrict {env : LinuxSyscallEnv} {h : SyscallHandlerRel} {args : SyscallArgs}
    {fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} {post : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStepOom env false h args fPre onExit onOom post) :
    LinuxSyscallStep env h args fPre onExit onOom post := by
  intro m os hva hsig hrel
  obtain ⟨htot, hstep⟩ := hs m os hva hsig hrel
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hstep P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with ⟨out, hterm, he⟩ | ⟨ho, hoo⟩ | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
  · exact Or.inl ⟨out, hterm, he⟩
  · rcases hoo with hfalse | hoo
    · cases hfalse
    · exact Or.inr (Or.inl ⟨ho, hoo⟩)
  · exact Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩)

end LinuxSyscallStepOom

/-! ## 3. Strict-to-OOM Lifters & Physical-Memory Monotonicity (`PhysOomMono`) -/

/-- Erase `physBudget` and `oomMode` while preserving `vaSlots`, used when lifting strict
    non-`.gib64` / `brkWin` VM transitions into OOM mode. -/
def LinuxMemFrag.stripPhysOom (f : LinuxMemFrag) : LinuxMemFrag :=
  { f with os := { f.os with physBudget := ⟨0⟩, oomMode := none } }

theorem LinuxMemFrag.stripOom_op (a b : LinuxMemFrag) :
    (a • b).stripOom = a.stripOom • b.stripOom := by
  apply LinuxMemFrag.ext
  · rfl
  · rfl
  · apply LinuxUR.ext <;> rfl

theorem LinuxMemFrag.stripPhysOom_op (a b : LinuxMemFrag) :
    (a • b).stripPhysOom = a.stripPhysOom • b.stripPhysOom := by
  apply LinuxMemFrag.ext
  · rfl
  · rfl
  · apply LinuxUR.ext <;> rfl

theorem linuxOsState_eq_setPhysMemAvail_of_zero {os1 os2 : LinuxOsState}
    (h : os1.setPhysMemAvail 0 = os2.setPhysMemAvail 0) :
    os1 = os2.setPhysMemAvail os1.physMemAvail := by
  cases os1
  cases os2
  simp only [LinuxOsState.setPhysMemAvail, LinuxOsState.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩

theorem linuxMemRelOom_true_setPhysMemAvail {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {f : LinuxMemFrag} (n : Nat)
    (h : LinuxMemRelOom cfg true m os f) :
    LinuxMemRelOom cfg true m (os.setPhysMemAvail n) f := h

theorem sigStateInvCore_setPhysMemAvail {os : LinuxOsState} (n : Nat)
    (h : SigStateInvCore os) : SigStateInvCore (os.setPhysMemAvail n) := h

/-- Witness that a `VaAccount` constrains either `brkWin` or a non-`.gib64` granularity pool,
    forcing `VaSlotsRelOomCore` to coincide with strict `VaSlotsRelCore`. -/
def VaAccount.nonGib64Active (va : VaAccount) : Prop :=
  va.brkWin ≠ none ∨ ∃ g : VaGranularity, g ≠ .gib64 ∧ ¬ VaPool.Empty (va.pool g)

theorem vaSlotsRelOomCore_to_strict_of_non_gib64 {cfg : VaSlotConfig} {m : Memory} {va : VaAccount}
    (h : VaSlotsRelOomCore cfg m va) (hng : va.nonGib64Active) :
    VaSlotsRelCore cfg m va := by
  unfold VaSlotsRelCore
  unfold VaSlotsRelOomCore at h
  cases hbw : va.brkWin with
  | some e =>
    rw [hbw] at h
    cases e <;> exact h
  | none =>
    rw [hbw] at h
    obtain ⟨g0, hemp, hp⟩ := h
    rcases hng with hne | ⟨g, hg_ne, hnonemp⟩
    · exact absurd hbw hne
    · have hg0 : g0 = g := by
        apply Classical.byContradiction
        intro hne
        exact hnonemp (hemp g (Ne.symm hne))
      subst hg0
      refine ⟨g0, hemp, ?_⟩
      cases g0 with
      | gib64 => exact absurd rfl hg_ne
      | gib2 | gib1 | mib512 | mib256 | mib64 => exact hp

theorem vaAccount_nonGib64Active_op_left {cfg : VaSlotConfig} {m : Memory} {va1 va2 : VaAccount}
    (h : VaSlotsRelOomCore cfg m (va1 • va2)) (hng : va1.nonGib64Active) :
    (va1 • va2).nonGib64Active := by
  rcases hng with hbw1 | ⟨g, hg_ne, hnonemp⟩
  · refine Or.inl ?_
    have hvalid := vaSlotsRelOomCore_valid h
    show va1.brkWin • va2.brkWin ≠ none
    cases hb1 : va1.brkWin with
    | none => exact absurd hb1 hbw1
    | some e1 =>
      cases hb2 : va2.brkWin with
      | none => intro hc; cases hc
      | some e2 =>
        change ✓ (va1.brkWin • va2.brkWin) at hvalid
        rw [hb1, hb2] at hvalid
        exact False.elim hvalid
  · refine Or.inr ⟨g, hg_ne, fun hemp => ?_⟩
    rw [VaAccount.pool_op] at hemp
    exact hnonemp (VaPool.empty_of_add hemp).1

/-- Equivalence of two `SyscallResult`s modulo `os.physMemAvail`. -/
def SyscallResultEqModPhys (r1 r2 : SyscallResult) : Prop :=
  r1.mem = r2.mem ∧ r1.status = r2.status ∧ r1.ret = r2.ret ∧
  r1.writeRet = r2.writeRet ∧ r1.advancePc = r2.advancePc ∧
  r1.os.setPhysMemAvail 0 = r2.os.setPhysMemAvail 0

theorem syscallResultEqModPhys_refl (r : SyscallResult) : SyscallResultEqModPhys r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Monotonicity of a `SyscallHandlerRel` under increasing `os.physMemAvail`:
    lowering `physMemAvail` can only turn an execution into `SyscallResult.oom` (with
    `KeepsFrozen m r.mem`) or produce a result equal modulo `physMemAvail`. -/
def PhysOomMono (abi : SyscallAbi) (h : SyscallHandlerRel) (args : SyscallArgs) : Prop :=
  ∀ (m : Memory) (os : LinuxOsState) (big : Nat),
    os.physMemAvail ≤ big →
    (∃ r, ∀ P : SyscallResult → Prop, P r → h abi args m os P) ∧
    (∀ P : SyscallResult → Prop, h abi args m os P →
      (∃ r, P r ∧ KeepsFrozen m r.mem ∧ r.status = .OutOfMemory) ∨
      h abi args m (os.setPhysMemAvail big)
        (fun rBig => ∃ r, P r ∧ SyscallResultEqModPhys r rBig))

theorem PhysOomMono.ofDet {abi : SyscallAbi} {h : SyscallHandler} {args : SyscallArgs}
    (hdet : ∀ (m : Memory) (os : LinuxOsState) (big : Nat),
      os.physMemAvail ≤ big →
      (KeepsFrozen m (h abi args m os).mem ∧ (h abi args m os).status = .OutOfMemory) ∨
      SyscallResultEqModPhys (h abi args m os) (h abi args m (os.setPhysMemAvail big))) :
    PhysOomMono abi (SyscallHandlerRel.ofFn h) args := by
  intro m os big hle
  refine ⟨⟨h abi args m os, fun _ hP => hP⟩, fun P hP => ?_⟩
  rcases hdet m os big hle with ⟨hfr, hoom⟩ | heq
  · exact Or.inl ⟨h abi args m os, hP, hfr, hoom⟩
  · exact Or.inr ⟨h abi args m os, hP, heq⟩

private theorem resTerminatedOutcome_of_eqModPhys {r rBig : SyscallResult} {out : ProcessOutcome}
    (heq : SyscallResultEqModPhys r rBig) (hterm : ResTerminatedOutcome rBig out) :
    ResTerminatedOutcome r out := by
  obtain ⟨_, hstat, _, _, _, hos0⟩ := heq
  have hos : r.os = rBig.os.setPhysMemAvail r.os.physMemAvail :=
    linuxOsState_eq_setPhysMemAvail_of_zero hos0
  rcases hterm with ⟨code, hs, hout⟩ | ⟨sig, hs, hout⟩
  · refine Or.inl ⟨code, hstat.trans hs, ?_⟩
    rw [hout, hos]; rfl
  · refine Or.inr ⟨sig, hstat.trans hs, ?_⟩
    rw [hout, hos]; rfl

namespace LinuxSyscallStep

/-- Embed any strict `LinuxSyscallStep` as a `LinuxSyscallStepOom` at `allowOom = false`. -/
theorem toOomFalse {env : LinuxSyscallEnv} {h : SyscallHandlerRel} {args : SyscallArgs}
    {fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} {post : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStep env h args fPre onExit onOom post) :
    LinuxSyscallStepOom env false h args fPre onExit onOom post := by
  intro m os hva hsig hrel
  obtain ⟨htot, hstep⟩ := hs m os hva hsig hrel
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hstep P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with ⟨out, hterm, he⟩ | ⟨ho, hoo⟩ | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
  · exact Or.inl ⟨out, hterm, he⟩
  · exact Or.inr (Or.inl ⟨ho, Or.inr hoo⟩)
  · exact Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩)

/-- Lift a strict non-VM `LinuxSyscallStep` (whose `fPre`/`fPost` carry zero `physBudget`, empty
    `vaSlots`, and no `oomMode`, and whose memory transitions preserve unmapped cells) to
    `LinuxSyscallStepOom` for arbitrary `allowOom : Bool`. -/
theorem to_oom_of_perm_mono {env : LinuxSyscallEnv} {allowOom : Bool} {h : SyscallHandlerRel}
    {args : SyscallArgs} {fPre : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStep env h args fPre onExit onOom post)
    (hpre_phys : fPre.os.physBudget = ⟨0⟩)
    (hpre_va : fPre.os.vaSlots = {})
    (hpre_oom : fPre.os.oomMode = none)
    (hpost_va : ∀ ret fPost, post ret fPost → fPost.os.vaSlots = {})
    (hpost_oom : ∀ ret fPost, post ret fPost → fPost.os.oomMode = none)
    (hperm : ∀ (m : Memory) (os : LinuxOsState) (P : SyscallResult → Prop),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      LinuxMemRel env.cfg m os fPre →
      h env.abi args m os P →
      h env.abi args m os (fun r => P r ∧ ∀ a, m.perm a = none → r.mem.perm a = none)) :
    LinuxSyscallStepOom env allowOom h args fPre onExit onOom post := by
  cases allowOom with
  | false => exact hs.toOomFalse
  | true =>
    intro m os hva hsig hrel
    have hstrip_eq : fPre.stripOom = fPre := by
      apply LinuxMemFrag.ext
      · rfl
      · rfl
      · apply LinuxUR.ext <;> first | rfl | exact hpre_phys.symm | exact hpre_va.symm | exact hpre_oom.symm
    have hrel_strict : LinuxMemRel env.cfg m os fPre := by
      rw [← hstrip_eq]; exact linuxMemRelOom_stripOom hrel
    obtain ⟨htot, hstep⟩ := hs m os hva hsig hrel_strict
    refine ⟨htot, fun P hP => ?_⟩
    obtain ⟨r, ⟨hPr, hperm_r⟩, hf, hout⟩ :=
      hstep (fun r => P r ∧ ∀ a, m.perm a = none → r.mem.perm a = none)
        (hperm m os P hva hsig hrel_strict hP)
    refine ⟨r, hPr, hf, ?_⟩
    rcases hout with ⟨out, hterm, he⟩ | ⟨ho, _⟩ | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
    · exact Or.inl ⟨out, hterm, he⟩
    · exact Or.inr (Or.inl ⟨ho, Or.inl rfl⟩)
    · refine Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fPost, fun frame hfr => ?_, hp⟩)
      exact linuxMemRelOom_of_strict_upd hpre_phys hpre_va hpre_oom
        (hpost_va r.ret fPost hp) (hpost_oom r.ret fPost hp) hperm_r hupd hfr

/-- Deterministic specialization of `LinuxSyscallStep.to_oom_of_perm_mono`. -/
theorem to_oom_of_det_perm_mono {env : LinuxSyscallEnv} {allowOom : Bool} {h : SyscallHandler}
    {args : SyscallArgs} {fPre : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStep env (SyscallHandlerRel.ofFn h) args fPre onExit onOom post)
    (hpre_phys : fPre.os.physBudget = ⟨0⟩)
    (hpre_va : fPre.os.vaSlots = {})
    (hpre_oom : fPre.os.oomMode = none)
    (hpost_va : ∀ ret fPost, post ret fPost → fPost.os.vaSlots = {})
    (hpost_oom : ∀ ret fPost, post ret fPost → fPost.os.oomMode = none)
    (hperm : ∀ (m : Memory) (os : LinuxOsState),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      LinuxMemRel env.cfg m os fPre →
      ∀ a, m.perm a = none → (h env.abi args m os).mem.perm a = none) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn h) args fPre onExit onOom post :=
  hs.to_oom_of_perm_mono hpre_phys hpre_va hpre_oom hpost_va hpost_oom
    fun m os _ hva hsig hrel hP => ⟨hP, hperm m os hva hsig hrel⟩

/-- Lift a strict VM `LinuxSyscallStep` with empty pre/post `vaSlots` and `oomMode` (possibly
    charging/refunding `physBudget`) to `LinuxSyscallStepOom` via `PhysOomMono` and unmapped-cell
    monotonicity (`brk` query/same, `mprotect`, `munmap`, `MAP_FIXED`, in-place `mremap` shrink). -/
theorem to_oom_of_phys_perm_mono {env : LinuxSyscallEnv} {allowOom : Bool} {h : SyscallHandlerRel}
    {args : SyscallArgs} {fPre : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStep env h args fPre onExit onOom post)
    (hphys_mono : PhysOomMono env.abi h args)
    (hpre_va : fPre.os.vaSlots = {})
    (hpre_oom : fPre.os.oomMode = none)
    (hpost_va : ∀ ret fPost, post ret fPost → fPost.os.vaSlots = {})
    (hpost_oom : ∀ ret fPost, post ret fPost → fPost.os.oomMode = none)
    (hperm : ∀ (m : Memory) (os : LinuxOsState) (P : SyscallResult → Prop),
      UserVaMappedCore env.cfg.vaLimit m →
      SigStateInvCore os →
      LinuxMemRel env.cfg m os fPre →
      h env.abi args m os P →
      h env.abi args m os (fun r => P r ∧ ∀ a, m.perm a = none → r.mem.perm a = none)) :
    LinuxSyscallStepOom env allowOom h args fPre onExit onOom post := by
  cases allowOom with
  | false => exact hs.toOomFalse
  | true =>
    intro m os hva hsig hrel
    let big := os.physMemAvail + fPre.os.physBudget.val
    let osBig := os.setPhysMemAvail big
    have hle_big : os.physMemAvail ≤ big := Nat.le_add_right _ _
    obtain ⟨htot, hmono⟩ := hphys_mono m os big hle_big
    have hrel_big : LinuxMemRel env.cfg m osBig fPre := by
      rcases hrel with ⟨hd, hc, ha, hbrk, _, hfds, hfdc, hsi, hso, hse, hfs, _, hsa, hsas, hsm, hsp, _⟩
      exact ⟨hd, hc, ha, hbrk, Nat.le_add_left _ _, hfds, hfdc, hsi, hso, hse, hfs,
        by rw [hpre_va]; exact vaSlotsRelCore_unit env.cfg m,
        hsa, hsas, hsm, hsp, fun _ h => by rw [hpre_oom] at h; cases h⟩
    have hsig_big : SigStateInvCore osBig := sigStateInvCore_setPhysMemAvail big hsig
    obtain ⟨_, hstep_big⟩ := hs m osBig hva hsig_big hrel_big
    refine ⟨htot, fun P hP => ?_⟩
    rcases hmono P hP with ⟨r, hPr, hfr, hoom⟩ | hPbig
    · exact ⟨r, hPr, hfr, Or.inr (Or.inl ⟨hoom, Or.inl rfl⟩)⟩
    · obtain ⟨rBig, ⟨⟨r, hPr, heq⟩, hperm_r⟩, hf, hout⟩ :=
        hstep_big _ (hperm m osBig _ hva hsig_big hrel_big hPbig)
      obtain ⟨hmem_eq, hstat_eq, hret_eq, hwr_eq, hadv_eq, hos0_eq⟩ := heq
      have hos_eq : r.os = rBig.os.setPhysMemAvail r.os.physMemAvail :=
        linuxOsState_eq_setPhysMemAvail_of_zero hos0_eq
      refine ⟨r, hPr, by rw [hmem_eq]; exact hf, ?_⟩
      rcases hout with ⟨out, hterm, he⟩ | ⟨ho, _⟩ | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
      · exact Or.inl ⟨out, resTerminatedOutcome_of_eqModPhys
          ⟨hmem_eq, hstat_eq, hret_eq, hwr_eq, hadv_eq, hos0_eq⟩ hterm, he⟩
      · exact Or.inr (Or.inl ⟨hstat_eq.trans ho, Or.inl rfl⟩)
      · refine Or.inr (Or.inr ⟨hstat_eq.trans hrun, hwr_eq.trans hwr, hadv_eq.trans hadv,
          by rw [hmem_eq]; exact hva',
          by rw [hos_eq]; exact sigStateInvCore_setPhysMemAvail _ hsig',
          fPost, fun frame hfr => ?_, by rw [hret_eq]; exact hp⟩)
        have hfr_big : LinuxMemRel env.cfg m osBig (fPre • frame.stripOom) := by
          rcases hfr with ⟨hd, hc, ha, hbrk, _, hfds, hfdc, hsi, hso, hse, hfs, _, hsa, hsas, hsm, hsp, _⟩
          have hphys_le : (fPre • frame.stripOom).os.physBudget.val ≤ osBig.physMemAvail := by
            change fPre.os.physBudget.val + 0 ≤ os.physMemAvail + fPre.os.physBudget.val
            omega
          have hva_eq : (fPre • frame.stripOom).os.vaSlots = {} := by
            change fPre.os.vaSlots • ({} : VaAccount) = {}
            rw [hpre_va]; exact Iris.UORA.unit_left_id
          have hoom_eq : (fPre • frame.stripOom).os.oomMode = none := by
            change fPre.os.oomMode • none = none
            rw [hpre_oom]; rfl
          exact ⟨hd, hc, ha, hbrk, hphys_le, hfds, hfdc, hsi, hso, hse, hfs,
            by rw [hva_eq]; exact vaSlotsRelCore_unit env.cfg m,
            hsa, hsas, hsm, hsp, fun _ h => by rw [hoom_eq] at h; cases h⟩
        have hout_big := hupd frame.stripOom hfr_big
        have hva_in : VaSlotsRelOomCore env.cfg m frame.os.vaSlots := by
          have h := hfr.2.2.2.2.2.2.2.2.2.2.2.1
          change VaSlotsRelOomCore env.cfg m (fPre.os.vaSlots • frame.os.vaSlots) at h
          rw [hpre_va, show ({} : VaAccount) • frame.os.vaSlots = frame.os.vaSlots from
            Iris.UORA.unit_left_id] at h
          exact h
        have hoom_in : ∀ ag, frame.os.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk true) := by
          intro ag hag
          exact hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ag
            (by change fPre.os.oomMode • frame.os.oomMode = some ag; rw [hpre_oom, hag]; rfl)
        rw [hmem_eq, hos_eq]
        apply linuxMemRelOom_true_setPhysMemAvail
        rcases hout_big with ⟨hd, hc, ha, hbrk, _, hfds, hfdc, hsi, hso, hse, hfs, _, hsa, hsas, hsm, hsp, _⟩
        refine ⟨hd, hc, ha, hbrk, trivial, hfds, hfdc, hsi, hso, hse, hfs, ?_,
          hsa, hsas, hsm, hsp, fun ag hag => ?_⟩
        · change VaSlotsRelOomCore env.cfg rBig.mem (fPost.os.vaSlots • frame.os.vaSlots)
          rw [hpost_va rBig.ret fPost hp,
            show ({} : VaAccount) • frame.os.vaSlots = frame.os.vaSlots from Iris.UORA.unit_left_id]
          exact vaSlotsRelOomCore_mono_perm hva_in hperm_r
        · change fPost.os.oomMode • frame.os.oomMode = some ag at hag
          rw [hpost_oom rBig.ret fPost hp] at hag
          exact hoom_in ag hag

/-- Lift any strict VM `LinuxSyscallStep` whose `fPre` activates `brkWin` or a non-`.gib64`
    granularity pool (`fPre.os.vaSlots.nonGib64Active`) to `LinuxSyscallStepOom` via
    `PhysOomMono`, requiring zero unmapped-cell monotonicity proofs. -/
theorem to_oom_of_phys_non_gib64 {env : LinuxSyscallEnv} {allowOom : Bool} {h : SyscallHandlerRel}
    {args : SyscallArgs} {fPre : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStep env h args fPre onExit onOom post)
    (hphys_mono : PhysOomMono env.abi h args)
    (hpre_ng : fPre.os.vaSlots.nonGib64Active)
    (hpre_oom : fPre.os.oomMode = none)
    (hpost_oom : ∀ ret fPost, post ret fPost → fPost.os.oomMode = none) :
    LinuxSyscallStepOom env allowOom h args fPre onExit onOom post := by
  cases allowOom with
  | false => exact hs.toOomFalse
  | true =>
    intro m os hva hsig hrel
    let big := os.physMemAvail + fPre.os.physBudget.val
    let osBig := os.setPhysMemAvail big
    have hle_big : os.physMemAvail ≤ big := Nat.le_add_right _ _
    obtain ⟨htot, hmono⟩ := hphys_mono m os big hle_big
    have hrel_big : LinuxMemRel env.cfg m osBig fPre := by
      rcases hrel with ⟨hd, hc, ha, hbrk, _, hfds, hfdc, hsi, hso, hse, hfs, hva_oom, hsa, hsas, hsm, hsp, _⟩
      exact ⟨hd, hc, ha, hbrk, Nat.le_add_left _ _, hfds, hfdc, hsi, hso, hse, hfs,
        vaSlotsRelOomCore_to_strict_of_non_gib64 hva_oom hpre_ng,
        hsa, hsas, hsm, hsp, fun _ h => by rw [hpre_oom] at h; cases h⟩
    have hsig_big : SigStateInvCore osBig := sigStateInvCore_setPhysMemAvail big hsig
    obtain ⟨_, hstep_big⟩ := hs m osBig hva hsig_big hrel_big
    refine ⟨htot, fun P hP => ?_⟩
    rcases hmono P hP with ⟨r, hPr, hfr, hoom⟩ | hPbig
    · exact ⟨r, hPr, hfr, Or.inr (Or.inl ⟨hoom, Or.inl rfl⟩)⟩
    · obtain ⟨rBig, ⟨r, hPr, heq⟩, hf, hout⟩ := hstep_big _ hPbig
      obtain ⟨hmem_eq, hstat_eq, hret_eq, hwr_eq, hadv_eq, hos0_eq⟩ := heq
      have hos_eq : r.os = rBig.os.setPhysMemAvail r.os.physMemAvail :=
        linuxOsState_eq_setPhysMemAvail_of_zero hos0_eq
      refine ⟨r, hPr, by rw [hmem_eq]; exact hf, ?_⟩
      rcases hout with ⟨out, hterm, he⟩ | ⟨ho, _⟩ | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hp⟩
      · exact Or.inl ⟨out, resTerminatedOutcome_of_eqModPhys
          ⟨hmem_eq, hstat_eq, hret_eq, hwr_eq, hadv_eq, hos0_eq⟩ hterm, he⟩
      · exact Or.inr (Or.inl ⟨hstat_eq.trans ho, Or.inl rfl⟩)
      · refine Or.inr (Or.inr ⟨hstat_eq.trans hrun, hwr_eq.trans hwr, hadv_eq.trans hadv,
          by rw [hmem_eq]; exact hva',
          by rw [hos_eq]; exact sigStateInvCore_setPhysMemAvail _ hsig',
          fPost, fun frame hfr => ?_, by rw [hret_eq]; exact hp⟩)
        have hfr_big : LinuxMemRel env.cfg m osBig (fPre • frame.stripPhysOom) := by
          rcases hfr with ⟨hd, hc, ha, hbrk, _, hfds, hfdc, hsi, hso, hse, hfs, hva_oom, hsa, hsas, hsm, hsp, _⟩
          have hphys_le : (fPre • frame.stripPhysOom).os.physBudget.val ≤ osBig.physMemAvail := by
            change fPre.os.physBudget.val + 0 ≤ os.physMemAvail + fPre.os.physBudget.val
            omega
          have hoom_eq : (fPre • frame.stripPhysOom).os.oomMode = none := by
            change fPre.os.oomMode • none = none
            rw [hpre_oom]; rfl
          exact ⟨hd, hc, ha, hbrk, hphys_le, hfds, hfdc, hsi, hso, hse, hfs,
            vaSlotsRelOomCore_to_strict_of_non_gib64 hva_oom
              (vaAccount_nonGib64Active_op_left hva_oom hpre_ng),
            hsa, hsas, hsm, hsp, fun _ h => by rw [hoom_eq] at h; cases h⟩
        have hout_big := hupd frame.stripPhysOom hfr_big
        have hoom_in : ∀ ag, frame.os.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk true) := by
          intro ag hag
          exact hfr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ag
            (by change fPre.os.oomMode • frame.os.oomMode = some ag; rw [hpre_oom, hag]; rfl)
        rw [hmem_eq, hos_eq]
        apply linuxMemRelOom_true_setPhysMemAvail
        rcases hout_big with ⟨hd, hc, ha, hbrk, _, hfds, hfdc, hsi, hso, hse, hfs, hva_out,
          hsa, hsas, hsm, hsp, _⟩
        exact ⟨hd, hc, ha, hbrk, trivial, hfds, hfdc, hsi, hso, hse, hfs,
          vaSlotsRelCore_to_oom hva_out,
          hsa, hsas, hsm, hsp, fun ag hag => by
            change fPost.os.oomMode • frame.os.oomMode = some ag at hag
            rw [hpost_oom rBig.ret fPost hp] at hag
            exact hoom_in ag hag⟩

end LinuxSyscallStep

/-- Lift a stripped strict `LinuxMemRel` transition (carrying zero `physBudget`, `vaSlots`, and
    `oomMode`) to `LinuxMemRelOom cfg true` whenever `fPre` holds a non-empty `.gib64` pool
    (which absorbs arbitrary memory changes and replaces `.gib64` with `p2` via
    `vaSlotsRelOomCore_gib64_any_mem`). -/
theorem linuxMemRelOom_true_of_gib64_strip_upd {cfg : VaSlotConfig}
    {m m' : Memory} {os os' : LinuxOsState} {fPre fPost frame : LinuxMemFrag}
    {p1 p2 : VaPool}
    (hpre_va : fPre.os.vaSlots = VaAccount.ofPool .gib64 p1)
    (hp1 : ¬ VaPool.Empty p1)
    (hpost_va : fPost.os.vaSlots = VaAccount.ofPool .gib64 p2)
    (hoom_post : fPost.os.oomMode = none ∨ fPost.os.oomMode = fPre.os.oomMode)
    (hupd : LinuxMemRel cfg m os (fPre.stripOom • frame.stripOom) →
      LinuxMemRel cfg m' os' (fPost.stripOom • frame.stripOom))
    (hrel : LinuxMemRelOom cfg true m os (fPre • frame)) :
    LinuxMemRelOom cfg true m' os' (fPost • frame) := by
  have hstrict_in : LinuxMemRel cfg m os (fPre.stripOom • frame.stripOom) := by
    rw [← LinuxMemFrag.stripOom_op]; exact linuxMemRelOom_stripOom hrel
  have hstrict_out := hupd hstrict_in
  have hva_in : VaSlotsRelOomCore cfg m (VaAccount.ofPool .gib64 p1 • frame.os.vaSlots) := by
    have h := hrel.2.2.2.2.2.2.2.2.2.2.2.1
    change VaSlotsRelOomCore cfg m (fPre.os.vaSlots • frame.os.vaSlots) at h
    rwa [hpre_va] at h
  have hva_out : VaSlotsRelOomCore cfg m' (fPost.os.vaSlots • frame.os.vaSlots) := by
    rw [hpost_va]
    exact vaSlotsRelOomCore_gib64_any_mem hp1 hva_in
  have hoom_out : ∀ ag, (fPost • frame).os.oomMode = some ag →
      ag = Iris.toAgree (DiscreteVal.mk true) := by
    intro ag hag
    rcases hoom_post with hnone | heq
    · change fPost.os.oomMode • frame.os.oomMode = some ag at hag
      rw [hnone] at hag
      have hrel_fr := linuxMemRelOom_mono_left (by rw [Iris.ORA.comm]; exact hrel)
      exact hrel_fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ag hag
    · change fPost.os.oomMode • frame.os.oomMode = some ag at hag
      rw [heq] at hag
      exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ag hag
  rcases hstrict_out with ⟨hd, hc, ha, hbrk, _, hfds, hfdc, hsi, hso, hse, hfs, _, hsa, hsas, hsm, hsp, _⟩
  exact ⟨hd, hc, ha, hbrk, trivial, hfds, hfdc, hsi, hso, hse, hfs, hva_out,
    hsa, hsas, hsm, hsp, hoom_out⟩

end AtomSep
