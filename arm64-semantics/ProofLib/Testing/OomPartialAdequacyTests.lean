/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Logic.Core
public import ProofLib.Core.ObjUnit
import ProofLib

/-!
# Regression Tests for Simultaneous `oomAllowed` + `stopAllowed (partialStop _)` Adequacy

Kernel-checked end-to-end regression tests exercising:
1. A non-deterministic AArch64 partial loop (`widgetOomPartialLoopAtom`) that performs an
   unbounded-iteration OOM-capable `SYS_mmap(..., PROT_NONE, ...)` on every iteration (via
   `Reaches.step_sys_mmap_anon_protNone_oom` using `oomAllowed ∗ vaSlots 1`), samples a byte via
   `SYS_getrandom`, retries on `0` via `Reaches.partial_loop_here_partialStop` (using
   `stopAllowed (partialStop onExit)`), and terminates via `SYS_exit_group` with the non-zero byte.
2. Closing trusted `ProcessPartialRunsTo Program.pureMem s0 (fun out => out.exitCode ≠ 0#64)
   (fun _ => True)` via `stateBaseWorld_partial_adequacy_oom`.
3. Closing trusted whole-binary `ElfPartialRunsTo elfBytes pre (fun _ out => out.exitCode ≠ 0#64)
   (fun _ _ => True) Program.pureMem` via `elfPartialRunsTo_of_loadState_reaches_oom_partialStop`
   while exercising both `oomAllowed` and `stopAllowed (partialStop _)` in the same proof.
4. Standard-axiom-only verification (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace AtomSep.Testing.OomPartialAdequacy

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

@[expose] public def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-- Minimal AArch64 loop combining an OOM-capable syscall (`SYS_mmap` with `PROT_NONE`, repeated on
    every iteration with zero fixed RAM or VA budget) and a non-deterministic rejection-sampling
    partial loop (`SYS_getrandom` retrying on `0`), exiting via `SYS_exit_group` with the non-zero
    sampled byte once accepted. -/
@[expose] public def widgetOomPartialLoopAtom : CodeAtom :=
  { id := { unit := "widget_oom_partial_loop.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xd2800000#32, -- 0x00 (pc_hdr): mov  x0, #0
      0xd2820001#32, -- 0x04:          mov  x1, #4096
      0xd2800002#32, -- 0x08:          mov  x2, #0     (PROT_NONE)
      0xd2800443#32, -- 0x0c:          mov  x3, #0x22  (MAP_PRIVATE | MAP_ANONYMOUS)
      0xd2800005#32, -- 0x10:          mov  x5, #0
      0xd2801bc8#32, -- 0x14:          mov  x8, #222   (SYS_mmap)
      0xd4000001#32, -- 0x18:          svc  #0
      0xaa1303e0#32, -- 0x1c:          mov  x0, x19
      0xd2800021#32, -- 0x20:          mov  x1, #1
      0xd2800002#32, -- 0x24:          mov  x2, #0
      0xd28022c8#32, -- 0x28:          mov  x8, #278   (SYS_getrandom)
      0xd4000001#32, -- 0x2c:          svc  #0
      0x39400269#32, -- 0x30:          ldrb w9, [x19]
      0x35000049#32, -- 0x34:          cbnz w9, +8     (-> 0x3c)
      0x17fffff2#32, -- 0x38 (pc_mid): b    #-56       (-> 0x00)
      0xaa0903e0#32, -- 0x3c (exit):   mov  x0, x9
      0xd2800bc8#32, -- 0x40:          mov  x8, #94    (SYS_exit_group)
      0xd4000001#32  -- 0x44:          svc  #0
    ]
    relocs := [] }

private theorem widgetOomPartialLoopAtom_reaches_exit
    (pl : LinkPlacement) (buf : BitVec 64) (rb0 : MachineRegs) (b0 : BitVec 8)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hx19 : rb0.x19 = buf) :
    let onExit : ProcessOutcome → Prop := fun out => out.exitCode ≠ 0#64
    let pc0 := pl.atomAddr widgetOomPartialLoopAtom.id
    Reaches onExit pc0
      (oomAllowed ∗
        stopAllowed (partialStop onExit) ∗
        CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
        regsOwn rb0 ∗
        ptsTo buf .full [b0] ∗
        vaSlots 1 ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries .full entries)
      (fun _ => ⌜False⌝) := by
  intro onExit pc0
  let Inv : SepProp :=
    ∃ₛ rb : MachineRegs, ∃ₛ b : BitVec 8,
      ⌜rb.x19 = buf⌝ ∗
      oomAllowed ∗
      CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
      regsOwn rb ∗
      ptsTo buf .full [b] ∗
      vaSlots 1 ∗
      stdoutStream outBytes ∗
      stderrStream errBytes ∗
      fsEntries .full entries
  let Mid : SepProp :=
    ∃ₛ rb : MachineRegs,
      ⌜rb.x19 = buf⌝ ∗
      oomAllowed ∗
      CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
      regsOwn rb ∗
      ptsTo buf .full [0#8] ∗
      vaSlots 1 ∗
      stdoutStream outBytes ∗
      stderrStream errBytes ∗
      fsEntries .full entries
  let loopPost : BitVec 64 → SepProp := fun pc =>
    ⌜pc = pc0 + 0x3c#64⌝ ∗
      ∃ₛ rb' : MachineRegs, ∃ₛ b : BitVec 8,
        ⌜b ≠ 0#8 ∧ rb'.x9 = b.zeroExtend 64⌝ ∗
        CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
        regsOwn rb' ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries .full entries
  have hpre :
      (oomAllowed ∗
        stopAllowed (partialStop onExit) ∗
        CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
        regsOwn rb0 ∗
        ptsTo buf .full [b0] ∗
        vaSlots 1 ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries .full entries) ⊢
      (stopAllowed (partialStop onExit) ∗ Inv) := by
    have hperm :
        (oomAllowed ∗
          stopAllowed (partialStop onExit) ∗
          CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
          regsOwn rb0 ∗
          ptsTo buf .full [b0] ∗
          vaSlots 1 ∗
          stdoutStream outBytes ∗
          stderrStream errBytes ∗
          fsEntries .full entries) ⊢
        (stopAllowed (partialStop onExit) ∗
          (oomAllowed ∗
            CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
            regsOwn rb0 ∗
            ptsTo buf .full [b0] ∗
            vaSlots 1 ∗
            stdoutStream outBytes ∗
            stderrStream errBytes ∗
            fsEntries .full entries)) := by sep_frame
    refine hperm.trans (sepConj_mono Entails.rfl ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb0)
    refine Entails.trans ?_ (sepExists_intro _ b0)
    exact pure_sepConj_intro_left hx19 Entails.rfl
  have hloop : Reaches onExit pc0 (stopAllowed (partialStop onExit) ∗ Inv) loopPost := by
    refine Reaches.partial_loop_here_partialStop
      (pc_hdr := pc0) (pc_mid := pc0 + 0x38#64) (Inv := Inv) (Mid := Mid) (post := loopPost) ?_ ?_ ?_
    · dsimp only [pc0]
      intro hEq
      have h38 : (0x38#64 : BitVec 64) = 0#64 := by bv_omega
      revert h38; decide
    · -- Header (`pc0`): OOM-capable `SYS_mmap(PROT_NONE)` then `SYS_getrandom`, branch on sampled byte.
      dsimp only [Inv, Mid, loopPost, pc0]
      refine Reaches.exists_left fun rb => ?_
      refine Reaches.exists_left fun b => ?_
      refine Reaches.pure_left fun hrbx19 => ?_
      sym_steps 6
      have hwordMmap :
          CodeAtomLoaded widgetOomPartialLoopAtom pl ⊢
            CodeWordAt widgetOomPartialLoopAtom.id pl 0x18 svc0InstrWord := by
        have h := codeAtomLoaded_word_noReloc (atom := widgetOomPartialLoopAtom) (pl := pl)
          (off := 0x18) (by decide) (by decide) (by decide) (by decide)
        have hw : Arm64.word32OfBytesLE widgetOomPartialLoopAtom.bytes 0x18 = svc0InstrWord := by
          decide
        rw [hw] at h
        exact h
      refine with_codeWordAt hwordMmap fun hcodeMmap halignMmap => ?_
      have hdup :
          CodeAtomLoaded widgetOomPartialLoopAtom pl ⊢
            (codeAt (pl.atomAddr widgetOomPartialLoopAtom.id + 0x18#64) (leBytes32 svc0InstrWord) ∗
              CodeAtomLoaded widgetOomPartialLoopAtom pl) :=
        Entails.trans
          (by rw [← pers_dup (CodeAtomLoaded widgetOomPartialLoopAtom pl)]; exact Entails.rfl)
          (sepConj_mono hcodeMmap Entails.rfl)
      refine Reaches.mono_pre (P' :=
        (codeAt (pl.atomAddr widgetOomPartialLoopAtom.id + 0x18#64) (leBytes32 svc0InstrWord) ∗
          (regsOwn { rb with x0 := 0#64, x1 := 0x1000#64, x2 := 0#64, x3 := 0x22#64,
                             x5 := 0#64, x8 := 222#64 } ∗
            oomAllowed ∗ vaSlots 1)) ∗
        (CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
          ptsTo buf .full [b] ∗
          stdoutStream outBytes ∗
          stderrStream errBytes ∗
          fsEntries .full entries)) ?_ ?_
      · exact (sepConj_mono hdup Entails.rfl).trans (by sep_frame)
      · refine Reaches.bind (Reaches.frame _
          (Reaches.step_sys_mmap_anon_protNone_oom halignMmap rfl (by dsimp only; decide) rfl (Or.inl rfl) rfl))
          fun pc1 => ?_
        rw [sepConj_assoc]
        refine Reaches.pure_left fun hpc1 => ?_
        subst hpc1
        rw [atomAddr_add_off_add4]
        rw [sepExists_sepConj_left]
        refine Reaches.exists_left fun base => ?_
        rw [sepConj_assoc]
        refine Reaches.pure_left fun _ => ?_
        refine Reaches.mono_pre (P' :=
          oomAllowed ∗
          CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
          regsOwn { rb with x0 := base, x1 := 0x1000#64, x2 := 0#64, x3 := 0x22#64,
                            x5 := 0#64, x8 := 222#64 } ∗
          ptsTo buf .full [b] ∗
          vaSlots 1 ∗
          stdoutStream outBytes ∗
          stderrStream errBytes ∗
          fsEntries .full entries) (by sep_frame) ?_
        sym_steps 4
        have hwordRand :
            CodeAtomLoaded widgetOomPartialLoopAtom pl ⊢
              CodeWordAt widgetOomPartialLoopAtom.id pl 0x2c svc0InstrWord := by
          have h := codeAtomLoaded_word_noReloc (atom := widgetOomPartialLoopAtom) (pl := pl)
            (off := 0x2c) (by decide) (by decide) (by decide) (by decide)
          have hw : Arm64.word32OfBytesLE widgetOomPartialLoopAtom.bytes 0x2c = svc0InstrWord := by
            decide
          rw [hw] at h
          exact h
        refine with_codeWordAt hwordRand fun hcodeRand halignRand => ?_
        refine Reaches.mono_pre (P' :=
          CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
          regsOwn { rb with x0 := rb.x19, x1 := 1#64, x2 := 0#64, x3 := 0x22#64,
                            x5 := 0#64, x8 := 278#64 } ∗
          ptsTo rb.x19 .full [b] ∗
          (oomAllowed ∗ vaSlots 1 ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
            fsEntries .full entries))
          (by rw [hrbx19]; sep_frame) ?_
        refine Reaches.step_sys_getrandom_in_ctx hcodeRand halignRand rfl
          (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) rfl
          (by dsimp only; decide) fun bytes hbytes_len => ?_
        rcases bytes with _ | ⟨b', _ | _⟩
        · simp at hbytes_len
        · clear hbytes_len
          rw [atomAddr_add_off_add4]
          refine Reaches.mono_pre (P' :=
            CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
            regsOwn { rb with x0 := 1#64, x1 := 1#64, x2 := 0#64, x3 := 0x22#64,
                              x5 := 0#64, x8 := 278#64 } ∗
            ptsTo buf .full [b'] ∗
            oomAllowed ∗ vaSlots 1 ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
            fsEntries .full entries)
            (by rw [hrbx19]; sep_frame) ?_
          sym_step
          sym_branch
          · -- Taken (`b' ≠ 0#8`): exit loop to `loopPost (pc0 + 0x3c)`.
            have hb0 : b' ≠ 0#8 := by
              intro h0
              subst h0
              revert hbr; decide
            apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
            refine Entails.trans ?_ (sepOr_intro_right _ _)
            refine pure_sepConj_intro_left rfl ?_
            refine Entails.trans ?_ (sepExists_intro _
              { rb with x0 := 1#64, x1 := 1#64, x2 := 0#64, x3 := 0x22#64,
                        x5 := 0#64, x8 := 278#64, x9 := BitVec.zeroExtend 64 b' })
            refine Entails.trans ?_ (sepExists_intro _ b')
            exact pure_sepConj_intro_left ⟨hb0, rfl⟩ (by sep_frame)
          · -- Fallthrough (`b' = 0#8`): retry via `pc0 + 0x38` with `Mid`.
            have hb0 : b' = 0#8 := by
              have hze : BitVec.zeroExtend 64 b' = 0#64 := by simpa using hbr
              have htr := congrArg (BitVec.truncate 8) hze
              simpa using htr
            subst hb0
            apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
            refine Entails.trans ?_ (sepOr_intro_left _ _)
            refine pure_sepConj_intro_left rfl ?_
            refine Entails.trans ?_ (sepExists_intro _
              { rb with x0 := 1#64, x1 := 1#64, x2 := 0#64, x3 := 0x22#64,
                        x5 := 0#64, x8 := 278#64, x9 := BitVec.zeroExtend 64 (0#8 : BitVec 8) })
            exact pure_sepConj_intro_left hrbx19 (by sep_frame)
        · simp at hbytes_len
    · -- Back-edge (`pc0 + 0x38`) -> `pc0` with `Inv`.
      dsimp only [Inv, Mid, loopPost, pc0]
      refine Reaches.exists_left fun rb => ?_
      refine Reaches.pure_left fun hrbx19 => ?_
      sym_branch
      rw [BitVec.add_zero]
      apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ rb)
      refine Entails.trans ?_ (sepExists_intro _ 0#8)
      exact pure_sepConj_intro_left hrbx19 (by sep_frame)
  -- Exit block (`pc0 + 0x3c`): `mov x0, x9; mov x8, #94; svc #0` (`SYS_exit_group`).
  refine Reaches.mono_pre hpre (Reaches.bind hloop fun pc1 => ?_)
  dsimp only [loopPost, pc0]
  refine Reaches.pure_left fun hpc1 => ?_
  subst hpc1
  refine Reaches.exists_left fun rb' => ?_
  refine Reaches.exists_left fun b => ?_
  refine Reaches.pure_left fun ⟨hb0, hrbx9⟩ => ?_
  sym_steps 2
  have hwordExit :
      CodeAtomLoaded widgetOomPartialLoopAtom pl ⊢
        CodeWordAt widgetOomPartialLoopAtom.id pl 0x44 svc0InstrWord := by
    have h := codeAtomLoaded_word_noReloc (atom := widgetOomPartialLoopAtom) (pl := pl)
      (off := 0x44) (by decide) (by decide) (by decide) (by decide)
    have hw : Arm64.word32OfBytesLE widgetOomPartialLoopAtom.bytes 0x44 = svc0InstrWord := by
      decide
    rw [hw] at h
    exact h
  refine with_codeWordAt hwordExit fun hcodeExit halignExit => ?_
  refine Reaches.mono_pre (P' :=
    codeAt (pl.atomAddr widgetOomPartialLoopAtom.id + 0x44#64) (leBytes32 svc0InstrWord) ∗
    regsOwn { rb' with x0 := rb'.x9, x8 := 94#64 } ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries .full entries) ?_ ?_
  · have hdup :
        CodeAtomLoaded widgetOomPartialLoopAtom pl ⊢
          (codeAt (pl.atomAddr widgetOomPartialLoopAtom.id + 0x44#64) (leBytes32 svc0InstrWord) ∗
            CodeAtomLoaded widgetOomPartialLoopAtom pl) :=
      Entails.trans
        (by rw [← pers_dup (CodeAtomLoaded widgetOomPartialLoopAtom pl)]; exact Entails.rfl)
        (sepConj_mono hcodeExit Entails.rfl)
    have hstep1 :
        (CodeAtomLoaded widgetOomPartialLoopAtom pl ∗
          regsOwn { rb' with x0 := rb'.x9, x8 := 94#64 } ∗
          stdoutStream outBytes ∗
          stderrStream errBytes ∗
          fsEntries .full entries) ⊢
        ((codeAt (pl.atomAddr widgetOomPartialLoopAtom.id + 0x44#64) (leBytes32 svc0InstrWord) ∗
            CodeAtomLoaded widgetOomPartialLoopAtom pl) ∗
          regsOwn { rb' with x0 := rb'.x9, x8 := 94#64 } ∗
          stdoutStream outBytes ∗
          stderrStream errBytes ∗
          fsEntries .full entries) :=
      sepConj_mono hdup Entails.rfl
    exact hstep1.trans (by sep_frame)
  · refine Reaches.step_sys_exit (fun _ => ⌜False⌝) halignExit (Or.inr rfl) fun fs _ => ?_
    dsimp only [onExit]
    rw [hrbx9]
    intro hzero
    apply hb0
    have htr := congrArg (BitVec.truncate 8) hzero
    have hmask : ∀ x : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 x &&& 0xff#64) = x := by
      decide
    rw [hmask b] at htr
    exact htr

/-- End-to-end `ProcessPartialRunsTo ... (fun _ => True)` adequacy closing a state that runs
    `widgetOomPartialLoopAtom` using BOTH `oomAllowed` (`SYS_mmap` with `PROT_NONE` on every
    iteration) and `stopAllowed (partialStop _)` (`Reaches.partial_loop_here_partialStop`). -/
public theorem test_oom_partial_loop_processPartialRunsTo
    {s0 : State} {pl : LinkPlacement} {buf : BitVec 64} {b0 : BitVec 8}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.atomAddr widgetOomPartialLoopAtom.id)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hstd : s0.fs.stdioClosed = 0#3)
    (hfd1 : ∃ d : FdEntry, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true)
    (hfd2 : ∃ d : FdEntry, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true)
    (hx19 : (MachineRegs.ofState s0).x19 = buf)
    (hvaSlot : 1 ≤ countFreeVaSlots s0.mem)
    (hmem : memPool s0.mem (fun _ => true) ⊢
      CodeAtomLoaded widgetOomPartialLoopAtom pl ∗ ptsTo buf .full [b0]) :
    ProcessPartialRunsTo Program.pureMem s0 (fun out => out.exitCode ≠ 0#64) (fun _ => True) := by
  let onExit : ProcessOutcome → Prop := fun out => out.exitCode ≠ 0#64
  refine stateBaseWorld_partial_adequacy_oom
    (onExit := onExit) (onStop := partialStop onExit)
    hrun hpc hva ?_ (fun _ _ h => partialStop_to_processPartialRunsTo h) hsig hstd hfd1 hfd2
  refine Entails.trans ?_
    ((widgetOomPartialLoopAtom_reaches_exit pl buf (MachineRegs.ofState s0) b0
      (ProcessOutcome.traceStreamBytes .stdout s0.trace)
      (ProcessOutcome.traceStreamBytes .stderr s0.trace)
      s0.fs.entries hx19).to_execAt (fun _ => false_elim _))
  rw [stateBaseWorld_eq]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hvaSlot
  rw [hk, vaSlots_add]
  have hcarve :
      (oomAllowed ∗
        (regsOwn (MachineRegs.ofState s0) ∗
          tpidrOwn .full s0.tpidrEl0 ∗
          brkOwn s0.brkStart s0.brk ∗
          physMem s0.physMemAvail ∗
          fdCredit (countFreeDynamicFds s0.fs) ∗
          (vaSlots 1 ∗ vaSlots k) ∗
          sigActionsOwn s0.sigActions ∗
          sigAltStackOwn s0.sigAltStack ∗
          sigMaskOwn s0.sigMask ∗
          sigPendingOwn s0.sigPending ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries ∗
          memPool s0.mem (fun _ => true)) ∗
        stopAllowed (partialStop onExit)) ⊢
      (oomAllowed ∗
        (regsOwn (MachineRegs.ofState s0) ∗
          tpidrOwn .full s0.tpidrEl0 ∗
          brkOwn s0.brkStart s0.brk ∗
          physMem s0.physMemAvail ∗
          fdCredit (countFreeDynamicFds s0.fs) ∗
          (vaSlots 1 ∗ vaSlots k) ∗
          sigActionsOwn s0.sigActions ∗
          sigAltStackOwn s0.sigAltStack ∗
          sigMaskOwn s0.sigMask ∗
          sigPendingOwn s0.sigPending ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries ∗
          (CodeAtomLoaded widgetOomPartialLoopAtom pl ∗ ptsTo buf .full [b0])) ∗
        stopAllowed (partialStop onExit)) := by
    refine sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl hmem))))))))))))
  exact hcarve.trans (by sep_frame)

/-- End-to-end whole-binary `ElfPartialRunsTo ... (oom := fun _ _ => True)` adequacy via
    `elfPartialRunsTo_of_loadState_reaches_oom_partialStop` combining `oomAllowed` and
    `stopAllowed (partialStop _)` on a partial loop that executes OOM-capable `SYS_mmap` on every
    iteration. -/
public theorem test_oom_partial_loop_elfPartialRunsTo
    {elfBytes : List (BitVec 8)} {img : ElfImage} {pre : ProcessInputs → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hloaded : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ∃ (pl : LinkPlacement) (buf : BitVec 64) (b0 : BitVec 8),
        img.entry = pl.atomAddr widgetOomPartialLoopAtom.id ∧
        (MachineRegs.ofState s0).x19 = buf ∧
        1 ≤ countFreeVaSlots s0.mem ∧
        (memPool s0.mem (fun _ => true) ⊢
          CodeAtomLoaded widgetOomPartialLoopAtom pl ∗ ptsTo buf .full [b0])) :
    ElfPartialRunsTo elfBytes pre (fun _ out => out.exitCode ≠ 0#64)
      (fun _ _ => True) Program.pureMem := by
  refine AtomSep.Process.elfPartialRunsTo_of_loadState_reaches_oom_partialStop
    hparse hbrk hvalid fun inputs s0 hpre hs0 => ?_
  obtain ⟨pl, buf, b0, hentry, hx19, hvaSlot, hmem⟩ := hloaded inputs s0 hpre hs0
  rw [hentry]
  refine Reaches.mono_pre ?_
    (widgetOomPartialLoopAtom_reaches_exit pl buf (MachineRegs.ofState s0) b0
      (ProcessOutcome.traceStreamBytes .stdout s0.trace)
      (ProcessOutcome.traceStreamBytes .stderr s0.trace)
      s0.fs.entries hx19)
  rw [fullStateWorld_eq, stateBaseWorld_eq]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hvaSlot
  rw [hk, vaSlots_add]
  have hcarve :
      (oomAllowed ∗
        (stdinStream s0.fs.stdin ∗
          fdOwn 1#64 .full stdioOutFdEntry ∗
          fdOwn 2#64 .full stdioOutFdEntry ∗
          regsOwn (MachineRegs.ofState s0) ∗
          tpidrOwn .full s0.tpidrEl0 ∗
          brkOwn s0.brkStart s0.brk ∗
          physMem s0.physMemAvail ∗
          fdCredit (countFreeDynamicFds s0.fs) ∗
          (vaSlots 1 ∗ vaSlots k) ∗
          sigActionsOwn s0.sigActions ∗
          sigAltStackOwn s0.sigAltStack ∗
          sigMaskOwn s0.sigMask ∗
          sigPendingOwn s0.sigPending ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries ∗
          memPool s0.mem (fun _ => true)) ∗
        stopAllowed (partialStop (fun out => out.exitCode ≠ 0#64))) ⊢
      (oomAllowed ∗
        (stdinStream s0.fs.stdin ∗
          fdOwn 1#64 .full stdioOutFdEntry ∗
          fdOwn 2#64 .full stdioOutFdEntry ∗
          regsOwn (MachineRegs.ofState s0) ∗
          tpidrOwn .full s0.tpidrEl0 ∗
          brkOwn s0.brkStart s0.brk ∗
          physMem s0.physMemAvail ∗
          fdCredit (countFreeDynamicFds s0.fs) ∗
          (vaSlots 1 ∗ vaSlots k) ∗
          sigActionsOwn s0.sigActions ∗
          sigAltStackOwn s0.sigAltStack ∗
          sigMaskOwn s0.sigMask ∗
          sigPendingOwn s0.sigPending ∗
          stdoutStream (ProcessOutcome.traceStreamBytes .stdout s0.trace) ∗
          stderrStream (ProcessOutcome.traceStreamBytes .stderr s0.trace) ∗
          fsEntries .full s0.fs.entries ∗
          (CodeAtomLoaded widgetOomPartialLoopAtom pl ∗ ptsTo buf .full [b0])) ∗
        stopAllowed (partialStop (fun out => out.exitCode ≠ 0#64))) := by
    refine sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl hmem)))))))))))))))
  exact hcarve.trans (by sep_frame)

end AtomSep.Testing.OomPartialAdequacy
