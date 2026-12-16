/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression Tests for `Reaches.partial_loop`, `Reaches.partial_loop_multi`, & `partialStop`

Covers positive tests for:
1. A non-deterministic `SYS_getrandom` rejection-sampling loop (`0x00..0x20`) proved via
   `Reaches.partial_loop_here_partialStop` (allowing arbitrary / oscillating oracle outcomes while
   guaranteeing every terminating run produces a non-zero sampled byte).
2. Sequential composition of two `SYS_getrandom` rejection-sampling loops (exercising the nested
   finite-horizon path when the continuation itself carries `stopAllowed (partialStop onExit)`).
3. True nested non-deterministic `SYS_getrandom` rejection-sampling loops via `Reaches.partial_loop`
   (outer loop calling the inner `SYS_getrandom` rejection loop via `blr x20` inside `hMid`,
   rejecting `0` in the inner loop and `1` in the outer loop without embedding `stopAllowed` in
   `Inv` or `Mid`).
4. Multi-midpoint partial loop via `Reaches.partial_loop_multi` (header branching to two distinct
   midpoints `≠ pc_hdr`).
5. Compatibility of `partialStop onExit` with `Reaches.stop_diverge_loop_here` via
   `partialStop_of_diverging`, with `stateBaseWorld_partial_adequacy` via
   `partialStop_to_processPartialRunsTo`, and with whole-binary `ElfPartialRunsTo` via
   `elfPartialRunsTo_of_loadState_reaches_partialStop`.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.PartialLoop

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-- Minimal AArch64 `SYS_getrandom` rejection-sampling loop:
    samples 1 byte into `[x19]` via `SYS_getrandom(x19, 1, 0)` and retries whenever the byte is `0`,
    jumping to `0x20` once a non-zero byte is sampled. -/
@[expose] def widgetGetrandomRejectAtom : CodeAtom :=
  { id := { unit := "widget_getrandom_reject.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xaa1303e0#32, -- 0x00 (pc_hdr): mov  x0, x19
      0xd2800021#32, -- 0x04:          mov  x1, #1
      0xd2800002#32, -- 0x08:          mov  x2, #0
      0xd28022c8#32, -- 0x0c:          mov  x8, #278 (SYS_getrandom)
      0xd4000001#32, -- 0x10:          svc  #0
      0x39400269#32, -- 0x14:          ldrb w9, [x19]
      0x35000049#32, -- 0x18:          cbnz w9, +8 (-> 0x20)
      0x17fffff9#32, -- 0x1c (pc_mid): b    #-28 (-> 0x00)
      0xd65f03c0#32  -- 0x20 (exit):   ret
    ]
    relocs := [] }

@[expose] def widgetPartialSpinAtom : CodeAtom :=
  { id := { unit := "widget_partial_spin.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xd503201f#32, -- 0x00: nop
      0x17ffffff#32  -- 0x04: b #-4
    ]
    relocs := [] }

/-- Outer non-deterministic rejection-sampling loop calling `widgetGetrandomRejectAtom` via
    `blr x20` and retrying whenever the sampled non-zero byte equals `1#8`, exiting at `0x10`
    only once `b ≠ 0#8 ∧ b ≠ 1#8`. -/
@[expose] def widgetNestedGetrandomAtom : CodeAtom :=
  { id := { unit := "widget_nested_getrandom.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xd63f0280#32, -- 0x00 (outer_hdr): blr  x20
      0x7100053f#32, -- 0x04:             cmp  w9, #1
      0x54000041#32, -- 0x08:             b.ne +8 (-> 0x10)
      0x17fffffd#32, -- 0x0c (outer_mid): b    #-12 (-> 0x00)
      0xd65f03c0#32  -- 0x10 (exit):      ret
    ]
    relocs := [] }

/-- Multi-midpoint loop whose header branches to two distinct midpoints (`0x04` and `0x08`, both
    `≠ 0x00`): `w9 = 0` spins via `0x04`, `w9 = 1` spins via `0x08..0x10`, and `w9 ∉ {0, 1}` exits
    at `0x14`. -/
@[expose] def widgetMultiMidpointAtom : CodeAtom :=
  { id := { unit := "widget_multi_midpoint.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0x35000049#32, -- 0x00 (hdr):  cbnz w9, +8 (-> 0x08)
      0x17ffffff#32, -- 0x04 (mid1): b    #-4  (-> 0x00)
      0x7100053f#32, -- 0x08 (mid2): cmp  w9, #1
      0x54000041#32, -- 0x0c:        b.ne +8  (-> 0x14)
      0x17fffffc#32, -- 0x10:        b    #-16 (-> 0x00)
      0xd65f03c0#32  -- 0x14 (exit): ret
    ]
    relocs := [] }

private theorem getrandom_rejection_loop_partial_aux
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (buf : BitVec 64) (rb0 : MachineRegs) (b0 : BitVec 8)
    (hx19 : rb0.x19 = buf) :
    let pc0 := pl.atomAddr widgetGetrandomRejectAtom.id
    Reaches onExit pc0
      (stopAllowed (partialStop onExit) ∗
        (CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb0 ∗ ptsTo buf .full [b0]))
      (fun pc =>
        ⌜pc = pc0 + 0x20#64⌝ ∗
          ∃ₛ rb' : MachineRegs, ∃ₛ b : BitVec 8,
            ⌜b ≠ 0#8 ∧ rb'.x19 = buf ∧ rb'.x9 = b.zeroExtend 64 ∧
              rb'.x20 = rb0.x20 ∧ rb'.x30 = rb0.x30⌝ ∗
            CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb' ∗ ptsTo buf .full [b]) := by
  intro pc0
  let Inv : SepProp :=
    ∃ₛ rb : MachineRegs, ∃ₛ b : BitVec 8,
      ⌜rb.x19 = buf ∧ rb.x20 = rb0.x20 ∧ rb.x30 = rb0.x30⌝ ∗
      CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb ∗ ptsTo buf .full [b]
  let Mid : SepProp :=
    ∃ₛ rb : MachineRegs,
      ⌜rb.x19 = buf ∧ rb.x20 = rb0.x20 ∧ rb.x30 = rb0.x30⌝ ∗
      CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb ∗ ptsTo buf .full [0#8]
  let post : BitVec 64 → SepProp := fun pc =>
    ⌜pc = pc0 + 0x20#64⌝ ∗
      ∃ₛ rb' : MachineRegs, ∃ₛ b : BitVec 8,
        ⌜b ≠ 0#8 ∧ rb'.x19 = buf ∧ rb'.x9 = b.zeroExtend 64 ∧
          rb'.x20 = rb0.x20 ∧ rb'.x30 = rb0.x30⌝ ∗
        CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb' ∗ ptsTo buf .full [b]
  have hpre :
      (stopAllowed (partialStop onExit) ∗
        (CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb0 ∗ ptsTo buf .full [b0])) ⊢
      (stopAllowed (partialStop onExit) ∗ Inv) := by
    refine sepConj_mono Entails.rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb0)
    refine Entails.trans ?_ (sepExists_intro _ b0)
    exact pure_sepConj_intro_left ⟨hx19, rfl, rfl⟩ Entails.rfl
  refine Reaches.mono_pre hpre ?_
  refine Reaches.partial_loop_here_partialStop
    (pc_hdr := pc0) (pc_mid := pc0 + 0x1c#64) (Inv := Inv) (Mid := Mid) (post := post) ?_ ?_ ?_
  · dsimp only [pc0]
    intro hEq
    have h1c : (0x1c#64 : BitVec 64) = 0#64 := by bv_omega
    revert h1c; decide
  · -- Header (`pc0`) -> either retry (`pc0 + 0x1c` with `Mid`) or accept (`post (pc0 + 0x20)`).
    dsimp only [Inv, Mid, post, pc0]
    refine Reaches.exists_left fun rb => ?_
    refine Reaches.exists_left fun b => ?_
    refine Reaches.pure_left fun ⟨hrbx19, hrbx20, hrbx30⟩ => ?_
    sym_steps 4
    have hword :
        CodeAtomLoaded widgetGetrandomRejectAtom pl ⊢
          CodeWordAt widgetGetrandomRejectAtom.id pl 0x10 svc0InstrWord := by
      have h := codeAtomLoaded_word_noReloc (atom := widgetGetrandomRejectAtom) (pl := pl)
        (off := 0x10) (by decide) (by decide) (by decide) (by decide)
      have hw : Arm64.word32OfBytesLE widgetGetrandomRejectAtom.bytes 0x10 = svc0InstrWord := by
        decide
      rw [hw] at h
      exact h
    refine with_codeWordAt hword fun hcode halign => ?_
    refine Reaches.mono_pre (P' :=
      CodeAtomLoaded widgetGetrandomRejectAtom pl ∗
      regsOwn { rb with x0 := rb.x19, x1 := 1#64, x2 := 0#64, x8 := 278#64 } ∗
      ptsTo rb.x19 .full [b] ∗ emp) (by rw [hrbx19]; sep_frame) ?_
    refine Reaches.step_sys_getrandom_in_ctx hcode halign rfl
      (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) rfl
      (by dsimp only; decide) fun bytes hbytes_len => ?_
    rcases bytes with _ | ⟨b', _ | _⟩
    · simp at hbytes_len
    · clear hbytes_len
      rw [atomAddr_add_off_add4]
      refine Reaches.mono_pre (P' :=
        CodeAtomLoaded widgetGetrandomRejectAtom pl ∗
        regsOwn { rb with x0 := 1#64, x1 := 1#64, x2 := 0#64, x8 := 278#64 } ∗
        ptsTo buf .full [b']) (by rw [hrbx19]; sep_frame) ?_
      -- `0x14: ldrb w9, [x19]`
      sym_step
      -- `0x18: cbnz w9, +8`
      sym_branch
      · -- Taken (`b' ≠ 0#8`): exit loop to `post (pc0 + 0x20)`.
        have hb0 : b' ≠ 0#8 := by
          intro h0
          subst h0
          revert hbr; decide
        apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
        refine Entails.trans ?_ (sepOr_intro_right _ _)
        refine pure_sepConj_intro_left rfl ?_
        refine Entails.trans ?_ (sepExists_intro _
          { rb with x0 := 1#64, x1 := 1#64, x2 := 0#64, x8 := 278#64,
                    x9 := BitVec.zeroExtend 64 b' })
        refine Entails.trans ?_ (sepExists_intro _ b')
        exact pure_sepConj_intro_left ⟨hb0, hrbx19, rfl, hrbx20, hrbx30⟩ (by sep_frame)
      · -- Fallthrough (`b' = 0#8`): retry via `pc0 + 0x1c` with `Mid`.
        have hb0 : b' = 0#8 := by
          have hze : BitVec.zeroExtend 64 b' = 0#64 := by simpa using hbr
          have htr := congrArg (BitVec.truncate 8) hze
          simpa using htr
        subst hb0
        apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
        refine Entails.trans ?_ (sepOr_intro_left _ _)
        refine pure_sepConj_intro_left rfl ?_
        refine Entails.trans ?_ (sepExists_intro _
          { rb with x0 := 1#64, x1 := 1#64, x2 := 0#64, x8 := 278#64,
                    x9 := BitVec.zeroExtend 64 (0#8 : BitVec 8) })
        exact pure_sepConj_intro_left ⟨hrbx19, hrbx20, hrbx30⟩ (by sep_frame)
    · simp at hbytes_len
  · -- Back-edge (`pc0 + 0x1c`) -> `pc0` with `Inv`.
    dsimp only [Inv, Mid, post, pc0]
    refine Reaches.exists_left fun rb => ?_
    refine Reaches.pure_left fun ⟨hrbx19, hrbx20, hrbx30⟩ => ?_
    sym_branch
    rw [BitVec.add_zero]
    apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb)
    refine Entails.trans ?_ (sepExists_intro _ 0#8)
    exact pure_sepConj_intro_left ⟨hrbx19, hrbx20, hrbx30⟩ (by sep_frame)

/-- One-shot `Reaches.partial_loop_here_partialStop` proof for a non-deterministic `SYS_getrandom`
    rejection-sampling loop: every terminating run reaches `pc0 + 0x20` with a non-zero byte in
    `[buf]` and `x9 = b.zeroExtend 64`. -/
theorem test_getrandom_rejection_loop_partial
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (buf : BitVec 64) (rb0 : MachineRegs) (b0 : BitVec 8)
    (hx19 : rb0.x19 = buf) :
    let pc0 := pl.atomAddr widgetGetrandomRejectAtom.id
    Reaches onExit pc0
      (stopAllowed (partialStop onExit) ∗
        (CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb0 ∗ ptsTo buf .full [b0]))
      (fun pc =>
        ⌜pc = pc0 + 0x20#64⌝ ∗
          ∃ₛ rb' : MachineRegs, ∃ₛ b : BitVec 8,
            ⌜b ≠ 0#8 ∧ rb'.x19 = buf ∧ rb'.x9 = b.zeroExtend 64 ∧ rb'.x30 = rb0.x30⌝ ∗
            CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb' ∗ ptsTo buf .full [b]) := by
  refine Reaches.mono_post (fun pc => ?_)
    (getrandom_rejection_loop_partial_aux onExit pl buf rb0 b0 hx19)
  refine sepConj_mono Entails.rfl ?_
  refine sepExists_elim fun rb' => sepExists_elim fun b => ?_
  refine pure_sepConj_elim_left fun ⟨hb0, h19, h9, _, h30⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine Entails.trans ?_ (sepExists_intro _ b)
  exact pure_sepConj_intro_left ⟨hb0, h19, h9, h30⟩ Entails.rfl

/-- Sequential composition of two `SYS_getrandom` rejection-sampling loops (running the same
    rejection atom twice via `ret` back to `pc0`): verifies that the continuation of the first
    `Reaches.partial_loop_here_partialStop` can itself invoke `Reaches.partial_loop_here_partialStop`
    under the same `stopAllowed (partialStop onExit)` token. -/
theorem test_sequential_getrandom_rejection_loops
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (buf : BitVec 64) (rb0 : MachineRegs) (b0 : BitVec 8)
    (hx19 : rb0.x19 = buf)
    (hx30 : rb0.x30 = pl.atomAddr widgetGetrandomRejectAtom.id) :
    let pc0 := pl.atomAddr widgetGetrandomRejectAtom.id
    Reaches onExit pc0
      (stopAllowed (partialStop onExit) ∗
        (CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb0 ∗ ptsTo buf .full [b0]))
      (fun pc =>
        ⌜pc = pc0 + 0x20#64⌝ ∗
          ∃ₛ rb' : MachineRegs, ∃ₛ b2 : BitVec 8,
            ⌜b2 ≠ 0#8 ∧ rb'.x9 = b2.zeroExtend 64⌝ ∗
            CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb' ∗ ptsTo buf .full [b2]) := by
  intro pc0
  have hdup :
      (stopAllowed (partialStop onExit) ∗
        (CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb0 ∗ ptsTo buf .full [b0])) ⊢
      ((stopAllowed (partialStop onExit) ∗
          (CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb0 ∗ ptsTo buf .full [b0])) ∗
        stopAllowed (partialStop onExit)) := by
    sep_frame
  refine Reaches.mono_pre hdup ?_
  refine Reaches.bind (Reaches.frame (stopAllowed (partialStop onExit))
    (test_getrandom_rejection_loop_partial onExit pl buf rb0 b0 hx19)) fun pc1 => ?_
  refine Reaches.mono_pre (by sep_perm) ?_
  refine Reaches.pure_left fun hpc1 => ?_
  subst hpc1
  rw [sepConj_comm]
  refine Reaches.mono_pre (P' :=
    stopAllowed (partialStop onExit) ∗
    (∃ₛ rb' : MachineRegs, ∃ₛ b : BitVec 8,
      ⌜b ≠ 0#8 ∧ rb'.x19 = buf ∧ rb'.x9 = b.zeroExtend 64 ∧ rb'.x30 = rb0.x30⌝ ∗
      CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb' ∗ ptsTo buf .full [b]) ∗ emp)
    (by rw [sepConj_emp]; exact Entails.rfl) ?_
  refine Reaches.exists_in_ctx fun rb1 => ?_
  refine Reaches.exists_in_ctx fun b1 => ?_
  refine Reaches.pure_in_ctx fun ⟨_, hrb1x19, _, hrb1x30⟩ => ?_
  refine Reaches.mono_pre (by sep_perm) ?_
  -- `0x20: ret` jumps back to `rb1.x30 = rb0.x30 = pc0` for the second rejection-sampling loop.
  sym_step
  change Reaches onExit rb1.x30
    (CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb1 ∗
      stopAllowed (partialStop onExit) ∗ ptsTo buf .full [b1]) _
  rw [hrb1x30, hx30]
  refine Reaches.mono_post (fun pc2 => ?_)
    (Reaches.mono_pre (by sep_frame)
      (test_getrandom_rejection_loop_partial onExit pl buf rb1 b1 hrb1x19))
  refine sepConj_mono Entails.rfl ?_
  refine sepExists_elim fun rb2 => sepExists_elim fun b2 => ?_
  refine pure_sepConj_elim_left fun ⟨hb2, _, hrb2x9, _⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb2)
  refine Entails.trans ?_ (sepExists_intro _ b2)
  exact pure_sepConj_intro_left ⟨hb2, hrb2x9⟩ Entails.rfl

/-- `partialStop onExit` strictly subsumes unconditional divergence (`Reaches.stop_diverge_loop_here`)
    via `partialStop_of_diverging`. -/
theorem test_partialStop_subsumes_diverge_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (post : BitVec 64 → SepProp) :
    let pc0 := pl.atomAddr widgetPartialSpinAtom.id
    Reaches onExit pc0
      (stopAllowed (partialStop onExit) ∗ (CodeAtomLoaded widgetPartialSpinAtom pl ∗ regsOwn rb0))
      post := by
  intro pc0
  let Inv : Nat → SepProp := fun _ => CodeAtomLoaded widgetPartialSpinAtom pl ∗ regsOwn rb0
  refine Reaches.stop_diverge_loop_here
    (pc_hdr := pc0) (pc_mid := fun _ => pc0 + 4#64)
    (Inv := Inv) (Mid := Inv) post (Reaches.refl _ _ _) ?_ ?_ ?_ ?_
  · intro _
    dsimp only [Inv, pc0]
    sym_step
    apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
    have hrb : ({ rb0 with sp := rb0.sp } : MachineRegs) = rb0 := rfl
    rw [hrb]
    sep_frame
  · intro _
    dsimp only [Inv, pc0]
    sym_branch
    have h0 : pl.atomAddr widgetPartialSpinAtom.id + 0#64 = pl.atomAddr widgetPartialSpinAtom.id :=
      BitVec.add_zero _
    rw [h0]
    apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
    have hrb : ({ rb0 with sp := rb0.sp } : MachineRegs) = rb0 := rfl
    rw [hrb]
    sep_frame
  · intro _ hEq
    dsimp only [pc0] at hEq
    have h4 : (4#64 : BitVec 64) = 0#64 := by bv_omega
    revert h4; decide
  · intro _ _ _ hdiv
    exact partialStop_of_diverging hdiv

/-- End-to-end adequacy bridge: `stopAllowed (partialStop onExit)` discharges
    `ProcessPartialRunsTo Program.pureMem` for any `oom` via `stateBaseWorld_partial_adequacy`. -/
theorem test_partialStop_adequacy_bridge
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hexec : (stateBaseWorld s0 ∗ stopAllowed (partialStop onExit)) ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0)
    (hstd : s0.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d : FdEntry, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d : FdEntry, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioErrFd, rfl, rfl, rfl⟩) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom :=
  stateBaseWorld_partial_adequacy hrun hpc hva hexec
    (fun _ _ h => partialStop_to_processPartialRunsTo h) hsig hstd hfd1 hfd2

/-- True nested non-deterministic `SYS_getrandom` rejection loops proved via `Reaches.partial_loop`:
    the outer loop calls the inner rejection loop (`widgetGetrandomRejectAtom`) via `blr x20`
    inside `hMid` without embedding `stopAllowed` in `Inv` or `Mid`, exiting only once a byte
    `b ≠ 0#8 ∧ b ≠ 1#8` is sampled. -/
theorem test_nested_getrandom_rejection_loops
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (buf : BitVec 64) (rb0 : MachineRegs) (b0 : BitVec 8)
    (hx19 : rb0.x19 = buf)
    (hx20 : rb0.x20 = pl.atomAddr widgetGetrandomRejectAtom.id) :
    let pcOuter := pl.atomAddr widgetNestedGetrandomAtom.id
    Reaches onExit pcOuter
      (stopAllowed (partialStop onExit) ∗
        (CodeAtomLoaded widgetNestedGetrandomAtom pl ∗
          CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb0 ∗ ptsTo buf .full [b0]))
      (fun pc =>
        ⌜pc = pcOuter + 0x10#64⌝ ∗
          ∃ₛ rb' : MachineRegs, ∃ₛ b : BitVec 8,
            ⌜b ≠ 0#8 ∧ b ≠ 1#8 ∧ rb'.x19 = buf ∧ rb'.x9 = b.zeroExtend 64⌝ ∗
            CodeAtomLoaded widgetNestedGetrandomAtom pl ∗
            CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb' ∗ ptsTo buf .full [b]) := by
  intro pcOuter
  let pcInner := pl.atomAddr widgetGetrandomRejectAtom.id
  let Inv : SepProp :=
    ∃ₛ rb : MachineRegs, ∃ₛ b : BitVec 8,
      ⌜rb.x19 = buf ∧ rb.x20 = pcInner⌝ ∗
      CodeAtomLoaded widgetNestedGetrandomAtom pl ∗
      CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb ∗ ptsTo buf .full [b]
  let Mid : SepProp :=
    ∃ₛ rb : MachineRegs, ∃ₛ b : BitVec 8,
      ⌜rb.x19 = buf ∧ rb.x20 = pcInner⌝ ∗
      CodeAtomLoaded widgetNestedGetrandomAtom pl ∗
      CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb ∗ ptsTo buf .full [b]
  let post : BitVec 64 → SepProp := fun pc =>
    ⌜pc = pcOuter + 0x10#64⌝ ∗
      ∃ₛ rb' : MachineRegs, ∃ₛ b : BitVec 8,
        ⌜b ≠ 0#8 ∧ b ≠ 1#8 ∧ rb'.x19 = buf ∧ rb'.x9 = b.zeroExtend 64⌝ ∗
        CodeAtomLoaded widgetNestedGetrandomAtom pl ∗
        CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb' ∗ ptsTo buf .full [b]
  have hpre :
      (stopAllowed (partialStop onExit) ∗
        (CodeAtomLoaded widgetNestedGetrandomAtom pl ∗
          CodeAtomLoaded widgetGetrandomRejectAtom pl ∗ regsOwn rb0 ∗ ptsTo buf .full [b0])) ⊢
      (stopAllowed (partialStop onExit) ∗ Inv) := by
    refine sepConj_mono Entails.rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb0)
    refine Entails.trans ?_ (sepExists_intro _ b0)
    exact pure_sepConj_intro_left ⟨hx19, hx20⟩ Entails.rfl
  refine Reaches.mono_pre hpre ?_
  refine Reaches.partial_loop
    (pc_hdr := pcOuter) (pc_mid := pcOuter + 0x0c#64) (Inv := Inv) (Mid := Mid) (post := post)
    ?_ ?_ ?_
  · dsimp only [pcOuter]
    intro hEq
    have h0c : (0x0c#64 : BitVec 64) = 0#64 := by bv_omega
    revert h0c; decide
  · -- Outer header (`pcOuter`) -> call inner `SYS_getrandom` loop -> check `w9 ≠ 1`.
    dsimp only [Inv, Mid, post, pcOuter, pcInner]
    rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun rb => ?_
    rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun b => ?_
    rw [← sepConj_assoc, sepConj_comm (stopAllowed (partialStop onExit)) _, sepConj_assoc]
    refine Reaches.pure_left fun ⟨hrbx19, hrbx20⟩ => ?_
    -- `0x00: blr x20` jumps to `rb.x20 = pcInner` with `x30 := pcOuter + 0x04`.
    sym_step
    change Reaches onExit rb.x20 _ _
    rw [hrbx20]
    refine Reaches.bind (Reaches.mono_pre (by rw [hrbx20]; sep_frame)
      (Reaches.frame (CodeAtomLoaded widgetNestedGetrandomAtom pl)
        (getrandom_rejection_loop_partial_aux onExit pl buf
          { rb with x30 := pl.atomAddr widgetNestedGetrandomAtom.id + 4#64 }
          b hrbx19))) fun pc1 => ?_
    rw [sepConj_assoc]
    refine Reaches.pure_left fun hpc1 => ?_
    subst hpc1
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun rb1 => ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun b1 => ?_
    rw [sepConj_assoc]
    refine Reaches.pure_left fun ⟨hb1_nz, hrb1x19, hrb1x9, hrb1x20, hrb1x30⟩ => ?_
    -- `0x20: ret` inside `widgetGetrandomRejectAtom` returns to `rb1.x30 = pcOuter + 0x04`.
    dsimp only at hrb1x20 hrb1x30
    sym_step
    change Reaches onExit rb1.x30 _ _
    rw [hrb1x30]
    -- `0x04: cmp w9, #1`
    sym_step
    -- `0x08: b.ne +8 (-> 0x10)`
    sym_branch
    · -- Taken (`b1 ≠ 1#8`): exit outer loop with `b1 ≠ 0#8 ∧ b1 ≠ 1#8`.
      have hb1_ne1 : b1 ≠ 1#8 := by
        intro h1
        subst h1
        rw [hrb1x9] at hbr
        revert hbr; decide
      apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
      refine Entails.trans ?_ (sepOr_intro_right _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _
        { rb1 with pstate := subPState (BitVec.truncate 32 rb1.x9) (BitVec.truncate 32 1#64) })
      refine Entails.trans ?_ (sepExists_intro _ b1)
      exact pure_sepConj_intro_left ⟨hb1_nz, hb1_ne1, hrb1x19, hrb1x9⟩ (by rw [hrb1x30]; sep_frame)
    · -- Fallthrough (`b1 = 1#8`): retry outer loop via `pcOuter + 0x0c` (`Mid`).
      apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _
        { rb1 with pstate := subPState (BitVec.truncate 32 rb1.x9) (BitVec.truncate 32 1#64) })
      refine Entails.trans ?_ (sepExists_intro _ b1)
      exact pure_sepConj_intro_left ⟨hrb1x19, hrb1x20.trans hrbx20⟩ (by rw [hrb1x30]; sep_frame)
  · -- Outer back-edge (`pcOuter + 0x0c`) -> `pcOuter` with `Inv`.
    dsimp only [Inv, Mid, post, pcOuter, pcInner]
    rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun rb => ?_
    rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun b => ?_
    rw [← sepConj_assoc, sepConj_comm (stopAllowed (partialStop onExit)) _, sepConj_assoc]
    refine Reaches.pure_left fun ⟨hrbx19, hrbx20⟩ => ?_
    sym_branch
    rw [BitVec.add_zero]
    apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb)
    refine Entails.trans ?_ (sepExists_intro _ b)
    exact pure_sepConj_intro_left ⟨hrbx19, hrbx20⟩ (by sep_frame)

/-- Multi-midpoint partial-correctness loop test via `Reaches.partial_loop_multi`: header `0x00`
    branches to two distinct midpoints (`0x04` and `0x08`), both `≠ 0x00`. -/
theorem test_multi_midpoint_partial_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    let pc0 := pl.atomAddr widgetMultiMidpointAtom.id
    Reaches onExit pc0
      (stopAllowed (partialStop onExit) ∗
        (CodeAtomLoaded widgetMultiMidpointAtom pl ∗ regsOwn rb0))
      (fun pc =>
        ⌜pc = pc0 + 0x14#64⌝ ∗
          ∃ₛ rb' : MachineRegs,
            ⌜BitVec.truncate 32 rb'.x9 ≠ 0#32 ∧ BitVec.truncate 32 rb'.x9 ≠ 1#32⌝ ∗
            CodeAtomLoaded widgetMultiMidpointAtom pl ∗ regsOwn rb') := by
  intro pc0
  let Inv : SepProp :=
    ∃ₛ rb : MachineRegs, CodeAtomLoaded widgetMultiMidpointAtom pl ∗ regsOwn rb
  let Mid : BitVec 64 → SepProp := fun pc =>
    (⌜pc = pc0 + 4#64⌝ ∗
      ∃ₛ rb : MachineRegs, CodeAtomLoaded widgetMultiMidpointAtom pl ∗ regsOwn rb) ∨ₛ
    (⌜pc = pc0 + 8#64⌝ ∗
      ∃ₛ rb : MachineRegs, ⌜BitVec.truncate 32 rb.x9 ≠ 0#32⌝ ∗
        CodeAtomLoaded widgetMultiMidpointAtom pl ∗ regsOwn rb)
  let post : BitVec 64 → SepProp := fun pc =>
    ⌜pc = pc0 + 0x14#64⌝ ∗
      ∃ₛ rb' : MachineRegs,
        ⌜BitVec.truncate 32 rb'.x9 ≠ 0#32 ∧ BitVec.truncate 32 rb'.x9 ≠ 1#32⌝ ∗
        CodeAtomLoaded widgetMultiMidpointAtom pl ∗ regsOwn rb'
  have hpre :
      (stopAllowed (partialStop onExit) ∗
        (CodeAtomLoaded widgetMultiMidpointAtom pl ∗ regsOwn rb0)) ⊢
      (stopAllowed (partialStop onExit) ∗ Inv) := by
    dsimp only [Inv]
    exact sepConj_mono Entails.rfl
      (sepExists_intro (fun rb => CodeAtomLoaded widgetMultiMidpointAtom pl ∗ regsOwn rb) rb0)
  refine Reaches.mono_pre hpre ?_
  refine Reaches.partial_loop_multi (pc_hdr := pc0) (Inv := Inv) (Mid := Mid) (post := post) ?_ ?_
  · dsimp only [Inv, Mid, post, pc0]
    rw [sepExists_sepConj_right]
    refine Reaches.exists_left fun rb => ?_
    sym_branch
    · -- Taken (`w9 ≠ 0`): midpoint `pc0 + 8#64`.
      have hne8 : pl.atomAddr widgetMultiMidpointAtom.id + 8#64 ≠
          pl.atomAddr widgetMultiMidpointAtom.id := by
        intro hEq
        have h8 : (8#64 : BitVec 64) = 0#64 := by bv_omega
        revert h8; decide
      apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left hne8 ?_
      refine Entails.trans ?_ (sepOr_intro_right _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ rb)
      exact pure_sepConj_intro_left (by simpa using hbr) (by sep_frame)
    · -- Fallthrough (`w9 = 0`): midpoint `pc0 + 4#64`.
      have hne4 : pl.atomAddr widgetMultiMidpointAtom.id + 4#64 ≠
          pl.atomAddr widgetMultiMidpointAtom.id := by
        intro hEq
        have h4 : (4#64 : BitVec 64) = 0#64 := by bv_omega
        revert h4; decide
      apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left hne4 ?_
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ rb)
      sep_frame
  · intro pc_mid _
    dsimp only [Inv, Mid, post, pc0]
    rw [sepConj_comm (stopAllowed (partialStop onExit)) _]
    rw [sepOr_sepConj_left]
    refine Reaches.or_left ?_ ?_
    · -- Midpoint 1 (`pc0 + 4`): `b #-4 -> pc0`.
      rw [sepConj_assoc]
      refine Reaches.pure_left fun hpc => ?_
      subst hpc
      rw [sepExists_sepConj_left]
      refine Reaches.exists_left fun rb => ?_
      sym_branch
      rw [BitVec.add_zero]
      apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ rb)
      sep_frame
    · -- Midpoint 2 (`pc0 + 8`): `cmp w9, #1; b.ne +8 -> exit; b #-16 -> pc0`.
      rw [sepConj_assoc]
      refine Reaches.pure_left fun hpc => ?_
      subst hpc
      rw [sepExists_sepConj_left]
      refine Reaches.exists_left fun rb => ?_
      rw [sepConj_assoc]
      refine Reaches.pure_left fun hnz => ?_
      sym_step
      sym_branch
      · -- Taken (`w9 ≠ 1`): exit at `pc0 + 0x14`.
        have hne1 : BitVec.truncate 32 rb.x9 ≠ 1#32 := by
          intro h1
          rw [h1] at hbr
          revert hbr; decide
        apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
        refine Entails.trans ?_ (sepOr_intro_right _ _)
        refine pure_sepConj_intro_left rfl ?_
        refine Entails.trans ?_ (sepExists_intro _
          { rb with pstate := subPState (BitVec.truncate 32 rb.x9) (BitVec.truncate 32 1#64) })
        exact pure_sepConj_intro_left ⟨hnz, hne1⟩ (by sep_frame)
      · -- Fallthrough (`w9 = 1`): `b #-16 -> pc0`.
        sym_branch
        rw [BitVec.add_zero]
        apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
        refine Entails.trans ?_ (sepOr_intro_left _ _)
        refine pure_sepConj_intro_left rfl ?_
        refine Entails.trans ?_ (sepExists_intro _
          { rb with pstate := subPState (BitVec.truncate 32 rb.x9) (BitVec.truncate 32 1#64) })
        sep_frame

/-- End-to-end whole-binary `ElfPartialRunsTo` adequacy bridge via
    `elfPartialRunsTo_of_loadState_reaches_partialStop`: discharges `ElfPartialRunsTo` directly
    from a `Reaches ... (fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs)))` proof
    (such as one invoking nested `Reaches.partial_loop`). -/
theorem test_partialStop_elfPartialRunsTo_bridge
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs))) (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_reaches_partialStop hparse hbrk hvalid hrun

end AtomSep.Testing.PartialLoop
