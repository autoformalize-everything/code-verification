/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Refinement
public import Equivalence.Testing.PilotElfKit
import Equivalence.Proofs.HybridSim
import Equivalence.Proofs.UnaryInRel
import ProofLib.Process.ElfInit

/-!
# Pilots 4a & 4b: Zero-TCB Prophecy Elimination and Relative Peak-Memory Scaling

End-to-end static AArch64 ELF64 machine-code pilots validating two orthogonal capabilities of the
hybrid relational + single-behavior refinement framework:

- **Pilot 4a (`pilot4a_prophecy_refines`)**: Early nondeterministic choice in `earlyChoiceAElf`
  (`SYS_GETRANDOM` before writing `'H'`) refined by late nondeterministic choice in
  `lateChoiceBElf` (writing `'H'` before `SYS_GETRANDOM`), proved via zero-TCB
  `Equivalence.Proofs.prophecy_elim` over prophecy domain `P := BitVec 8`.
- **Pilot 4b (`pilot4b_relative_mem_refines`, `pilot4b_relative_mem_noLimit`)**: Relative
  physical-memory scaling (`MemLimit.scaled 2 0`) between `memAElf` (`SYS_BRK` growth of `4096`
  bytes) and `memBElf` (`SYS_BRK` growth of `8192 = 2 * 4096` bytes), explicitly witnessing the
  ghost peak-usage invariant `MemCoupling ⟨2, 0⟩ mA0` when `4096 ≤ mA0` and clean OOM behavior
  when `mA0 < 4096`, plus automatic weakening to `MemLimit.noLimit`.
-/

set_option autoImplicit false

namespace Equivalence.Testing.HybridProphecyMemPilot

open Arm64 Arm64.Process AsmCore AtomSep AtomSep.Process
open Equivalence Equivalence.Proofs Equivalence.Testing

/-! ## Shared Private Helpers -/

/-- Single-pass Boolean validator for a pilot ELF binary and its expected decoded instruction list:
    evaluates `ElfImage.parse` once per binary under `decide +kernel`. -/
private def pilotSpecOk (e : List (BitVec 8)) (instrs : List (BitVec 64 × Instr)) : Bool :=
  match ElfImage.parse e with
  | .error _ => false
  | .ok img =>
      let snap : Memory := ⟨Snapshot.loadCellAt img.segments⟩
      img.WellFormed &&
      decide (img.entry = pilotEntry) &&
      decide (img.brkStart = pilotBrkStart) &&
      decide (img.brkStart.toNat ≤ STACK_BASE_MIN) &&
      decide (snap.perm pilotBufAddr = some Perm.rw) &&
      decide (snap.isLazyFree pilotBufAddr = false) &&
      decide (snap.perm (pilotBufAddr + 1#64) = some Perm.rw) &&
      decide (snap.isLazyFree (pilotBufAddr + 1#64) = false) &&
      instrs.all fun p =>
        decide (0x400000 ≤ p.1.toNat) &&
        decide (p.1.toNat + 4 ≤ 0x401000) &&
        decide (Program.pureMem.fetchMem snap p.1 = some p.2)

private structure PilotParsed (e : List (BitVec 8)) (instrs : List (BitVec 64 × Instr)) : Type where
  img      : ElfImage
  hParse   : ElfImage.parse e = .ok img
  hWf      : img.WellFormed = true
  hEntry   : img.entry = pilotEntry
  hBrk     : img.brkStart = pilotBrkStart
  hBrkLe   : img.brkStart.toNat ≤ STACK_BASE_MIN
  hBufSnap : PilotBufReady ⟨Snapshot.loadCellAt img.segments⟩
  hAll     : ∀ p ∈ instrs,
    0x400000 ≤ p.1.toNat ∧ p.1.toNat + 4 ≤ 0x401000 ∧
    Program.pureMem.fetchMem ⟨Snapshot.loadCellAt img.segments⟩ p.1 = some p.2

private def pilotParsedOfOk {e : List (BitVec 8)} {instrs : List (BitVec 64 × Instr)}
    (h : pilotSpecOk e instrs = true) : PilotParsed e instrs := by
  unfold pilotSpecOk at h
  cases hP : ElfImage.parse e with
  | error _ =>
      rw [hP] at h
      cases h
  | ok img =>
      rw [hP] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hWf, hEntry⟩, hBrk⟩, hBrkLe⟩, hp0⟩, hl0⟩, hp1⟩, hl1⟩, hAll⟩
      exact
        { img := img
          hParse := hP
          hWf := hWf
          hEntry := hEntry
          hBrk := hBrk
          hBrkLe := hBrkLe
          hBufSnap := ⟨hp0, hl0, hp1, hl1⟩
          hAll := fun p hp => by
            have := hAll p hp
            exact ⟨this.1.1, this.1.2, this.2⟩ }

private theorem PilotParsed.fetch {e : List (BitVec 8)} {instrs : List (BitVec 64 × Instr)}
    (P : PilotParsed e instrs) {s : State} {pc : BitVec 64} {inst : Instr}
    (hRx : PilotRxLoaded P.img s.mem) (hPc : s.pc = pc)
    (k : Nat) (hAt : instrs[k]? = some (pc, inst)) :
    Program.pureMem.fetchMem s.mem s.pc = some inst := by
  have hMem : (pc, inst) ∈ instrs := List.mem_of_getElem? hAt
  have ⟨hLo, hHi, hSnap⟩ := P.hAll (pc, inst) hMem
  rw [hPc]
  exact (fetchMem_of_pilotRxLoaded hRx hLo hHi).trans hSnap

private theorem stepsOn_trans {stepB : State → State → Prop} {s1 s2 s3 : State}
    (h12 : StepsOn stepB s1 s2) (h23 : StepsOn stepB s2 s3) : StepsOn stepB s1 s3 := by
  induction h12 with
  | refl _ => exact h23
  | step h1 _ ih => exact StepsOn.step h1 (ih h23)

private theorem terminated_exited_unique {s : State} {code : BitVec 64} {out : ProcessOutcome}
    (hEx : s.status = .Exited code) (hTerm : ProcessTerminatedOutcome s out) :
    out = ProcessOutcome.ofOsState code s.os := by
  rcases hTerm with ⟨c, hEq, hOut⟩ | ⟨sig, hEq, _⟩
  · change s.status = .Exited c at hEq
    rw [hEx] at hEq
    cases hEq
    exact hOut
  · change s.status = .Signaled sig at hEq
    rw [hEx] at hEq
    cases hEq

private theorem not_terminated_of_running {s : State} {out : ProcessOutcome}
    (hRun : s.status = .Running) (hTerm : ProcessTerminatedOutcome s out) : False := by
  rcases hTerm with ⟨c, hEq, _⟩ | ⟨sig, hEq, _⟩
  · change s.status = .Exited c at hEq; rw [hRun] at hEq; cases hEq
  · change s.status = .Signaled sig at hEq; rw [hRun] at hEq; cases hEq

/-- Concatenate two `DetChain`s without nesting intermediate `let`-bindings. -/
private def detChain_trans {s0 s1 s2 : State} {n1 n2 : Nat}
    (c1 : DetChain s0 s1 n1) (c2 : DetChain s1 s2 n2) : DetChain s0 s2 (n1 + n2) where
  states := fun i =>
    if h : i.1 < n1 then c1.states ⟨i.1, Nat.lt_succ_of_lt h⟩
    else c2.states ⟨i.1 - n1, by omega⟩
  h0 := by
    by_cases h : 0 < n1
    · simp only [h, ↓reduceDIte]; exact c1.h0
    · have hn1 : n1 = 0 := by omega
      subst hn1
      simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.sub_zero]
      rw [c2.h0, ← c1.hf]
      exact c1.h0
  hf := by
    have h : ¬ n1 + n2 < n1 := by omega
    simp only [h, ↓reduceDIte]
    have hIdx : (⟨n1 + n2 - n1, by omega⟩ : Fin (n2 + 1)) = ⟨n2, Nat.lt_succ_self n2⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hIdx, c2.hf]
  hstep := fun i => by
    by_cases h1 : i.1 < n1
    · simp only [h1, ↓reduceDIte]
      have hst := c1.hstep ⟨i.1, h1⟩
      refine ⟨hst.1, fun sve => ?_⟩
      by_cases h2 : i.1 + 1 < n1
      · simp only [h2, ↓reduceDIte]; exact hst.2 sve
      · simp only [h2, ↓reduceDIte]
        have hEq1 : (⟨i.1 + 1, Nat.succ_lt_succ h1⟩ : Fin (n1 + 1)) =
            ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext (by dsimp only; omega)
        have hEq2 : (⟨i.1 + 1 - n1, by omega⟩ : Fin (n2 + 1)) =
            ⟨0, Nat.zero_lt_succ n2⟩ := Fin.ext (by dsimp only; omega)
        have hEnd : c2.states ⟨0, Nat.zero_lt_succ n2⟩ = c1.states ⟨n1, Nat.lt_succ_self n1⟩ :=
          c2.h0.trans c1.hf.symm
        rw [hEq2, hEnd, ← hEq1]
        exact hst.2 sve
    · have h2 : ¬ i.1 + 1 < n1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hst := c2.hstep ⟨i.1 - n1, by omega⟩
      refine ⟨hst.1, fun sve => ?_⟩
      have hIdx : (⟨i.1 - n1 + 1, by omega⟩ : Fin (n2 + 1)) =
          ⟨i.1 + 1 - n1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [← hIdx]
      exact hst.2 sve

/-- Deterministic-modulo-SVE `n`-step chain under `Program.pureMem` where every non-final state
    is `.Running` and satisfies `P`. -/
private structure DetChainProp (P : State → Prop) (s0 sf : State) (n : Nat) : Type where
  states : Fin (n + 1) → State
  h0     : states ⟨0, Nat.zero_lt_succ n⟩ = s0
  hf     : states ⟨n, Nat.lt_succ_self n⟩ = sf
  hstep  : ∀ i : Fin n,
    (states ⟨i.1, Nat.lt_succ_of_lt i.2⟩).status = .Running ∧
    P (states ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ∧
    ∀ sve : SveState,
      Step Program.pureMem { states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ with sve := sve }
        { states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ with sve := sve } ∧
      ∀ s', Step Program.pureMem { states ⟨i.1, Nat.lt_succ_of_lt i.2⟩ with sve := sve } s' →
        ∃ sve' : SveState, s' = { states ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ with sve := sve' }

private def detChainProp_nil {P : State → Prop} (s : State) : DetChainProp P s s 0 where
  states := fun _ => s
  h0 := rfl
  hf := rfl
  hstep := fun i => Fin.elim0 i

private def detChainProp_cons {P : State → Prop} {s0 s1 sf : State} {n : Nat}
    (hrun : s0.status = .Running) (hP : P s0)
    (huniq : ∀ sve : SveState,
      Step Program.pureMem { s0 with sve := sve } { s1 with sve := sve } ∧
      ∀ s', Step Program.pureMem { s0 with sve := sve } s' →
        ∃ sve' : SveState, s' = { s1 with sve := sve' })
    (rest : DetChainProp P s1 sf n) : DetChainProp P s0 sf (n + 1) where
  states := fun i =>
    match i with
    | ⟨0, _⟩ => s0
    | ⟨k + 1, hk⟩ => rest.states ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  h0 := rfl
  hf := rest.hf
  hstep := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨hrun, hP, fun sve => by dsimp only; rw [rest.h0]; exact huniq sve⟩
    | ⟨k + 1, hk⟩ => rest.hstep ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private def detChainProp_trans {P : State → Prop} {s0 s1 s2 : State} {n1 n2 : Nat}
    (c1 : DetChainProp P s0 s1 n1) (c2 : DetChainProp P s1 s2 n2) :
    DetChainProp P s0 s2 (n1 + n2) where
  states := fun i =>
    if h : i.1 < n1 then c1.states ⟨i.1, Nat.lt_succ_of_lt h⟩
    else c2.states ⟨i.1 - n1, by omega⟩
  h0 := by
    by_cases h : 0 < n1
    · simp only [h, ↓reduceDIte]; exact c1.h0
    · have hn1 : n1 = 0 := by omega
      subst hn1
      simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.sub_zero]
      rw [c2.h0, ← c1.hf]
      exact c1.h0
  hf := by
    have h : ¬ n1 + n2 < n1 := by omega
    simp only [h, ↓reduceDIte]
    have hIdx : (⟨n1 + n2 - n1, by omega⟩ : Fin (n2 + 1)) = ⟨n2, Nat.lt_succ_self n2⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hIdx, c2.hf]
  hstep := fun i => by
    by_cases h1 : i.1 < n1
    · simp only [h1, ↓reduceDIte]
      have hst := c1.hstep ⟨i.1, h1⟩
      refine ⟨hst.1, hst.2.1, fun sve => ?_⟩
      by_cases h2 : i.1 + 1 < n1
      · simp only [h2, ↓reduceDIte]; exact hst.2.2 sve
      · simp only [h2, ↓reduceDIte]
        have hEq1 : (⟨i.1 + 1, Nat.succ_lt_succ h1⟩ : Fin (n1 + 1)) =
            ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext (by dsimp only; omega)
        have hEq2 : (⟨i.1 + 1 - n1, by omega⟩ : Fin (n2 + 1)) =
            ⟨0, Nat.zero_lt_succ n2⟩ := Fin.ext (by dsimp only; omega)
        have hEnd : c2.states ⟨0, Nat.zero_lt_succ n2⟩ = c1.states ⟨n1, Nat.lt_succ_self n1⟩ :=
          c2.h0.trans c1.hf.symm
        rw [hEq2, hEnd, ← hEq1]
        exact hst.2.2 sve
    · have h2 : ¬ i.1 + 1 < n1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hst := c2.hstep ⟨i.1 - n1, by omega⟩
      refine ⟨hst.1, hst.2.1, fun sve => ?_⟩
      have hIdx : (⟨i.1 - n1 + 1, by omega⟩ : Fin (n2 + 1)) =
          ⟨i.1 + 1 - n1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [← hIdx]
      exact hst.2.2 sve

private theorem stepsOn_mono {R1 R2 : State → State → Prop}
    {s u : State} (h : StepsOn R1 s u) (hImp : ∀ s s', R1 s s' → R2 s s') : StepsOn R2 s u := by
  induction h with
  | refl _ => exact .refl _
  | step h1 _ ih => exact .step (hImp _ _ h1) ih

private theorem detChainProp_steps_split {P : State → Prop} {s0 sf u : State} {n : Nat}
    {valid : State → State → Prop}
    (c : DetChainProp P s0 sf n)
    (hValid : ∀ s sve s', P s → valid { s with sve := sve } s')
    (k : Nat) (hk : k ≤ n) (sve : SveState)
    (hSt : Steps Program.pureMem { c.states ⟨k, Nat.lt_succ_of_le hk⟩ with sve := sve } u) :
    StepsOn (fun s s' => Step Program.pureMem s s' ∧ valid s s')
      { c.states ⟨k, Nat.lt_succ_of_le hk⟩ with sve := sve } u ∨
    ∃ sveMid : SveState,
      StepsOn (fun s s' => Step Program.pureMem s s' ∧ valid s s')
        { c.states ⟨k, Nat.lt_succ_of_le hk⟩ with sve := sve } { sf with sve := sveMid } ∧
      Steps Program.pureMem { sf with sve := sveMid } u := by
  generalize hStart : ({ c.states ⟨k, Nat.lt_succ_of_le hk⟩ with sve := sve } : State) = start at hSt
  induction hSt generalizing k sve with
  | refl _ =>
      subst hStart
      exact Or.inl (StepsOn.refl _)
  | step h1 h2 ih =>
      rename_i s1 s2 s3
      subst hStart
      by_cases hEq : k = n
      · subst hEq
        rw [c.hf] at h1 ⊢
        exact Or.inr ⟨sve, StepsOn.refl _, Steps.step h1 h2⟩
      · have hkLt : k < n := by omega
        have hst := c.hstep ⟨k, hkLt⟩
        obtain ⟨sve', hs2⟩ := (hst.2.2 sve).2 s2 h1
        rcases ih (k + 1) hkLt sve' hs2.symm with hOn | ⟨sveMid, hPre, hAfter⟩
        · exact Or.inl (StepsOn.step ⟨h1, hValid _ sve s2 hst.2.1⟩ (hs2 ▸ hOn))
        · exact Or.inr ⟨sveMid, StepsOn.step ⟨h1, hValid _ sve s2 hst.2.1⟩ (hs2 ▸ hPre), hAfter⟩

private theorem detChainProp_run_eq {P : State → Prop} {s0 sf : State} {n : Nat}
    (c : DetChainProp P s0 sf n) {run : Nat → State} {off : Nat} {sve0 : SveState}
    (hStart : run off = { s0 with sve := sve0 })
    (hRun : ∀ m, Step Program.pureMem (run m) (run (m + 1))) :
    ∀ k (hk : k ≤ n), ∃ sve : SveState,
      run (off + k) = { c.states ⟨k, Nat.lt_succ_of_le hk⟩ with sve := sve } := by
  intro k hk
  induction k with
  | zero =>
      simp only [Nat.add_zero]
      exact ⟨sve0, by rw [hStart, c.h0]⟩
  | succ k ih =>
      have hkLt : k < n := by omega
      obtain ⟨sve, hPrev⟩ := ih (Nat.le_of_lt hkLt)
      have hStep := hRun (off + k)
      rw [hPrev] at hStep
      have hst := c.hstep ⟨k, hkLt⟩
      obtain ⟨sve', hEq⟩ := (hst.2.2 sve).2 _ hStep
      exact ⟨sve', by simpa [Nat.add_assoc] using hEq⟩

/-- Zero-TCB prophecy elimination for a terminating `B` execution with a single nondeterministic
    branch at `sMid` (`pc = midPc`) choosing `b : P`, refined against `A` where `A` chooses `b` early. -/
private theorem prophecy_elim_single_branch {Ev Out P : Type} [Inhabited P]
    {obs : Observer Ev Out}
    {s0A s0B sMid : State} {midPc : BitVec 64} {n1 n2 : Nat}
    {sPost sFin sfA : P → State} {codeB : P → BitVec 64} {outA : P → ProcessOutcome}
    (hMidPc : sMid.pc = midPc)
    (cPre : DetChainProp (fun s => s.pc ≠ midPc) s0B sMid n1)
    (hMidRun : sMid.status = .Running)
    (hMidStep : ∀ sve s', Step Program.pureMem { sMid with sve := sve } s' ↔
      ∃ (b : P) (sve' : SveState), sve'.vlLen = sve.vlLen ∧ s' = { sPost b with sve := sve' })
    (cPost : ∀ b : P, DetChainProp (fun s => s.pc ≠ midPc) (sPost b) (sFin b) n2)
    (hFinEx : ∀ b : P, (sFin b).status = .Exited (codeB b))
    (hStepsA : ∀ b : P, Steps Program.pureMem s0A (sfA b))
    (hTermA : ∀ b : P, ProcessTerminatedOutcome (sfA b) (outA b))
    (hTr : ∀ b : P, obs.projectTrace (sfA b).trace = obs.projectTrace (sFin b).trace)
    (hOut : ∀ b : P, obs.outcome (outA b) = obs.outcome (ProcessOutcome.ofOsState (codeB b) (sFin b).os)) :
    (∀ tr, ¬ HasBehavior obs s0B (.wrong tr)) ∧
    (∀ tr, ¬ HasBehavior obs s0B (.oom tr)) ∧
    (∀ beh, HasBehavior obs s0B beh → HasBehavior obs s0A beh) := by
  let valid : P → State → State → Prop := fun π s s' =>
    s.pc = midPc → ∃ sve' : SveState, s' = { sPost π with sve := sve' }
  let N : Nat := n1 + 1 + n2
  let statesπ : P → Fin (N + 1) → State := fun π i =>
    if h : i.1 ≤ n1 then
      cPre.states ⟨i.1, Nat.lt_succ_of_le h⟩
    else
      (cPost π).states ⟨i.1 - (n1 + 1), by omega⟩
  let I : P → Nat → Bool → State → State → Prop := fun π k progA sA sB =>
    ∃ (i : Fin (N + 1)) (sve : SveState),
      k = N - i.1 ∧ { statesπ π i with sve := sve } = sB ∧ s0A = sA ∧ false = progA
  refine prophecy_elim (lt := (· < ·)) (hwf := Nat.lt_wfRel.wf)
    valid I (fun _ => N) traceMonotone_pureMem ?_ ?_ ?_ ?_
  · -- `hCoverFin`
    intro sf hSteps
    have hPre0 : ({ cPre.states ⟨0, Nat.zero_lt_succ n1⟩ with sve := s0B.sve } : State) = s0B := by
      rw [cPre.h0]
    rcases detChainProp_steps_split (valid := fun s s' => ∀ π, valid π s s') cPre
        (fun _ _ _ hne _ heq => absurd heq hne) 0 (Nat.zero_le n1) s0B.sve
        (by rw [hPre0]; exact hSteps) with hInPre | ⟨sveMid, hPreOnAll, hFromMid⟩
    · rw [hPre0] at hInPre
      exact ⟨default, stepsOn_mono hInPre (fun _ _ h => ⟨h.1, h.2 default⟩)⟩
    · rw [hPre0] at hPreOnAll
      cases hFromMid with
      | refl _ =>
          exact ⟨default, stepsOn_mono hPreOnAll (fun _ _ h => ⟨h.1, h.2 default⟩)⟩
      | step hMidS hAfter =>
          rename_i sNext
          rcases (hMidStep sveMid sNext).mp hMidS with ⟨b, svePost, _, rfl⟩
          have hPreOn : StepsOn (fun s s' => Step Program.pureMem s s' ∧ valid b s s')
              s0B { sMid with sve := sveMid } :=
            stepsOn_mono hPreOnAll (fun _ _ h => ⟨h.1, h.2 b⟩)
          have hMidOn : StepsOn (fun s s' => Step Program.pureMem s s' ∧ valid b s s')
              { sMid with sve := sveMid } { sPost b with sve := svePost } :=
            StepsOn.step ⟨hMidS, fun _ => ⟨svePost, rfl⟩⟩ (StepsOn.refl _)
          have hPost0 : ({ (cPost b).states ⟨0, Nat.zero_lt_succ n2⟩ with sve := svePost } : State) =
              { sPost b with sve := svePost } := by rw [(cPost b).h0]
          rcases detChainProp_steps_split (valid := valid b) (cPost b)
              (fun _ _ _ hne heq => absurd heq hne) 0 (Nat.zero_le n2) svePost
              (by rw [hPost0]; exact hAfter) with hInPost | ⟨sveFin, hPostOn, hFromFin⟩
          · rw [hPost0] at hInPost
            exact ⟨b, stepsOn_trans hPreOn (stepsOn_trans hMidOn hInPost)⟩
          · cases hFromFin with
            | refl _ =>
                rw [hPost0] at hPostOn
                exact ⟨b, stepsOn_trans hPreOn (stepsOn_trans hMidOn hPostOn)⟩
            | step hImpossible _ =>
                exact False.elim (exited_no_step (s := { sFin b with sve := sveFin }) (hFinEx b) _ hImpossible)
  · -- `hCoverInf`: vacuous because every run of `B` terminates after `n1 + 1 + n2` steps
    intro run h0 hRun
    obtain ⟨sveMid, hAtMid⟩ := detChainProp_run_eq cPre (off := 0) (sve0 := s0B.sve)
      (by simpa using h0) hRun n1 (Nat.le_refl n1)
    rw [Nat.zero_add, cPre.hf] at hAtMid
    have hStepMid : Step Program.pureMem { sMid with sve := sveMid } (run (n1 + 1)) :=
      hAtMid ▸ hRun n1
    rcases (hMidStep sveMid _).mp hStepMid with ⟨b, svePost, _, hPostEq⟩
    obtain ⟨sveFin, hAtFin⟩ := detChainProp_run_eq (cPost b) (off := n1 + 1) (sve0 := svePost)
      hPostEq hRun n2 (Nat.le_refl n2)
    rw [(cPost b).hf] at hAtFin
    have hBad : Step Program.pureMem { sFin b with sve := sveFin } (run (n1 + 1 + n2 + 1)) :=
      hAtFin ▸ hRun (n1 + 1 + n2)
    exact False.elim (exited_no_step (s := { sFin b with sve := sveFin }) (hFinEx b) _ hBad)
  · -- `hSim`
    intro π
    refine
      { stepB_sub := fun _ _ h => h.1
        noWrongB := ?_
        termMatch := ?_
        stepMatch := ?_ }
    · intro k progA sA sB ⟨i, sve, _, hSB, _, _⟩
      subst hSB
      by_cases hi : i.1 < N
      · left
        by_cases h1 : i.1 < n1
        · have hle : i.1 ≤ n1 := Nat.le_of_lt h1
          simp only [statesπ, hle, ↓reduceDIte]
          exact (cPre.hstep ⟨i.1, h1⟩).1
        · by_cases hEq : i.1 = n1
          · have hle : i.1 ≤ n1 := Nat.le_of_eq hEq
            simp only [statesπ, hle, ↓reduceDIte]
            have hIdx : (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (n1 + 1)) =
                ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext hEq
            rw [hIdx, cPre.hf]
            exact hMidRun
          · have hgt : ¬ i.1 ≤ n1 := by omega
            simp only [statesπ, hgt, ↓reduceDIte]
            exact ((cPost π).hstep ⟨i.1 - (n1 + 1), by omega⟩).1
      · right
        have hgt : ¬ i.1 ≤ n1 := by omega
        have hFinEq : statesπ π i = sFin π := by
          simp only [statesπ, hgt, ↓reduceDIte]
          have hIdx : (⟨i.1 - (n1 + 1), by omega⟩ : Fin (n2 + 1)) =
              ⟨n2, Nat.lt_succ_self n2⟩ := Fin.ext (by dsimp only; omega)
          rw [hIdx, (cPost π).hf]
        rw [hFinEq]
        exact ⟨ProcessOutcome.ofOsState (codeB π) (sFin π).os,
          terminated_of_exited (s := { sFin π with sve := sve }) (hFinEx π)⟩
    · intro k progA sA sB outB ⟨i, sve, _, hSB, hSA, _⟩ hTermB
      subst hSB; subst hSA
      by_cases hi : i.1 < N
      · have hRun : ({ statesπ π i with sve := sve } : State).status = .Running := by
          by_cases h1 : i.1 < n1
          · have hle : i.1 ≤ n1 := Nat.le_of_lt h1
            simp only [statesπ, hle, ↓reduceDIte]
            exact (cPre.hstep ⟨i.1, h1⟩).1
          · by_cases hEq : i.1 = n1
            · have hle : i.1 ≤ n1 := Nat.le_of_eq hEq
              simp only [statesπ, hle, ↓reduceDIte]
              have hIdx : (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (n1 + 1)) =
                  ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext hEq
              rw [hIdx, cPre.hf]
              exact hMidRun
            · have hgt : ¬ i.1 ≤ n1 := by omega
              simp only [statesπ, hgt, ↓reduceDIte]
              exact ((cPost π).hstep ⟨i.1 - (n1 + 1), by omega⟩).1
        exact False.elim (not_terminated_of_running hRun hTermB)
      · have hgt : ¬ i.1 ≤ n1 := by omega
        have hFinEq : statesπ π i = sFin π := by
          simp only [statesπ, hgt, ↓reduceDIte]
          have hIdx : (⟨i.1 - (n1 + 1), by omega⟩ : Fin (n2 + 1)) =
              ⟨n2, Nat.lt_succ_self n2⟩ := Fin.ext (by dsimp only; omega)
          rw [hIdx, (cPost π).hf]
        rw [hFinEq] at hTermB ⊢
        have hOutEq := terminated_exited_unique (s := { sFin π with sve := sve }) (hFinEx π) hTermB
        exact ⟨sfA π, outA π, hStepsA π, hTermA π, hTr π, hOutEq ▸ hOut π⟩
    · intro k progA sA sB ⟨i, sve, hkEq, hSB, hSA, hPA⟩ hRunB
      subst hSB; subst hSA; subst hPA
      by_cases hi : i.1 < N
      · have hNext : ∃ sB', Step Program.pureMem { statesπ π i with sve := sve } sB' := by
          by_cases h1 : i.1 < n1
          · have hle : i.1 ≤ n1 := Nat.le_of_lt h1
            simp only [statesπ, hle, ↓reduceDIte]
            exact ⟨{ cPre.states ⟨i.1 + 1, Nat.succ_lt_succ h1⟩ with sve := sve },
              ((cPre.hstep ⟨i.1, h1⟩).2.2 sve).1⟩
          · by_cases hEq : i.1 = n1
            · have hle : i.1 ≤ n1 := Nat.le_of_eq hEq
              simp only [statesπ, hle, ↓reduceDIte]
              have hIdx : (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (n1 + 1)) =
                  ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext hEq
              rw [hIdx, cPre.hf]
              exact ⟨{ sPost π with sve := sve }, (hMidStep sve _).mpr ⟨π, sve, rfl, rfl⟩⟩
            · have hgt : ¬ i.1 ≤ n1 := by omega
              simp only [statesπ, hgt, ↓reduceDIte]
              exact ⟨{ (cPost π).states ⟨i.1 - (n1 + 1) + 1, by omega⟩ with sve := sve },
                (((cPost π).hstep ⟨i.1 - (n1 + 1), by omega⟩).2.2 sve).1⟩
        refine ⟨hNext, fun sB' ⟨hStepB, hValB⟩ => Or.inr ?_⟩
        have hsB' : ∃ sve' : SveState, { statesπ π ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ with sve := sve' } = sB' := by
          by_cases h1 : i.1 < n1
          · have hle : i.1 ≤ n1 := Nat.le_of_lt h1
            have hle1 : i.1 + 1 ≤ n1 := h1
            simp only [statesπ, hle, hle1, ↓reduceDIte] at hStepB ⊢
            obtain ⟨sve', hEq⟩ := ((cPre.hstep ⟨i.1, h1⟩).2.2 sve).2 sB' hStepB
            exact ⟨sve', hEq.symm⟩
          · by_cases hEq : i.1 = n1
            · have hle : i.1 ≤ n1 := Nat.le_of_eq hEq
              have hgt1 : ¬ i.1 + 1 ≤ n1 := by omega
              have hCur : statesπ π i = sMid := by
                simp only [statesπ, hle, ↓reduceDIte]
                have hIdx : (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (n1 + 1)) =
                    ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext hEq
                rw [hIdx, cPre.hf]
              have hNextEq : statesπ π ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ = sPost π := by
                simp only [statesπ, hgt1, ↓reduceDIte]
                have hIdx : (⟨i.1 + 1 - (n1 + 1), by omega⟩ : Fin (n2 + 1)) =
                    ⟨0, Nat.zero_lt_succ n2⟩ := Fin.ext (by dsimp only; omega)
                rw [hIdx, (cPost π).h0]
              rw [hNextEq]
              obtain ⟨sve', hEq'⟩ := hValB (show ({ statesπ π i with sve := sve } : State).pc = midPc from hCur ▸ hMidPc)
              exact ⟨sve', hEq'.symm⟩
            · have hgt : ¬ i.1 ≤ n1 := by omega
              have hgt1 : ¬ i.1 + 1 ≤ n1 := by omega
              simp only [statesπ, hgt, hgt1, ↓reduceDIte] at hStepB ⊢
              obtain ⟨sve', hEqStep⟩ := (((cPost π).hstep ⟨i.1 - (n1 + 1), by omega⟩).2.2 sve).2 sB' hStepB
              have hIdx : (⟨i.1 - (n1 + 1) + 1, by omega⟩ : Fin (n2 + 1)) =
                  ⟨i.1 + 1 - (n1 + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hIdx] at hEqStep
              exact ⟨sve', hEqStep.symm⟩
        obtain ⟨sve', hsB'Eq⟩ := hsB'
        refine ⟨N - (i.1 + 1), false, s0A, by omega, Or.inr ⟨rfl, rfl⟩,
          ⟨⟨i.1 + 1, Nat.succ_lt_succ hi⟩, sve', rfl, hsB'Eq, rfl, rfl⟩⟩
      · have hgt : ¬ i.1 ≤ n1 := by omega
        have hFinEq : statesπ π i = sFin π := by
          simp only [statesπ, hgt, ↓reduceDIte]
          have hIdx : (⟨i.1 - (n1 + 1), by omega⟩ : Fin (n2 + 1)) =
              ⟨n2, Nat.lt_succ_self n2⟩ := Fin.ext (by dsimp only; omega)
          rw [hIdx, (cPost π).hf]
        rw [hFinEq] at hRunB
        change (sFin π).status = .Running at hRunB
        rw [hFinEx π] at hRunB
        cases hRunB
  · -- `hInit`
    intro π
    have h0Eq : ({ statesπ π ⟨0, Nat.zero_lt_succ N⟩ with sve := s0B.sve } : State) = s0B := by
      simp only [statesπ, Nat.zero_le, ↓reduceDIte]
      rw [cPre.h0]
    exact ⟨⟨0, Nat.zero_lt_succ N⟩, s0B.sve, by simp, h0Eq, rfl, rfl⟩

/-! ## Pilot 4a: Early Choice in `A` vs Late Choice in `B` via `prophecy_elim` -/

/-- Reference binary `A`: calls `SYS_GETRANDOM(0x410001, 1, 0)` first, writes `'H'` (`0x48`)
    from `0x410000`, then writes `'0' + (b &&& 1)` from `0x410001`, and exits with code `0`. -/
@[expose] public def earlyChoiceAWords : List (BitVec 32) :=
  [ wMovzX 4 0x41 1       -- 0:  x4 := 0x410000
  , wAddXImm 0 4 1        -- 1:  x0 := 0x410001
  , wMovzX 1 1 0          -- 2:  x1 := 1
  , wMovzX 2 0 0          -- 3:  x2 := 0
  , wMovzX 8 278 0        -- 4:  x8 := SYS_GETRANDOM (278)
  , wSvc0                 -- 5:  SYS_GETRANDOM(0x410001, 1, 0)
  , wMovzX 0 0x48 0       -- 6:  x0 := 0x48 ('H')
  , wStrb 0 4 0           -- 7:  [0x410000] := 0x48
  , wMovzX 0 1 0          -- 8:  x0 := 1 (stdout)
  , wMovzX 1 0x41 1       -- 9:  x1 := 0x410000
  , wMovzX 2 1 0          -- 10: x2 := 1
  , wMovzX 8 64 0         -- 11: x8 := SYS_WRITE (64)
  , wSvc0                 -- 12: SYS_WRITE(1, 0x410000, 1)
  , wLdrb 0 4 1           -- 13: x0 := zeroExtend [0x410001]
  , wAndX0_1              -- 14: x0 := x0 &&& 1
  , wAddXImm 0 0 0x30     -- 15: x0 := (b &&& 1) + 0x30
  , wStrb 0 4 1           -- 16: [0x410001] := (b &&& 1) + 0x30
  , wMovzX 0 1 0          -- 17: x0 := 1 (stdout)
  , wAddXImm 1 4 1        -- 18: x1 := 0x410001
  , wSvc0                 -- 19: SYS_WRITE(1, 0x410001, 1) (x2 = 1, x8 = 64 preserved)
  , wMovzX 0 0 0          -- 20: x0 := 0
  , wMovzX 8 94 0         -- 21: x8 := SYS_EXIT_GROUP (94)
  , wSvc0 ]               -- 22: SYS_EXIT_GROUP(0)

@[expose] public def earlyChoiceAElf : List (BitVec 8) := mkPilotElf earlyChoiceAWords

/-- Candidate binary `B`: writes `'H'` (`0x48`) from `0x410000` first, then calls
    `SYS_GETRANDOM(0x410001, 1, 0)` late, writes `'0' + (b &&& 1)` from `0x410001`, and exits `0`. -/
@[expose] public def lateChoiceBWords : List (BitVec 32) :=
  [ wMovzX 4 0x41 1       -- 0:  x4 := 0x410000
  , wMovzX 0 0x48 0       -- 1:  x0 := 0x48 ('H')
  , wStrb 0 4 0           -- 2:  [0x410000] := 0x48
  , wMovzX 0 1 0          -- 3:  x0 := 1 (stdout)
  , wMovzX 1 0x41 1       -- 4:  x1 := 0x410000
  , wMovzX 2 1 0          -- 5:  x2 := 1
  , wMovzX 8 64 0         -- 6:  x8 := SYS_WRITE (64)
  , wSvc0                 -- 7:  SYS_WRITE(1, 0x410000, 1)
  , wAddXImm 0 4 1        -- 8:  x0 := 0x410001
  , wMovzX 1 1 0          -- 9:  x1 := 1
  , wMovzX 2 0 0          -- 10: x2 := 0
  , wMovzX 8 278 0        -- 11: x8 := SYS_GETRANDOM (278)
  , wSvc0                 -- 12: SYS_GETRANDOM(0x410001, 1, 0)
  , wLdrb 0 4 1           -- 13: x0 := zeroExtend [0x410001]
  , wAndX0_1              -- 14: x0 := x0 &&& 1
  , wAddXImm 0 0 0x30     -- 15: x0 := (b &&& 1) + 0x30
  , wStrb 0 4 1           -- 16: [0x410001] := (b &&& 1) + 0x30
  , wMovzX 0 1 0          -- 17: x0 := 1 (stdout)
  , wAddXImm 1 4 1        -- 18: x1 := 0x410001
  , wMovzX 2 1 0          -- 19: x2 := 1
  , wMovzX 8 64 0         -- 20: x8 := SYS_WRITE (64)
  , wSvc0                 -- 21: SYS_WRITE(1, 0x410001, 1)
  , wMovzX 0 0 0          -- 22: x0 := 0
  , wMovzX 8 94 0         -- 23: x8 := SYS_EXIT_GROUP (94)
  , wSvc0 ]               -- 24: SYS_EXIT_GROUP(0)

@[expose] public def lateChoiceBElf : List (BitVec 8) := mkPilotElf lateChoiceBWords

private def earlyChoiceAInstrs : List (BitVec 64 × Instr) :=
  [ (0x400100#64, .moveWide .W64 .MOVZ (Reg.gpr 4#5) 0x41#16 16)
  , (0x400104#64, .addSubImm .W64 .ADD Reg.x0 (Reg.gpr 4#5) 1#12 false)
  , (0x400108#64, .moveWide .W64 .MOVZ Reg.x1 1#16 0)
  , (0x40010c#64, .moveWide .W64 .MOVZ Reg.x2 0#16 0)
  , (0x400110#64, .moveWide .W64 .MOVZ Reg.x8 278#16 0)
  , (0x400114#64, .system false 0#16)
  , (0x400118#64, .moveWide .W64 .MOVZ Reg.x0 0x48#16 0)
  , (0x40011c#64, .str .B8 Reg.x0 (.Offset (Reg.gpr 4#5) 0#64))
  , (0x400120#64, .moveWide .W64 .MOVZ Reg.x0 1#16 0)
  , (0x400124#64, .moveWide .W64 .MOVZ Reg.x1 0x41#16 16)
  , (0x400128#64, .moveWide .W64 .MOVZ Reg.x2 1#16 0)
  , (0x40012c#64, .moveWide .W64 .MOVZ Reg.x8 64#16 0)
  , (0x400130#64, .system false 0#16)
  , (0x400134#64, .ldr .W32 .B8 false Reg.x0 (.Offset (Reg.gpr 4#5) 1#64))
  , (0x400138#64, .logicalImm .W64 .AND Reg.x0 Reg.x0 1#64)
  , (0x40013c#64, .addSubImm .W64 .ADD Reg.x0 Reg.x0 0x30#12 false)
  , (0x400140#64, .str .B8 Reg.x0 (.Offset (Reg.gpr 4#5) 1#64))
  , (0x400144#64, .moveWide .W64 .MOVZ Reg.x0 1#16 0)
  , (0x400148#64, .addSubImm .W64 .ADD Reg.x1 (Reg.gpr 4#5) 1#12 false)
  , (0x40014c#64, .system false 0#16)
  , (0x400150#64, .moveWide .W64 .MOVZ Reg.x0 0#16 0)
  , (0x400154#64, .moveWide .W64 .MOVZ Reg.x8 94#16 0)
  , (0x400158#64, .system false 0#16) ]

private def lateChoiceBInstrs : List (BitVec 64 × Instr) :=
  [ (0x400100#64, .moveWide .W64 .MOVZ (Reg.gpr 4#5) 0x41#16 16)
  , (0x400104#64, .moveWide .W64 .MOVZ Reg.x0 0x48#16 0)
  , (0x400108#64, .str .B8 Reg.x0 (.Offset (Reg.gpr 4#5) 0#64))
  , (0x40010c#64, .moveWide .W64 .MOVZ Reg.x0 1#16 0)
  , (0x400110#64, .moveWide .W64 .MOVZ Reg.x1 0x41#16 16)
  , (0x400114#64, .moveWide .W64 .MOVZ Reg.x2 1#16 0)
  , (0x400118#64, .moveWide .W64 .MOVZ Reg.x8 64#16 0)
  , (0x40011c#64, .system false 0#16)
  , (0x400120#64, .addSubImm .W64 .ADD Reg.x0 (Reg.gpr 4#5) 1#12 false)
  , (0x400124#64, .moveWide .W64 .MOVZ Reg.x1 1#16 0)
  , (0x400128#64, .moveWide .W64 .MOVZ Reg.x2 0#16 0)
  , (0x40012c#64, .moveWide .W64 .MOVZ Reg.x8 278#16 0)
  , (0x400130#64, .system false 0#16)
  , (0x400134#64, .ldr .W32 .B8 false Reg.x0 (.Offset (Reg.gpr 4#5) 1#64))
  , (0x400138#64, .logicalImm .W64 .AND Reg.x0 Reg.x0 1#64)
  , (0x40013c#64, .addSubImm .W64 .ADD Reg.x0 Reg.x0 0x30#12 false)
  , (0x400140#64, .str .B8 Reg.x0 (.Offset (Reg.gpr 4#5) 1#64))
  , (0x400144#64, .moveWide .W64 .MOVZ Reg.x0 1#16 0)
  , (0x400148#64, .addSubImm .W64 .ADD Reg.x1 (Reg.gpr 4#5) 1#12 false)
  , (0x40014c#64, .moveWide .W64 .MOVZ Reg.x2 1#16 0)
  , (0x400150#64, .moveWide .W64 .MOVZ Reg.x8 64#16 0)
  , (0x400154#64, .system false 0#16)
  , (0x400158#64, .moveWide .W64 .MOVZ Reg.x0 0#16 0)
  , (0x40015c#64, .moveWide .W64 .MOVZ Reg.x8 94#16 0)
  , (0x400160#64, .system false 0#16) ]

private theorem earlyChoiceA_spec_ok : pilotSpecOk earlyChoiceAElf earlyChoiceAInstrs = true := by
  decide +kernel

private theorem lateChoiceB_spec_ok : pilotSpecOk lateChoiceBElf lateChoiceBInstrs = true := by
  decide +kernel

private def earlyChoiceAParsed : PilotParsed earlyChoiceAElf earlyChoiceAInstrs :=
  pilotParsedOfOk earlyChoiceA_spec_ok

private def lateChoiceBParsed : PilotParsed lateChoiceBElf lateChoiceBInstrs :=
  pilotParsedOfOk lateChoiceB_spec_ok

/-! ### Phase Lemmas for `earlyChoiceA` (each ≤ 7 steps, zero nested `wrapSvcState`) -/

private theorem earlyChoiceA_phase1 {s0 : State}
    (hRun0 : s0.status = .Running) (hPc0 : s0.pc = 0x400100#64)
    (hRx0 : PilotRxLoaded earlyChoiceAParsed.img s0.mem) (hBuf0 : PilotBufReady s0.mem)
    (b : BitVec 8) :
    ∃ s6, Steps Program.pureMem s0 s6 ∧
      s6.status = .Running ∧ s6.pc = 0x400118#64 ∧
      PilotRxLoaded earlyChoiceAParsed.img s6.mem ∧ PilotBufReady s6.mem ∧
      s6.readReg64 (Reg.gpr 4#5) = 0x410000#64 ∧
      s6.mem.read8 (pilotBufAddr + 1#64) = b ∧
      s6.trace = s0.trace ∧ s6.fs = s0.fs := by
  let s1 := (s0.writeReg64 (Reg.gpr 4#5) 0x410000#64).advancePC
  have hStep0 : Step Program.pureMem s0 s1 := by
    have hf := earlyChoiceAParsed.fetch hRx0 hPc0 0 rfl
    rw [step_pure_iff hRun0 hf (by decide)]
    exact (exec_movz_x_eq s0 (Reg.gpr 4#5) 0x41#16 16 0x410000#64 (by decide +kernel)).symm
  have hRun1 : s1.status = .Running := hRun0
  have hPc1 : s1.pc = 0x400104#64 := by dsimp only [s1]; rw [pc_writeReg64_adv, hPc0]; decide +kernel
  have hx4_1 : s1.readReg64 (Reg.gpr 4#5) = 0x410000#64 :=
    readReg64_writeReg64_eq s0 (by decide) 0x410000#64
  let s2 := (s1.writeReg64 Reg.x0 (pilotBufAddr + 1#64)).advancePC
  have hStep1 : Step Program.pureMem s1 s2 := by
    have hf := earlyChoiceAParsed.fetch (s := s1) hRx0 hPc1 1 rfl
    rw [step_pure_iff hRun1 hf (by decide)]
    rw [exec_add_imm_x_eq s1 Reg.x0 (Reg.gpr 4#5) 1#12 false 1#64 (by decide +kernel), hx4_1]; rfl
  have hRun2 : s2.status = .Running := hRun1
  have hPc2 : s2.pc = 0x400108#64 := by dsimp only [s2]; rw [pc_writeReg64_adv, hPc1]; decide +kernel
  have hx4_2 : s2.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s2]; rw [readReg64_writeReg64_ne s1 (by decide), hx4_1]
  have hx0_2 : s2.readReg64 Reg.x0 = pilotBufAddr + 1#64 :=
    readReg64_writeReg64_eq s1 (by decide) (pilotBufAddr + 1#64)
  let s3 := (s2.writeReg64 Reg.x1 1#64).advancePC
  have hStep2 : Step Program.pureMem s2 s3 := by
    have hf := earlyChoiceAParsed.fetch (s := s2) hRx0 hPc2 2 rfl
    rw [step_pure_iff hRun2 hf (by decide)]
    exact (exec_movz_x_eq s2 Reg.x1 1#16 0 1#64 (by decide +kernel)).symm
  have hRun3 : s3.status = .Running := hRun2
  have hPc3 : s3.pc = 0x40010c#64 := by dsimp only [s3]; rw [pc_writeReg64_adv, hPc2]; decide +kernel
  have hx4_3 : s3.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s3]; rw [readReg64_writeReg64_ne s2 (by decide), hx4_2]
  have hx0_3 : s3.readReg64 Reg.x0 = pilotBufAddr + 1#64 := by
    dsimp only [s3]; rw [readReg64_writeReg64_ne s2 (by decide), hx0_2]
  have hx1_3 : s3.readReg64 Reg.x1 = 1#64 := readReg64_writeReg64_eq s2 (by decide) 1#64
  let s4 := (s3.writeReg64 Reg.x2 0#64).advancePC
  have hStep3 : Step Program.pureMem s3 s4 := by
    have hf := earlyChoiceAParsed.fetch (s := s3) hRx0 hPc3 3 rfl
    rw [step_pure_iff hRun3 hf (by decide)]
    exact (exec_movz_x_eq s3 Reg.x2 0#16 0 0#64 (by decide +kernel)).symm
  have hRun4 : s4.status = .Running := hRun3
  have hPc4 : s4.pc = 0x400110#64 := by dsimp only [s4]; rw [pc_writeReg64_adv, hPc3]; decide +kernel
  have hx4_4 : s4.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s4]; rw [readReg64_writeReg64_ne s3 (by decide), hx4_3]
  have hx0_4 : s4.readReg64 Reg.x0 = pilotBufAddr + 1#64 := by
    dsimp only [s4]; rw [readReg64_writeReg64_ne s3 (by decide), hx0_3]
  have hx1_4 : s4.readReg64 Reg.x1 = 1#64 := by
    dsimp only [s4]; rw [readReg64_writeReg64_ne s3 (by decide), hx1_3]
  have hx2_4 : s4.readReg64 Reg.x2 = 0#64 := readReg64_writeReg64_eq s3 (by decide) 0#64
  let s5 := (s4.writeReg64 Reg.x8 SYS_GETRANDOM).advancePC
  have hStep4 : Step Program.pureMem s4 s5 := by
    have hf := earlyChoiceAParsed.fetch (s := s4) hRx0 hPc4 4 rfl
    rw [step_pure_iff hRun4 hf (by decide)]
    exact (exec_movz_x_eq s4 Reg.x8 278#16 0 SYS_GETRANDOM (by decide +kernel)).symm
  have hRun5 : s5.status = .Running := hRun4
  have hPc5 : s5.pc = 0x400114#64 := by dsimp only [s5]; rw [pc_writeReg64_adv, hPc4]; decide +kernel
  have hx4_5 : s5.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s5]; rw [readReg64_writeReg64_ne s4 (by decide), hx4_4]
  have hx0_5 : s5.readReg64 Reg.x0 = pilotBufAddr + 1#64 := by
    dsimp only [s5]; rw [readReg64_writeReg64_ne s4 (by decide), hx0_4]
  have hx1_5 : s5.readReg64 Reg.x1 = 1#64 := by
    dsimp only [s5]; rw [readReg64_writeReg64_ne s4 (by decide), hx1_4]
  have hx2_5 : s5.readReg64 Reg.x2 = 0#64 := by
    dsimp only [s5]; rw [readReg64_writeReg64_ne s4 (by decide), hx2_4]
  have hx8_5 : s5.readReg64 Reg.x8 = SYS_GETRANDOM :=
    readReg64_writeReg64_eq s4 (by decide) SYS_GETRANDOM
  let s6 := wrapSvcState s5 (applySyscallResult s5
    (AsmCore.SyscallResult.retVal (s5.mem.writeBytes (pilotBufAddr + 1#64) [b]) s5.os 1#64))
  have hStep5 : Step Program.pureMem s5 s6 := by
    have hf := earlyChoiceAParsed.fetch (s := s5) hRx0 hPc5 5 rfl
    exact (step_getrandom1_iff hRun5 hf hx8_5 hx0_5 hx1_5 hx2_5
      (pilotBufReady_canWrite1_off1 hBuf0)).mpr ⟨b, s5.sve, rfl, rfl⟩
  refine ⟨s6,
    Steps.step hStep0 <| Steps.step hStep1 <| Steps.step hStep2 <| Steps.step hStep3 <|
      Steps.step hStep4 <| Steps.step hStep5 (Steps.refl _),
    hRun5, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · dsimp only [s6]; rw [pc_wrapSvc_retVal, hPc5]; decide +kernel
  · exact pilotRxLoaded_wrapSvc hRx0 (pilotRxLoaded_write8_of_ge hRx0 (by decide +kernel) b)
  · exact pilotBufReady_wrapSvc hBuf0 (pilotBufReady_write8 hBuf0 b)
  · dsimp only [s6]; rw [readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide), hx4_5]
  · dsimp only [s6]
    have hp5 : s5.mem.perm (pilotBufAddr + 1#64) = some Perm.rw := hBuf0.2.2.1
    rw [wrapSvcState_read8_of_rw hp5]
    exact read8_write8_eq s5.mem (pilotBufAddr + 1#64) b

private theorem earlyChoiceA_phase2 {s6 : State} {b : BitVec 8}
    (hRun6 : s6.status = .Running) (hPc6 : s6.pc = 0x400118#64)
    (hRx6 : PilotRxLoaded earlyChoiceAParsed.img s6.mem) (hBuf6 : PilotBufReady s6.mem)
    (hx4_6 : s6.readReg64 (Reg.gpr 4#5) = 0x410000#64)
    (hByteB6 : s6.mem.read8 (pilotBufAddr + 1#64) = b)
    (hOpen6 : StdoutOpen s6.os.fs) :
    ∃ s13, Steps Program.pureMem s6 s13 ∧
      s13.status = .Running ∧ s13.pc = 0x400134#64 ∧
      PilotRxLoaded earlyChoiceAParsed.img s13.mem ∧ PilotBufReady s13.mem ∧
      s13.readReg64 (Reg.gpr 4#5) = 0x410000#64 ∧
      s13.readReg64 Reg.x2 = 1#64 ∧ s13.readReg64 Reg.x8 = SYS_WRITE ∧
      s13.mem.read8 (pilotBufAddr + 1#64) = b ∧
      s13.trace = s6.trace ++ [.writeByte .stdout 0x48#8] ∧ s13.fs = s6.fs := by
  let s7 := (s6.writeReg64 Reg.x0 0x48#64).advancePC
  have hStep6 : Step Program.pureMem s6 s7 := by
    have hf := earlyChoiceAParsed.fetch hRx6 hPc6 6 rfl
    rw [step_pure_iff hRun6 hf (by decide)]
    exact (exec_movz_x_eq s6 Reg.x0 0x48#16 0 0x48#64 (by decide +kernel)).symm
  have hRun7 : s7.status = .Running := hRun6
  have hPc7 : s7.pc = 0x40011c#64 := by dsimp only [s7]; rw [pc_writeReg64_adv, hPc6]; decide +kernel
  have hx4_7 : s7.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s7]; rw [readReg64_writeReg64_ne s6 (by decide), hx4_6]
  have hx0_7 : s7.readReg64 Reg.x0 = 0x48#64 := readReg64_writeReg64_eq s6 (by decide) 0x48#64
  let s8 := (s7.setMem (s7.mem.write8 pilotBufAddr 0x48#8)).advancePC
  have hStep7 : Step Program.pureMem s7 s8 := by
    have hf := earlyChoiceAParsed.fetch (s := s7) hRx6 hPc7 7 rfl
    rw [step_pure_iff hRun7 hf (by decide)]
    have hAddr : s7.readReg64 (Reg.gpr 4#5) + 0#64 = pilotBufAddr := by rw [hx4_7]; decide +kernel
    have hWr : s7.mem.canWrite (s7.readReg64 (Reg.gpr 4#5) + 0#64) 1 = true := by
      rw [hAddr]; exact pilotBufReady_canWrite1 hBuf6
    rw [exec_strb_imm s7 Reg.x0 (Reg.gpr 4#5) 0#64 (by decide) hWr, hAddr, hx0_7]; rfl
  have hRun8 : s8.status = .Running := hRun7
  have hPc8 : s8.pc = 0x400120#64 := by dsimp only [s8]; rw [pc_setMem_adv, hPc7]; decide +kernel
  have hRx8 : PilotRxLoaded earlyChoiceAParsed.img s8.mem :=
    pilotRxLoaded_write8_of_ge hRx6 (by decide +kernel) 0x48#8
  have hBuf8 : PilotBufReady s8.mem := pilotBufReady_write8 hBuf6 0x48#8
  have hx4_8 : s8.readReg64 (Reg.gpr 4#5) = 0x410000#64 := hx4_7
  have hByteH8 : s8.mem.read8 pilotBufAddr = 0x48#8 := read8_write8_eq s7.mem pilotBufAddr 0x48#8
  have hByteB8 : s8.mem.read8 (pilotBufAddr + 1#64) = b := by
    change (s7.mem.write8 pilotBufAddr 0x48#8).read8 (pilotBufAddr + 1#64) = b
    rw [read8_write8_ne s7.mem (by decide +kernel) 0x48#8]; exact hByteB6
  let s9 := (s8.writeReg64 Reg.x0 1#64).advancePC
  have hStep8 : Step Program.pureMem s8 s9 := by
    have hf := earlyChoiceAParsed.fetch hRx8 hPc8 8 rfl
    rw [step_pure_iff hRun8 hf (by decide)]
    exact (exec_movz_x_eq s8 Reg.x0 1#16 0 1#64 (by decide +kernel)).symm
  have hRun9 : s9.status = .Running := hRun8
  have hPc9 : s9.pc = 0x400124#64 := by dsimp only [s9]; rw [pc_writeReg64_adv, hPc8]; decide +kernel
  have hx4_9 : s9.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s9]; rw [readReg64_writeReg64_ne s8 (by decide), hx4_8]
  have hx0_9 : s9.readReg64 Reg.x0 = 1#64 := readReg64_writeReg64_eq s8 (by decide) 1#64
  let s10 := (s9.writeReg64 Reg.x1 pilotBufAddr).advancePC
  have hStep9 : Step Program.pureMem s9 s10 := by
    have hf := earlyChoiceAParsed.fetch (s := s9) hRx8 hPc9 9 rfl
    rw [step_pure_iff hRun9 hf (by decide)]
    exact (exec_movz_x_eq s9 Reg.x1 0x41#16 16 pilotBufAddr (by decide +kernel)).symm
  have hRun10 : s10.status = .Running := hRun9
  have hPc10 : s10.pc = 0x400128#64 := by dsimp only [s10]; rw [pc_writeReg64_adv, hPc9]; decide +kernel
  have hx4_10 : s10.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s10]; rw [readReg64_writeReg64_ne s9 (by decide), hx4_9]
  have hx0_10 : s10.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s10]; rw [readReg64_writeReg64_ne s9 (by decide), hx0_9]
  have hx1_10 : s10.readReg64 Reg.x1 = pilotBufAddr :=
    readReg64_writeReg64_eq s9 (by decide) pilotBufAddr
  let s11 := (s10.writeReg64 Reg.x2 1#64).advancePC
  have hStep10 : Step Program.pureMem s10 s11 := by
    have hf := earlyChoiceAParsed.fetch (s := s10) hRx8 hPc10 10 rfl
    rw [step_pure_iff hRun10 hf (by decide)]
    exact (exec_movz_x_eq s10 Reg.x2 1#16 0 1#64 (by decide +kernel)).symm
  have hRun11 : s11.status = .Running := hRun10
  have hPc11 : s11.pc = 0x40012c#64 := by dsimp only [s11]; rw [pc_writeReg64_adv, hPc10]; decide +kernel
  have hx4_11 : s11.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s11]; rw [readReg64_writeReg64_ne s10 (by decide), hx4_10]
  have hx0_11 : s11.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s11]; rw [readReg64_writeReg64_ne s10 (by decide), hx0_10]
  have hx1_11 : s11.readReg64 Reg.x1 = pilotBufAddr := by
    dsimp only [s11]; rw [readReg64_writeReg64_ne s10 (by decide), hx1_10]
  have hx2_11 : s11.readReg64 Reg.x2 = 1#64 := readReg64_writeReg64_eq s10 (by decide) 1#64
  let s12 := (s11.writeReg64 Reg.x8 SYS_WRITE).advancePC
  have hStep11 : Step Program.pureMem s11 s12 := by
    have hf := earlyChoiceAParsed.fetch (s := s11) hRx8 hPc11 11 rfl
    rw [step_pure_iff hRun11 hf (by decide)]
    exact (exec_movz_x_eq s11 Reg.x8 64#16 0 SYS_WRITE (by decide +kernel)).symm
  have hRun12 : s12.status = .Running := hRun11
  have hPc12 : s12.pc = 0x400130#64 := by dsimp only [s12]; rw [pc_writeReg64_adv, hPc11]; decide +kernel
  have hx4_12 : s12.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s12]; rw [readReg64_writeReg64_ne s11 (by decide), hx4_11]
  have hx0_12 : s12.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s12]; rw [readReg64_writeReg64_ne s11 (by decide), hx0_11]
  have hx1_12 : s12.readReg64 Reg.x1 = pilotBufAddr := by
    dsimp only [s12]; rw [readReg64_writeReg64_ne s11 (by decide), hx1_11]
  have hx2_12 : s12.readReg64 Reg.x2 = 1#64 := by
    dsimp only [s12]; rw [readReg64_writeReg64_ne s11 (by decide), hx2_11]
  have hx8_12 : s12.readReg64 Reg.x8 = SYS_WRITE :=
    readReg64_writeReg64_eq s11 (by decide) SYS_WRITE
  let s13 := wrapSvcState s12 (applySyscallResult s12
    (AsmCore.SyscallResult.retVal s12.mem
      (s12.os.appendTrace (TraceEvent.ofBytes .stdout (s12.mem.readBytes pilotBufAddr 1)))
      (BitVec.ofNat 64 1)))
  have hStep12 : Step Program.pureMem s12 s13 := by
    have hf := earlyChoiceAParsed.fetch (s := s12) hRx8 hPc12 12 rfl
    exact (step_write_stdout_iff hRun12 hf hx8_12 hx0_12 hx1_12 hx2_12
      (by omega) (by decide +kernel) (by decide +kernel) (pilotBufReady_canRead1 hBuf8) hOpen6).mpr
      ⟨s12.sve, rfl, rfl⟩
  refine ⟨s13,
    Steps.step hStep6 <| Steps.step hStep7 <| Steps.step hStep8 <| Steps.step hStep9 <|
      Steps.step hStep10 <| Steps.step hStep11 <| Steps.step hStep12 (Steps.refl _),
    hRun12, ?_, pilotRxLoaded_wrapSvc hRx8 hRx8, pilotBufReady_wrapSvc hBuf8 hBuf8,
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only [s13]; rw [pc_wrapSvc_retVal, hPc12]; decide +kernel
  · dsimp only [s13]; rw [readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide), hx4_12]
  · dsimp only [s13]; rw [readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide), hx2_12]
  · dsimp only [s13]; rw [readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide), hx8_12]
  · dsimp only [s13]
    have hp12 : s12.mem.perm (pilotBufAddr + 1#64) = some Perm.rw := hBuf8.2.2.1
    rw [wrapSvcState_read8_of_rw hp12]; exact hByteB8
  · change s6.trace ++ TraceEvent.ofBytes .stdout [s8.mem.read8 pilotBufAddr] = _
    rw [hByteH8]; simp only [TraceEvent.ofBytes, List.map_cons, List.map_nil]

private theorem earlyChoiceA_phase3 {s13 : State} {b : BitVec 8}
    (hRun13 : s13.status = .Running) (hPc13 : s13.pc = 0x400134#64)
    (hRx13 : PilotRxLoaded earlyChoiceAParsed.img s13.mem) (hBuf13 : PilotBufReady s13.mem)
    (hx4_13 : s13.readReg64 (Reg.gpr 4#5) = 0x410000#64)
    (hx2_13 : s13.readReg64 Reg.x2 = 1#64) (hx8_13 : s13.readReg64 Reg.x8 = SYS_WRITE)
    (hByteB13 : s13.mem.read8 (pilotBufAddr + 1#64) = b)
    (hOpen13 : StdoutOpen s13.os.fs) :
    ∃ s20, Steps Program.pureMem s13 s20 ∧
      s20.status = .Running ∧ s20.pc = 0x400150#64 ∧
      PilotRxLoaded earlyChoiceAParsed.img s20.mem ∧
      s20.trace = s13.trace ++ [.writeByte .stdout (((b.zeroExtend 64 &&& 1#64) + 0x30#64).setWidth 8)] ∧
      s20.fs = s13.fs := by
  let s14 := (s13.writeReg64 Reg.x0 (b.zeroExtend 64)).advancePC
  have hStep13 : Step Program.pureMem s13 s14 := by
    have hf := earlyChoiceAParsed.fetch hRx13 hPc13 13 rfl
    rw [step_pure_iff hRun13 hf (by decide)]
    have hAddr : s13.readReg64 (Reg.gpr 4#5) + 1#64 = pilotBufAddr + 1#64 := by rw [hx4_13]; rfl
    have hRd : s13.mem.canRead (s13.readReg64 (Reg.gpr 4#5) + 1#64) 1 = true := by
      rw [hAddr]; exact pilotBufReady_canRead1_off1 hBuf13
    rw [exec_ldrb_imm s13 Reg.x0 (Reg.gpr 4#5) 1#64 (by decide) hRd, hAddr, hByteB13]
  have hRun14 : s14.status = .Running := hRun13
  have hPc14 : s14.pc = 0x400138#64 := by dsimp only [s14]; rw [pc_writeReg64_adv, hPc13]; decide +kernel
  have hx4_14 : s14.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s14]; rw [readReg64_writeReg64_ne s13 (by decide), hx4_13]
  have hx2_14 : s14.readReg64 Reg.x2 = 1#64 := by
    dsimp only [s14]; rw [readReg64_writeReg64_ne s13 (by decide), hx2_13]
  have hx8_14 : s14.readReg64 Reg.x8 = SYS_WRITE := by
    dsimp only [s14]; rw [readReg64_writeReg64_ne s13 (by decide), hx8_13]
  have hx0_14 : s14.readReg64 Reg.x0 = b.zeroExtend 64 :=
    readReg64_writeReg64_eq s13 (by decide) (b.zeroExtend 64)
  let s15 := (s14.writeReg64 Reg.x0 (b.zeroExtend 64 &&& 1#64)).advancePC
  have hStep14 : Step Program.pureMem s14 s15 := by
    have hf := earlyChoiceAParsed.fetch (s := s14) hRx13 hPc14 14 rfl
    rw [step_pure_iff hRun14 hf (by decide)]
    rw [exec_and_x0_1, hx0_14]
  have hRun15 : s15.status = .Running := hRun14
  have hPc15 : s15.pc = 0x40013c#64 := by dsimp only [s15]; rw [pc_writeReg64_adv, hPc14]; decide +kernel
  have hx4_15 : s15.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s15]; rw [readReg64_writeReg64_ne s14 (by decide), hx4_14]
  have hx2_15 : s15.readReg64 Reg.x2 = 1#64 := by
    dsimp only [s15]; rw [readReg64_writeReg64_ne s14 (by decide), hx2_14]
  have hx8_15 : s15.readReg64 Reg.x8 = SYS_WRITE := by
    dsimp only [s15]; rw [readReg64_writeReg64_ne s14 (by decide), hx8_14]
  have hx0_15 : s15.readReg64 Reg.x0 = (b.zeroExtend 64 &&& 1#64) :=
    readReg64_writeReg64_eq s14 (by decide) _
  let outVal64 : BitVec 64 := (b.zeroExtend 64 &&& 1#64) + 0x30#64
  let s16 := (s15.writeReg64 Reg.x0 outVal64).advancePC
  have hStep15 : Step Program.pureMem s15 s16 := by
    have hf := earlyChoiceAParsed.fetch (s := s15) hRx13 hPc15 15 rfl
    rw [step_pure_iff hRun15 hf (by decide)]
    rw [exec_add_imm_x_eq s15 Reg.x0 Reg.x0 0x30#12 false 0x30#64 (by decide +kernel), hx0_15]
  have hRun16 : s16.status = .Running := hRun15
  have hPc16 : s16.pc = 0x400140#64 := by dsimp only [s16]; rw [pc_writeReg64_adv, hPc15]; decide +kernel
  have hx4_16 : s16.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s16]; rw [readReg64_writeReg64_ne s15 (by decide), hx4_15]
  have hx2_16 : s16.readReg64 Reg.x2 = 1#64 := by
    dsimp only [s16]; rw [readReg64_writeReg64_ne s15 (by decide), hx2_15]
  have hx8_16 : s16.readReg64 Reg.x8 = SYS_WRITE := by
    dsimp only [s16]; rw [readReg64_writeReg64_ne s15 (by decide), hx8_15]
  have hx0_16 : s16.readReg64 Reg.x0 = outVal64 := readReg64_writeReg64_eq s15 (by decide) outVal64
  let s17 := (s16.setMem (s16.mem.write8 (pilotBufAddr + 1#64) (outVal64.setWidth 8))).advancePC
  have hStep16 : Step Program.pureMem s16 s17 := by
    have hf := earlyChoiceAParsed.fetch (s := s16) hRx13 hPc16 16 rfl
    rw [step_pure_iff hRun16 hf (by decide)]
    have hAddr : s16.readReg64 (Reg.gpr 4#5) + 1#64 = pilotBufAddr + 1#64 := by rw [hx4_16]; rfl
    have hWr : s16.mem.canWrite (s16.readReg64 (Reg.gpr 4#5) + 1#64) 1 = true := by
      rw [hAddr]; exact pilotBufReady_canWrite1_off1 hBuf13
    rw [exec_strb_imm s16 Reg.x0 (Reg.gpr 4#5) 1#64 (by decide) hWr, hAddr, hx0_16]
  have hRun17 : s17.status = .Running := hRun16
  have hPc17 : s17.pc = 0x400144#64 := by dsimp only [s17]; rw [pc_setMem_adv, hPc16]; decide +kernel
  have hRx17 : PilotRxLoaded earlyChoiceAParsed.img s17.mem :=
    pilotRxLoaded_write8_of_ge hRx13 (by decide +kernel) _
  have hBuf17 : PilotBufReady s17.mem := pilotBufReady_write8 hBuf13 _
  have hx4_17 : s17.readReg64 (Reg.gpr 4#5) = 0x410000#64 := hx4_16
  have hx2_17 : s17.readReg64 Reg.x2 = 1#64 := hx2_16
  have hx8_17 : s17.readReg64 Reg.x8 = SYS_WRITE := hx8_16
  have hByteOut17 : s17.mem.read8 (pilotBufAddr + 1#64) = outVal64.setWidth 8 :=
    read8_write8_eq s16.mem (pilotBufAddr + 1#64) (outVal64.setWidth 8)
  let s18 := (s17.writeReg64 Reg.x0 1#64).advancePC
  have hStep17 : Step Program.pureMem s17 s18 := by
    have hf := earlyChoiceAParsed.fetch hRx17 hPc17 17 rfl
    rw [step_pure_iff hRun17 hf (by decide)]
    exact (exec_movz_x_eq s17 Reg.x0 1#16 0 1#64 (by decide +kernel)).symm
  have hRun18 : s18.status = .Running := hRun17
  have hPc18 : s18.pc = 0x400148#64 := by dsimp only [s18]; rw [pc_writeReg64_adv, hPc17]; decide +kernel
  have hx4_18 : s18.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s18]; rw [readReg64_writeReg64_ne s17 (by decide), hx4_17]
  have hx0_18 : s18.readReg64 Reg.x0 = 1#64 := readReg64_writeReg64_eq s17 (by decide) 1#64
  have hx2_18 : s18.readReg64 Reg.x2 = 1#64 := by
    dsimp only [s18]; rw [readReg64_writeReg64_ne s17 (by decide), hx2_17]
  have hx8_18 : s18.readReg64 Reg.x8 = SYS_WRITE := by
    dsimp only [s18]; rw [readReg64_writeReg64_ne s17 (by decide), hx8_17]
  let s19 := (s18.writeReg64 Reg.x1 (pilotBufAddr + 1#64)).advancePC
  have hStep18 : Step Program.pureMem s18 s19 := by
    have hf := earlyChoiceAParsed.fetch (s := s18) hRx17 hPc18 18 rfl
    rw [step_pure_iff hRun18 hf (by decide)]
    rw [exec_add_imm_x_eq s18 Reg.x1 (Reg.gpr 4#5) 1#12 false 1#64 (by decide +kernel), hx4_18]; rfl
  have hRun19 : s19.status = .Running := hRun18
  have hPc19 : s19.pc = 0x40014c#64 := by dsimp only [s19]; rw [pc_writeReg64_adv, hPc18]; decide +kernel
  have hx0_19 : s19.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s19]; rw [readReg64_writeReg64_ne s18 (by decide), hx0_18]
  have hx1_19 : s19.readReg64 Reg.x1 = pilotBufAddr + 1#64 :=
    readReg64_writeReg64_eq s18 (by decide) (pilotBufAddr + 1#64)
  have hx2_19 : s19.readReg64 Reg.x2 = 1#64 := by
    dsimp only [s19]; rw [readReg64_writeReg64_ne s18 (by decide), hx2_18]
  have hx8_19 : s19.readReg64 Reg.x8 = SYS_WRITE := by
    dsimp only [s19]; rw [readReg64_writeReg64_ne s18 (by decide), hx8_18]
  let s20 := wrapSvcState s19 (applySyscallResult s19
    (AsmCore.SyscallResult.retVal s19.mem
      (s19.os.appendTrace (TraceEvent.ofBytes .stdout (s19.mem.readBytes (pilotBufAddr + 1#64) 1)))
      (BitVec.ofNat 64 1)))
  have hStep19 : Step Program.pureMem s19 s20 := by
    have hf := earlyChoiceAParsed.fetch (s := s19) hRx17 hPc19 19 rfl
    exact (step_write_stdout_iff hRun19 hf hx8_19 hx0_19 hx1_19 hx2_19
      (by omega) (by decide +kernel) (by decide +kernel) (pilotBufReady_canRead1_off1 hBuf17) hOpen13).mpr
      ⟨s19.sve, rfl, rfl⟩
  refine ⟨s20,
    Steps.step hStep13 <| Steps.step hStep14 <| Steps.step hStep15 <| Steps.step hStep16 <|
      Steps.step hStep17 <| Steps.step hStep18 <| Steps.step hStep19 (Steps.refl _),
    hRun19, ?_, pilotRxLoaded_wrapSvc hRx17 hRx17, ?_, rfl⟩
  · dsimp only [s20]; rw [pc_wrapSvc_retVal, hPc19]; decide +kernel
  · change s13.trace ++ TraceEvent.ofBytes .stdout [s17.mem.read8 (pilotBufAddr + 1#64)] = _
    rw [hByteOut17]; simp only [TraceEvent.ofBytes, List.map_cons, List.map_nil]; rfl

private theorem earlyChoiceA_phase4 {s20 : State}
    (hRun20 : s20.status = .Running) (hPc20 : s20.pc = 0x400150#64)
    (hRx20 : PilotRxLoaded earlyChoiceAParsed.img s20.mem) :
    ∃ s23, Steps Program.pureMem s20 s23 ∧
      s23.status = .Exited 0#64 ∧ s23.trace = s20.trace ∧ s23.fs = s20.fs := by
  let s21 := (s20.writeReg64 Reg.x0 0#64).advancePC
  have hStep20 : Step Program.pureMem s20 s21 := by
    have hf := earlyChoiceAParsed.fetch hRx20 hPc20 20 rfl
    rw [step_pure_iff hRun20 hf (by decide)]
    exact (exec_movz_x_eq s20 Reg.x0 0#16 0 0#64 (by decide +kernel)).symm
  have hRun21 : s21.status = .Running := hRun20
  have hPc21 : s21.pc = 0x400154#64 := by dsimp only [s21]; rw [pc_writeReg64_adv, hPc20]; decide +kernel
  have hx0_21 : s21.readReg64 Reg.x0 = 0#64 := readReg64_writeReg64_eq s20 (by decide) 0#64
  let s22 := (s21.writeReg64 Reg.x8 SYS_EXIT_GROUP).advancePC
  have hStep21 : Step Program.pureMem s21 s22 := by
    have hf := earlyChoiceAParsed.fetch (s := s21) hRx20 hPc21 21 rfl
    rw [step_pure_iff hRun21 hf (by decide)]
    exact (exec_movz_x_eq s21 Reg.x8 94#16 0 SYS_EXIT_GROUP (by decide +kernel)).symm
  have hRun22 : s22.status = .Running := hRun21
  have hPc22 : s22.pc = 0x400158#64 := by dsimp only [s22]; rw [pc_writeReg64_adv, hPc21]; decide +kernel
  have hx0_22 : s22.readReg64 Reg.x0 = 0#64 := by
    dsimp only [s22]; rw [readReg64_writeReg64_ne s21 (by decide), hx0_21]
  have hx8_22 : s22.readReg64 Reg.x8 = SYS_EXIT_GROUP :=
    readReg64_writeReg64_eq s21 (by decide) SYS_EXIT_GROUP
  let s23 := wrapSvcState s22 (applySyscallResult s22
    (AsmCore.SyscallResult.halt s22.mem s22.os (.Exited (s22.readReg64 Reg.x0 &&& 0xff#64))))
  have hStep22 : Step Program.pureMem s22 s23 := by
    have hf := earlyChoiceAParsed.fetch (s := s22) hRx20 hPc22 22 rfl
    exact (step_exitGroup_iff hRun22 hf hx8_22).mpr ⟨s22.sve, rfl, rfl⟩
  refine ⟨s23, Steps.step hStep20 <| Steps.step hStep21 <| Steps.step hStep22 (Steps.refl _),
    ?_, rfl, rfl⟩
  change ExecStatus.Exited (s22.readReg64 Reg.x0 &&& 0xff#64) = .Exited 0#64
  rw [hx0_22]; rfl

private theorem earlyChoiceA_runs_for_byte {s0 : State}
    (hRun0 : s0.status = .Running) (hPc0 : s0.pc = pilotEntry) (hTr0 : s0.trace = [])
    (hRx0 : PilotRxLoaded earlyChoiceAParsed.img s0.mem) (hBuf0 : PilotBufReady s0.mem)
    (hOpen0 : StdoutOpen s0.os.fs)
    (b : BitVec 8) :
    ∃ sf, Steps Program.pureMem s0 sf ∧
      sf.status = .Exited 0#64 ∧ sf.fs = s0.fs ∧
      Observer.stdio.projectTrace sf.trace =
        [.stdout 0x48#8, .stdout (((b.zeroExtend 64 &&& 1#64) + 0x30#64).setWidth 8)] := by
  obtain ⟨s6, hSt1, hRun6, hPc6, hRx6, hBuf6, hx4_6, hByteB6, hTr6, hFs6⟩ :=
    earlyChoiceA_phase1 hRun0 hPc0 hRx0 hBuf0 b
  have hOpen6 : StdoutOpen s6.os.fs := by
    change StdoutOpen s6.fs; rw [hFs6]; exact hOpen0
  obtain ⟨s13, hSt2, hRun13, hPc13, hRx13, hBuf13, hx4_13, hx2_13, hx8_13, hByteB13, hTr13, hFs13⟩ :=
    earlyChoiceA_phase2 hRun6 hPc6 hRx6 hBuf6 hx4_6 hByteB6 hOpen6
  have hOpen13 : StdoutOpen s13.os.fs := by
    change StdoutOpen s13.fs; rw [hFs13]; exact hOpen6
  obtain ⟨s20, hSt3, hRun20, hPc20, hRx20, hTr20, hFs20⟩ :=
    earlyChoiceA_phase3 hRun13 hPc13 hRx13 hBuf13 hx4_13 hx2_13 hx8_13 hByteB13 hOpen13
  obtain ⟨s23, hSt4, hEx23, hTr23, hFs23⟩ := earlyChoiceA_phase4 hRun20 hPc20 hRx20
  refine ⟨s23, steps_trans hSt1 (steps_trans hSt2 (steps_trans hSt3 hSt4)), hEx23,
    by rw [hFs23, hFs20, hFs13, hFs6], ?_⟩
  rw [hTr23, hTr20, hTr13, hTr6, hTr0]
  simp only [List.nil_append, List.cons_append, Observer.stdio, Observer.projectTrace,
    StdioEvent.ofTraceEvent?, List.filterMap_cons, List.filterMap_nil]

/-! ### Phase Lemmas for `lateChoiceB` (each ≤ 9 steps, avoiding `pc = 0x400130`) -/

private structure LateBPhase1Res (s0 : State) : Type where
  s8    : State
  chain : DetChainProp (fun s => s.pc ≠ 0x400130#64) s0 s8 8
  hRun  : s8.status = .Running
  hPc   : s8.pc = 0x400120#64
  hRx   : PilotRxLoaded lateChoiceBParsed.img s8.mem
  hBuf  : PilotBufReady s8.mem
  hx4   : s8.readReg64 (Reg.gpr 4#5) = 0x410000#64
  hTr   : s8.trace = s0.trace ++ [.writeByte .stdout 0x48#8]
  hFs   : s8.fs = s0.fs

private def lateChoiceB_phase1 {s0 : State}
    (hRun0 : s0.status = .Running) (hPc0 : s0.pc = 0x400100#64)
    (hRx0 : PilotRxLoaded lateChoiceBParsed.img s0.mem) (hBuf0 : PilotBufReady s0.mem)
    (hOpen0 : StdoutOpen s0.os.fs) :
    LateBPhase1Res s0 := by
  let s1 := (s0.writeReg64 (Reg.gpr 4#5) 0x410000#64).advancePC
  have hU0 := by
    have hf := lateChoiceBParsed.fetch hRx0 hPc0 0 rfl
    exact step_pure_mod_sve_of_indep hRun0 hf rfl
      (exec_movz_x_eq s0 (Reg.gpr 4#5) 0x41#16 16 0x410000#64 (by decide +kernel))
  have hRun1 : s1.status = .Running := hRun0
  have hPc1 : s1.pc = 0x400104#64 := by dsimp only [s1]; rw [pc_writeReg64_adv, hPc0]; decide +kernel
  have hx4_1 : s1.readReg64 (Reg.gpr 4#5) = 0x410000#64 :=
    readReg64_writeReg64_eq s0 (by decide) 0x410000#64
  let s2 := (s1.writeReg64 Reg.x0 0x48#64).advancePC
  have hU1 := by
    have hf := lateChoiceBParsed.fetch (s := s1) hRx0 hPc1 1 rfl
    exact step_pure_mod_sve_of_indep hRun1 hf rfl
      (exec_movz_x_eq s1 Reg.x0 0x48#16 0 0x48#64 (by decide +kernel))
  have hRun2 : s2.status = .Running := hRun1
  have hPc2 : s2.pc = 0x400108#64 := by dsimp only [s2]; rw [pc_writeReg64_adv, hPc1]; decide +kernel
  have hx4_2 : s2.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s2]; rw [readReg64_writeReg64_ne s1 (by decide), hx4_1]
  have hx0_2 : s2.readReg64 Reg.x0 = 0x48#64 := readReg64_writeReg64_eq s1 (by decide) 0x48#64
  let s3 := (s2.setMem (s2.mem.write8 pilotBufAddr 0x48#8)).advancePC
  have hU2 := by
    have hf := lateChoiceBParsed.fetch (s := s2) hRx0 hPc2 2 rfl
    have hAddr : s2.readReg64 (Reg.gpr 4#5) + 0#64 = pilotBufAddr := by rw [hx4_2]; decide +kernel
    have hWr : s2.mem.canWrite (s2.readReg64 (Reg.gpr 4#5) + 0#64) 1 = true := by
      rw [hAddr]; exact pilotBufReady_canWrite1 hBuf0
    exact step_pure_mod_sve_of_indep (s1 := s3) hRun2 hf rfl (by
      rw [exec_strb_imm s2 Reg.x0 (Reg.gpr 4#5) 0#64 (by decide) hWr, hAddr, hx0_2]; rfl)
  have hRun3 : s3.status = .Running := hRun2
  have hPc3 : s3.pc = 0x40010c#64 := by dsimp only [s3]; rw [pc_setMem_adv, hPc2]; decide +kernel
  have hRx3 : PilotRxLoaded lateChoiceBParsed.img s3.mem :=
    pilotRxLoaded_write8_of_ge hRx0 (by decide +kernel) 0x48#8
  have hBuf3 : PilotBufReady s3.mem := pilotBufReady_write8 hBuf0 0x48#8
  have hx4_3 : s3.readReg64 (Reg.gpr 4#5) = 0x410000#64 := hx4_2
  have hByteH3 : s3.mem.read8 pilotBufAddr = 0x48#8 := read8_write8_eq s2.mem pilotBufAddr 0x48#8
  let s4 := (s3.writeReg64 Reg.x0 1#64).advancePC
  have hU3 := by
    have hf := lateChoiceBParsed.fetch hRx3 hPc3 3 rfl
    exact step_pure_mod_sve_of_indep hRun3 hf rfl
      (exec_movz_x_eq s3 Reg.x0 1#16 0 1#64 (by decide +kernel))
  have hRun4 : s4.status = .Running := hRun3
  have hPc4 : s4.pc = 0x400110#64 := by dsimp only [s4]; rw [pc_writeReg64_adv, hPc3]; decide +kernel
  have hx4_4 : s4.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s4]; rw [readReg64_writeReg64_ne s3 (by decide), hx4_3]
  have hx0_4 : s4.readReg64 Reg.x0 = 1#64 := readReg64_writeReg64_eq s3 (by decide) 1#64
  let s5 := (s4.writeReg64 Reg.x1 pilotBufAddr).advancePC
  have hU4 := by
    have hf := lateChoiceBParsed.fetch (s := s4) hRx3 hPc4 4 rfl
    exact step_pure_mod_sve_of_indep hRun4 hf rfl
      (exec_movz_x_eq s4 Reg.x1 0x41#16 16 pilotBufAddr (by decide +kernel))
  have hRun5 : s5.status = .Running := hRun4
  have hPc5 : s5.pc = 0x400114#64 := by dsimp only [s5]; rw [pc_writeReg64_adv, hPc4]; decide +kernel
  have hx4_5 : s5.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s5]; rw [readReg64_writeReg64_ne s4 (by decide), hx4_4]
  have hx0_5 : s5.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s5]; rw [readReg64_writeReg64_ne s4 (by decide), hx0_4]
  have hx1_5 : s5.readReg64 Reg.x1 = pilotBufAddr :=
    readReg64_writeReg64_eq s4 (by decide) pilotBufAddr
  let s6 := (s5.writeReg64 Reg.x2 1#64).advancePC
  have hU5 := by
    have hf := lateChoiceBParsed.fetch (s := s5) hRx3 hPc5 5 rfl
    exact step_pure_mod_sve_of_indep hRun5 hf rfl
      (exec_movz_x_eq s5 Reg.x2 1#16 0 1#64 (by decide +kernel))
  have hRun6 : s6.status = .Running := hRun5
  have hPc6 : s6.pc = 0x400118#64 := by dsimp only [s6]; rw [pc_writeReg64_adv, hPc5]; decide +kernel
  have hx4_6 : s6.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s6]; rw [readReg64_writeReg64_ne s5 (by decide), hx4_5]
  have hx0_6 : s6.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s6]; rw [readReg64_writeReg64_ne s5 (by decide), hx0_5]
  have hx1_6 : s6.readReg64 Reg.x1 = pilotBufAddr := by
    dsimp only [s6]; rw [readReg64_writeReg64_ne s5 (by decide), hx1_5]
  have hx2_6 : s6.readReg64 Reg.x2 = 1#64 := readReg64_writeReg64_eq s5 (by decide) 1#64
  let s7 := (s6.writeReg64 Reg.x8 SYS_WRITE).advancePC
  have hU6 := by
    have hf := lateChoiceBParsed.fetch (s := s6) hRx3 hPc6 6 rfl
    exact step_pure_mod_sve_of_indep hRun6 hf rfl
      (exec_movz_x_eq s6 Reg.x8 64#16 0 SYS_WRITE (by decide +kernel))
  have hRun7 : s7.status = .Running := hRun6
  have hPc7 : s7.pc = 0x40011c#64 := by dsimp only [s7]; rw [pc_writeReg64_adv, hPc6]; decide +kernel
  have hx4_7 : s7.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s7]; rw [readReg64_writeReg64_ne s6 (by decide), hx4_6]
  have hx0_7 : s7.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s7]; rw [readReg64_writeReg64_ne s6 (by decide), hx0_6]
  have hx1_7 : s7.readReg64 Reg.x1 = pilotBufAddr := by
    dsimp only [s7]; rw [readReg64_writeReg64_ne s6 (by decide), hx1_6]
  have hx2_7 : s7.readReg64 Reg.x2 = 1#64 := by
    dsimp only [s7]; rw [readReg64_writeReg64_ne s6 (by decide), hx2_6]
  have hx8_7 : s7.readReg64 Reg.x8 = SYS_WRITE := readReg64_writeReg64_eq s6 (by decide) SYS_WRITE
  let s8 := wrapSvcState s7 (applySyscallResult s7
    (AsmCore.SyscallResult.retVal s7.mem
      (s7.os.appendTrace (TraceEvent.ofBytes .stdout (s7.mem.readBytes pilotBufAddr 1)))
      (BitVec.ofNat 64 1)))
  have hU7 := by
    have hf := lateChoiceBParsed.fetch (s := s7) hRx3 hPc7 7 rfl
    exact step_svc_mod_sve (s := s7) (s1 := s8) (fun sve s' =>
      step_write_stdout_iff (s := { s7 with sve := sve }) hRun7 hf hx8_7 hx0_7 hx1_7 hx2_7
        (by omega) (by decide +kernel) (by decide +kernel) (pilotBufReady_canRead1 hBuf3) hOpen0)
  exact
    { s8 := s8
      chain :=
        detChainProp_cons hRun0 (by rw [hPc0]; decide +kernel) hU0 <|
        detChainProp_cons hRun1 (by rw [hPc1]; decide +kernel) hU1 <|
        detChainProp_cons hRun2 (by rw [hPc2]; decide +kernel) hU2 <|
        detChainProp_cons hRun3 (by rw [hPc3]; decide +kernel) hU3 <|
        detChainProp_cons hRun4 (by rw [hPc4]; decide +kernel) hU4 <|
        detChainProp_cons hRun5 (by rw [hPc5]; decide +kernel) hU5 <|
        detChainProp_cons hRun6 (by rw [hPc6]; decide +kernel) hU6 <|
        detChainProp_cons hRun7 (by rw [hPc7]; decide +kernel) hU7 <|
        detChainProp_nil s8
      hRun := hRun7
      hPc := by dsimp only [s8]; rw [pc_wrapSvc_retVal, hPc7]; decide +kernel
      hRx := pilotRxLoaded_wrapSvc hRx3 hRx3
      hBuf := pilotBufReady_wrapSvc hBuf3 hBuf3
      hx4 := by dsimp only [s8]; rw [readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide), hx4_7]
      hTr := by
        change s0.trace ++ TraceEvent.ofBytes .stdout [s3.mem.read8 pilotBufAddr] = _
        rw [hByteH3]; simp only [TraceEvent.ofBytes, List.map_cons, List.map_nil]
      hFs := rfl }

private structure LateBPhase2Res (s8 : State) : Type where
  s12      : State
  chain    : DetChainProp (fun s => s.pc ≠ 0x400130#64) s8 s12 4
  hRun     : s12.status = .Running
  hPc      : s12.pc = 0x400130#64
  sPost    : BitVec 8 → State
  hMidStep : ∀ sve s', Step Program.pureMem { s12 with sve := sve } s' ↔
    ∃ (b : BitVec 8) (sve' : SveState), sve'.vlLen = sve.vlLen ∧ s' = { sPost b with sve := sve' }
  hPostRun : ∀ b, (sPost b).status = .Running
  hPostPc  : ∀ b, (sPost b).pc = 0x400134#64
  hPostRx  : ∀ b, PilotRxLoaded lateChoiceBParsed.img (sPost b).mem
  hPostBuf : ∀ b, PilotBufReady (sPost b).mem
  hPostX4  : ∀ b, (sPost b).readReg64 (Reg.gpr 4#5) = 0x410000#64
  hPostB   : ∀ b, (sPost b).mem.read8 (pilotBufAddr + 1#64) = b
  hPostTr  : ∀ b, (sPost b).trace = s8.trace
  hPostFs  : ∀ b, (sPost b).fs = s8.fs

private def lateChoiceB_phase2 {s8 : State}
    (hRun8 : s8.status = .Running) (hPc8 : s8.pc = 0x400120#64)
    (hRx8 : PilotRxLoaded lateChoiceBParsed.img s8.mem) (hBuf8 : PilotBufReady s8.mem)
    (hx4_8 : s8.readReg64 (Reg.gpr 4#5) = 0x410000#64) :
    LateBPhase2Res s8 := by
  let s9 := (s8.writeReg64 Reg.x0 (pilotBufAddr + 1#64)).advancePC
  have hU8 := by
    have hf := lateChoiceBParsed.fetch hRx8 hPc8 8 rfl
    exact step_pure_mod_sve_of_indep (s1 := s9) hRun8 hf rfl (by
      rw [exec_add_imm_x_eq s8 Reg.x0 (Reg.gpr 4#5) 1#12 false 1#64 (by decide +kernel), hx4_8]; rfl)
  have hRun9 : s9.status = .Running := hRun8
  have hPc9 : s9.pc = 0x400124#64 := by dsimp only [s9]; rw [pc_writeReg64_adv, hPc8]; decide +kernel
  have hx4_9 : s9.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s9]; rw [readReg64_writeReg64_ne s8 (by decide), hx4_8]
  have hx0_9 : s9.readReg64 Reg.x0 = pilotBufAddr + 1#64 :=
    readReg64_writeReg64_eq s8 (by decide) (pilotBufAddr + 1#64)
  let s10 := (s9.writeReg64 Reg.x1 1#64).advancePC
  have hU9 := by
    have hf := lateChoiceBParsed.fetch (s := s9) hRx8 hPc9 9 rfl
    exact step_pure_mod_sve_of_indep hRun9 hf rfl
      (exec_movz_x_eq s9 Reg.x1 1#16 0 1#64 (by decide +kernel))
  have hRun10 : s10.status = .Running := hRun9
  have hPc10 : s10.pc = 0x400128#64 := by dsimp only [s10]; rw [pc_writeReg64_adv, hPc9]; decide +kernel
  have hx4_10 : s10.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s10]; rw [readReg64_writeReg64_ne s9 (by decide), hx4_9]
  have hx0_10 : s10.readReg64 Reg.x0 = pilotBufAddr + 1#64 := by
    dsimp only [s10]; rw [readReg64_writeReg64_ne s9 (by decide), hx0_9]
  have hx1_10 : s10.readReg64 Reg.x1 = 1#64 := readReg64_writeReg64_eq s9 (by decide) 1#64
  let s11 := (s10.writeReg64 Reg.x2 0#64).advancePC
  have hU10 := by
    have hf := lateChoiceBParsed.fetch (s := s10) hRx8 hPc10 10 rfl
    exact step_pure_mod_sve_of_indep hRun10 hf rfl
      (exec_movz_x_eq s10 Reg.x2 0#16 0 0#64 (by decide +kernel))
  have hRun11 : s11.status = .Running := hRun10
  have hPc11 : s11.pc = 0x40012c#64 := by dsimp only [s11]; rw [pc_writeReg64_adv, hPc10]; decide +kernel
  have hx4_11 : s11.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s11]; rw [readReg64_writeReg64_ne s10 (by decide), hx4_10]
  have hx0_11 : s11.readReg64 Reg.x0 = pilotBufAddr + 1#64 := by
    dsimp only [s11]; rw [readReg64_writeReg64_ne s10 (by decide), hx0_10]
  have hx1_11 : s11.readReg64 Reg.x1 = 1#64 := by
    dsimp only [s11]; rw [readReg64_writeReg64_ne s10 (by decide), hx1_10]
  have hx2_11 : s11.readReg64 Reg.x2 = 0#64 := readReg64_writeReg64_eq s10 (by decide) 0#64
  let s12 := (s11.writeReg64 Reg.x8 SYS_GETRANDOM).advancePC
  have hU11 := by
    have hf := lateChoiceBParsed.fetch (s := s11) hRx8 hPc11 11 rfl
    exact step_pure_mod_sve_of_indep hRun11 hf rfl
      (exec_movz_x_eq s11 Reg.x8 278#16 0 SYS_GETRANDOM (by decide +kernel))
  have hRun12 : s12.status = .Running := hRun11
  have hPc12 : s12.pc = 0x400130#64 := by dsimp only [s12]; rw [pc_writeReg64_adv, hPc11]; decide +kernel
  have hx4_12 : s12.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s12]; rw [readReg64_writeReg64_ne s11 (by decide), hx4_11]
  have hx0_12 : s12.readReg64 Reg.x0 = pilotBufAddr + 1#64 := by
    dsimp only [s12]; rw [readReg64_writeReg64_ne s11 (by decide), hx0_11]
  have hx1_12 : s12.readReg64 Reg.x1 = 1#64 := by
    dsimp only [s12]; rw [readReg64_writeReg64_ne s11 (by decide), hx1_11]
  have hx2_12 : s12.readReg64 Reg.x2 = 0#64 := by
    dsimp only [s12]; rw [readReg64_writeReg64_ne s11 (by decide), hx2_11]
  have hx8_12 : s12.readReg64 Reg.x8 = SYS_GETRANDOM :=
    readReg64_writeReg64_eq s11 (by decide) SYS_GETRANDOM
  let sPost : BitVec 8 → State := fun b =>
    wrapSvcState s12 (applySyscallResult s12
      (AsmCore.SyscallResult.retVal (s12.mem.writeBytes (pilotBufAddr + 1#64) [b]) s12.os 1#64))
  exact
    { s12 := s12
      chain :=
        detChainProp_cons hRun8 (by rw [hPc8]; decide +kernel) hU8 <|
        detChainProp_cons hRun9 (by rw [hPc9]; decide +kernel) hU9 <|
        detChainProp_cons hRun10 (by rw [hPc10]; decide +kernel) hU10 <|
        detChainProp_cons hRun11 (by rw [hPc11]; decide +kernel) hU11 <|
        detChainProp_nil s12
      hRun := hRun12
      hPc := hPc12
      sPost := sPost
      hMidStep := fun sve s' => by
        have hf := lateChoiceBParsed.fetch (s := s12) hRx8 hPc12 12 rfl
        exact step_getrandom1_iff (s := { s12 with sve := sve }) hRun12 hf hx8_12 hx0_12 hx1_12 hx2_12
          (pilotBufReady_canWrite1_off1 hBuf8)
      hPostRun := fun _ => hRun12
      hPostPc := fun _ => by dsimp only [sPost]; rw [pc_wrapSvc_retVal, hPc12]; decide +kernel
      hPostRx := fun b =>
        pilotRxLoaded_wrapSvc hRx8 (pilotRxLoaded_write8_of_ge hRx8 (by decide +kernel) b)
      hPostBuf := fun b => pilotBufReady_wrapSvc hBuf8 (pilotBufReady_write8 hBuf8 b)
      hPostX4 := fun _ => by
        dsimp only [sPost]; rw [readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide), hx4_12]
      hPostB := fun b => by
        dsimp only [sPost]
        have hp12 : s12.mem.perm (pilotBufAddr + 1#64) = some Perm.rw := hBuf8.2.2.1
        rw [wrapSvcState_read8_of_rw hp12]
        exact read8_write8_eq s12.mem (pilotBufAddr + 1#64) b
      hPostTr := fun _ => rfl
      hPostFs := fun _ => rfl }

private structure LateBPhase3Res (s13 : State) (b : BitVec 8) : Type where
  s22   : State
  chain : DetChainProp (fun s => s.pc ≠ 0x400130#64) s13 s22 9
  hRun  : s22.status = .Running
  hPc   : s22.pc = 0x400158#64
  hRx   : PilotRxLoaded lateChoiceBParsed.img s22.mem
  hTr   : s22.trace = s13.trace ++ [.writeByte .stdout (((b.zeroExtend 64 &&& 1#64) + 0x30#64).setWidth 8)]
  hFs   : s22.fs = s13.fs

private def lateChoiceB_phase3 {s13 : State} {b : BitVec 8}
    (hRun13 : s13.status = .Running) (hPc13 : s13.pc = 0x400134#64)
    (hRx13 : PilotRxLoaded lateChoiceBParsed.img s13.mem) (hBuf13 : PilotBufReady s13.mem)
    (hx4_13 : s13.readReg64 (Reg.gpr 4#5) = 0x410000#64)
    (hByteB13 : s13.mem.read8 (pilotBufAddr + 1#64) = b)
    (hOpen13 : StdoutOpen s13.os.fs) :
    LateBPhase3Res s13 b := by
  let s14 := (s13.writeReg64 Reg.x0 (b.zeroExtend 64)).advancePC
  have hU13 := by
    have hf := lateChoiceBParsed.fetch hRx13 hPc13 13 rfl
    have hAddr : s13.readReg64 (Reg.gpr 4#5) + 1#64 = pilotBufAddr + 1#64 := by rw [hx4_13]; rfl
    have hRd : s13.mem.canRead (s13.readReg64 (Reg.gpr 4#5) + 1#64) 1 = true := by
      rw [hAddr]; exact pilotBufReady_canRead1_off1 hBuf13
    exact step_pure_mod_sve_of_indep hRun13 hf rfl (by
      rw [exec_ldrb_imm s13 Reg.x0 (Reg.gpr 4#5) 1#64 (by decide) hRd, hAddr, hByteB13])
  have hRun14 : s14.status = .Running := hRun13
  have hPc14 : s14.pc = 0x400138#64 := by dsimp only [s14]; rw [pc_writeReg64_adv, hPc13]; decide +kernel
  have hx4_14 : s14.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s14]; rw [readReg64_writeReg64_ne s13 (by decide), hx4_13]
  have hx0_14 : s14.readReg64 Reg.x0 = b.zeroExtend 64 :=
    readReg64_writeReg64_eq s13 (by decide) (b.zeroExtend 64)
  let s15 := (s14.writeReg64 Reg.x0 (b.zeroExtend 64 &&& 1#64)).advancePC
  have hU14 := by
    have hf := lateChoiceBParsed.fetch (s := s14) hRx13 hPc14 14 rfl
    exact step_pure_mod_sve_of_indep hRun14 hf rfl (by rw [exec_and_x0_1, hx0_14])
  have hRun15 : s15.status = .Running := hRun14
  have hPc15 : s15.pc = 0x40013c#64 := by dsimp only [s15]; rw [pc_writeReg64_adv, hPc14]; decide +kernel
  have hx4_15 : s15.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s15]; rw [readReg64_writeReg64_ne s14 (by decide), hx4_14]
  have hx0_15 : s15.readReg64 Reg.x0 = (b.zeroExtend 64 &&& 1#64) :=
    readReg64_writeReg64_eq s14 (by decide) _
  let outVal64 : BitVec 64 := (b.zeroExtend 64 &&& 1#64) + 0x30#64
  let s16 := (s15.writeReg64 Reg.x0 outVal64).advancePC
  have hU15 := by
    have hf := lateChoiceBParsed.fetch (s := s15) hRx13 hPc15 15 rfl
    exact step_pure_mod_sve_of_indep hRun15 hf rfl (by
      rw [exec_add_imm_x_eq s15 Reg.x0 Reg.x0 0x30#12 false 0x30#64 (by decide +kernel), hx0_15])
  have hRun16 : s16.status = .Running := hRun15
  have hPc16 : s16.pc = 0x400140#64 := by dsimp only [s16]; rw [pc_writeReg64_adv, hPc15]; decide +kernel
  have hx4_16 : s16.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s16]; rw [readReg64_writeReg64_ne s15 (by decide), hx4_15]
  have hx0_16 : s16.readReg64 Reg.x0 = outVal64 := readReg64_writeReg64_eq s15 (by decide) outVal64
  let s17 := (s16.setMem (s16.mem.write8 (pilotBufAddr + 1#64) (outVal64.setWidth 8))).advancePC
  have hU16 := by
    have hf := lateChoiceBParsed.fetch (s := s16) hRx13 hPc16 16 rfl
    have hAddr : s16.readReg64 (Reg.gpr 4#5) + 1#64 = pilotBufAddr + 1#64 := by rw [hx4_16]; rfl
    have hWr : s16.mem.canWrite (s16.readReg64 (Reg.gpr 4#5) + 1#64) 1 = true := by
      rw [hAddr]; exact pilotBufReady_canWrite1_off1 hBuf13
    exact step_pure_mod_sve_of_indep hRun16 hf rfl (by
      rw [exec_strb_imm s16 Reg.x0 (Reg.gpr 4#5) 1#64 (by decide) hWr, hAddr, hx0_16])
  have hRun17 : s17.status = .Running := hRun16
  have hPc17 : s17.pc = 0x400144#64 := by dsimp only [s17]; rw [pc_setMem_adv, hPc16]; decide +kernel
  have hRx17 : PilotRxLoaded lateChoiceBParsed.img s17.mem :=
    pilotRxLoaded_write8_of_ge hRx13 (by decide +kernel) _
  have hBuf17 : PilotBufReady s17.mem := pilotBufReady_write8 hBuf13 _
  have hx4_17 : s17.readReg64 (Reg.gpr 4#5) = 0x410000#64 := hx4_16
  have hByteOut17 : s17.mem.read8 (pilotBufAddr + 1#64) = outVal64.setWidth 8 :=
    read8_write8_eq s16.mem (pilotBufAddr + 1#64) (outVal64.setWidth 8)
  let s18 := (s17.writeReg64 Reg.x0 1#64).advancePC
  have hU17 := by
    have hf := lateChoiceBParsed.fetch hRx17 hPc17 17 rfl
    exact step_pure_mod_sve_of_indep hRun17 hf rfl
      (exec_movz_x_eq s17 Reg.x0 1#16 0 1#64 (by decide +kernel))
  have hRun18 : s18.status = .Running := hRun17
  have hPc18 : s18.pc = 0x400148#64 := by dsimp only [s18]; rw [pc_writeReg64_adv, hPc17]; decide +kernel
  have hx4_18 : s18.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s18]; rw [readReg64_writeReg64_ne s17 (by decide), hx4_17]
  have hx0_18 : s18.readReg64 Reg.x0 = 1#64 := readReg64_writeReg64_eq s17 (by decide) 1#64
  let s19 := (s18.writeReg64 Reg.x1 (pilotBufAddr + 1#64)).advancePC
  have hU18 := by
    have hf := lateChoiceBParsed.fetch (s := s18) hRx17 hPc18 18 rfl
    exact step_pure_mod_sve_of_indep (s1 := s19) hRun18 hf rfl (by
      rw [exec_add_imm_x_eq s18 Reg.x1 (Reg.gpr 4#5) 1#12 false 1#64 (by decide +kernel), hx4_18]; rfl)
  have hRun19 : s19.status = .Running := hRun18
  have hPc19 : s19.pc = 0x40014c#64 := by dsimp only [s19]; rw [pc_writeReg64_adv, hPc18]; decide +kernel
  have hx0_19 : s19.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s19]; rw [readReg64_writeReg64_ne s18 (by decide), hx0_18]
  have hx1_19 : s19.readReg64 Reg.x1 = pilotBufAddr + 1#64 :=
    readReg64_writeReg64_eq s18 (by decide) (pilotBufAddr + 1#64)
  let s20 := (s19.writeReg64 Reg.x2 1#64).advancePC
  have hU19 := by
    have hf := lateChoiceBParsed.fetch (s := s19) hRx17 hPc19 19 rfl
    exact step_pure_mod_sve_of_indep hRun19 hf rfl
      (exec_movz_x_eq s19 Reg.x2 1#16 0 1#64 (by decide +kernel))
  have hRun20 : s20.status = .Running := hRun19
  have hPc20 : s20.pc = 0x400150#64 := by dsimp only [s20]; rw [pc_writeReg64_adv, hPc19]; decide +kernel
  have hx0_20 : s20.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s20]; rw [readReg64_writeReg64_ne s19 (by decide), hx0_19]
  have hx1_20 : s20.readReg64 Reg.x1 = pilotBufAddr + 1#64 := by
    dsimp only [s20]; rw [readReg64_writeReg64_ne s19 (by decide), hx1_19]
  have hx2_20 : s20.readReg64 Reg.x2 = 1#64 := readReg64_writeReg64_eq s19 (by decide) 1#64
  let s21 := (s20.writeReg64 Reg.x8 SYS_WRITE).advancePC
  have hU20 := by
    have hf := lateChoiceBParsed.fetch (s := s20) hRx17 hPc20 20 rfl
    exact step_pure_mod_sve_of_indep hRun20 hf rfl
      (exec_movz_x_eq s20 Reg.x8 64#16 0 SYS_WRITE (by decide +kernel))
  have hRun21 : s21.status = .Running := hRun20
  have hPc21 : s21.pc = 0x400154#64 := by dsimp only [s21]; rw [pc_writeReg64_adv, hPc20]; decide +kernel
  have hx0_21 : s21.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s21]; rw [readReg64_writeReg64_ne s20 (by decide), hx0_20]
  have hx1_21 : s21.readReg64 Reg.x1 = pilotBufAddr + 1#64 := by
    dsimp only [s21]; rw [readReg64_writeReg64_ne s20 (by decide), hx1_20]
  have hx2_21 : s21.readReg64 Reg.x2 = 1#64 := by
    dsimp only [s21]; rw [readReg64_writeReg64_ne s20 (by decide), hx2_20]
  have hx8_21 : s21.readReg64 Reg.x8 = SYS_WRITE := readReg64_writeReg64_eq s20 (by decide) SYS_WRITE
  let s22 := wrapSvcState s21 (applySyscallResult s21
    (AsmCore.SyscallResult.retVal s21.mem
      (s21.os.appendTrace (TraceEvent.ofBytes .stdout (s21.mem.readBytes (pilotBufAddr + 1#64) 1)))
      (BitVec.ofNat 64 1)))
  have hU21 := by
    have hf := lateChoiceBParsed.fetch (s := s21) hRx17 hPc21 21 rfl
    exact step_svc_mod_sve (s := s21) (s1 := s22) (fun sve s' =>
      step_write_stdout_iff (s := { s21 with sve := sve }) hRun21 hf hx8_21 hx0_21 hx1_21 hx2_21
        (by omega) (by decide +kernel) (by decide +kernel) (pilotBufReady_canRead1_off1 hBuf17) hOpen13)
  exact
    { s22 := s22
      chain :=
        detChainProp_cons hRun13 (by rw [hPc13]; decide +kernel) hU13 <|
        detChainProp_cons hRun14 (by rw [hPc14]; decide +kernel) hU14 <|
        detChainProp_cons hRun15 (by rw [hPc15]; decide +kernel) hU15 <|
        detChainProp_cons hRun16 (by rw [hPc16]; decide +kernel) hU16 <|
        detChainProp_cons hRun17 (by rw [hPc17]; decide +kernel) hU17 <|
        detChainProp_cons hRun18 (by rw [hPc18]; decide +kernel) hU18 <|
        detChainProp_cons hRun19 (by rw [hPc19]; decide +kernel) hU19 <|
        detChainProp_cons hRun20 (by rw [hPc20]; decide +kernel) hU20 <|
        detChainProp_cons hRun21 (by rw [hPc21]; decide +kernel) hU21 <|
        detChainProp_nil s22
      hRun := hRun21
      hPc := by dsimp only [s22]; rw [pc_wrapSvc_retVal, hPc21]; decide +kernel
      hRx := pilotRxLoaded_wrapSvc hRx17 hRx17
      hTr := by
        change s13.trace ++ TraceEvent.ofBytes .stdout [s17.mem.read8 (pilotBufAddr + 1#64)] = _
        rw [hByteOut17]; simp only [TraceEvent.ofBytes, List.map_cons, List.map_nil]; rfl
      hFs := rfl }

private structure LateBPhase4Res (s22 : State) : Type where
  s25   : State
  chain : DetChainProp (fun s => s.pc ≠ 0x400130#64) s22 s25 3
  hEx   : s25.status = .Exited 0#64
  hTr   : s25.trace = s22.trace
  hFs   : s25.fs = s22.fs

private def lateChoiceB_phase4 {s22 : State}
    (hRun22 : s22.status = .Running) (hPc22 : s22.pc = 0x400158#64)
    (hRx22 : PilotRxLoaded lateChoiceBParsed.img s22.mem) :
    LateBPhase4Res s22 := by
  let s23 := (s22.writeReg64 Reg.x0 0#64).advancePC
  have hU22 := by
    have hf := lateChoiceBParsed.fetch hRx22 hPc22 22 rfl
    exact step_pure_mod_sve_of_indep hRun22 hf rfl
      (exec_movz_x_eq s22 Reg.x0 0#16 0 0#64 (by decide +kernel))
  have hRun23 : s23.status = .Running := hRun22
  have hPc23 : s23.pc = 0x40015c#64 := by dsimp only [s23]; rw [pc_writeReg64_adv, hPc22]; decide +kernel
  have hx0_23 : s23.readReg64 Reg.x0 = 0#64 := readReg64_writeReg64_eq s22 (by decide) 0#64
  let s24 := (s23.writeReg64 Reg.x8 SYS_EXIT_GROUP).advancePC
  have hU23 := by
    have hf := lateChoiceBParsed.fetch (s := s23) hRx22 hPc23 23 rfl
    exact step_pure_mod_sve_of_indep hRun23 hf rfl
      (exec_movz_x_eq s23 Reg.x8 94#16 0 SYS_EXIT_GROUP (by decide +kernel))
  have hRun24 : s24.status = .Running := hRun23
  have hPc24 : s24.pc = 0x400160#64 := by dsimp only [s24]; rw [pc_writeReg64_adv, hPc23]; decide +kernel
  have hx0_24 : s24.readReg64 Reg.x0 = 0#64 := by
    dsimp only [s24]; rw [readReg64_writeReg64_ne s23 (by decide), hx0_23]
  have hx8_24 : s24.readReg64 Reg.x8 = SYS_EXIT_GROUP :=
    readReg64_writeReg64_eq s23 (by decide) SYS_EXIT_GROUP
  let s25 := wrapSvcState s24 (applySyscallResult s24
    (AsmCore.SyscallResult.halt s24.mem s24.os (.Exited (s24.readReg64 Reg.x0 &&& 0xff#64))))
  have hU24 := by
    have hf := lateChoiceBParsed.fetch (s := s24) hRx22 hPc24 24 rfl
    exact step_svc_mod_sve (s := s24) (s1 := s25) (fun sve s' =>
      step_exitGroup_iff (s := { s24 with sve := sve }) hRun24 hf hx8_24)
  exact
    { s25 := s25
      chain :=
        detChainProp_cons hRun22 (by rw [hPc22]; decide +kernel) hU22 <|
        detChainProp_cons hRun23 (by rw [hPc23]; decide +kernel) hU23 <|
        detChainProp_cons hRun24 (by rw [hPc24]; decide +kernel) hU24 <|
        detChainProp_nil s25
      hEx := by change ExecStatus.Exited (s24.readReg64 Reg.x0 &&& 0xff#64) = .Exited 0#64; rw [hx0_24]; rfl
      hTr := rfl
      hFs := rfl }

/-- **Pilot 4a (Zero-TCB `prophecy_elim`)**: `lateChoiceBElf` (which emits `'H'` before calling
    `SYS_GETRANDOM`) refines `earlyChoiceAElf` (which calls `SYS_GETRANDOM` before emitting `'H'`),
    proved with `Equivalence.Proofs.prophecy_elim` over prophecy domain `P := BitVec 8`. -/
public theorem pilot4a_prophecy_refines :
    ElfInteractiveRefines lateChoiceBElf earlyChoiceAElf ProcessInputs.Valid Observer.stdio := by
  refine ⟨earlyChoiceAParsed.img, lateChoiceBParsed.img,
    earlyChoiceAParsed.hParse, lateChoiceBParsed.hParse, ?_⟩
  intro inputs hValid
  obtain ⟨s0A, hLoadA, hRunA0, hPcA0, _, _, _, hFsA0, hTrA0, hCellsA0, _⟩ :=
    pilot_load_ok earlyChoiceAParsed.hWf earlyChoiceAParsed.hBrkLe hValid
  refine ⟨s0A, hLoadA, 0, trivial, fun mB _ => ?_⟩
  have hValidB := withPhysMem_valid hValid mB
  obtain ⟨s0B, hLoadB, hRunB0, hPcB0, _, _, _, hFsB0, hTrB0, hCellsB0, _⟩ :=
    pilot_load_ok lateChoiceBParsed.hWf lateChoiceBParsed.hBrkLe hValidB
  have hRxA0 : PilotRxLoaded earlyChoiceAParsed.img s0A.mem := pilotRxLoaded_of_segments hCellsA0
  have hBufA0 : PilotBufReady s0A.mem :=
    pilotBufReady_of_segments hCellsA0 earlyChoiceAParsed.hBufSnap
  have hRxB0 : PilotRxLoaded lateChoiceBParsed.img s0B.mem := pilotRxLoaded_of_segments hCellsB0
  have hBufB0 : PilotBufReady s0B.mem :=
    pilotBufReady_of_segments hCellsB0 lateChoiceBParsed.hBufSnap
  rw [earlyChoiceAParsed.hEntry] at hPcA0
  rw [lateChoiceBParsed.hEntry] at hPcB0
  have hOpenA0 : StdoutOpen s0A.os.fs := by
    change StdoutOpen s0A.fs; rw [hFsA0]; exact stdoutOpen_initFsState _
  have hOpenB0 : StdoutOpen s0B.os.fs := by
    change StdoutOpen s0B.fs; rw [hFsB0]; exact stdoutOpen_initFsState _
  let p1 := lateChoiceB_phase1 hRunB0 hPcB0 hRxB0 hBufB0 hOpenB0
  let p2 := lateChoiceB_phase2 p1.hRun p1.hPc p1.hRx p1.hBuf p1.hx4
  let cPreB := detChainProp_trans p1.chain p2.chain
  let p3 : ∀ b : BitVec 8, LateBPhase3Res (p2.sPost b) b :=
    fun b => lateChoiceB_phase3 (p2.hPostRun b) (p2.hPostPc b) (p2.hPostRx b)
      (p2.hPostBuf b) (p2.hPostX4 b) (p2.hPostB b)
      (by change StdoutOpen (p2.sPost b).fs; rw [p2.hPostFs b, p1.hFs]; exact hOpenB0)
  let p4 : ∀ b : BitVec 8, LateBPhase4Res (p3 b).s22 :=
    fun b => lateChoiceB_phase4 (p3 b).hRun (p3 b).hPc (p3 b).hRx
  let cPostB : ∀ b : BitVec 8, DetChainProp (fun s => s.pc ≠ 0x400130#64) (p2.sPost b) (p4 b).s25 12 :=
    fun b => detChainProp_trans (p3 b).chain (p4 b).chain
  have hAAll : ∀ b : BitVec 8,
      ∃ sfA, Steps Program.pureMem s0A sfA ∧ sfA.status = .Exited 0#64 ∧ sfA.fs = s0A.fs ∧
        Observer.stdio.projectTrace sfA.trace =
          [.stdout 0x48#8, .stdout (((b.zeroExtend 64 &&& 1#64) + 0x30#64).setWidth 8)] :=
    fun b => earlyChoiceA_runs_for_byte hRunA0 hPcA0 hTrA0 hRxA0 hBufA0 hOpenA0 b
  let sfAFn : BitVec 8 → State := fun b => Classical.choose (hAAll b)
  have hAFnSpec : ∀ b : BitVec 8,
      Steps Program.pureMem s0A (sfAFn b) ∧ (sfAFn b).status = .Exited 0#64 ∧
      (sfAFn b).fs = s0A.fs ∧
      Observer.stdio.projectTrace (sfAFn b).trace =
        [.stdout 0x48#8, .stdout (((b.zeroExtend 64 &&& 1#64) + 0x30#64).setWidth 8)] :=
    fun b => Classical.choose_spec (hAAll b)
  have hRef := prophecy_elim_single_branch (obs := Observer.stdio)
    (s0A := s0A) (s0B := s0B) (sMid := p2.s12) (midPc := 0x400130#64)
    (sPost := p2.sPost) (sFin := fun b => (p4 b).s25)
    (codeB := fun _ => 0#64)
    (outA := fun b => ProcessOutcome.ofOsState 0#64 (sfAFn b).os)
    p2.hPc cPreB p2.hRun p2.hMidStep cPostB (fun b => (p4 b).hEx)
    (fun b => (hAFnSpec b).1)
    (fun b => terminated_of_exited (hAFnSpec b).2.1)
    (fun b => by
      rw [(hAFnSpec b).2.2.2, (p4 b).hTr, (p3 b).hTr, p2.hPostTr b, p1.hTr, hTrB0]
      simp only [List.nil_append, List.cons_append, Observer.stdio, Observer.projectTrace,
        StdioEvent.ofTraceEvent?, List.filterMap_cons, List.filterMap_nil])
    (fun b => by
      have hFsEq : (sfAFn b).os.fs = ((p4 b).s25).os.fs := by
        change (sfAFn b).fs = ((p4 b).s25).fs
        rw [(hAFnSpec b).2.2.1, (p4 b).hFs, (p3 b).hFs, p2.hPostFs b, p1.hFs, hFsA0, hFsB0]
        rfl
      simp only [Observer.stdio, ProcessOutcome.ofOsState, hFsEq])
  exact ⟨s0B, hLoadB, hRef.1, fun _ _ => ⟨hRef.2.1, hRef.2.2⟩⟩

/-! ## Pilot 4b: Relative Peak-Memory Scaling (`MemLimit.scaled 2 0`) + `MemCoupling` -/

/-- Reference binary `A`: grows `brk` from `0x411000` to `0x412000` (`+4096` bytes), writes `'M'`
    (`0x4d`) from `0x410000`, and exits with code `0`. -/
@[expose] public def memAWords : List (BitVec 32) :=
  [ wMovzX 0 0x41 1           -- 0:  x0 := 0x410000
  , wAddXImmShift12 0 0 2     -- 1:  x0 := 0x412000 (+4096 from pilotBrkStart)
  , wMovzX 8 214 0            -- 2:  x8 := SYS_BRK (214)
  , wSvc0                     -- 3:  SYS_BRK(0x412000)
  , wMovzX 4 0x41 1           -- 4:  x4 := 0x410000
  , wMovzX 0 0x4d 0           -- 5:  x0 := 0x4d ('M')
  , wStrb 0 4 0               -- 6:  [0x410000] := 0x4d
  , wMovzX 0 1 0              -- 7:  x0 := 1 (stdout)
  , wMovzX 1 0x41 1           -- 8:  x1 := 0x410000
  , wMovzX 2 1 0              -- 9:  x2 := 1
  , wMovzX 8 64 0             -- 10: x8 := SYS_WRITE (64)
  , wSvc0                     -- 11: SYS_WRITE(1, 0x410000, 1)
  , wMovzX 0 0 0              -- 12: x0 := 0
  , wMovzX 8 94 0             -- 13: x8 := SYS_EXIT_GROUP (94)
  , wSvc0 ]                   -- 14: SYS_EXIT_GROUP(0)

@[expose] public def memAElf : List (BitVec 8) := mkPilotElf memAWords

/-- Candidate binary `B`: grows `brk` from `0x411000` to `0x413000` (`+8192 = 2 * 4096` bytes),
    writes `'M'` (`0x4d`) from `0x410000`, and exits with code `0`. -/
@[expose] public def memBWords : List (BitVec 32) :=
  [ wMovzX 0 0x41 1           -- 0:  x0 := 0x410000
  , wAddXImmShift12 0 0 3     -- 1:  x0 := 0x413000 (+8192 from pilotBrkStart)
  , wMovzX 8 214 0            -- 2:  x8 := SYS_BRK (214)
  , wSvc0                     -- 3:  SYS_BRK(0x413000)
  , wMovzX 4 0x41 1           -- 4:  x4 := 0x410000
  , wMovzX 0 0x4d 0           -- 5:  x0 := 0x4d ('M')
  , wStrb 0 4 0               -- 6:  [0x410000] := 0x4d
  , wMovzX 0 1 0              -- 7:  x0 := 1 (stdout)
  , wMovzX 1 0x41 1           -- 8:  x1 := 0x410000
  , wMovzX 2 1 0              -- 9:  x2 := 1
  , wMovzX 8 64 0             -- 10: x8 := SYS_WRITE (64)
  , wSvc0                     -- 11: SYS_WRITE(1, 0x410000, 1)
  , wMovzX 0 0 0              -- 12: x0 := 0
  , wMovzX 8 94 0             -- 13: x8 := SYS_EXIT_GROUP (94)
  , wSvc0 ]                   -- 14: SYS_EXIT_GROUP(0)

@[expose] public def memBElf : List (BitVec 8) := mkPilotElf memBWords

private def memInstrs (imm12 : BitVec 12) : List (BitVec 64 × Instr) :=
  [ (0x400100#64, .moveWide .W64 .MOVZ Reg.x0 0x41#16 16)
  , (0x400104#64, .addSubImm .W64 .ADD Reg.x0 Reg.x0 imm12 true)
  , (0x400108#64, .moveWide .W64 .MOVZ Reg.x8 214#16 0)
  , (0x40010c#64, .system false 0#16)
  , (0x400110#64, .moveWide .W64 .MOVZ (Reg.gpr 4#5) 0x41#16 16)
  , (0x400114#64, .moveWide .W64 .MOVZ Reg.x0 0x4d#16 0)
  , (0x400118#64, .str .B8 Reg.x0 (.Offset (Reg.gpr 4#5) 0#64))
  , (0x40011c#64, .moveWide .W64 .MOVZ Reg.x0 1#16 0)
  , (0x400120#64, .moveWide .W64 .MOVZ Reg.x1 0x41#16 16)
  , (0x400124#64, .moveWide .W64 .MOVZ Reg.x2 1#16 0)
  , (0x400128#64, .moveWide .W64 .MOVZ Reg.x8 64#16 0)
  , (0x40012c#64, .system false 0#16)
  , (0x400130#64, .moveWide .W64 .MOVZ Reg.x0 0#16 0)
  , (0x400134#64, .moveWide .W64 .MOVZ Reg.x8 94#16 0)
  , (0x400138#64, .system false 0#16) ]

private theorem memA_spec_ok : pilotSpecOk memAElf (memInstrs 2#12) = true := by decide +kernel
private theorem memB_spec_ok : pilotSpecOk memBElf (memInstrs 3#12) = true := by decide +kernel

private def memAParsed : PilotParsed memAElf (memInstrs 2#12) := pilotParsedOfOk memA_spec_ok
private def memBParsed : PilotParsed memBElf (memInstrs 3#12) := pilotParsedOfOk memB_spec_ok

/-! ### Phase Lemmas for `memA` & `memB` -/

private structure MemBrkOkRes (img : ElfImage) (s0 : State) (delta : Nat) : Type where
  s4    : State
  chain : DetChain s0 s4 4
  hRun  : s4.status = .Running
  hPc   : s4.pc = 0x400110#64
  hRx   : PilotRxLoaded img s4.mem
  hBuf  : PilotBufReady s4.mem
  hPhys : s4.physMemAvail = s0.physMemAvail - delta
  hTr   : s4.trace = s0.trace
  hFs   : s4.fs = s0.fs

private structure MemBrkOomRes (s0 : State) : Type where
  s4    : State
  chain : DetChain s0 s4 4
  hOom  : s4.status = .OutOfMemory
  hTr   : s4.trace = s0.trace

private structure MemBrkSetupRes (s0 : State) (newBrk : BitVec 64) : Type where
  s3       : State
  chain3   : DetChain s0 s3 3
  hRun3    : s3.status = .Running
  hPc3     : s3.pc = 0x40010c#64
  hMem3    : s3.mem = s0.mem
  hOs3     : s3.os = s0.os
  hBrkIff  : ∀ sve s', Step Program.pureMem { s3 with sve := sve } s' ↔
    ∃ sve' : SveState, sve'.vlLen = sve.vlLen ∧
      s' = { wrapSvcState s3 (applySyscallResult s3
        (if !decide (newBrk.toNat - s3.os.brk.toNat ≤ s3.os.physMemAvail) then
          AsmCore.SyscallResult.oom s3.mem s3.os
        else
          AsmCore.SyscallResult.retVal
            (s3.mem.mapZero s3.os.brk (newBrk.toNat - s3.os.brk.toNat))
            (((s3.os.setBrk newBrk).setPhysMemAvail
              (s3.os.physMemAvail - (newBrk.toNat - s3.os.brk.toNat))).setVmAccounting
              (s3.os.totalVm + (newBrk.toNat - s3.os.brk.toNat))
              (s3.os.dataVm + (newBrk.toNat - s3.os.brk.toNat)))
            newBrk)) with
        sve := sve' }

private def mem_brk_setup {e : List (BitVec 8)} {imm12 : BitVec 12}
    (P : PilotParsed e (memInstrs imm12)) {s0 : State}
    (shiftVal newBrk : BitVec 64)
    (hShift : (if true then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = shiftVal)
    (hAdd : (0x410000#64 : BitVec 64) + shiftVal = newBrk)
    (hGe : pilotBrkStart.toNat ≤ newBrk.toNat) (hPos : 0 < newBrk.toNat)
    (hAl : newBrk.toNat % PAGE_SIZE = 0) (hLt : pilotBrkStart.toNat < newBrk.toNat)
    (hVa : newBrk.toNat + BRK_GUARD_GAP ≤ USER_VA_LIMIT)
    (hStack : newBrk.toNat + BRK_GUARD_GAP ≤ STACK_BASE_MIN)
    (hRun0 : s0.status = .Running) (hPc0 : s0.pc = 0x400100#64)
    (hBrkStart0 : s0.brkStart = pilotBrkStart) (hBrk0 : s0.brk = pilotBrkStart)
    (hRx0 : PilotRxLoaded P.img s0.mem)
    (hUnmap0 : ∀ a : BitVec 64, pilotBrkStart.toNat ≤ a.toNat → a.toNat < STACK_BASE_MIN →
      s0.mem.perm a = none)
    (hRlim0 : s0.os.rlimits = {}) :
    MemBrkSetupRes s0 newBrk := by
  let s1 := (s0.writeReg64 Reg.x0 0x410000#64).advancePC
  have hU0 := by
    have hf := P.fetch hRx0 hPc0 0 rfl
    exact step_pure_mod_sve_of_indep hRun0 hf rfl
      (exec_movz_x_eq s0 Reg.x0 0x41#16 16 0x410000#64 (by decide +kernel))
  have hRun1 : s1.status = .Running := hRun0
  have hPc1 : s1.pc = 0x400104#64 := by dsimp only [s1]; rw [pc_writeReg64_adv, hPc0]; decide +kernel
  have hx0_1 : s1.readReg64 Reg.x0 = 0x410000#64 := readReg64_writeReg64_eq s0 (by decide) 0x410000#64
  let s2 := (s1.writeReg64 Reg.x0 newBrk).advancePC
  have hU1 := by
    have hf := P.fetch (s := s1) hRx0 hPc1 1 rfl
    exact step_pure_mod_sve_of_indep hRun1 hf rfl (by
      rw [exec_add_imm_x_eq s1 Reg.x0 Reg.x0 imm12 true shiftVal hShift, hx0_1, hAdd])
  have hRun2 : s2.status = .Running := hRun1
  have hPc2 : s2.pc = 0x400108#64 := by dsimp only [s2]; rw [pc_writeReg64_adv, hPc1]; decide +kernel
  have hx0_2 : s2.readReg64 Reg.x0 = newBrk := readReg64_writeReg64_eq s1 (by decide) newBrk
  let s3 := (s2.writeReg64 Reg.x8 SYS_BRK).advancePC
  have hU2 := by
    have hf := P.fetch (s := s2) hRx0 hPc2 2 rfl
    exact step_pure_mod_sve_of_indep hRun2 hf rfl
      (exec_movz_x_eq s2 Reg.x8 214#16 0 SYS_BRK (by decide +kernel))
  have hRun3 : s3.status = .Running := hRun2
  have hPc3 : s3.pc = 0x40010c#64 := by dsimp only [s3]; rw [pc_writeReg64_adv, hPc2]; decide +kernel
  have hx0_3 : s3.readReg64 Reg.x0 = newBrk := by
    dsimp only [s3]; rw [readReg64_writeReg64_ne s2 (by decide), hx0_2]
  have hx8_3 : s3.readReg64 Reg.x8 = SYS_BRK := readReg64_writeReg64_eq s2 (by decide) SYS_BRK
  have hMap : s3.mem.canMap s3.os.brk ((newBrk.toNat - s3.os.brk.toNat) + BRK_GUARD_GAP) = true := by
    apply canMap_of_all_none
    intro i hi
    have hBrkEq : s3.os.brk = pilotBrkStart := hBrk0
    rw [hBrkEq] at hi ⊢
    have hStack64 : STACK_BASE_MIN < 2 ^ 64 := by decide +kernel
    have hAddNat : (pilotBrkStart + BitVec.ofNat 64 i).toNat = pilotBrkStart.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    exact hUnmap0 _ (by omega) (by omega)
  exact
    { s3 := s3
      chain3 :=
        detChain_cons hRun0 hU0 <|
        detChain_cons hRun1 hU1 <|
        detChain_cons hRun2 hU2 <|
        detChain_nil s3
      hRun3 := hRun3
      hPc3 := hPc3
      hMem3 := rfl
      hOs3 := rfl
      hBrkIff := fun sve s' => by
        have hf := P.fetch (s := s3) hRx0 hPc3 3 rfl
        exact step_brk_grow_iff (s := { s3 with sve := sve }) hRun3 hf hx8_3 hx0_3
          (by change s0.brkStart.toNat ≤ _; rw [hBrkStart0]; exact hGe)
          hPos
          (by change s0.brk.toNat % PAGE_SIZE = 0; rw [hBrk0]; decide +kernel)
          hAl
          (by change s0.brk.toNat < _; rw [hBrk0]; exact hLt)
          hVa hMap hRlim0 }

private def mem_brk_succeed {img : ElfImage} {s0 : State} {newBrk : BitVec 64} {delta : Nat}
    (setup : MemBrkSetupRes s0 newBrk)
    (hBrk0 : s0.brk = pilotBrkStart)
    (hDelta : newBrk.toNat - pilotBrkStart.toNat = delta)
    (hEnd : pilotBrkStart.toNat + delta < 2 ^ 64)
    (hAvail : delta ≤ s0.physMemAvail)
    (hRx0 : PilotRxLoaded img s0.mem) (hBuf0 : PilotBufReady s0.mem) :
    MemBrkOkRes img s0 delta := by
  have hBrk3 : setup.s3.os.brk = pilotBrkStart := by rw [setup.hOs3]; exact hBrk0
  have hDelta3 : newBrk.toNat - setup.s3.os.brk.toNat = delta := by rw [hBrk3, hDelta]
  have hPhys3 : setup.s3.os.physMemAvail = s0.physMemAvail := by rw [setup.hOs3]; rfl
  have hDec : (!decide (newBrk.toNat - setup.s3.os.brk.toNat ≤ setup.s3.os.physMemAvail)) = false := by
    rw [hDelta3, hPhys3]; simp [hAvail]
  let s4 := wrapSvcState setup.s3 (applySyscallResult setup.s3
    (AsmCore.SyscallResult.retVal
      (setup.s3.mem.mapZero setup.s3.os.brk (newBrk.toNat - setup.s3.os.brk.toNat))
      (((setup.s3.os.setBrk newBrk).setPhysMemAvail
        (setup.s3.os.physMemAvail - (newBrk.toNat - setup.s3.os.brk.toNat))).setVmAccounting
        (setup.s3.os.totalVm + (newBrk.toNat - setup.s3.os.brk.toNat))
        (setup.s3.os.dataVm + (newBrk.toNat - setup.s3.os.brk.toNat)))
      newBrk))
  have hU3 := step_svc_mod_sve (s := setup.s3) (s1 := s4) (fun sve s' => by
    have h := setup.hBrkIff sve s'
    simp only [hDec, Bool.false_eq_true, ↓reduceIte] at h
    exact h)
  have hRx3 : PilotRxLoaded img setup.s3.mem := by rw [setup.hMem3]; exact hRx0
  have hBuf3 : PilotBufReady setup.s3.mem := by rw [setup.hMem3]; exact hBuf0
  exact
    { s4 := s4
      chain := detChain_trans setup.chain3 (detChain_cons setup.hRun3 hU3 (detChain_nil s4))
      hRun := setup.hRun3
      hPc := by dsimp only [s4]; rw [pc_wrapSvc_retVal, setup.hPc3]; decide +kernel
      hRx := by
        apply pilotRxLoaded_wrapSvc hRx3
        rw [hBrk3, hDelta]
        exact pilotRxLoaded_mapZero_of_ge hRx3 (by decide +kernel) hEnd
      hBuf := by
        apply pilotBufReady_wrapSvc hBuf3
        rw [hBrk3, hDelta]
        exact pilotBufReady_of_cells_eq hBuf3
          (mapZero_cells_of_lt (by decide +kernel) hEnd)
          (mapZero_cells_of_lt (by decide +kernel) hEnd)
      hPhys := by
        change setup.s3.os.physMemAvail - (newBrk.toNat - setup.s3.os.brk.toNat) = _
        rw [hPhys3, hDelta3]
      hTr := by change setup.s3.os.trace = s0.os.trace; rw [setup.hOs3]
      hFs := by change setup.s3.os.fs = s0.os.fs; rw [setup.hOs3] }

private def mem_brk_oom {s0 : State} {newBrk : BitVec 64} {delta : Nat}
    (setup : MemBrkSetupRes s0 newBrk)
    (hBrk0 : s0.brk = pilotBrkStart)
    (hDelta : newBrk.toNat - pilotBrkStart.toNat = delta)
    (hLt : ¬ delta ≤ s0.physMemAvail) :
    MemBrkOomRes s0 := by
  have hBrk3 : setup.s3.os.brk = pilotBrkStart := by rw [setup.hOs3]; exact hBrk0
  have hDelta3 : newBrk.toNat - setup.s3.os.brk.toNat = delta := by rw [hBrk3, hDelta]
  have hPhys3 : setup.s3.os.physMemAvail = s0.physMemAvail := by rw [setup.hOs3]; rfl
  have hDec : (!decide (newBrk.toNat - setup.s3.os.brk.toNat ≤ setup.s3.os.physMemAvail)) = true := by
    rw [hDelta3, hPhys3]; simp [hLt]
  let s4 := wrapSvcState setup.s3 (applySyscallResult setup.s3
    (AsmCore.SyscallResult.oom setup.s3.mem setup.s3.os))
  have hU3 := step_svc_mod_sve (s := setup.s3) (s1 := s4) (fun sve s' => by
    have h := setup.hBrkIff sve s'
    simp only [hDec, ↓reduceIte] at h
    exact h)
  exact
    { s4 := s4
      chain := detChain_trans setup.chain3 (detChain_cons setup.hRun3 hU3 (detChain_nil s4))
      hOom := rfl
      hTr := by change setup.s3.os.trace = s0.os.trace; rw [setup.hOs3] }

private structure MemWriteRes (img : ElfImage) (s4 : State) : Type where
  s12   : State
  chain : DetChain s4 s12 8
  hRun  : s12.status = .Running
  hPc   : s12.pc = 0x400130#64
  hRx   : PilotRxLoaded img s12.mem
  hTr   : s12.trace = s4.trace ++ [.writeByte .stdout 0x4d#8]
  hFs   : s12.fs = s4.fs

private def mem_write_phase {e : List (BitVec 8)} {imm12 : BitVec 12}
    (P : PilotParsed e (memInstrs imm12)) {s4 : State}
    (hRun4 : s4.status = .Running) (hPc4 : s4.pc = 0x400110#64)
    (hRx4 : PilotRxLoaded P.img s4.mem) (hBuf4 : PilotBufReady s4.mem)
    (hOpen4 : StdoutOpen s4.os.fs) :
    MemWriteRes P.img s4 := by
  let s5 := (s4.writeReg64 (Reg.gpr 4#5) 0x410000#64).advancePC
  have hU4 := by
    have hf := P.fetch hRx4 hPc4 4 rfl
    exact step_pure_mod_sve_of_indep hRun4 hf rfl
      (exec_movz_x_eq s4 (Reg.gpr 4#5) 0x41#16 16 0x410000#64 (by decide +kernel))
  have hRun5 : s5.status = .Running := hRun4
  have hPc5 : s5.pc = 0x400114#64 := by dsimp only [s5]; rw [pc_writeReg64_adv, hPc4]; decide +kernel
  have hx4_5 : s5.readReg64 (Reg.gpr 4#5) = 0x410000#64 :=
    readReg64_writeReg64_eq s4 (by decide) 0x410000#64
  let s6 := (s5.writeReg64 Reg.x0 0x4d#64).advancePC
  have hU5 := by
    have hf := P.fetch (s := s5) hRx4 hPc5 5 rfl
    exact step_pure_mod_sve_of_indep hRun5 hf rfl
      (exec_movz_x_eq s5 Reg.x0 0x4d#16 0 0x4d#64 (by decide +kernel))
  have hRun6 : s6.status = .Running := hRun5
  have hPc6 : s6.pc = 0x400118#64 := by dsimp only [s6]; rw [pc_writeReg64_adv, hPc5]; decide +kernel
  have hx4_6 : s6.readReg64 (Reg.gpr 4#5) = 0x410000#64 := by
    dsimp only [s6]; rw [readReg64_writeReg64_ne s5 (by decide), hx4_5]
  have hx0_6 : s6.readReg64 Reg.x0 = 0x4d#64 := readReg64_writeReg64_eq s5 (by decide) 0x4d#64
  let s7 := (s6.setMem (s6.mem.write8 pilotBufAddr 0x4d#8)).advancePC
  have hU6 := by
    have hf := P.fetch (s := s6) hRx4 hPc6 6 rfl
    have hAddr : s6.readReg64 (Reg.gpr 4#5) + 0#64 = pilotBufAddr := by rw [hx4_6]; decide +kernel
    have hWr : s6.mem.canWrite (s6.readReg64 (Reg.gpr 4#5) + 0#64) 1 = true := by
      rw [hAddr]; exact pilotBufReady_canWrite1 hBuf4
    exact step_pure_mod_sve_of_indep (s1 := s7) hRun6 hf rfl (by
      rw [exec_strb_imm s6 Reg.x0 (Reg.gpr 4#5) 0#64 (by decide) hWr, hAddr, hx0_6]; rfl)
  have hRun7 : s7.status = .Running := hRun6
  have hPc7 : s7.pc = 0x40011c#64 := by dsimp only [s7]; rw [pc_setMem_adv, hPc6]; decide +kernel
  have hRx7 : PilotRxLoaded P.img s7.mem := pilotRxLoaded_write8_of_ge hRx4 (by decide +kernel) 0x4d#8
  have hBuf7 : PilotBufReady s7.mem := pilotBufReady_write8 hBuf4 0x4d#8
  have hByteM7 : s7.mem.read8 pilotBufAddr = 0x4d#8 := read8_write8_eq s6.mem pilotBufAddr 0x4d#8
  let s8 := (s7.writeReg64 Reg.x0 1#64).advancePC
  have hU7 := by
    have hf := P.fetch hRx7 hPc7 7 rfl
    exact step_pure_mod_sve_of_indep hRun7 hf rfl
      (exec_movz_x_eq s7 Reg.x0 1#16 0 1#64 (by decide +kernel))
  have hRun8 : s8.status = .Running := hRun7
  have hPc8 : s8.pc = 0x400120#64 := by dsimp only [s8]; rw [pc_writeReg64_adv, hPc7]; decide +kernel
  have hx0_8 : s8.readReg64 Reg.x0 = 1#64 := readReg64_writeReg64_eq s7 (by decide) 1#64
  let s9 := (s8.writeReg64 Reg.x1 pilotBufAddr).advancePC
  have hU8 := by
    have hf := P.fetch (s := s8) hRx7 hPc8 8 rfl
    exact step_pure_mod_sve_of_indep hRun8 hf rfl
      (exec_movz_x_eq s8 Reg.x1 0x41#16 16 pilotBufAddr (by decide +kernel))
  have hRun9 : s9.status = .Running := hRun8
  have hPc9 : s9.pc = 0x400124#64 := by dsimp only [s9]; rw [pc_writeReg64_adv, hPc8]; decide +kernel
  have hx0_9 : s9.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s9]; rw [readReg64_writeReg64_ne s8 (by decide), hx0_8]
  have hx1_9 : s9.readReg64 Reg.x1 = pilotBufAddr := readReg64_writeReg64_eq s8 (by decide) pilotBufAddr
  let s10 := (s9.writeReg64 Reg.x2 1#64).advancePC
  have hU9 := by
    have hf := P.fetch (s := s9) hRx7 hPc9 9 rfl
    exact step_pure_mod_sve_of_indep hRun9 hf rfl
      (exec_movz_x_eq s9 Reg.x2 1#16 0 1#64 (by decide +kernel))
  have hRun10 : s10.status = .Running := hRun9
  have hPc10 : s10.pc = 0x400128#64 := by dsimp only [s10]; rw [pc_writeReg64_adv, hPc9]; decide +kernel
  have hx0_10 : s10.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s10]; rw [readReg64_writeReg64_ne s9 (by decide), hx0_9]
  have hx1_10 : s10.readReg64 Reg.x1 = pilotBufAddr := by
    dsimp only [s10]; rw [readReg64_writeReg64_ne s9 (by decide), hx1_9]
  have hx2_10 : s10.readReg64 Reg.x2 = 1#64 := readReg64_writeReg64_eq s9 (by decide) 1#64
  let s11 := (s10.writeReg64 Reg.x8 SYS_WRITE).advancePC
  have hU10 := by
    have hf := P.fetch (s := s10) hRx7 hPc10 10 rfl
    exact step_pure_mod_sve_of_indep hRun10 hf rfl
      (exec_movz_x_eq s10 Reg.x8 64#16 0 SYS_WRITE (by decide +kernel))
  have hRun11 : s11.status = .Running := hRun10
  have hPc11 : s11.pc = 0x40012c#64 := by dsimp only [s11]; rw [pc_writeReg64_adv, hPc10]; decide +kernel
  have hx0_11 : s11.readReg64 Reg.x0 = 1#64 := by
    dsimp only [s11]; rw [readReg64_writeReg64_ne s10 (by decide), hx0_10]
  have hx1_11 : s11.readReg64 Reg.x1 = pilotBufAddr := by
    dsimp only [s11]; rw [readReg64_writeReg64_ne s10 (by decide), hx1_10]
  have hx2_11 : s11.readReg64 Reg.x2 = 1#64 := by
    dsimp only [s11]; rw [readReg64_writeReg64_ne s10 (by decide), hx2_10]
  have hx8_11 : s11.readReg64 Reg.x8 = SYS_WRITE := readReg64_writeReg64_eq s10 (by decide) SYS_WRITE
  let s12 := wrapSvcState s11 (applySyscallResult s11
    (AsmCore.SyscallResult.retVal s11.mem
      (s11.os.appendTrace (TraceEvent.ofBytes .stdout (s11.mem.readBytes pilotBufAddr 1)))
      (BitVec.ofNat 64 1)))
  have hU11 := by
    have hf := P.fetch (s := s11) hRx7 hPc11 11 rfl
    exact step_svc_mod_sve (s := s11) (s1 := s12) (fun sve s' =>
      step_write_stdout_iff (s := { s11 with sve := sve }) hRun11 hf hx8_11 hx0_11 hx1_11 hx2_11
        (by omega) (by decide +kernel) (by decide +kernel) (pilotBufReady_canRead1 hBuf7) hOpen4)
  exact
    { s12 := s12
      chain :=
        detChain_cons hRun4 hU4 <|
        detChain_cons hRun5 hU5 <|
        detChain_cons hRun6 hU6 <|
        detChain_cons hRun7 hU7 <|
        detChain_cons hRun8 hU8 <|
        detChain_cons hRun9 hU9 <|
        detChain_cons hRun10 hU10 <|
        detChain_cons hRun11 hU11 <|
        detChain_nil s12
      hRun := hRun11
      hPc := by dsimp only [s12]; rw [pc_wrapSvc_retVal, hPc11]; decide +kernel
      hRx := pilotRxLoaded_wrapSvc hRx7 hRx7
      hTr := by
        change s4.trace ++ TraceEvent.ofBytes .stdout [s7.mem.read8 pilotBufAddr] = _
        rw [hByteM7]; simp only [TraceEvent.ofBytes, List.map_cons, List.map_nil]
      hFs := rfl }

private structure MemExitRes (s12 : State) : Type where
  s15   : State
  chain : DetChain s12 s15 3
  hEx   : s15.status = .Exited 0#64
  hTr   : s15.trace = s12.trace
  hFs   : s15.fs = s12.fs

private def mem_exit_phase {e : List (BitVec 8)} {imm12 : BitVec 12}
    (P : PilotParsed e (memInstrs imm12)) {s12 : State}
    (hRun12 : s12.status = .Running) (hPc12 : s12.pc = 0x400130#64)
    (hRx12 : PilotRxLoaded P.img s12.mem) :
    MemExitRes s12 := by
  let s13 := (s12.writeReg64 Reg.x0 0#64).advancePC
  have hU12 := by
    have hf := P.fetch hRx12 hPc12 12 rfl
    exact step_pure_mod_sve_of_indep hRun12 hf rfl
      (exec_movz_x_eq s12 Reg.x0 0#16 0 0#64 (by decide +kernel))
  have hRun13 : s13.status = .Running := hRun12
  have hPc13 : s13.pc = 0x400134#64 := by dsimp only [s13]; rw [pc_writeReg64_adv, hPc12]; decide +kernel
  have hx0_13 : s13.readReg64 Reg.x0 = 0#64 := readReg64_writeReg64_eq s12 (by decide) 0#64
  let s14 := (s13.writeReg64 Reg.x8 SYS_EXIT_GROUP).advancePC
  have hU13 := by
    have hf := P.fetch (s := s13) hRx12 hPc13 13 rfl
    exact step_pure_mod_sve_of_indep hRun13 hf rfl
      (exec_movz_x_eq s13 Reg.x8 94#16 0 SYS_EXIT_GROUP (by decide +kernel))
  have hRun14 : s14.status = .Running := hRun13
  have hPc14 : s14.pc = 0x400138#64 := by dsimp only [s14]; rw [pc_writeReg64_adv, hPc13]; decide +kernel
  have hx0_14 : s14.readReg64 Reg.x0 = 0#64 := by
    dsimp only [s14]; rw [readReg64_writeReg64_ne s13 (by decide), hx0_13]
  have hx8_14 : s14.readReg64 Reg.x8 = SYS_EXIT_GROUP :=
    readReg64_writeReg64_eq s13 (by decide) SYS_EXIT_GROUP
  let s15 := wrapSvcState s14 (applySyscallResult s14
    (AsmCore.SyscallResult.halt s14.mem s14.os (.Exited (s14.readReg64 Reg.x0 &&& 0xff#64))))
  have hU14 := by
    have hf := P.fetch (s := s14) hRx12 hPc14 14 rfl
    exact step_svc_mod_sve (s := s14) (s1 := s15) (fun sve s' =>
      step_exitGroup_iff (s := { s14 with sve := sve }) hRun14 hf hx8_14)
  exact
    { s15 := s15
      chain :=
        detChain_cons hRun12 hU12 <|
        detChain_cons hRun13 hU13 <|
        detChain_cons hRun14 hU14 <|
        detChain_nil s15
      hEx := by change ExecStatus.Exited (s14.readReg64 Reg.x0 &&& 0xff#64) = .Exited 0#64; rw [hx0_14]; rfl
      hTr := rfl
      hFs := rfl }

/-- Construct the ghost `peakA = 4096` `MemCoupling ⟨2, 0⟩ mA0` witness after both `SYS_BRK` calls
    succeed (`4096 ≤ mA0`, `usedA = 4096`, `usedB = 8192 ≤ 2 * peakA + 0`). -/
private def mkMemCouplingBrk {mA0 : Nat} {s0A s0B sA4 sB4 : State}
    (hMem : 4096 ≤ mA0)
    (hPhysA0 : s0A.physMemAvail = mA0)
    (hPhysB0 : s0B.physMemAvail = 2 * mA0 + 0)
    (hPhysA4 : sA4.physMemAvail = mA0 - 4096)
    (hPhysB4 : sB4.physMemAvail = (2 * mA0 + 0) - 8192) :
    MemCoupling ⟨2, 0⟩ mA0 sA4 sB4 :=
  (MemCoupling.init ⟨2, 0⟩ mA0 hPhysA0 hPhysB0).raisePeak 4096 (Nat.zero_le _) hMem
    |>.stepA
    |>.stepB (by
      change (2 * mA0 + 0) - sB4.physMemAvail ≤ 2 * max 4096 (mA0 - sA4.physMemAvail) + 0
      rw [hPhysA4, hPhysB4]
      omega)

/-- **Pilot 4b (Relative Peak-Memory Scaling `MemLimit.scaled 2 0` + Ghost `peakA` `MemCoupling`)**:
    `memBElf` (growing `brk` by `8192 = 2 * 4096` bytes) refines `memAElf` (growing `brk` by
    `4096` bytes) under `MemLimit.scaled 2 0`. -/
public theorem pilot4b_relative_mem_refines :
    ElfInteractiveRefines memBElf memAElf ProcessInputs.Valid Observer.stdio
      (MemLimit.scaled 2 0) := by
  refine elfInteractiveRefines_of_hybridSim traceMonotone_pureMem
    memAParsed.img memBParsed.img memAParsed.hParse memBParsed.hParse ?_
  intro inputs hValid
  let mA0 : Nat := inputs.init.physMemAvail
  obtain ⟨s0A, hLoadA, hRunA0, hPcA0, hBrkStartA0, hBrkA0, hPhysA0, hFsA0, hTrA0, hCellsA0, hUnmapA0⟩ :=
    pilot_load_ok memAParsed.hWf memAParsed.hBrkLe hValid
  refine ⟨s0A, hLoadA, 2 * mA0 + 0,
    by change 2 * mA0 + 0 ≤ 2 * mA0 + 0; omega,
    fun mB hmB => ?_⟩
  have hValidB : (withPhysMem mB inputs).Valid := withPhysMem_valid hValid _
  obtain ⟨s0B, hLoadB, hRunB0, hPcB0, hBrkStartB0, hBrkB0, hPhysB0, hFsB0, hTrB0, hCellsB0, hUnmapB0⟩ :=
    pilot_load_ok memBParsed.hWf memBParsed.hBrkLe hValidB
  change s0B.physMemAvail = mB at hPhysB0
  rw [memAParsed.hEntry] at hPcA0
  rw [memAParsed.hBrk] at hBrkStartA0 hBrkA0 hUnmapA0
  rw [memBParsed.hEntry] at hPcB0
  rw [memBParsed.hBrk] at hBrkStartB0 hBrkB0 hUnmapB0
  have hRxA0 : PilotRxLoaded memAParsed.img s0A.mem := pilotRxLoaded_of_segments hCellsA0
  have hBufA0 : PilotBufReady s0A.mem := pilotBufReady_of_segments hCellsA0 memAParsed.hBufSnap
  have hRxB0 : PilotRxLoaded memBParsed.img s0B.mem := pilotRxLoaded_of_segments hCellsB0
  have hBufB0 : PilotBufReady s0B.mem := pilotBufReady_of_segments hCellsB0 memBParsed.hBufSnap
  have hRlimA0 : s0A.os.rlimits = {} := pilot_load_rlimits hValid hLoadA
  have hRlimB0 : s0B.os.rlimits = {} := pilot_load_rlimits hValidB hLoadB
  let setupA := mem_brk_setup memAParsed 0x2000#64 0x412000#64
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    hRunA0 hPcA0 hBrkStartA0 hBrkA0 hRxA0 hUnmapA0 hRlimA0
  let setupB := mem_brk_setup memBParsed 0x3000#64 0x413000#64
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    hRunB0 hPcB0 hBrkStartB0 hBrkB0 hRxB0 hUnmapB0 hRlimB0
  refine ⟨s0B, hLoadB, ?_⟩
  by_cases hMem : 4096 ≤ mA0
  · -- Case `4096 ≤ mA0`: both `SYS_BRK` calls succeed (`8192 ≤ 2 * mA0 + 0 ≤ mB`).
    have hAvailA : 4096 ≤ s0A.physMemAvail := by rw [hPhysA0]; exact hMem
    have hAvailB : 8192 ≤ s0B.physMemAvail := by rw [hPhysB0]; omega
    let brkA := mem_brk_succeed setupA hBrkA0 (by decide +kernel) (by decide +kernel) hAvailA hRxA0 hBufA0
    let brkB := mem_brk_succeed setupB hBrkB0 (by decide +kernel) (by decide +kernel) hAvailB hRxB0 hBufB0
    -- Explicit ghost `peakA = 4096` memory-coupling witness (`usedB ≤ 2 * peakA + 0`)
    let mcBrk : MemCoupling ⟨2, 0⟩ mA0 brkA.s4 brkB.s4 :=
      { peakA := 4096
        usedA_le := by rw [brkA.hPhys, hPhysA0]; omega
        peakA_le := hMem
        usedB_le := by
          change (2 * mA0 + 0) - brkB.s4.physMemAvail ≤ 2 * 4096 + 0
          rw [brkB.hPhys, hPhysB0]; omega }
    have hUsedB : (2 * mA0 + 0) - brkB.s4.physMemAvail ≤ 2 * mA0 + 0 := mcBrk.usedB_le_budget
    let wrA := mem_write_phase memAParsed brkA.hRun brkA.hPc brkA.hRx brkA.hBuf
      (by change StdoutOpen brkA.s4.fs; rw [brkA.hFs, hFsA0]; exact stdoutOpen_initFsState _)
    let exA := mem_exit_phase memAParsed wrA.hRun wrA.hPc wrA.hRx
    let wrB := mem_write_phase memBParsed brkB.hRun brkB.hPc brkB.hRx brkB.hBuf
      (by change StdoutOpen brkB.s4.fs; rw [brkB.hFs, hFsB0]; exact stdoutOpen_initFsState _)
    let exB := mem_exit_phase memBParsed wrB.hRun wrB.hPc wrB.hRx
    let cFullA : DetChain s0A exA.s15 15 :=
      detChain_trans brkA.chain (detChain_trans wrA.chain exA.chain)
    let cFullB : DetChain s0B exB.s15 15 :=
      detChain_trans brkB.chain (detChain_trans wrB.chain exB.chain)
    have hNoWrongB : ∀ tr, ¬ HasBehavior Observer.stdio s0B (.wrong tr) :=
      cFullB.noWrong (exited_no_step exB.hEx) (not_isWrongState_exited exB.hEx)
    refine ⟨hNoWrongB, fun _ _ => ?_⟩
    have hTrEq : Observer.stdio.projectTrace exA.s15.trace =
        Observer.stdio.projectTrace exB.s15.trace := by
      rw [exA.hTr, wrA.hTr, brkA.hTr, hTrA0, exB.hTr, wrB.hTr, brkB.hTr, hTrB0]
    have hFsEq : exA.s15.os.fs = exB.s15.os.fs := by
      have _ := hUsedB
      change exA.s15.fs = exB.s15.fs
      rw [exA.hFs, wrA.hFs, brkA.hFs, hFsA0, exB.hFs, wrB.hFs, brkB.hFs, hFsB0]
      rfl
    obtain ⟨I, hSim, hInit⟩ := DetChain.hybridSim_terminating (obs := Observer.stdio)
      cFullB (terminated_of_exited exB.hEx) cFullA.steps (terminated_of_exited exA.hEx)
      hTrEq (by simp only [Observer.stdio, ProcessOutcome.ofOsState, hFsEq])
    exact ⟨Nat, (· < ·), Nat.lt_wfRel.wf, I, 15, hSim, hInit⟩
  · -- Case `mA0 < 4096`: `A` hits clean `.OutOfMemory`; `B` either exits cleanly (`mB ≥ 8192`) or OOMs cleanly (`mB < 8192`).
    have hLtA : ¬ 4096 ≤ s0A.physMemAvail := by rw [hPhysA0]; exact hMem
    let oomA := mem_brk_oom setupA hBrkA0 (by decide +kernel) hLtA
    have hOomA : HasBehavior Observer.stdio s0A (.oom []) := by
      refine ⟨oomA.s4, oomA.chain.steps, oomA.hOom, ?_⟩
      rw [oomA.hTr, hTrA0]; rfl
    by_cases hMemB : 8192 ≤ mB
    · have hAvailB : 8192 ≤ s0B.physMemAvail := by rw [hPhysB0]; exact hMemB
      let brkB := mem_brk_succeed setupB hBrkB0 (by decide +kernel) (by decide +kernel) hAvailB hRxB0 hBufB0
      let wrB := mem_write_phase memBParsed brkB.hRun brkB.hPc brkB.hRx brkB.hBuf
        (by change StdoutOpen brkB.s4.fs; rw [brkB.hFs, hFsB0]; exact stdoutOpen_initFsState _)
      let exB := mem_exit_phase memBParsed wrB.hRun wrB.hPc wrB.hRx
      let cFullB : DetChain s0B exB.s15 15 :=
        detChain_trans brkB.chain (detChain_trans wrB.chain exB.chain)
      have hNoWrongB : ∀ tr, ¬ HasBehavior Observer.stdio s0B (.wrong tr) :=
        cFullB.noWrong (exited_no_step exB.hEx) (not_isWrongState_exited exB.hEx)
      exact ⟨hNoWrongB, fun _ hNoOomA => absurd hOomA (hNoOomA [])⟩
    · have hLtB : ¬ 8192 ≤ s0B.physMemAvail := by rw [hPhysB0]; exact hMemB
      let oomB := mem_brk_oom setupB hBrkB0 (by decide +kernel) hLtB
      have hNoWrongB : ∀ tr, ¬ HasBehavior Observer.stdio s0B (.wrong tr) :=
        oomB.chain.noWrong (oom_no_step oomB.hOom) (not_isWrongState_oom oomB.hOom)
      exact ⟨hNoWrongB, fun _ hNoOomA => absurd hOomA (hNoOomA [])⟩

/-- **Pilot 4b (`MemLimit.noLimit` weakening)**: automatic corollary of
    `pilot4b_relative_mem_refines` via `elfInteractiveRefines_to_noLimit`. -/
public theorem pilot4b_relative_mem_noLimit :
    ElfInteractiveRefines memBElf memAElf ProcessInputs.Valid Observer.stdio :=
  elfInteractiveRefines_to_noLimit pilot4b_relative_mem_refines

end Equivalence.Testing.HybridProphecyMemPilot
