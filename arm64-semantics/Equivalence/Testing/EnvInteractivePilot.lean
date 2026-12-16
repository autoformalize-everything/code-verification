/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Refinement
public import Equivalence.Proofs.EnvHybridSim
public import Equivalence.Proofs.UnaryInRel
public import Equivalence.Testing.PilotElfKit
public import Equivalence.Testing.HybridNondetPilot

/-!
# `Equivalence.Testing.EnvInteractivePilot`: Validation Pilots for Chunked `stdin` & Adaptive `EnvStrategy`

- **Layer / Role**: `Equivalence` validation testing (`Role::Test`, `0` TCB).
- **Purpose**: End-to-end validation of the closed-loop interactive refinement stack on real static
  AArch64 `ET_EXEC` ELF64 binaries under `Program.pureMem`:
  1. **Pilot 1 (`pilot_chunked_refines`)**: Interactive chunked `stdin` (`[[b0], [b1]]`) under
     byte-level `StepObserver.channels` (`stdinByte` / `stdoutByte` interleaving) comparing a
     1-byte reader against a 2-byte reader via `ElfChunkedRefines` and
     `elfChunkedRefines_of_envHybridSim`.
  2. **Pilot 2 (`pilot_adaptive_env_refines`, `pilot_adaptive_wrong_order_fails`)**: Adaptive
     request-response `EnvStrategy` (`xorReplyStrategy`) that reacts to `stdoutByte q` by feeding
     `q ^^^ 0x55#8` on the next drained `read(0)`, proving stuttering refinement (`ElfEnvRefines`)
     and a negative witness showing a binary that reads before writing fails refinement.
  3. **Pilot 3 (`pilot_conservation_law`)**: Exact conservation law transferring open-loop
     `ElfInteractiveRefines` (`HybridNondetPilot.pilot1_nondet_refines_noLimit`) into closed-loop
     `ElfEnvRefines` under `EnvStrategy.none`.
-/

set_option autoImplicit false

namespace Equivalence.Testing.EnvInteractivePilot

open Arm64 Arm64.Process AsmCore Equivalence Equivalence.Proofs
open Equivalence.Testing

/-! ## 1. Deterministic Closed-Loop Chain (`EnvDetChain`) & `SYS_READ` Stepping -/

/-- Single-step deterministic-modulo-SVE transition under `EnvStep obs strat`. -/
public def EnvStepMod {Env Ev Out : Type}
    (obs : StepObserver Ev Out) (strat : EnvStrategy Env Ev)
    (c0 c1 : EnvConfig Env Ev) : Prop :=
  (∀ sve : SveState,
    EnvStep obs strat { c0 with state := { c0.state with sve := sve } }
      { c1 with state := { c1.state with sve := sve } }) ∧
  (∀ (sve : SveState) (c' : EnvConfig Env Ev),
    EnvStep obs strat { c0 with state := { c0.state with sve := sve } } c' →
      ∃ sve' : SveState, c' = { c1 with state := { c1.state with sve := sve' } })

/-- Exact deterministic-modulo-SVE closed-loop execution chain of length `n` from `c0` to `cf` under
    `EnvStep obs strat`. -/
public def EnvDetChain {Env Ev Out : Type}
    (obs : StepObserver Ev Out) (strat : EnvStrategy Env Ev)
    (c0 cf : EnvConfig Env Ev) (n : Nat) : Prop :=
  ∃ cfg : Nat → EnvConfig Env Ev,
    cfg 0 = c0 ∧
    cfg n = cf ∧
    ∀ i, i < n → EnvStepMod obs strat (cfg i) (cfg (i + 1))

public theorem envDetChain_nil {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    (c : EnvConfig Env Ev) : EnvDetChain obs strat c c 0 :=
  ⟨fun _ => c, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

public theorem envDetChain_cons {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c0 c1 cf : EnvConfig Env Ev} {n : Nat}
    (h : EnvStepMod obs strat c0 c1)
    (rest : EnvDetChain obs strat c1 cf n) :
    EnvDetChain obs strat c0 cf (n + 1) := by
  obtain ⟨rcfg, rh0, rhEnd, rhStep⟩ := rest
  refine ⟨fun i => match i with | 0 => c0 | j + 1 => rcfg j, rfl, rhEnd, fun i hi => ?_⟩
  cases i with
  | zero =>
    change EnvStepMod obs strat c0 (rcfg 0)
    rw [rh0]
    exact h
  | succ j => exact rhStep j (Nat.lt_of_succ_lt_succ hi)

private theorem envStep_running {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c c' : EnvConfig Env Ev}
    (h : EnvStep obs strat c c') :
    c.state.status = .Running := by
  cases h with
  | feed _ _ hs => cases hs <;> assumption
  | plain _ hs => cases hs <;> assumption

private theorem envDetChain_steps_from {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {cfg : Nat → EnvConfig Env Ev} {cf : EnvConfig Env Ev} {n : Nat}
    (hEnd : cfg n = cf)
    (hStep : ∀ i, i < n →
      (∀ sve : SveState,
        EnvStep obs strat { cfg i with state := { (cfg i).state with sve := sve } }
          { cfg (i + 1) with state := { (cfg (i + 1)).state with sve := sve } }) ∧
      (∀ (sve : SveState) (c' : EnvConfig Env Ev),
        EnvStep obs strat { cfg i with state := { (cfg i).state with sve := sve } } c' →
          ∃ sve' : SveState, c' = { cfg (i + 1) with state := { (cfg (i + 1)).state with sve := sve' } })) :
    ∀ k, k ≤ n → ∀ sve : SveState,
      EnvSteps obs strat { cfg k with state := { (cfg k).state with sve := sve } }
        { cf with state := { cf.state with sve := sve } } := by
  intro k hk sve
  induction hd : n - k generalizing k with
  | zero =>
    have heq : k = n := by omega
    subst heq; rw [hEnd]; exact .refl _
  | succ d ih =>
    have hlt : k < n := by omega
    exact .step ((hStep k hlt).1 sve) (ih (k + 1) (by omega) (by omega))

public theorem EnvDetChain.envSteps {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c0 cf : EnvConfig Env Ev} {n : Nat}
    (c : EnvDetChain obs strat c0 cf n) :
    EnvSteps obs strat c0 { cf with state := { cf.state with sve := c0.state.sve } } := by
  obtain ⟨cfg, h0, hEnd, hStep⟩ := c
  have h := envDetChain_steps_from hEnd hStep 0 (Nat.zero_le n) c0.state.sve
  rw [h0] at h
  exact h

private theorem envStep_exited_false {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c c' : EnvConfig Env Ev} {code : BitVec 64}
    (h : c.state.status = .Exited code)
    (hs : EnvStep obs strat c c') : False := by
  have hR := envStep_running hs
  rw [h] at hR; cases hR

private theorem not_isEnvWrong_exited {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c : EnvConfig Env Ev} {code : BitVec 64}
    (h : c.state.status = .Exited code) :
    ¬ IsEnvWrongState obs strat c := by
  intro hw
  rcases hw with h1 | h1 | ⟨_, h1⟩ | ⟨h1, _⟩ <;> (rw [h] at h1; cases h1)

public theorem EnvDetChain.reachable_mem {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c0 cf : EnvConfig Env Ev} {n : Nat}
    (c : EnvDetChain obs strat c0 cf n)
    (hTerm : ∀ sve c', ¬ EnvStep obs strat { cf with state := { cf.state with sve := sve } } c')
    {c' : EnvConfig Env Ev} (hSt : EnvSteps obs strat c0 c') :
    ∃ cfg : Nat → EnvConfig Env Ev,
      cfg 0 = c0 ∧ cfg n = cf ∧
      (∀ i, i < n →
        (∀ sve : SveState,
          EnvStep obs strat { cfg i with state := { (cfg i).state with sve := sve } }
            { cfg (i + 1) with state := { (cfg (i + 1)).state with sve := sve } }) ∧
        (∀ (sve : SveState) (d' : EnvConfig Env Ev),
          EnvStep obs strat { cfg i with state := { (cfg i).state with sve := sve } } d' →
            ∃ sve' : SveState, d' = { cfg (i + 1) with state := { (cfg (i + 1)).state with sve := sve' } })) ∧
      ∃ k sve, k ≤ n ∧ c' = { cfg k with state := { (cfg k).state with sve := sve } } := by
  obtain ⟨cfg, h0, hEnd, hStep⟩ := c
  refine ⟨cfg, h0, hEnd, hStep, ?_⟩
  suffices hGen : ∀ a x, EnvSteps obs strat a x →
      ∀ k sve, k ≤ n → a = { cfg k with state := { (cfg k).state with sve := sve } } →
        ∃ j sve', j ≤ n ∧ x = { cfg j with state := { (cfg j).state with sve := sve' } } by
    exact hGen c0 c' hSt 0 c0.state.sve (Nat.zero_le n) (by rw [h0])
  intro a x hFrom
  induction hFrom with
  | refl u => intro k sve hk ha; exact ⟨k, sve, hk, ha⟩
  | @step u b d hub _ ih =>
    intro k sve hk hu
    subst hu
    by_cases hlt : k < n
    · obtain ⟨sve', hb⟩ := (hStep k hlt).2 sve b hub
      exact ih (k + 1) sve' (by omega) hb
    · have heq : k = n := by omega
      subst heq; rw [hEnd] at hub
      exact False.elim (hTerm sve b hub)

public theorem EnvDetChain.noWrong {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c0 cf : EnvConfig Env Ev} {n : Nat} {code : BitVec 64}
    (c : EnvDetChain obs strat c0 cf n)
    (hExit : cf.state.status = .Exited code) :
    ∀ tr, ¬ HasEnvBehavior obs strat c0 (.wrong tr) := by
  rintro tr ⟨x, hSt, hW, _⟩
  obtain ⟨cfg, _, hEnd, hStep, k, sve, hk, rfl⟩ :=
    c.reachable_mem (fun sve c' hs =>
      envStep_exited_false (c := { cf with state := { cf.state with sve := sve } }) hExit hs) hSt
  by_cases hlt : k < n
  · have hStK := (hStep k hlt).1 sve
    have hRun : ({ cfg k with state := { (cfg k).state with sve := sve } } : EnvConfig Env Ev).state.status = .Running :=
      envStep_running hStK
    rcases hW with h | h | ⟨_, h⟩ | ⟨_, hNo⟩
    · rw [hRun] at h; cases h
    · rw [hRun] at h; cases h
    · rw [hRun] at h; cases h
    · exact hNo ⟨_, hStK⟩
  · have heq : k = n := by omega
    subst heq; rw [hEnd] at hW
    exact not_isEnvWrong_exited (c := { cf with state := { cf.state with sve := sve } }) hExit hW

public theorem EnvDetChain.noOom {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c0 cf : EnvConfig Env Ev} {n : Nat} {code : BitVec 64}
    (c : EnvDetChain obs strat c0 cf n)
    (hExit : cf.state.status = .Exited code) :
    ∀ tr, ¬ HasEnvBehavior obs strat c0 (.oom tr) := by
  rintro tr ⟨x, hSt, hOom, _⟩
  obtain ⟨cfg, _, hEnd, hStep, k, sve, hk, rfl⟩ :=
    c.reachable_mem (fun sve c' hs =>
      envStep_exited_false (c := { cf with state := { cf.state with sve := sve } }) hExit hs) hSt
  by_cases hlt : k < n
  · have hRun : ({ cfg k with state := { (cfg k).state with sve := sve } } : EnvConfig Env Ev).state.status = .Running :=
      envStep_running ((hStep k hlt).1 sve)
    rw [hRun] at hOom; cases hOom
  · have heq : k = n := by omega
    subst heq; rw [hEnd] at hOom
    change cf.state.status = .OutOfMemory at hOom
    rw [hExit] at hOom; cases hOom

/-- Build an `IsEnvHybridSim` between two terminating `EnvDetChain`s with identical final `events`,
    exit code, and projected outcome. -/
public theorem EnvDetChain.sim_terminating {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c0A cfA c0B cfB : EnvConfig Env Ev} {nA nB : Nat}
    {code : BitVec 64}
    (cA : EnvDetChain obs strat c0A cfA nA)
    (cB : EnvDetChain obs strat c0B cfB nB)
    (hExitA : cfA.state.status = .Exited code)
    (hExitB : cfB.state.status = .Exited code)
    (hEv : cfA.events = cfB.events)
    (hOut : obs.outcome (ProcessOutcome.ofOsState code cfA.state.os) =
      obs.outcome (ProcessOutcome.ofOsState code cfB.state.os)) :
    ∃ (I : Nat → Bool → EnvConfig Env Ev → EnvConfig Env Ev → Prop),
      IsEnvHybridSim (· < ·) Nat.lt_wfRel.wf obs strat I ∧
      I nB false c0A c0B := by
  obtain ⟨cfgB, h0B, hEndB, hStepB⟩ := cB
  let I : Nat → Bool → EnvConfig Env Ev → EnvConfig Env Ev → Prop :=
    fun k sync sA sB =>
      sync = false ∧ sA = c0A ∧ k ≤ nB ∧
      ∃ sve : SveState, sB = { cfgB (nB - k) with state := { (cfgB (nB - k)).state with sve := sve } }
  refine ⟨I, ?_, rfl, rfl, Nat.le_refl nB, c0B.state.sve, by simp [h0B]⟩
  refine
    { noWrongB := ?_
      syncEq := ?_
      termMatch := ?_
      stepMatch := ?_ }
  · rintro k sync sA sB ⟨_, _, hk, sve, rfl⟩
    by_cases h0 : k = 0
    · subst h0; simp only [Nat.sub_zero, hEndB]
      exact Or.inr ⟨ProcessOutcome.ofOsState code cfB.state.os,
        terminated_of_exited (s := { cfB.state with sve := sve }) hExitB⟩
    · have hlt : nB - k < nB := by omega
      exact Or.inl (envStep_running ((hStepB (nB - k) hlt).1 sve))
  · rintro k sA sB ⟨hF, _⟩; cases hF
  · rintro k sync sA sB outB ⟨_, rfl, hk, sve, rfl⟩ hTermB
    by_cases h0 : k = 0
    · subst h0; simp only [Nat.sub_zero, hEndB] at hTermB ⊢
      have houtB : outB = ProcessOutcome.ofOsState code cfB.state.os := by
        rcases hTermB with ⟨c, hEx, rfl⟩ | ⟨_, hSig, _⟩
        · change cfB.state.status = _ at hEx
          rw [hExitB] at hEx; cases hEx; rfl
        · change cfB.state.status = _ at hSig
          rw [hExitB] at hSig; cases hSig
      subst houtB
      exact ⟨{ cfA with state := { cfA.state with sve := sA.state.sve } },
        ProcessOutcome.ofOsState code cfA.state.os, cA.envSteps,
        terminated_of_exited (s := { cfA.state with sve := sA.state.sve }) hExitA, hEv, hOut⟩
    · have hlt : nB - k < nB := by omega
      have hRun : ({ cfgB (nB - k) with state := { (cfgB (nB - k)).state with sve := sve } } : EnvConfig Env Ev).state.status = .Running :=
        envStep_running ((hStepB (nB - k) hlt).1 sve)
      rcases hTermB with ⟨_, hEx, _⟩ | ⟨_, hSig, _⟩
      · change ({ cfgB (nB - k) with state := { (cfgB (nB - k)).state with sve := sve } } : EnvConfig Env Ev).state.status = _ at hEx
        rw [hRun] at hEx; cases hEx
      · change ({ cfgB (nB - k) with state := { (cfgB (nB - k)).state with sve := sve } } : EnvConfig Env Ev).state.status = _ at hSig
        rw [hRun] at hSig; cases hSig
  · rintro k sync sA sB ⟨_, rfl, hk, sve, rfl⟩ hRun
    by_cases h0 : k = 0
    · subst h0; simp only [Nat.sub_zero, hEndB] at hRun
      change cfB.state.status = .Running at hRun
      rw [hExitB] at hRun; cases hRun
    · have hlt : nB - k < nB := by omega
      obtain ⟨hSt, hDet⟩ := hStepB (nB - k) hlt
      refine ⟨⟨_, hSt sve⟩, fun sB' hSt' => ?_⟩
      obtain ⟨sve', hEq⟩ := hDet sve sB' hSt'
      subst hEq
      have hSub : nB - (k - 1) = nB - k + 1 := by omega
      exact Or.inr ⟨k - 1, by omega, rfl, rfl, by omega, sve', by rw [hSub]⟩

private theorem find_read :
    Syscall.standardTable.find? (·.1 == SYS_READ) = some (SYS_READ, SvcRel.ofFn Arm64.execRead) := rfl

private theorem step_pureMem_svc_iff {s s' : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16)) :
    Step Program.pureMem s s' ↔ evalSvcRel Program.pureMem.svc s s' := by
  constructor
  · intro hs
    cases hs with
    | exec _ hf hns => rw [hfetch] at hf; cases hf; exact absurd rfl hns
    | exec_svc _ _ hsvc => exact hsvc
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · intro hsvc
    exact .exec_svc hrun hfetch hsvc

/-- Exact `Step Program.pureMem` characterization for `SYS_READ` (`63`) on `fd = 0` (`stdin`). -/
public theorem step_read_stdin_iff {s s' : State} {buf : BitVec 64} {len : Nat} {desc : FdEntry}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hx8 : s.readReg64 Reg.x8 = SYS_READ)
    (hx0 : s.readReg64 Reg.x0 = 0#64)
    (hx1 : s.readReg64 Reg.x1 = buf)
    (hx2 : s.readReg64 Reg.x2 = BitVec.ofNat 64 len)
    (hlen : len ≤ MAX_RW_COUNT)
    (hva : buf.toNat + len ≤ USER_VA_LIMIT)
    (hfd : s.os.fs.fds 0#64 = some desc)
    (hkind : desc.kind = .stdio)
    (hacc : desc.accMode = .rdonly)
    (hpos : s.os.fs.stdinPos = desc.offset)
    (hne : (s.os.fs.stdin.drop desc.offset).isEmpty = false)
    (hwr : s.mem.canWrite buf ((s.os.fs.stdin.drop desc.offset).take len).length = true) :
    Step Program.pureMem s s' ↔
      let chunk := (s.os.fs.stdin.drop desc.offset).take len
      let newPos := desc.offset + chunk.length
      ∃ sve' : SveState, sve'.vlLen = s.sve.vlLen ∧
        s' = { wrapSvcState s
          (applySyscallResult s
            (AsmCore.SyscallResult.retVal
              (s.mem.writeBytes buf chunk)
              ((s.os.setFs ({ s.os.fs with stdinPos := newPos }.setFd 0#64 (some { desc with offset := newPos }))).appendTrace
                (TraceEvent.ofStdinBytes chunk))
              (BitVec.ofNat 64 chunk.length))) with
          sve := sve' } := by
  rw [step_pureMem_svc_iff hrun hfetch]
  unfold evalSvcRel Program.pureMem Program.pureWithSvc CpuProgram.ofSvc Syscall.standard Arm64.Syscall.dispatch
  dsimp only
  rw [hx8, find_read]
  have hlen64 : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold MAX_RW_COUNT at hlen; omega)
  have hmin : min len MAX_RW_COUNT = len := Nat.min_eq_left hlen
  have hLim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold USER_VA_LIMIT; omega)
  have hnotgt : ¬ (buf.toNat + len > USER_VA_LIMIT) := by omega
  have hslt : (BitVec.truncate 32 (0#64 : BitVec 64)).slt 0#32 = false := by decide
  have hfd0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) = 0#64 := by decide
  simp only [SvcRel.ofFn, Arm64.execRead, AsmCore.execRead, AsmCore.execReadCommon,
    hx0, hx1, hx2, hslt, hfd0, hfd, hkind, hacc, FdAccessMode.canRead,
    hlen64, hLim, hnotgt, decide_false, hmin, hpos, hne, hwr,
    Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun ⟨_, sve', h1, hvl, h2⟩ => ⟨sve', hvl, h1 ▸ h2⟩,
    fun ⟨sve', hvl, h⟩ => ⟨_, sve', rfl, hvl, h⟩⟩

public theorem step_read_stdin_eof_iff {s s' : State} {buf : BitVec 64} {len : Nat} {desc : FdEntry}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hx8 : s.readReg64 Reg.x8 = SYS_READ)
    (hx0 : s.readReg64 Reg.x0 = 0#64)
    (hx1 : s.readReg64 Reg.x1 = buf)
    (hx2 : s.readReg64 Reg.x2 = BitVec.ofNat 64 len)
    (hposLen : 0 < len)
    (hlen : len ≤ MAX_RW_COUNT)
    (hva : buf.toNat + len ≤ USER_VA_LIMIT)
    (hfd : s.os.fs.fds 0#64 = some desc)
    (hkind : desc.kind = .stdio)
    (hacc : desc.accMode = .rdonly)
    (hpos : s.os.fs.stdinPos = desc.offset)
    (hemp : (s.os.fs.stdin.drop desc.offset).isEmpty = true)
    (hq : s.os.fs.stdinQueue = [])
    (hwr : s.mem.canWrite buf 0 = true) :
    Step Program.pureMem s s' ↔
      ∃ sve' : SveState, sve'.vlLen = s.sve.vlLen ∧
        s' = { wrapSvcState s
          (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os 0#64)) with
          sve := sve' } := by
  rw [step_pureMem_svc_iff hrun hfetch]
  unfold evalSvcRel Program.pureMem Program.pureWithSvc CpuProgram.ofSvc Syscall.standard Arm64.Syscall.dispatch
  dsimp only
  rw [hx8, find_read]
  have hlen64 : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold MAX_RW_COUNT at hlen; omega)
  have hmin : min len MAX_RW_COUNT = len := Nat.min_eq_left hlen
  have hLim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold USER_VA_LIMIT; omega)
  have hnotgt : ¬ (buf.toNat + len > USER_VA_LIMIT) := by omega
  have hslt : (BitVec.truncate 32 (0#64 : BitVec 64)).slt 0#32 = false := by decide
  have hfd0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) = 0#64 := by decide
  have hgt0 : decide (len > 0) = true := decide_eq_true hposLen
  simp only [SvcRel.ofFn, Arm64.execRead, AsmCore.execRead, AsmCore.execReadCommon,
    hx0, hx1, hx2, hslt, hfd0, hfd, hkind, hacc, FdAccessMode.canRead,
    hlen64, hLim, hnotgt, decide_false, hmin, hpos, hemp, hgt0, hq, hwr,
    Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun ⟨_, sve', h1, hvl, h2⟩ => ⟨sve', hvl, h1 ▸ h2⟩,
    fun ⟨sve', hvl, h⟩ => ⟨_, sve', rfl, hvl, h⟩⟩

/-! ## 2. `EnvStep` Single-Step Helper Lemmas -/

private theorem wantsStdinChunk_with_sve (s : State) (sve : SveState) :
    wantsStdinChunk { s with sve := sve } = wantsStdinChunk s := rfl

private theorem feedStdin_with_sve (s : State) (chunk : List (BitVec 8)) (sve : SveState) :
    feedStdin { s with sve := sve } chunk = { feedStdin s chunk with sve := sve } := rfl

private theorem wrapSvcState_with_sve (s : State) (sve sve' : SveState) (res : AsmCore.SyscallResult) :
    ({ wrapSvcState { s with sve := sve } (applySyscallResult { s with sve := sve } res) with sve := sve' } : State) =
    { wrapSvcState s (applySyscallResult s res) with sve := sve' } := by
  cases res <;> rfl

private theorem envStep_plain_det {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {cfg : EnvConfig Env Ev} {s' : State}
    (hNoFeed : wantsStdinChunk cfg.state = false ∨ strat.nextChunk cfg.env = Option.none)
    (hEvSve : ∀ sve sve', obs.stepEvents { cfg.state with sve := sve } { s' with sve := sve' } =
      obs.stepEvents cfg.state s')
    (hStepMod : ∀ sve : SveState,
      Step Program.pureMem { cfg.state with sve := sve } { s' with sve := sve } ∧
      ∀ t, Step Program.pureMem { cfg.state with sve := sve } t →
        ∃ sve' : SveState, t = { s' with sve := sve' }) :
    EnvStepMod obs strat cfg
      { state  := s'
        env    := (obs.stepEvents cfg.state s').foldl strat.onEvent cfg.env
        events := cfg.events ++ obs.stepEvents cfg.state s' } := by
  refine ⟨fun sve => ?_, fun sve c' hc' => ?_⟩
  · have hNF : wantsStdinChunk { cfg.state with sve := sve } = false ∨ strat.nextChunk cfg.env = Option.none :=
      hNoFeed.imp (fun h => (wantsStdinChunk_with_sve _ _).trans h) id
    have h := EnvStep.plain (obs := obs) (strat := strat)
      (cfg := { cfg with state := { cfg.state with sve := sve } }) hNF (hStepMod sve).1
    simpa only [hEvSve sve sve] using h
  · cases hc' with
    | feed hW hC _ =>
      rw [wantsStdinChunk_with_sve] at hW
      rcases hNoFeed with hF | hN
      · rw [hW] at hF; cases hF
      · rw [hC] at hN; cases hN
    | plain _ hs =>
      obtain ⟨sve', hEq⟩ := (hStepMod sve).2 _ hs
      subst hEq
      exact ⟨sve', by simp only [hEvSve sve sve']⟩

private theorem envStep_feed_det {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {cfg : EnvConfig Env Ev} {chunk : List (BitVec 8)} {env1 : Env} {s' : State}
    (hWants : wantsStdinChunk cfg.state = true)
    (hChunk : strat.nextChunk cfg.env = some (chunk, env1))
    (hEvSve : ∀ sve sve',
      obs.stepEvents { feedStdin cfg.state chunk with sve := sve } { s' with sve := sve' } =
        obs.stepEvents (feedStdin cfg.state chunk) s')
    (hStepMod : ∀ sve : SveState,
      Step Program.pureMem { feedStdin cfg.state chunk with sve := sve } { s' with sve := sve } ∧
      ∀ t, Step Program.pureMem { feedStdin cfg.state chunk with sve := sve } t →
        ∃ sve' : SveState, t = { s' with sve := sve' }) :
    EnvStepMod obs strat cfg
      { state  := s'
        env    := (obs.stepEvents (feedStdin cfg.state chunk) s').foldl strat.onEvent env1
        events := cfg.events ++ obs.stepEvents (feedStdin cfg.state chunk) s' } := by
  refine ⟨fun sve => ?_, fun sve c' hc' => ?_⟩
  · have hW : wantsStdinChunk { cfg.state with sve := sve } = true :=
      (wantsStdinChunk_with_sve _ _).trans hWants
    have h := EnvStep.feed (obs := obs) (strat := strat)
      (cfg := { cfg with state := { cfg.state with sve := sve } }) hW hChunk
      (by rw [feedStdin_with_sve]; exact (hStepMod sve).1)
    simpa only [feedStdin_with_sve, hEvSve sve sve] using h
  · cases hc' with
    | feed _ hC hs =>
      rw [hChunk] at hC
      injection hC with hPair
      injection hPair with hc he
      subst hc; subst he
      rw [feedStdin_with_sve] at hs
      obtain ⟨sve', hEq⟩ := (hStepMod sve).2 _ hs
      subst hEq
      exact ⟨sve', by simp only [feedStdin_with_sve, hEvSve sve sve']⟩
    | plain hNF _ =>
      rcases hNF with hF | hN
      · rw [wantsStdinChunk_with_sve, hWants] at hF; cases hF
      · rw [hChunk] at hN; cases hN

private theorem step_pure_det_env {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {cfg : EnvConfig Env Ev} {inst : Instr}
    (hrun : cfg.state.status = .Running)
    (hfetch : Program.pureMem.fetchMem cfg.state.mem cfg.state.pc = some inst)
    (hSveIndep : IsSveIndepInst inst = true)
    (hEvSve : ∀ sve sve',
      obs.stepEvents { cfg.state with sve := sve } { execInstPure inst cfg.state with sve := sve' } =
        obs.stepEvents cfg.state (execInstPure inst cfg.state))
    (hEvNil : obs.stepEvents cfg.state (execInstPure inst cfg.state) = []) :
    EnvStepMod obs strat cfg
      { state := execInstPure inst cfg.state, env := cfg.env, events := cfg.events } := by
  have hns : inst ≠ .system false 0#16 := by intro h; subst h; cases hSveIndep
  have hfetchL : Program.linux.fetchMem cfg.state.mem cfg.state.pc = some inst := hfetch
  have hNF : wantsStdinChunk cfg.state = false :=
    wantsStdinChunk_false_of_non_svc (by rw [hfetchL]; intro h; injection h with hi; exact hns hi)
  have h := envStep_plain_det (obs := obs) (strat := strat) (cfg := cfg) (Or.inl hNF) hEvSve
    (step_pure_mod_sve_of_indep hrun hfetch hSveIndep rfl)
  simpa [hEvNil] using h

private theorem wantsStdinChunk_true_of_read {s : State} {desc : FdEntry} {buf : BitVec 64} {len : Nat}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hx8 : s.readReg64 Reg.x8 = SYS_READ)
    (hx0 : s.readReg64 Reg.x0 = 0#64)
    (hx1 : s.readReg64 Reg.x1 = buf)
    (hx2 : s.readReg64 Reg.x2 = BitVec.ofNat 64 len)
    (hpos : 0 < len) (hlen : len < 2 ^ 64)
    (hva : buf.toNat + len ≤ USER_VA_LIMIT)
    (hwr : s.mem.canWrite buf 1 = true)
    (hfd : s.os.fs.fds 0#64 = some desc)
    (hkind : desc.kind = .stdio)
    (hacc : desc.accMode = .rdonly)
    (hempty : (s.os.fs.stdin.drop desc.offset).isEmpty = true) :
    wantsStdinChunk s = true := by
  have hne0 : (BitVec.ofNat 64 len != 0#64) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h
    have ht : (BitVec.ofNat 64 len).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at ht
    omega
  have hlenNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hslt : (BitVec.truncate 32 (0#64 : BitVec 64)).slt 0#32 = false := by decide
  have hfd0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) = 0#64 := by decide
  have hrunB : (ExecStatus.Running != ExecStatus.Running) = false := rfl
  have hfetchB : (some (Instr.system false 0#16) != some (Instr.system false 0#16)) = false := rfl
  have hsysB : (SYS_READ == SYS_READ) = true := rfl
  have hkindEq : (FdKind.stdio == FdKind.stdio) = true := rfl
  have hfetchL : Program.linux.fetchMem s.mem s.pc = some (.system false 0#16) := hfetch
  unfold wantsStdinChunk
  simp only [hrun, hfetchL, hrunB, hfetchB, Bool.false_eq_true, ↓reduceIte,
    show s.readReg64 (.gpr 8#5) = SYS_READ from hx8,
    show s.readReg64 (.gpr 0#5) = 0#64 from hx0,
    show s.readReg64 (.gpr 1#5) = buf from hx1,
    show s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 len from hx2,
    hslt, hfd0, hfd, hkind, hkindEq, hacc, FdAccessMode.canRead, hempty,
    Bool.true_and, Bool.not_true, hsysB, hne0, hlenNat, hva, decide_true, hwr]

private theorem wantsStdinChunk_false_of_nonempty {s : State} {desc : FdEntry}
    (hx0 : s.readReg64 Reg.x0 = 0#64)
    (hfd : s.os.fs.fds 0#64 = some desc)
    (hnonempty : (s.os.fs.stdin.drop desc.offset).isEmpty = false) :
    wantsStdinChunk s = false := by
  have hfd0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) = 0#64 := by decide
  unfold wantsStdinChunk
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp only [show s.readReg64 (.gpr 0#5) = 0#64 from hx0, hfd0, hfd, hnonempty,
          Bool.and_false, Bool.not_false, ↓reduceIte]

private theorem wantsStdinChunk_false_of_nr_write {s : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_WRITE) :
    wantsStdinChunk s = false := by
  have h1 : (SYS_WRITE == SYS_READ) = false := by decide
  have h2 : (SYS_WRITE == SYS_READV) = false := by decide
  unfold wantsStdinChunk
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · split
          · rfl
          · simp [show s.readReg64 (.gpr 8#5) = SYS_WRITE from hx8, h1, h2]
        · rfl

private theorem wantsStdinChunk_false_of_nr_exit {s : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_EXIT_GROUP) :
    wantsStdinChunk s = false := by
  have h1 : (SYS_EXIT_GROUP == SYS_READ) = false := by decide
  have h2 : (SYS_EXIT_GROUP == SYS_READV) = false := by decide
  unfold wantsStdinChunk
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · split
          · rfl
          · simp [show s.readReg64 (.gpr 8#5) = SYS_EXIT_GROUP from hx8, h1, h2]
        · rfl

private theorem pilot_parse_ok {words : List (BitVec 32)}
    (h : (ElfImage.parse (mkPilotElf words)).isOk = true) :
    ElfImage.parse (mkPilotElf words) =
      .ok (match ElfImage.parse (mkPilotElf words) with | .ok img => img | .error _ => default) := by
  cases hE : ElfImage.parse (mkPilotElf words) with
  | error e => rw [hE] at h; cases h
  | ok img => rfl

private theorem pilotFetch {img : ElfImage} {m : Memory} {pc : BitVec 64} {inst : Instr}
    (hRx : PilotRxLoaded img m) (hLo : 0x400000 ≤ pc.toNat) (hHi : pc.toNat + 4 ≤ 0x401000)
    (hSnap : Program.pureMem.fetchMem ⟨Snapshot.loadCellAt img.segments⟩ pc = some inst) :
    Program.pureMem.fetchMem m pc = some inst :=
  (fetchMem_of_pilotRxLoaded hRx hLo hHi).trans hSnap

private theorem loadState_rx_buf {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hLoad : img.loadState inputs = .ok s0) (hval : inputs.Valid)
    (hbrk : img.brkStart = pilotBrkStart)
    (hSnap : PilotBufReady ⟨Snapshot.loadCellAt img.segments⟩) :
    PilotRxLoaded img s0.mem ∧ PilotBufReady s0.mem := by
  have hbrkLe : img.brkStart.toNat ≤ STACK_BASE_MIN := by rw [hbrk]; decide +kernel
  have hCells : ∀ a : BitVec 64, a.toNat < STACK_BASE_MIN →
      s0.mem.cells a = Snapshot.loadCellAt img.segments a :=
    fun a ha => loadState_cell_lt_stackBase hval hbrkLe hLoad ha
  exact ⟨pilotRxLoaded_of_segments hCells, pilotBufReady_of_segments hCells hSnap⟩

private theorem pilot_brk_le {img : ElfImage} (h : img.brkStart = pilotBrkStart) :
    img.brkStart.toNat ≤ STACK_BASE_MIN := by
  rw [h]; decide +kernel

private theorem pilotBuf_va_le {n : Nat} (hn : n ≤ 2) :
    pilotBufAddr.toNat + n ≤ USER_VA_LIMIT := by
  have hbuf : pilotBufAddr.toNat = 0x410000 := rfl
  unfold USER_VA_LIMIT; omega

private theorem stdinOffset_of_fd0 {fs : FsState} {d : FdEntry}
    (hfd : fs.fds 0#64 = some d) (hkind : d.kind = .stdio) :
    stdinOffset fs = d.offset := by
  have hk : (FdKind.stdio == FdKind.stdio) = true := rfl
  simp [stdinOffset, hfd, hkind, hk]

private theorem feedStdin_status (s : State) (c : List (BitVec 8)) :
    (feedStdin s c).status = s.status := rfl

private theorem feedStdin_readReg64 (s : State) (c : List (BitVec 8)) (r : Reg) :
    (feedStdin s c).readReg64 r = s.readReg64 r := rfl

private theorem add4_eq (base a b : BitVec 64) (h : a + 4#64 = b) :
    (base + a) + 4#64 = base + b := by
  rw [BitVec.add_assoc, h]

private theorem step_movz_det_env {Env : Type} {strat : EnvStrategy Env ChannelEvent}
    {cfg : EnvConfig Env ChannelEvent} {rd : Reg} {imm : BitVec 16} {sh : Nat} {v : BitVec 64}
    (hrun : cfg.state.status = .Running)
    (hfetch : Program.pureMem.fetchMem cfg.state.mem cfg.state.pc = some (.moveWide .W64 .MOVZ rd imm sh))
    (hv : imm.zeroExtend 64 <<< sh = v) :
    EnvStepMod StepObserver.channels strat cfg
      { cfg with state := (cfg.state.writeReg64 rd v).advancePC } := by
  have hEq : execInstPure (.moveWide .W64 .MOVZ rd imm sh) cfg.state =
      (cfg.state.writeReg64 rd v).advancePC :=
    exec_movz_x_eq cfg.state rd imm sh v hv
  have hSil : StepObserver.channels.stepEvents cfg.state
      (execInstPure (.moveWide .W64 .MOVZ rd imm sh) cfg.state) = [] := by
    rw [hEq]; exact stepEvents_channels_silent rfl rfl
  have h := step_pure_det_env (obs := StepObserver.channels) (strat := strat) (cfg := cfg)
    hrun hfetch rfl (fun _ _ => rfl) hSil
  simpa [hEq] using h

private theorem envDetChain_trans {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c0 c1 c2 : EnvConfig Env Ev} {n1 n2 : Nat}
    (h1 : EnvDetChain obs strat c0 c1 n1)
    (h2 : EnvDetChain obs strat c1 c2 n2) :
    EnvDetChain obs strat c0 c2 (n1 + n2) := by
  obtain ⟨cfg1, h0_1, hE_1, hS_1⟩ := h1
  obtain ⟨cfg2, h0_2, hE_2, hS_2⟩ := h2
  refine ⟨fun i => if i ≤ n1 then cfg1 i else cfg2 (i - n1),
    by simp [h0_1],
    by by_cases h : n1 + n2 ≤ n1
       · have hn2 : n2 = 0 := by omega
         subst hn2; simp [hE_1, ← h0_2, hE_2]
       · simp [h, hE_2],
    fun i hi => ?_⟩
  by_cases hlt : i < n1
  · have hle1 : i ≤ n1 := by omega
    have hle2 : i + 1 ≤ n1 := by omega
    simp only [hle1, hle2, ↓reduceIte]
    exact hS_1 i hlt
  · have hgt : ¬ (i + 1 ≤ n1) := by omega
    by_cases heq : i = n1
    · subst heq
      have hsub : i + 1 - i = 1 := by omega
      simp only [Nat.le_refl, hgt, ↓reduceIte, hsub]
      rw [hE_1, ← h0_2]
      exact hS_2 0 (by omega)
    · have hgt0 : ¬ (i ≤ n1) := by omega
      have hsub : i + 1 - n1 = (i - n1) + 1 := by omega
      simp only [hgt0, hgt, ↓reduceIte, hsub]
      exact hS_2 (i - n1) (by omega)

private theorem envDetChain_movz4 {Env : Type} {strat : EnvStrategy Env ChannelEvent}
    {s0 : State} {env : Env} {evs : List ChannelEvent} {pc0 : BitVec 64}
    {i0 i1 i2 i3 : BitVec 16} {sh0 sh1 sh2 sh3 : Nat} {v0 v1 v2 v3 : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = pc0)
    (hf0 : Program.pureMem.fetchMem s0.mem (pc0 + 0#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) i0 sh0))
    (hf1 : Program.pureMem.fetchMem s0.mem (pc0 + 4#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) i1 sh1))
    (hf2 : Program.pureMem.fetchMem s0.mem (pc0 + 8#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) i2 sh2))
    (hf3 : Program.pureMem.fetchMem s0.mem (pc0 + 12#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) i3 sh3))
    (hv0 : i0.zeroExtend 64 <<< sh0 = v0) (hv1 : i1.zeroExtend 64 <<< sh1 = v1)
    (hv2 : i2.zeroExtend 64 <<< sh2 = v2) (hv3 : i3.zeroExtend 64 <<< sh3 = v3) :
    ∃ s4,
      EnvDetChain StepObserver.channels strat { state := s0, env := env, events := evs }
        { state := s4, env := env, events := evs } 4 ∧
      s4.mem = s0.mem ∧ s4.os = s0.os ∧ s4.status = .Running ∧ s4.pc = pc0 + 16#64 ∧
      s4.readReg64 Reg.x0 = v0 ∧ s4.readReg64 Reg.x1 = v1 ∧
      s4.readReg64 Reg.x2 = v2 ∧ s4.readReg64 Reg.x8 = v3 := by
  let s1 := (s0.writeReg64 (.gpr 0#5) v0).advancePC
  let s2 := (s1.writeReg64 (.gpr 1#5) v1).advancePC
  let s3 := (s2.writeReg64 (.gpr 2#5) v2).advancePC
  let s4 := (s3.writeReg64 (.gpr 8#5) v3).advancePC
  have hpc1 : s1.pc = pc0 + 4#64 := by change s0.pc + 4#64 = pc0 + 4#64; rw [hpc]
  have hpc2 : s2.pc = pc0 + 8#64 := by change s1.pc + 4#64 = pc0 + 8#64; rw [hpc1]; exact add4_eq pc0 4#64 8#64 rfl
  have hpc3 : s3.pc = pc0 + 12#64 := by change s2.pc + 4#64 = pc0 + 12#64; rw [hpc2]; exact add4_eq pc0 8#64 12#64 rfl
  have hpc4 : s4.pc = pc0 + 16#64 := by change s3.pc + 4#64 = pc0 + 16#64; rw [hpc3]; exact add4_eq pc0 12#64 16#64 rfl
  have h0 := step_movz_det_env (strat := strat) (cfg := { state := s0, env := env, events := evs })
    hrun (by rw [hpc]; simpa using hf0) hv0
  have h1 := step_movz_det_env (strat := strat) (cfg := { state := s1, env := env, events := evs })
    hrun (by rw [hpc1]; exact hf1) hv1
  have h2 := step_movz_det_env (strat := strat) (cfg := { state := s2, env := env, events := evs })
    hrun (by rw [hpc2]; exact hf2) hv2
  have h3 := step_movz_det_env (strat := strat) (cfg := { state := s3, env := env, events := evs })
    hrun (by rw [hpc3]; exact hf3) hv3
  refine ⟨s4,
    envDetChain_cons h0 (envDetChain_cons h1
      (envDetChain_cons h2 (envDetChain_cons h3 (envDetChain_nil _)))),
    rfl, rfl, hrun, hpc4, ?_, ?_, ?_, ?_⟩
  · simp [s4, s3, s2, s1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  · simp [s4, s3, s2, s1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  · simp [s4, s3, s2, s1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  · simp [s4, s3, s2, s1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]

private theorem envDetChain_exit3 {Env : Type} {strat : EnvStrategy Env ChannelEvent}
    {s0 : State} {env : Env} {evs : List ChannelEvent} {pc0 : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = pc0)
    (hf0 : Program.pureMem.fetchMem s0.mem (pc0 + 0#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0))
    (hf1 : Program.pureMem.fetchMem s0.mem (pc0 + 4#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0))
    (hf2 : Program.pureMem.fetchMem s0.mem (pc0 + 8#64) = some (.system false 0#16)) :
    ∃ sf,
      EnvDetChain StepObserver.channels strat { state := s0, env := env, events := evs }
        { state := sf, env := env, events := evs } 3 ∧
      sf.status = .Exited 0#64 ∧ sf.os = s0.os := by
  let s1 := (s0.writeReg64 (.gpr 0#5) 0#64).advancePC
  let s2 := (s1.writeReg64 (.gpr 8#5) SYS_EXIT_GROUP).advancePC
  have hpc1 : s1.pc = pc0 + 4#64 := by change s0.pc + 4#64 = pc0 + 4#64; rw [hpc]
  have hpc2 : s2.pc = pc0 + 8#64 := by change s1.pc + 4#64 = pc0 + 8#64; rw [hpc1]; exact add4_eq pc0 4#64 8#64 rfl
  have hx0 : s2.readReg64 Reg.x0 = 0#64 := by
    simp [s2, s1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx8 : s2.readReg64 Reg.x8 = SYS_EXIT_GROUP := by
    simp [s2, s1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  let sf := wrapSvcState s2 (applySyscallResult s2 (AsmCore.SyscallResult.halt s0.mem s0.os (.Exited 0#64)))
  have hStep2_mod := step_svc_mod_sve (s := s2) (s1 := sf) (fun sve t => by
    have hIff := step_exitGroup_iff (s := { s2 with sve := sve }) (s' := t) hrun (by rw [hpc2]; exact hf2) hx8
    have hx0' : ({ s2 with sve := sve } : State).readReg64 Reg.x0 = 0#64 := hx0
    rw [hx0'] at hIff
    exact hIff)
  have hEv2 : StepObserver.channels.stepEvents s2 sf = [] :=
    stepEvents_channels_silent rfl rfl
  have h0 := step_movz_det_env (strat := strat) (cfg := { state := s0, env := env, events := evs }) (v := 0#64)
    hrun (by rw [hpc]; simpa using hf0) (by decide)
  have h1 := step_movz_det_env (strat := strat) (cfg := { state := s1, env := env, events := evs }) (v := SYS_EXIT_GROUP)
    hrun (by rw [hpc1]; exact hf1) (by decide)
  have h2 := envStep_plain_det (obs := StepObserver.channels) (strat := strat)
    (cfg := { state := s2, env := env, events := evs })
    (Or.inl (wantsStdinChunk_false_of_nr_exit hx8)) (fun _ _ => rfl) hStep2_mod
  simp only [hEv2, List.append_nil, List.foldl_nil] at h2
  exact ⟨sf, envDetChain_cons h0 (envDetChain_cons h1 (envDetChain_cons h2 (envDetChain_nil _))),
    rfl, rfl⟩

private theorem step_strb_det_env {Env : Type} {strat : EnvStrategy Env ChannelEvent}
    {cfg : EnvConfig Env ChannelEvent} {rt rn : Reg} {addr : BitVec 64} {val : BitVec 8}
    (hrun : cfg.state.status = .Running)
    (hfetch : Program.pureMem.fetchMem cfg.state.mem cfg.state.pc = some (.str .B8 rt (.Offset rn 0#64)))
    (hrn : rn ≠ Reg.sp)
    (haddr : cfg.state.readReg64 rn = addr)
    (hval : (cfg.state.readReg64 rt).setWidth 8 = val)
    (hwr : cfg.state.mem.canWrite addr 1 = true) :
    EnvStepMod StepObserver.channels strat cfg
      { cfg with state := (cfg.state.setMem (cfg.state.mem.write8 addr val)).advancePC } := by
  have hEq : execInstPure (.str .B8 rt (.Offset rn 0#64)) cfg.state =
      (cfg.state.setMem (cfg.state.mem.write8 addr val)).advancePC := by
    have h := exec_strb_imm cfg.state rt rn 0#64 hrn (by rw [haddr, BitVec.add_zero]; exact hwr)
    simpa [haddr, hval] using h
  have hSil : StepObserver.channels.stepEvents cfg.state
      (execInstPure (.str .B8 rt (.Offset rn 0#64)) cfg.state) = [] := by
    rw [hEq]; exact stepEvents_channels_silent rfl rfl
  have h := step_pure_det_env (obs := StepObserver.channels) (strat := strat) (cfg := cfg)
    hrun hfetch rfl (fun _ _ => rfl) hSil
  simpa [hEq] using h

private theorem wrapSvc_retVal_same_mem {s : State} {m : Memory} (hm : s.mem = m)
    (os : LinuxOsState) (ret : BitVec 64) :
    (wrapSvcState s (applySyscallResult s (.retVal m os ret))).mem = m := by
  subst hm
  ext a
  dsimp only [wrapSvcState, applySyscallResult]
  split <;> rfl

private theorem withStdin_valid {inputs : ProcessInputs} (hv : inputs.Valid) (st : List (BitVec 8)) :
    ({ inputs with stdin := st } : ProcessInputs).Valid := by
  rcases hv with ⟨⟨a1, a2, a3, a4, a5⟩, ⟨hAux, ⟨s1, s2, s3, s4, s5, s6⟩, hRlim⟩, ⟨f1, f2, f3, f4, f5⟩⟩
  exact ⟨⟨a1, a2, a3, a4, a5⟩, ⟨hAux, ⟨s1, s2, s3, s4, s5, s6⟩, hRlim⟩, ⟨f1, f2, f3, f4, f5⟩⟩

private theorem wrapSvc_write1_rx {img : ElfImage} {s : State} {m : Memory}
    (hm : s.mem = m) (hRx : PilotRxLoaded img m) (b : BitVec 8)
    (os : LinuxOsState) (ret : BitVec 64) :
    PilotRxLoaded img (wrapSvcState s (applySyscallResult s (.retVal (m.writeBytes pilotBufAddr [b]) os ret))).mem := by
  subst hm
  refine pilotRxLoaded_wrapSvc hRx ?_
  simpa [applySyscallResult, SyscallResult.retVal, Mem.writeBytes] using
    pilotRxLoaded_write8_of_ge hRx (p := pilotBufAddr) (by decide) b

private theorem wrapSvc_write1_buf {s : State} {m : Memory}
    (hm : s.mem = m) (hBuf : PilotBufReady m) (b : BitVec 8)
    (os : LinuxOsState) (ret : BitVec 64) :
    PilotBufReady (wrapSvcState s (applySyscallResult s (.retVal (m.writeBytes pilotBufAddr [b]) os ret))).mem := by
  subst hm
  refine pilotBufReady_wrapSvc hBuf ?_
  simpa [applySyscallResult, SyscallResult.retVal, Mem.writeBytes] using pilotBufReady_write8 hBuf b

private theorem wrapSvc_write1_read8 {s : State} {m : Memory}
    (hm : s.mem = m) (hBuf : PilotBufReady m) (b : BitVec 8)
    (os : LinuxOsState) (ret : BitVec 64) :
    (wrapSvcState s (applySyscallResult s (.retVal (m.writeBytes pilotBufAddr [b]) os ret))).mem.read8 pilotBufAddr = b := by
  subst hm
  rw [wrapSvcState_read8_of_rw hBuf.1]
  simp [SyscallResult.retVal, Mem.writeBytes, read8_write8_eq]

private theorem except_ite_ok_env {α : Type} {b : Bool} {e : String} {m : Except String α} {v : α}
    (h : (if b = true then Except.error e else m) = .ok v) : m = .ok v := by
  cases b <;> simp at h; exact h

private theorem loadState_basic {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hLoad : img.loadState inputs = .ok s0) (hEntry : img.entry = pilotEntry) :
    s0.pc = pilotEntry ∧ s0.status = .Running ∧ s0.os.fs.entries = (initFsState inputs).entries := by
  simp only [ElfImage.loadState, bind, Except.bind, Pure.pure, Except.pure] at hLoad
  have hLoad := except_ite_ok_env (except_ite_ok_env (except_ite_ok_env hLoad))
  cases hS : buildInitialStack img inputs with
  | error e => simp [hS] at hLoad
  | ok p =>
    simp only [hS] at hLoad
    have hLoad := except_ite_ok_env (except_ite_ok_env hLoad)
    injection hLoad with hEq
    subst hEq
    exact ⟨hEntry, rfl, rfl⟩

private theorem loadState_fd0 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (h : img.loadState inputs = .ok s0) :
    s0.os.fs.fds 0#64 = some { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio } ∧
    s0.os.fs.stdin = inputs.stdin := by
  simp only [ElfImage.loadState, bind, Except.bind, Pure.pure, Except.pure] at h
  have h := except_ite_ok_env (except_ite_ok_env (except_ite_ok_env h))
  cases hStack : buildInitialStack img inputs with
  | error e => simp [hStack] at h
  | ok pair =>
    simp only [hStack] at h
    have h := except_ite_ok_env (except_ite_ok_env h)
    injection h with hEq
    subst hEq
    exact ⟨by simp [initFsState, FsState.setFd], rfl⟩

private theorem loadState_stdio_meta {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (h : img.loadState inputs = .ok s0) :
    s0.os.fs.stdinPos = 0 ∧ s0.os.fs.stdinQueue = [] ∧ StdoutOpen s0.os.fs := by
  simp only [ElfImage.loadState, bind, Except.bind, Pure.pure, Except.pure] at h
  have h := except_ite_ok_env (except_ite_ok_env (except_ite_ok_env h))
  cases hStack : buildInitialStack img inputs with
  | error e => simp [hStack] at h
  | ok pair =>
    simp only [hStack] at h
    have h := except_ite_ok_env (except_ite_ok_env h)
    injection h with hEq
    subst hEq
    exact ⟨rfl, rfl, stdoutOpen_initFsState inputs⟩

/-! ## 3. Pilot 1: Chunked `stdin` (`[[b0], [b1]]`) & Byte-Level `StepObserver.channels` -/

/-- Reference binary `A`: reads up to `2` bytes per `read(0)` call, echoing 1 byte per chunk,
    across two `stdin` arrival chunks. -/
@[expose] public def chunkRead2Words : List (BitVec 32) :=
  [ wMovzX 0 0 0, wMovzX 1 0x41 1, wMovzX 2 2 0, wMovzX 8 63 0, wSvc0,
    wMovzX 0 1 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 64 0, wSvc0,
    wMovzX 0 0 0, wMovzX 1 0x41 1, wMovzX 2 2 0, wMovzX 8 63 0, wSvc0,
    wMovzX 0 1 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 64 0, wSvc0,
    wMovzX 0 0 0, wMovzX 8 94 0, wSvc0 ]

/-- Candidate binary `B`: reads `1` byte per `read(0)` call, echoing 1 byte per chunk, across two
    `stdin` arrival chunks. -/
@[expose] public def chunkRead1Words : List (BitVec 32) :=
  [ wMovzX 0 0 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 63 0, wSvc0,
    wMovzX 0 1 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 64 0, wSvc0,
    wMovzX 0 0 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 63 0, wSvc0,
    wMovzX 0 1 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 64 0, wSvc0,
    wMovzX 0 0 0, wMovzX 8 94 0, wSvc0 ]

@[expose] public def chunkRead2Elf : List (BitVec 8) := mkPilotElf chunkRead2Words
@[expose] public def chunkRead1Elf : List (BitVec 8) := mkPilotElf chunkRead1Words

private def chunkRead2Img : ElfImage :=
  match ElfImage.parse chunkRead2Elf with | .ok img => img | .error _ => default

private def chunkRead1Img : ElfImage :=
  match ElfImage.parse chunkRead1Elf with | .ok img => img | .error _ => default

set_option maxRecDepth 20000 in
private theorem parse_chunkRead2 : ElfImage.parse chunkRead2Elf = .ok chunkRead2Img :=
  pilot_parse_ok (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem parse_chunkRead1 : ElfImage.parse chunkRead1Elf = .ok chunkRead1Img :=
  pilot_parse_ok (by decide +kernel)

private theorem chunkRead2Img_props :
    chunkRead2Img.WellFormed = true ∧ chunkRead2Img.entry = pilotEntry ∧
    chunkRead2Img.brkStart = pilotBrkStart ∧
    PilotBufReady ⟨Snapshot.loadCellAt chunkRead2Img.segments⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem chunkRead1Img_props :
    chunkRead1Img.WellFormed = true ∧ chunkRead1Img.entry = pilotEntry ∧
    chunkRead1Img.brkStart = pilotBrkStart ∧
    PilotBufReady ⟨Snapshot.loadCellAt chunkRead1Img.segments⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem dec_movz_x (rd imm16 hw : Nat) :
    ∀ w, w = wMovzX rd imm16 hw →
      Arm64.decode w = some (.moveWide .W64 .MOVZ (.gpr (BitVec.ofNat 5 (rd % 32))) (BitVec.ofNat 16 (imm16 % 65536)) ((hw % 4) * 16)) →
      Arm64.decode w = some (.moveWide .W64 .MOVZ (.gpr (BitVec.ofNat 5 (rd % 32))) (BitVec.ofNat 16 (imm16 % 65536)) ((hw % 4) * 16)) :=
  fun _ _ h => h

private theorem add_assoc_eq (base a b c : BitVec 64) (h : a + b = c) :
    (base + a) + b = base + c := by
  rw [BitVec.add_assoc, h]

/-- Helper: execute a 4-`movz` + `read(0, pilotBufAddr, rdLen)` + 4-`movz` + `write(1, pilotBufAddr, 1)`
    pair twice (chunk 0 pre-buffered, chunk 1 dynamically fed) followed by `exit_group(0)` (23 steps). -/
private theorem chunkRead_chain_common {img : ElfImage} {rdLen : Nat}
    (hrdPos : 0 < rdLen) (hrdLe : rdLen ≤ 2)
    (hprops : img.WellFormed = true ∧ img.entry = pilotEntry ∧
      img.brkStart = pilotBrkStart ∧ PilotBufReady ⟨Snapshot.loadCellAt img.segments⟩)
    (hfetch : ∀ (m : Memory), PilotRxLoaded img m →
      Program.pureMem.fetchMem m (pilotEntry + 0#64)  = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 4#64)  = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
      Program.pureMem.fetchMem m (pilotEntry + 8#64)  = some (.moveWide .W64 .MOVZ (.gpr 2#5) (BitVec.ofNat 16 rdLen) 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 12#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 16#64) = some (.system false 0#16) ∧
      Program.pureMem.fetchMem m (pilotEntry + 20#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 24#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
      Program.pureMem.fetchMem m (pilotEntry + 28#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 32#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 36#64) = some (.system false 0#16) ∧
      Program.pureMem.fetchMem m (pilotEntry + 40#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 44#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
      Program.pureMem.fetchMem m (pilotEntry + 48#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) (BitVec.ofNat 16 rdLen) 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 52#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 56#64) = some (.system false 0#16) ∧
      Program.pureMem.fetchMem m (pilotEntry + 60#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 64#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
      Program.pureMem.fetchMem m (pilotEntry + 68#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 72#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 76#64) = some (.system false 0#16) ∧
      Program.pureMem.fetchMem m (pilotEntry + 80#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 84#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0) ∧
      Program.pureMem.fetchMem m (pilotEntry + 88#64) = some (.system false 0#16))
    {inputs : ProcessInputs} (hval : inputs.Valid) (b0 b1 : BitVec 8)
    {s0 : State} (hLoad : img.loadState { inputs with stdin := [b0] } = .ok s0) :
    ∃ cf,
      EnvDetChain StepObserver.channels EnvStrategy.ofChunks
        { state := s0, env := [[b1]], events := [] } cf 23 ∧
      cf.state.status = .Exited 0#64 ∧
      cf.events = [.stdinByte b0, .stdoutByte b0, .stdinByte b1, .stdoutByte b1] ∧
      StepObserver.channels.outcome (ProcessOutcome.ofOsState 0#64 cf.state.os) =
        { exitCode := 0#64
          signal := none
          fsEntries := (initFsState { inputs with stdin := [b0] }).entries
          unreadStdin := [] } := by
  have hval0 : ({ inputs with stdin := [b0] } : ProcessInputs).Valid := withStdin_valid hval [b0]
  have ⟨hRx0, hBuf0⟩ := loadState_rx_buf hLoad hval0 hprops.2.2.1 hprops.2.2.2
  have ⟨hFd0, hStdin0⟩ := loadState_fd0 hLoad
  have ⟨hPos0, hQ0, hOpen1_0⟩ := loadState_stdio_meta hLoad
  have ⟨hPc0, hRun0, hEntries0⟩ := loadState_basic hLoad hprops.2.1
  have hRdLenVal : (BitVec.ofNat 16 rdLen).zeroExtend 64 <<< 0 = BitVec.ofNat 64 rdLen := by
    have : rdLen = 1 ∨ rdLen = 2 := by omega
    rcases this with rfl | rfl <;> decide
  have hTake1 : ∀ (x : BitVec 8), ([x] : List (BitVec 8)).take rdLen = [x] := by
    intro x; have : rdLen = 1 ∨ rdLen = 2 := by omega
    rcases this with rfl | rfl <;> rfl
  -- Steps 0..3: setup read(0, pilotBufAddr, rdLen)
  obtain ⟨s4, c0_4, hs4_mem, hs4_os, hs4_run, hs4_pc, hs4_x0, hs4_x1, hs4_x2, hs4_x8⟩ :=
    envDetChain_movz4 (strat := EnvStrategy.ofChunks) (env := [[b1]]) (evs := [])
      (v0 := 0#64) (v1 := pilotBufAddr) (v2 := BitVec.ofNat 64 rdLen) (v3 := SYS_READ)
      hRun0 hPc0
      (hfetch s0.mem hRx0).1 (hfetch s0.mem hRx0).2.1
      (hfetch s0.mem hRx0).2.2.1 (hfetch s0.mem hRx0).2.2.2.1
      (by decide) (by decide) hRdLenVal (by decide)
  -- Step 4: read(0, pilotBufAddr, rdLen) reads `[b0]` from chunk 0 (no feed)
  let d0 : FdEntry := { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio }
  let d1 : FdEntry := { d0 with offset := 1 }
  let os5 := (s0.os.setFs ({ s0.os.fs with stdinPos := 1 }.setFd 0#64 (some d1))).appendTrace
    (TraceEvent.ofStdinBytes [b0])
  let s5 := wrapSvcState s4 (applySyscallResult s4
    (AsmCore.SyscallResult.retVal (s0.mem.writeBytes pilotBufAddr [b0]) os5 1#64))
  have hStep4_mod := step_svc_mod_sve (s := s4) (s1 := s5) (fun sve t => by
    have hIff := step_read_stdin_iff (s := { s4 with sve := sve }) (s' := t) (buf := pilotBufAddr) (len := rdLen) (desc := d0)
      hs4_run (by rw [hs4_pc, hs4_mem]; exact (hfetch s0.mem hRx0).2.2.2.2.1)
      hs4_x8 hs4_x0 hs4_x1 hs4_x2 (by unfold MAX_RW_COUNT; omega) (pilotBuf_va_le hrdLe)
      (by rw [hs4_os]; exact hFd0) rfl rfl
      (by rw [hs4_os, hPos0])
      (by rw [hs4_os, hStdin0]; rfl)
      (by rw [hs4_mem, hs4_os, hStdin0]; simpa [d0, hTake1 b0] using pilotBufReady_canWrite1 hBuf0)
    refine hIff.trans ?_
    simp only [wrapSvcState_with_sve]
    simp only [hs4_mem, hs4_os, hStdin0, d0, d1, List.drop_zero, hTake1 b0, List.length_singleton,
      Nat.zero_add, os5, s5])
  have hNF4 : wantsStdinChunk s4 = false :=
    wantsStdinChunk_false_of_nonempty hs4_x0 (by rw [hs4_os]; exact hFd0) (by rw [hs4_os, hStdin0]; rfl)
  have hEv4 : StepObserver.channels.stepEvents s4 s5 = [.stdinByte b0] := by
    rw [stepEvents_channels_stdin_append (bs := [b0])
      (by change s0.os.trace ++ TraceEvent.ofStdinBytes [b0] = s4.os.trace ++ TraceEvent.ofStdinBytes [b0]; rw [hs4_os])]
    have ho0 : stdinOffset s4.os.fs = 0 := by rw [hs4_os]; exact stdinOffset_of_fd0 hFd0 rfl
    have ho1 : stdinOffset s5.os.fs = 1 :=
      stdinOffset_of_fd0 (by change ({ s0.os.fs with stdinPos := 1 }.setFd 0#64 (some d1)).fds 0#64 = some d1; simp [FsState.setFd]) rfl
    have hst4 : s4.os.fs.stdin = [b0] := by rw [hs4_os, hStdin0]
    simp [stepStdinBytes, ho0, ho1, hst4]
  have h4 := envStep_plain_det (obs := StepObserver.channels) (strat := EnvStrategy.ofChunks)
    (cfg := { state := s4, env := [[b1]], events := [] })
    (Or.inl hNF4) (fun _ _ => rfl) hStep4_mod
  simp only [hEv4, List.nil_append, List.foldl_cons, List.foldl_nil, EnvStrategy.ofChunks] at h4
  have hRx5 : PilotRxLoaded img s5.mem := wrapSvc_write1_rx hs4_mem hRx0 b0 _ _
  have hBuf5 : PilotBufReady s5.mem := wrapSvc_write1_buf hs4_mem hBuf0 b0 _ _
  have hs5_read0 : s5.mem.read8 pilotBufAddr = b0 := wrapSvc_write1_read8 hs4_mem hBuf0 b0 _ _
  have hs5_pc : s5.pc = pilotEntry + 20#64 := by
    have := pc_wrapSvc_retVal s4 (s0.mem.writeBytes pilotBufAddr [b0]) os5 1#64
    rw [hs4_pc] at this
    exact this.trans (add4_eq pilotEntry 16#64 20#64 rfl)
  have hs5_run : s5.status = .Running := hs4_run
  have hs5_fd0 : s5.os.fs.fds 0#64 = some d1 := by
    change ({ s0.os.fs with stdinPos := 1 }.setFd 0#64 (some d1)).fds 0#64 = some d1; simp [FsState.setFd]
  have hs5_stdin : s5.os.fs.stdin = [b0] := hStdin0
  have hs5_open1 : StdoutOpen s5.os.fs := hOpen1_0
  have hs5_pos : s5.os.fs.stdinPos = 1 := rfl
  have hs5_q : s5.os.fs.stdinQueue = [] := hQ0
  -- Steps 5..8: setup write(1, pilotBufAddr, 1)
  obtain ⟨s9, c5_9, hs9_mem, hs9_os, hs9_run, hs9_pc, hs9_x0, hs9_x1, hs9_x2, hs9_x8⟩ :=
    envDetChain_movz4 (strat := EnvStrategy.ofChunks) (env := [[b1]]) (evs := [.stdinByte b0])
      (pc0 := pilotEntry + 20#64) (v0 := 1#64) (v1 := pilotBufAddr) (v2 := 1#64) (v3 := SYS_WRITE)
      hs5_run hs5_pc
      (by simpa [BitVec.add_zero] using (hfetch s5.mem hRx5).2.2.2.2.2.1)
      (by rw [add_assoc_eq pilotEntry 20#64 4#64 24#64 rfl]; exact (hfetch s5.mem hRx5).2.2.2.2.2.2.1)
      (by rw [add_assoc_eq pilotEntry 20#64 8#64 28#64 rfl]; exact (hfetch s5.mem hRx5).2.2.2.2.2.2.2.1)
      (by rw [add_assoc_eq pilotEntry 20#64 12#64 32#64 rfl]; exact (hfetch s5.mem hRx5).2.2.2.2.2.2.2.2.1)
      (by decide) (by decide) (by decide) (by decide)
  have hs9_pc' : s9.pc = pilotEntry + 36#64 := hs9_pc.trans (add_assoc_eq pilotEntry 20#64 16#64 36#64 rfl)
  -- Step 9: write(1, pilotBufAddr, 1) emits `.stdoutByte b0`
  let s10 := wrapSvcState s9 (applySyscallResult s9
    (AsmCore.SyscallResult.retVal s5.mem (s5.os.appendTrace (TraceEvent.ofBytes .stdout [b0])) 1#64))
  have hStep9_mod := step_svc_mod_sve (s := s9) (s1 := s10) (fun sve t => by
    have hIff := step_write_stdout_iff (s := { s9 with sve := sve }) (s' := t) (buf := pilotBufAddr) (len := 1)
      hs9_run (by rw [hs9_pc', hs9_mem]; exact (hfetch s5.mem hRx5).2.2.2.2.2.2.2.2.2.1)
      hs9_x8 hs9_x0 hs9_x1 hs9_x2 (by decide) (by unfold MAX_RW_COUNT; omega)
      (pilotBuf_va_le (by omega)) (by rw [hs9_mem]; exact pilotBufReady_canRead1 hBuf5)
      (by change StdoutOpen s9.os.fs; rw [hs9_os]; exact hs5_open1)
    have hrb : s5.mem.readBytes pilotBufAddr 1 = [b0] := by simp [Mem.readBytes, hs5_read0]
    refine hIff.trans ?_
    simp only [wrapSvcState_with_sve]
    simp only [hs9_mem, hs9_os, hrb, s10])
  have hEv9 : StepObserver.channels.stepEvents s9 s10 = [.stdoutByte b0] :=
    stepEvents_channels_stdout (s := s9) (s' := s10) (bs := [b0])
      (by change stdinOffset s5.os.fs = stdinOffset s9.os.fs; rw [hs9_os])
      (by change s5.os.trace ++ TraceEvent.ofBytes .stdout [b0] = s9.os.trace ++ TraceEvent.ofBytes .stdout [b0]; rw [hs9_os])
  have h9 := envStep_plain_det (obs := StepObserver.channels) (strat := EnvStrategy.ofChunks)
    (cfg := { state := s9, env := [[b1]], events := [.stdinByte b0] })
    (Or.inl (wantsStdinChunk_false_of_nr_write hs9_x8)) (fun _ _ => rfl) hStep9_mod
  simp only [hEv9, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, EnvStrategy.ofChunks] at h9
  have hs10_mem : s10.mem = s5.mem := wrapSvc_retVal_same_mem hs9_mem _ _
  have hs10_pc : s10.pc = pilotEntry + 40#64 := by
    have := pc_wrapSvc_retVal s9 s5.mem (s5.os.appendTrace (TraceEvent.ofBytes .stdout [b0])) 1#64
    rw [hs9_pc'] at this
    exact this.trans (add4_eq pilotEntry 36#64 40#64 rfl)
  have hs10_run : s10.status = .Running := hs9_run
  have hs10_fd0 : s10.os.fs.fds 0#64 = some d1 := hs5_fd0
  have hs10_stdin : s10.os.fs.stdin = [b0] := hs5_stdin
  -- Steps 10..13: setup 2nd read(0, pilotBufAddr, rdLen)
  obtain ⟨s14, c10_14, hs14_mem, hs14_os, hs14_run, hs14_pc, hs14_x0, hs14_x1, hs14_x2, hs14_x8⟩ :=
    envDetChain_movz4 (strat := EnvStrategy.ofChunks) (env := [[b1]]) (evs := [.stdinByte b0, .stdoutByte b0])
      (pc0 := pilotEntry + 40#64) (v0 := 0#64) (v1 := pilotBufAddr) (v2 := BitVec.ofNat 64 rdLen) (v3 := SYS_READ)
      hs10_run hs10_pc
      (by rw [hs10_mem]; simpa [BitVec.add_zero] using (hfetch s5.mem hRx5).2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hs10_mem, add_assoc_eq pilotEntry 40#64 4#64 44#64 rfl]; exact (hfetch s5.mem hRx5).2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hs10_mem, add_assoc_eq pilotEntry 40#64 8#64 48#64 rfl]; exact (hfetch s5.mem hRx5).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hs10_mem, add_assoc_eq pilotEntry 40#64 12#64 52#64 rfl]; exact (hfetch s5.mem hRx5).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by decide) (by decide) hRdLenVal (by decide)
  have hs14_pc' : s14.pc = pilotEntry + 56#64 := hs14_pc.trans (add_assoc_eq pilotEntry 40#64 16#64 56#64 rfl)
  have hs14_mem' : s14.mem = s5.mem := hs14_mem.trans hs10_mem
  -- Step 14: drained stdin! `EnvStep.feed` delivers chunk 1 `[b1]`, and `read(0)` reads `[b1]`
  have hWants14 : wantsStdinChunk s14 = true :=
    wantsStdinChunk_true_of_read hs14_run
      (by rw [hs14_pc', hs14_mem']; exact (hfetch s5.mem hRx5).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hs14_x8 hs14_x0 hs14_x1 hs14_x2 hrdPos (by omega) (pilotBuf_va_le hrdLe)
      (by rw [hs14_mem']; exact pilotBufReady_canWrite1 hBuf5)
      (by rw [hs14_os]; exact hs10_fd0) rfl rfl (by rw [hs14_os, hs10_stdin]; rfl)
  let s14f := feedStdin s14 [b1]
  let d2 : FdEntry := { d1 with offset := 2 }
  let os15 := (s14f.os.setFs ({ s14f.os.fs with stdinPos := 2 }.setFd 0#64 (some d2))).appendTrace
    (TraceEvent.ofStdinBytes [b1])
  let s15 := wrapSvcState s14f (applySyscallResult s14f
    (AsmCore.SyscallResult.retVal (s5.mem.writeBytes pilotBufAddr [b1]) os15 1#64))
  have hStep14_mod := step_svc_mod_sve (s := s14f) (s1 := s15) (fun sve t => by
    have hst : s14f.os.fs.stdin = [b0, b1] := by
      change s14.os.fs.stdin ++ [b1] = [b0, b1]; rw [hs14_os, hs10_stdin]; rfl
    have hfd14f : s14f.os.fs.fds 0#64 = some d1 := by
      change s14.os.fs.fds 0#64 = some d1; rw [hs14_os]; exact hs10_fd0
    have hpos14f : s14f.os.fs.stdinPos = d1.offset := by
      change s14.os.fs.stdinPos = 1; rw [hs14_os]; rfl
    have hIff := step_read_stdin_iff (s := { s14f with sve := sve }) (s' := t) (buf := pilotBufAddr) (len := rdLen) (desc := d1)
      ((feedStdin_status s14 [b1]).trans hs14_run)
      (by change Program.pureMem.fetchMem s14.mem s14.pc = _; rw [hs14_pc', hs14_mem']; exact (hfetch s5.mem hRx5).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      ((feedStdin_readReg64 s14 [b1] Reg.x8).trans hs14_x8)
      ((feedStdin_readReg64 s14 [b1] Reg.x0).trans hs14_x0)
      ((feedStdin_readReg64 s14 [b1] Reg.x1).trans hs14_x1)
      ((feedStdin_readReg64 s14 [b1] Reg.x2).trans hs14_x2)
      (by unfold MAX_RW_COUNT; omega) (pilotBuf_va_le hrdLe) hfd14f rfl rfl hpos14f
      (by rw [hst]; rfl)
      (by
        change s14.mem.canWrite pilotBufAddr ((s14f.os.fs.stdin.drop d1.offset).take rdLen).length = true
        rw [hs14_mem', hst]; simpa [d1, d0, hTake1 b1] using pilotBufReady_canWrite1 hBuf5)
    have hm14f : s14f.mem = s5.mem := hs14_mem'
    refine hIff.trans ?_
    simp only [wrapSvcState_with_sve]
    simp only [hm14f, hst, d1, d2, d0, List.drop_succ_cons, List.drop_zero, hTake1 b1,
      List.length_singleton, os15, s15])
  have hEv14 : StepObserver.channels.stepEvents s14f s15 = [.stdinByte b1] := by
    rw [stepEvents_channels_stdin_append (bs := [b1])
      (by change s14f.os.trace ++ TraceEvent.ofStdinBytes [b1] = s14f.os.trace ++ TraceEvent.ofStdinBytes [b1]; rfl)]
    have ho0 : stdinOffset s14f.os.fs = 1 :=
      stdinOffset_of_fd0 (by change s14.os.fs.fds 0#64 = some d1; rw [hs14_os]; exact hs10_fd0) rfl
    have ho1 : stdinOffset s15.os.fs = 2 :=
      stdinOffset_of_fd0 (by change ({ s14f.os.fs with stdinPos := 2 }.setFd 0#64 (some d2)).fds 0#64 = some d2; simp [FsState.setFd]) rfl
    have hst : s14f.os.fs.stdin = [b0, b1] := by
      change s14.os.fs.stdin ++ [b1] = [b0, b1]; rw [hs14_os, hs10_stdin]; rfl
    simp [stepStdinBytes, ho0, ho1, hst]
  have h14 := envStep_feed_det (obs := StepObserver.channels) (strat := EnvStrategy.ofChunks)
    (cfg := { state := s14, env := [[b1]], events := [.stdinByte b0, .stdoutByte b0] })
    (chunk := [b1]) (env1 := [])
    hWants14 rfl (fun _ _ => rfl) hStep14_mod
  simp only [show feedStdin s14 [b1] = s14f from rfl, hEv14, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil, EnvStrategy.ofChunks] at h14
  have hRx15 : PilotRxLoaded img s15.mem := wrapSvc_write1_rx hs14_mem' hRx5 b1 _ _
  have hBuf15 : PilotBufReady s15.mem := wrapSvc_write1_buf hs14_mem' hBuf5 b1 _ _
  have hs15_read0 : s15.mem.read8 pilotBufAddr = b1 := wrapSvc_write1_read8 hs14_mem' hBuf5 b1 _ _
  have hs15_pc : s15.pc = pilotEntry + 60#64 := by
    have := pc_wrapSvc_retVal s14f (s5.mem.writeBytes pilotBufAddr [b1]) os15 1#64
    have hpc14f : s14f.pc = pilotEntry + 56#64 := hs14_pc'
    rw [hpc14f] at this
    exact this.trans (add4_eq pilotEntry 56#64 60#64 rfl)
  have hs15_run : s15.status = .Running := hs14_run
  have hs15_open1 : StdoutOpen s15.os.fs := by
    change StdoutOpen s14.os.fs; rw [hs14_os]; exact hs5_open1
  -- Steps 15..18: setup 2nd write(1, pilotBufAddr, 1)
  obtain ⟨s19, c15_19, hs19_mem, hs19_os, hs19_run, hs19_pc, hs19_x0, hs19_x1, hs19_x2, hs19_x8⟩ :=
    envDetChain_movz4 (strat := EnvStrategy.ofChunks) (env := [])
      (evs := [.stdinByte b0, .stdoutByte b0, .stdinByte b1])
      (pc0 := pilotEntry + 60#64) (v0 := 1#64) (v1 := pilotBufAddr) (v2 := 1#64) (v3 := SYS_WRITE)
      hs15_run hs15_pc
      (by simpa [BitVec.add_zero] using (hfetch s15.mem hRx15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [add_assoc_eq pilotEntry 60#64 4#64 64#64 rfl]; exact (hfetch s15.mem hRx15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [add_assoc_eq pilotEntry 60#64 8#64 68#64 rfl]; exact (hfetch s15.mem hRx15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [add_assoc_eq pilotEntry 60#64 12#64 72#64 rfl]; exact (hfetch s15.mem hRx15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by decide) (by decide) (by decide) (by decide)
  have hs19_pc' : s19.pc = pilotEntry + 76#64 := hs19_pc.trans (add_assoc_eq pilotEntry 60#64 16#64 76#64 rfl)
  -- Step 19: write(1, pilotBufAddr, 1) emits `.stdoutByte b1`
  let s20 := wrapSvcState s19 (applySyscallResult s19
    (AsmCore.SyscallResult.retVal s15.mem (s15.os.appendTrace (TraceEvent.ofBytes .stdout [b1])) 1#64))
  have hStep19_mod := step_svc_mod_sve (s := s19) (s1 := s20) (fun sve t => by
    have hIff := step_write_stdout_iff (s := { s19 with sve := sve }) (s' := t) (buf := pilotBufAddr) (len := 1)
      hs19_run (by rw [hs19_pc', hs19_mem]; exact (hfetch s15.mem hRx15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hs19_x8 hs19_x0 hs19_x1 hs19_x2 (by decide) (by unfold MAX_RW_COUNT; omega)
      (pilotBuf_va_le (by omega)) (by rw [hs19_mem]; exact pilotBufReady_canRead1 hBuf15)
      (by change StdoutOpen s19.os.fs; rw [hs19_os]; exact hs15_open1)
    have hrb : s15.mem.readBytes pilotBufAddr 1 = [b1] := by simp [Mem.readBytes, hs15_read0]
    refine hIff.trans ?_
    simp only [wrapSvcState_with_sve]
    simp only [hs19_mem, hs19_os, hrb, s20])
  have hEv19 : StepObserver.channels.stepEvents s19 s20 = [.stdoutByte b1] :=
    stepEvents_channels_stdout (s := s19) (s' := s20) (bs := [b1])
      (by change stdinOffset s15.os.fs = stdinOffset s19.os.fs; rw [hs19_os])
      (by change s15.os.trace ++ TraceEvent.ofBytes .stdout [b1] = s19.os.trace ++ TraceEvent.ofBytes .stdout [b1]; rw [hs19_os])
  have h19 := envStep_plain_det (obs := StepObserver.channels) (strat := EnvStrategy.ofChunks)
    (cfg := { state := s19, env := [], events := [.stdinByte b0, .stdoutByte b0, .stdinByte b1] })
    (Or.inl (wantsStdinChunk_false_of_nr_write hs19_x8)) (fun _ _ => rfl) hStep19_mod
  simp only [hEv19, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, EnvStrategy.ofChunks] at h19
  have hs20_mem : s20.mem = s15.mem := wrapSvc_retVal_same_mem hs19_mem _ _
  have hs20_pc : s20.pc = pilotEntry + 80#64 := by
    have := pc_wrapSvc_retVal s19 s15.mem (s15.os.appendTrace (TraceEvent.ofBytes .stdout [b1])) 1#64
    rw [hs19_pc'] at this
    exact this.trans (add4_eq pilotEntry 76#64 80#64 rfl)
  have hs20_run : s20.status = .Running := hs19_run
  -- Steps 20..22: exit_group(0)
  obtain ⟨s23, c20_23, hs23_exit, hs23_os⟩ :=
    envDetChain_exit3 (strat := EnvStrategy.ofChunks) (env := [])
      (evs := [.stdinByte b0, .stdoutByte b0, .stdinByte b1, .stdoutByte b1])
      (pc0 := pilotEntry + 80#64) hs20_run hs20_pc
      (by rw [hs20_mem]; simpa [BitVec.add_zero] using (hfetch s15.mem hRx15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hs20_mem, add_assoc_eq pilotEntry 80#64 4#64 84#64 rfl]; exact (hfetch s15.mem hRx15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hs20_mem, add_assoc_eq pilotEntry 80#64 8#64 88#64 rfl]; exact (hfetch s15.mem hRx15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have cAll : EnvDetChain StepObserver.channels EnvStrategy.ofChunks
      { state := s0, env := [[b1]], events := [] }
      { state := s23, env := [], events := [.stdinByte b0, .stdoutByte b0, .stdinByte b1, .stdoutByte b1] } 23 :=
    envDetChain_trans c0_4 (envDetChain_cons h4
      (envDetChain_trans c5_9 (envDetChain_cons h9
        (envDetChain_trans c10_14 (envDetChain_cons h14
          (envDetChain_trans c15_19 (envDetChain_cons h19 c20_23)))))))
  have hFsEntries : s23.os.fs.entries = (initFsState { inputs with stdin := [b0] }).entries := by
    rw [hs23_os]
    change s14.os.fs.entries = _
    rw [hs14_os]
    exact hEntries0
  have hUnread : unreadStdin s23.os.fs = [] := by
    rw [hs23_os]
    have hst : s20.os.fs.stdin = [b0, b1] := by
      change s14.os.fs.stdin ++ [b1] = [b0, b1]; rw [hs14_os, hs10_stdin]; rfl
    have hpos : s20.os.fs.stdinPos = 2 := rfl
    have hq : s20.os.fs.stdinQueue = [] := by
      change s14.os.fs.stdinQueue = []; rw [hs14_os]; exact hs5_q
    simp [unreadStdin, FsState.unreadStdin, FsState.allStdin, hst, hpos, hq]
  exact ⟨{ state := s23, env := [], events := [.stdinByte b0, .stdoutByte b0, .stdinByte b1, .stdoutByte b1] },
    cAll, hs23_exit, rfl, by simp [StepObserver.channels, Observer.stdio, ProcessOutcome.ofOsState, hFsEntries, hUnread]⟩

private theorem chunkRead2_fetch (m : Memory) (hRx : PilotRxLoaded chunkRead2Img m) :
    Program.pureMem.fetchMem m (pilotEntry + 0#64)  = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 4#64)  = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 8#64)  = some (.moveWide .W64 .MOVZ (.gpr 2#5) 2#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 12#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 16#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 20#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 24#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 28#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 32#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 36#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 40#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 44#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 48#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 2#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 52#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 56#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 60#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 64#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 68#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 72#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 76#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 80#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 84#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 88#64) = some (.system false 0#16) := by
  refine ⟨
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel)⟩

private theorem chunkRead1_fetch (m : Memory) (hRx : PilotRxLoaded chunkRead1Img m) :
    Program.pureMem.fetchMem m (pilotEntry + 0#64)  = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 4#64)  = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 8#64)  = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 12#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 16#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 20#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 24#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 28#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 32#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 36#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 40#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 44#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 48#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 52#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 56#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 60#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 64#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 68#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 72#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 76#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 80#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 84#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 88#64) = some (.system false 0#16) := by
  refine ⟨
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel)⟩

/-- **Pilot 1 (`ElfChunkedRefines` + `StepObserver.channels`)**: under chunked `stdin` arrival
    `[[b0], [b1]]`, `chunkRead1Elf` (`read(0, buf, 1)`) refines `chunkRead2Elf` (`read(0, buf, 2)`)
    with identical byte-level `ChannelEvent` interleaving
    `[.stdinByte b0, .stdoutByte b0, .stdinByte b1, .stdoutByte b1]`. -/
public theorem pilot_chunked_refines :
    ElfChunkedRefines chunkRead1Elf chunkRead2Elf
      (fun inputs chunks => inputs.Valid ∧ ∃ b0 b1, chunks = [[b0], [b1]])
      StepObserver.channels := by
  refine elfChunkedRefines_of_envHybridSim chunkRead2Img chunkRead1Img
    parse_chunkRead2 parse_chunkRead1 ?_
  rintro inputs chunks ⟨hval, b0, b1, rfl⟩
  have hval0 : ({ inputs with stdin := [b0] } : ProcessInputs).Valid := withStdin_valid hval [b0]
  obtain ⟨s0A, hLA, _⟩ := pilot_load_ok chunkRead2Img_props.1 (pilot_brk_le chunkRead2Img_props.2.2.1) hval0
  refine ⟨s0A, [[b1]], by simp [loadStateInteractive, nextNonEmptyChunk, hLA, Except.map],
    0, trivial, fun mB _ => ?_⟩
  have hvalB : ({ withPhysMem mB inputs with stdin := [b0] } : ProcessInputs).Valid :=
    withStdin_valid (withPhysMem_valid hval _) [b0]
  obtain ⟨s0B, hLB, _⟩ := pilot_load_ok chunkRead1Img_props.1 (pilot_brk_le chunkRead1Img_props.2.2.1) hvalB
  obtain ⟨cfA, cA, hExA, hEvA, hOutA⟩ :=
    chunkRead_chain_common (rdLen := 2) (by decide) (by decide) chunkRead2Img_props chunkRead2_fetch hval0 b0 b1 hLA
  obtain ⟨cfB, cB, hExB, hEvB, hOutB⟩ :=
    chunkRead_chain_common (rdLen := 1) (by decide) (by decide) chunkRead1Img_props chunkRead1_fetch hvalB b0 b1 hLB
  refine ⟨s0B, [[b1]], by simp [loadStateInteractive, nextNonEmptyChunk, hLB, Except.map], cB.noWrong hExB, fun _ _ => ?_⟩
  have hEntriesEq : (initFsState { inputs with stdin := [b0] }).entries =
      (initFsState { withPhysMem mB inputs with stdin := [b0] }).entries := rfl
  obtain ⟨I, hSim, hInit⟩ := cA.sim_terminating cB hExA hExB (hEvA.trans hEvB.symm)
    (by rw [hOutA, hOutB, hEntriesEq])
  exact ⟨Nat, (· < ·), Nat.lt_wfRel.wf, I, 23, hSim, hInit⟩

/-! ## 4. Pilot 2: Adaptive `EnvStrategy` (`xorReplyStrategy`) & Negative Order Witness -/

/-- Adaptive interactive host strategy: on observing `.stdoutByte q`, queues `[q ^^^ 0x55#8]` for
    the next drained `read(0)`; otherwise returns `none` (EOF). -/
@[expose] public def xorReplyStrategy : EnvStrategy (Option (BitVec 8)) ChannelEvent where
  onEvent env ev :=
    match ev with
    | .stdoutByte q => some (q ^^^ 0x55#8)
    | .stdinByte _ | .stderrByte _ => env
  nextChunk
    | some r => some ([r], Option.none)
    | Option.none => Option.none

/-- Reference binary `A`: writes `'Q'` (`0x51#8`) to `stdout`, reads adaptive host reply (`0x04`)
    from `stdin`, echoes it to `stdout`, and exits `0`. -/
@[expose] public def adaptiveAWords : List (BitVec 32) :=
  [ wMovzX 3 0x41 1, wMovzX 0 0x51 0, wStrb 0 3,
    wMovzX 0 1 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 64 0, wSvc0,
    wMovzX 0 0 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 63 0, wSvc0,
    wMovzX 0 1 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 64 0, wSvc0,
    wMovzX 0 0 0, wMovzX 8 94 0, wSvc0 ]

/-- Candidate binary `B`: identical request-response protocol with an extra internal `movz x4, #0`
    instruction (exercising stuttering `IsEnvHybridSim`). -/
@[expose] public def adaptiveBWords : List (BitVec 32) :=
  wMovzX 4 0 0 :: adaptiveAWords

/-- Broken binary that calls `read(0)` BEFORE writing `'Q'`: sees `xorReplyStrategy.nextChunk none = none`
    (EOF) and emits a strictly different `ChannelEvent` trace. -/
@[expose] public def wrongOrderWords : List (BitVec 32) :=
  [ wMovzX 0 0 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 63 0, wSvc0,
    wMovzX 0 0 0, wMovzX 8 94 0, wSvc0 ]

@[expose] public def adaptiveAElf   : List (BitVec 8) := mkPilotElf adaptiveAWords
@[expose] public def adaptiveBElf   : List (BitVec 8) := mkPilotElf adaptiveBWords
@[expose] public def wrongOrderElf  : List (BitVec 8) := mkPilotElf wrongOrderWords

private def adaptiveAImg  : ElfImage := match ElfImage.parse adaptiveAElf  with | .ok i => i | .error _ => default
private def adaptiveBImg  : ElfImage := match ElfImage.parse adaptiveBElf  with | .ok i => i | .error _ => default
private def wrongOrderImg : ElfImage := match ElfImage.parse wrongOrderElf with | .ok i => i | .error _ => default

set_option maxRecDepth 20000 in
private theorem parse_adaptiveA  : ElfImage.parse adaptiveAElf  = .ok adaptiveAImg  := pilot_parse_ok (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem parse_adaptiveB  : ElfImage.parse adaptiveBElf  = .ok adaptiveBImg  := pilot_parse_ok (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem parse_wrongOrder : ElfImage.parse wrongOrderElf = .ok wrongOrderImg := pilot_parse_ok (by decide +kernel)

private theorem adaptiveAImg_props :
    adaptiveAImg.WellFormed = true ∧ adaptiveAImg.entry = pilotEntry ∧
    adaptiveAImg.brkStart = pilotBrkStart ∧ PilotBufReady ⟨Snapshot.loadCellAt adaptiveAImg.segments⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private theorem adaptiveBImg_props :
    adaptiveBImg.WellFormed = true ∧ adaptiveBImg.entry = pilotEntry ∧
    adaptiveBImg.brkStart = pilotBrkStart ∧ PilotBufReady ⟨Snapshot.loadCellAt adaptiveBImg.segments⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private theorem wrongOrderImg_props :
    wrongOrderImg.WellFormed = true ∧ wrongOrderImg.entry = pilotEntry ∧
    wrongOrderImg.brkStart = pilotBrkStart ∧ PilotBufReady ⟨Snapshot.loadCellAt wrongOrderImg.segments⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- Shared 21-step adaptive protocol chain from `pc0` (used at `pilotEntry` for `A` and
    `pilotEntry + 4` for `B` after `B`'s leading `movz x4, #0`). -/
private theorem adaptive_body_chain {img : ElfImage} {pc0 : BitVec 64} {s0 : State}
    (hRx0 : PilotRxLoaded img s0.mem) (hBuf0 : PilotBufReady s0.mem)
    (hRun0 : s0.status = .Running) (hPc0 : s0.pc = pc0)
    (hFd0 : s0.os.fs.fds 0#64 = some { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio })
    (hStdin0 : s0.os.fs.stdin = [])
    (hPos0 : s0.os.fs.stdinPos = 0)
    (hQ0 : s0.os.fs.stdinQueue = [])
    (hOpen1 : StdoutOpen s0.os.fs)
    (hTr0 : s0.trace = [])
    (hfetch : ∀ m, PilotRxLoaded img m →
      Program.pureMem.fetchMem m (pc0 + 0#64)  = some (.moveWide .W64 .MOVZ (.gpr 3#5) 0x41#16 16) ∧
      Program.pureMem.fetchMem m (pc0 + 4#64)  = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0x51#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 8#64)  = some (.str .B8 (.gpr 0#5) (.Offset (.gpr 3#5) 0#64)) ∧
      Program.pureMem.fetchMem m (pc0 + 12#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 16#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
      Program.pureMem.fetchMem m (pc0 + 20#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 24#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 28#64) = some (.system false 0#16) ∧
      Program.pureMem.fetchMem m (pc0 + 32#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 36#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
      Program.pureMem.fetchMem m (pc0 + 40#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 44#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 48#64) = some (.system false 0#16) ∧
      Program.pureMem.fetchMem m (pc0 + 52#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 56#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
      Program.pureMem.fetchMem m (pc0 + 60#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 64#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 68#64) = some (.system false 0#16) ∧
      Program.pureMem.fetchMem m (pc0 + 72#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 76#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0) ∧
      Program.pureMem.fetchMem m (pc0 + 80#64) = some (.system false 0#16)) :
    ∃ cf,
      EnvDetChain StepObserver.channels xorReplyStrategy
        { state := s0, env := Option.none, events := [] } cf 21 ∧
      cf.state.status = .Exited 0#64 ∧
      cf.events = [.stdoutByte 0x51#8, .stdinByte 0x04#8, .stdoutByte 0x04#8] ∧
      StepObserver.channels.outcome (ProcessOutcome.ofOsState 0#64 cf.state.os) =
        { exitCode := 0#64, signal := none, fsEntries := s0.os.fs.entries, unreadStdin := [] } := by
  have _ := hTr0
  -- Steps 0..2: store `'Q'` (`0x51`) into `pilotBufAddr`
  let s1 := (s0.writeReg64 (.gpr 3#5) pilotBufAddr).advancePC
  let s2 := (s1.writeReg64 (.gpr 0#5) 0x51#64).advancePC
  let s3 := (s2.setMem (s0.mem.write8 pilotBufAddr 0x51#8)).advancePC
  have hpc1 : s1.pc = pc0 + 4#64 := by change s0.pc + 4#64 = pc0 + 4#64; rw [hPc0]
  have hpc2 : s2.pc = pc0 + 8#64 := by change s1.pc + 4#64 = pc0 + 8#64; rw [hpc1]; exact add4_eq pc0 4#64 8#64 rfl
  have hs3_pc : s3.pc = pc0 + 12#64 := by change s2.pc + 4#64 = pc0 + 12#64; rw [hpc2]; exact add4_eq pc0 8#64 12#64 rfl
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = pilotBufAddr := by
    simp [s2, s1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hs2_x0 : (s2.readReg64 (.gpr 0#5)).setWidth 8 = 0x51#8 := by
    simp [s2, s1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have h0 := step_movz_det_env (strat := xorReplyStrategy)
    (cfg := { state := s0, env := Option.none, events := [] }) (v := pilotBufAddr)
    hRun0 (by rw [hPc0]; simpa using (hfetch s0.mem hRx0).1) (by decide)
  have h1 := step_movz_det_env (strat := xorReplyStrategy)
    (cfg := { state := s1, env := Option.none, events := [] }) (v := 0x51#64)
    hRun0 (by rw [hpc1]; exact (hfetch s0.mem hRx0).2.1) (by decide)
  have h2 := step_strb_det_env (strat := xorReplyStrategy)
    (cfg := { state := s2, env := Option.none, events := [] })
    hRun0 (by rw [hpc2]; exact (hfetch s0.mem hRx0).2.2.1) (by intro h; cases h)
    hs2_x3 hs2_x0 (pilotBufReady_canWrite1 hBuf0)
  have hRx3 : PilotRxLoaded img s3.mem := pilotRxLoaded_write8_of_ge hRx0 (p := pilotBufAddr) (by decide) 0x51#8
  have hBuf3 : PilotBufReady s3.mem := pilotBufReady_write8 hBuf0 0x51#8
  have hs3_read : s3.mem.read8 pilotBufAddr = 0x51#8 := read8_write8_eq s0.mem pilotBufAddr 0x51#8
  -- Steps 3..6: setup write(1, pilotBufAddr, 1)
  obtain ⟨s7, c3_7, hs7_mem, hs7_os, hs7_run, hs7_pc, hs7_x0, hs7_x1, hs7_x2, hs7_x8⟩ :=
    envDetChain_movz4 (strat := xorReplyStrategy) (s0 := s3) (env := Option.none) (evs := [])
      (pc0 := pc0 + 12#64) (v0 := 1#64) (v1 := pilotBufAddr) (v2 := 1#64) (v3 := SYS_WRITE)
      hRun0 hs3_pc
      (by simpa [BitVec.add_zero] using (hfetch s3.mem hRx3).2.2.2.1)
      (by rw [add_assoc_eq pc0 12#64 4#64 16#64 rfl]; exact (hfetch s3.mem hRx3).2.2.2.2.1)
      (by rw [add_assoc_eq pc0 12#64 8#64 20#64 rfl]; exact (hfetch s3.mem hRx3).2.2.2.2.2.1)
      (by rw [add_assoc_eq pc0 12#64 12#64 24#64 rfl]; exact (hfetch s3.mem hRx3).2.2.2.2.2.2.1)
      (by decide) (by decide) (by decide) (by decide)
  have hs7_pc' : s7.pc = pc0 + 28#64 := hs7_pc.trans (add_assoc_eq pc0 12#64 16#64 28#64 rfl)
  -- Step 7: write(1, pilotBufAddr, 1) emits `.stdoutByte 0x51#8` -> xorReplyStrategy arms `some 0x04#8`
  let s8 := wrapSvcState s7 (applySyscallResult s7
    (AsmCore.SyscallResult.retVal s3.mem (s0.os.appendTrace (TraceEvent.ofBytes .stdout [0x51#8])) 1#64))
  have hStep7_mod := step_svc_mod_sve (s := s7) (s1 := s8) (fun sve t => by
    have hIff := step_write_stdout_iff (s := { s7 with sve := sve }) (s' := t) (buf := pilotBufAddr) (len := 1)
      hs7_run (by rw [hs7_pc', hs7_mem]; exact (hfetch s3.mem hRx3).2.2.2.2.2.2.2.1)
      hs7_x8 hs7_x0 hs7_x1 hs7_x2 (by decide) (by unfold MAX_RW_COUNT; omega)
      (pilotBuf_va_le (by omega)) (by rw [hs7_mem]; exact pilotBufReady_canRead1 hBuf3)
      (by change StdoutOpen s7.os.fs; rw [hs7_os]; exact hOpen1)
    have hrb : s3.mem.readBytes pilotBufAddr 1 = [0x51#8] := by simp [Mem.readBytes, hs3_read]
    refine hIff.trans ?_
    simp only [wrapSvcState_with_sve]
    simp only [hs7_mem, hs7_os, hrb, s8]; rfl)
  have hEv7 : StepObserver.channels.stepEvents s7 s8 = [.stdoutByte 0x51#8] :=
    stepEvents_channels_stdout (s := s7) (s' := s8) (bs := [0x51#8])
      (by change stdinOffset s0.os.fs = stdinOffset s7.os.fs; rw [hs7_os]; rfl)
      (by change s0.os.trace ++ TraceEvent.ofBytes .stdout [0x51#8] = s7.os.trace ++ TraceEvent.ofBytes .stdout [0x51#8]; rw [hs7_os]; rfl)
  have hXor1 : (0x51#8 : BitVec 8) ^^^ 0x55#8 = 0x04#8 := by decide
  have hXor2 : (0x04#8 : BitVec 8) ^^^ 0x55#8 = 0x51#8 := by decide
  have h7 := envStep_plain_det (obs := StepObserver.channels) (strat := xorReplyStrategy)
    (cfg := { state := s7, env := Option.none, events := [] })
    (Or.inl (wantsStdinChunk_false_of_nr_write hs7_x8)) (fun _ _ => rfl) hStep7_mod
  simp only [hEv7, List.nil_append, List.foldl_cons, List.foldl_nil, xorReplyStrategy, hXor1] at h7
  have hs8_mem : s8.mem = s3.mem := wrapSvc_retVal_same_mem hs7_mem _ _
  have hs8_pc : s8.pc = pc0 + 32#64 := by
    have := pc_wrapSvc_retVal s7 s3.mem (s0.os.appendTrace (TraceEvent.ofBytes .stdout [0x51#8])) 1#64
    rw [hs7_pc'] at this
    exact this.trans (add4_eq pc0 28#64 32#64 rfl)
  have hs8_run : s8.status = .Running := hs7_run
  have hs8_fd0 : s8.os.fs.fds 0#64 = some { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio } := hFd0
  have hs8_stdin : s8.os.fs.stdin = [] := hStdin0
  -- Steps 8..11: setup read(0, pilotBufAddr, 1)
  obtain ⟨s12, c8_12, hs12_mem, hs12_os, hs12_run, hs12_pc, hs12_x0, hs12_x1, hs12_x2, hs12_x8⟩ :=
    envDetChain_movz4 (strat := xorReplyStrategy) (env := some 0x04#8) (evs := [.stdoutByte 0x51#8])
      (pc0 := pc0 + 32#64) (v0 := 0#64) (v1 := pilotBufAddr) (v2 := 1#64) (v3 := SYS_READ)
      hs8_run hs8_pc
      (by rw [hs8_mem]; simpa [BitVec.add_zero] using (hfetch s3.mem hRx3).2.2.2.2.2.2.2.2.1)
      (by rw [hs8_mem, add_assoc_eq pc0 32#64 4#64 36#64 rfl]; exact (hfetch s3.mem hRx3).2.2.2.2.2.2.2.2.2.1)
      (by rw [hs8_mem, add_assoc_eq pc0 32#64 8#64 40#64 rfl]; exact (hfetch s3.mem hRx3).2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hs8_mem, add_assoc_eq pc0 32#64 12#64 44#64 rfl]; exact (hfetch s3.mem hRx3).2.2.2.2.2.2.2.2.2.2.2.1)
      (by decide) (by decide) (by decide) (by decide)
  have hs12_pc' : s12.pc = pc0 + 48#64 := hs12_pc.trans (add_assoc_eq pc0 32#64 16#64 48#64 rfl)
  have hs12_mem' : s12.mem = s3.mem := hs12_mem.trans hs8_mem
  -- Step 12: drained read(0) triggers adaptive `EnvStep.feed` delivering `[0x04#8]`
  let d0 : FdEntry := { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio }
  let d1 : FdEntry := { d0 with offset := 1 }
  have hWants12 : wantsStdinChunk s12 = true :=
    wantsStdinChunk_true_of_read hs12_run
      (by rw [hs12_pc', hs12_mem']; exact (hfetch s3.mem hRx3).2.2.2.2.2.2.2.2.2.2.2.2.1)
      hs12_x8 hs12_x0 hs12_x1 hs12_x2 (by decide) (by decide) (pilotBuf_va_le (by omega))
      (by rw [hs12_mem']; exact pilotBufReady_canWrite1 hBuf3)
      (by rw [hs12_os]; exact hs8_fd0) rfl rfl (by rw [hs12_os, hs8_stdin]; rfl)
  let s12f := feedStdin s12 [0x04#8]
  let os13 := (s12f.os.setFs ({ s12f.os.fs with stdinPos := 1 }.setFd 0#64 (some d1))).appendTrace
    (TraceEvent.ofStdinBytes [0x04#8])
  let s13 := wrapSvcState s12f (applySyscallResult s12f
    (AsmCore.SyscallResult.retVal (s3.mem.writeBytes pilotBufAddr [0x04#8]) os13 1#64))
  have hStep12_mod := step_svc_mod_sve (s := s12f) (s1 := s13) (fun sve t => by
    have hst : s12f.os.fs.stdin = [0x04#8] := by
      change s12.os.fs.stdin ++ [0x04#8] = [0x04#8]; rw [hs12_os, hs8_stdin]; rfl
    have hfd12f : s12f.os.fs.fds 0#64 = some d0 := by
      change s12.os.fs.fds 0#64 = some d0; rw [hs12_os]; exact hs8_fd0
    have hpos12f : s12f.os.fs.stdinPos = d0.offset := by
      change s12.os.fs.stdinPos = 0; rw [hs12_os]; exact hPos0
    have hIff := step_read_stdin_iff (s := { s12f with sve := sve }) (s' := t) (buf := pilotBufAddr) (len := 1) (desc := d0)
      ((feedStdin_status s12 [0x04#8]).trans hs12_run)
      (by change Program.pureMem.fetchMem s12.mem s12.pc = _; rw [hs12_pc', hs12_mem']; exact (hfetch s3.mem hRx3).2.2.2.2.2.2.2.2.2.2.2.2.1)
      ((feedStdin_readReg64 s12 [0x04#8] Reg.x8).trans hs12_x8)
      ((feedStdin_readReg64 s12 [0x04#8] Reg.x0).trans hs12_x0)
      ((feedStdin_readReg64 s12 [0x04#8] Reg.x1).trans hs12_x1)
      ((feedStdin_readReg64 s12 [0x04#8] Reg.x2).trans hs12_x2)
      (by unfold MAX_RW_COUNT; omega) (pilotBuf_va_le (by omega)) hfd12f rfl rfl hpos12f
      (by rw [hst]; rfl)
      (by
        change s12.mem.canWrite pilotBufAddr ((s12f.os.fs.stdin.drop d0.offset).take 1).length = true
        rw [hs12_mem', hst]; exact pilotBufReady_canWrite1 hBuf3)
    have hm12f : s12f.mem = s3.mem := hs12_mem'
    refine hIff.trans ?_
    simp only [wrapSvcState_with_sve]
    simp only [hm12f, hst, d0, d1, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.length_singleton, Nat.zero_add, os13, s13])
  have hEv12 : StepObserver.channels.stepEvents s12f s13 = [.stdinByte 0x04#8] := by
    rw [stepEvents_channels_stdin_append (bs := [0x04#8])
      (by change s12f.os.trace ++ TraceEvent.ofStdinBytes [0x04#8] = s12f.os.trace ++ TraceEvent.ofStdinBytes [0x04#8]; rfl)]
    have ho0 : stdinOffset s12f.os.fs = 0 :=
      stdinOffset_of_fd0 (by change s12.os.fs.fds 0#64 = some d0; rw [hs12_os]; exact hs8_fd0) rfl
    have ho1 : stdinOffset s13.os.fs = 1 :=
      stdinOffset_of_fd0 (by change ({ s12f.os.fs with stdinPos := 1 }.setFd 0#64 (some d1)).fds 0#64 = some d1; simp [FsState.setFd]) rfl
    have hst : s12f.os.fs.stdin = [0x04#8] := by
      change s12.os.fs.stdin ++ [0x04#8] = [0x04#8]; rw [hs12_os, hs8_stdin]; rfl
    simp [stepStdinBytes, ho0, ho1, hst]
  have h12 := envStep_feed_det (obs := StepObserver.channels) (strat := xorReplyStrategy)
    (cfg := { state := s12, env := some 0x04#8, events := [.stdoutByte 0x51#8] })
    (chunk := [0x04#8]) (env1 := Option.none)
    hWants12 rfl (fun _ _ => rfl) hStep12_mod
  simp only [show feedStdin s12 [0x04#8] = s12f from rfl, hEv12, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil, xorReplyStrategy] at h12
  have hRx13 : PilotRxLoaded img s13.mem := wrapSvc_write1_rx hs12_mem' hRx3 0x04#8 _ _
  have hBuf13 : PilotBufReady s13.mem := wrapSvc_write1_buf hs12_mem' hBuf3 0x04#8 _ _
  have hs13_read : s13.mem.read8 pilotBufAddr = 0x04#8 := wrapSvc_write1_read8 hs12_mem' hBuf3 0x04#8 _ _
  have hs13_pc : s13.pc = pc0 + 52#64 := by
    have := pc_wrapSvc_retVal s12f (s3.mem.writeBytes pilotBufAddr [0x04#8]) os13 1#64
    have hpc12f : s12f.pc = pc0 + 48#64 := hs12_pc'
    rw [hpc12f] at this
    exact this.trans (add4_eq pc0 48#64 52#64 rfl)
  have hs13_run : s13.status = .Running := hs12_run
  have hs13_open1 : StdoutOpen s13.os.fs := by
    change StdoutOpen s12.os.fs; rw [hs12_os]; exact hOpen1
  -- Steps 13..16: setup echo write(1, pilotBufAddr, 1)
  obtain ⟨s17, c13_17, hs17_mem, hs17_os, hs17_run, hs17_pc, hs17_x0, hs17_x1, hs17_x2, hs17_x8⟩ :=
    envDetChain_movz4 (strat := xorReplyStrategy) (env := Option.none)
      (evs := [.stdoutByte 0x51#8, .stdinByte 0x04#8])
      (pc0 := pc0 + 52#64) (v0 := 1#64) (v1 := pilotBufAddr) (v2 := 1#64) (v3 := SYS_WRITE)
      hs13_run hs13_pc
      (by simpa [BitVec.add_zero] using (hfetch s13.mem hRx13).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [add_assoc_eq pc0 52#64 4#64 56#64 rfl]; exact (hfetch s13.mem hRx13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [add_assoc_eq pc0 52#64 8#64 60#64 rfl]; exact (hfetch s13.mem hRx13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [add_assoc_eq pc0 52#64 12#64 64#64 rfl]; exact (hfetch s13.mem hRx13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by decide) (by decide) (by decide) (by decide)
  have hs17_pc' : s17.pc = pc0 + 68#64 := hs17_pc.trans (add_assoc_eq pc0 52#64 16#64 68#64 rfl)
  -- Step 17: write(1, pilotBufAddr, 1) emits `.stdoutByte 0x04#8`
  let s18 := wrapSvcState s17 (applySyscallResult s17
    (AsmCore.SyscallResult.retVal s13.mem (s13.os.appendTrace (TraceEvent.ofBytes .stdout [0x04#8])) 1#64))
  have hStep17_mod := step_svc_mod_sve (s := s17) (s1 := s18) (fun sve t => by
    have hIff := step_write_stdout_iff (s := { s17 with sve := sve }) (s' := t) (buf := pilotBufAddr) (len := 1)
      hs17_run (by rw [hs17_pc', hs17_mem]; exact (hfetch s13.mem hRx13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hs17_x8 hs17_x0 hs17_x1 hs17_x2 (by decide) (by unfold MAX_RW_COUNT; omega)
      (pilotBuf_va_le (by omega)) (by rw [hs17_mem]; exact pilotBufReady_canRead1 hBuf13)
      (by change StdoutOpen s17.os.fs; rw [hs17_os]; exact hs13_open1)
    have hrb : s13.mem.readBytes pilotBufAddr 1 = [0x04#8] := by simp [Mem.readBytes, hs13_read]
    refine hIff.trans ?_
    simp only [wrapSvcState_with_sve]
    simp only [hs17_mem, hs17_os, hrb, s18])
  have hEv17 : StepObserver.channels.stepEvents s17 s18 = [.stdoutByte 0x04#8] :=
    stepEvents_channels_stdout (s := s17) (s' := s18) (bs := [0x04#8])
      (by change stdinOffset s13.os.fs = stdinOffset s17.os.fs; rw [hs17_os])
      (by change s13.os.trace ++ TraceEvent.ofBytes .stdout [0x04#8] = s17.os.trace ++ TraceEvent.ofBytes .stdout [0x04#8]; rw [hs17_os])
  have h17 := envStep_plain_det (obs := StepObserver.channels) (strat := xorReplyStrategy)
    (cfg := { state := s17, env := Option.none, events := [.stdoutByte 0x51#8, .stdinByte 0x04#8] })
    (Or.inl (wantsStdinChunk_false_of_nr_write hs17_x8)) (fun _ _ => rfl) hStep17_mod
  simp only [hEv17, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    xorReplyStrategy, hXor2] at h17
  have hs18_mem : s18.mem = s13.mem := wrapSvc_retVal_same_mem hs17_mem _ _
  have hs18_pc : s18.pc = pc0 + 72#64 := by
    have := pc_wrapSvc_retVal s17 s13.mem (s13.os.appendTrace (TraceEvent.ofBytes .stdout [0x04#8])) 1#64
    rw [hs17_pc'] at this
    exact this.trans (add4_eq pc0 68#64 72#64 rfl)
  have hs18_run : s18.status = .Running := hs17_run
  -- Steps 18..20: exit_group(0)
  obtain ⟨s21, c18_21, hs21_exit, hs21_os⟩ :=
    envDetChain_exit3 (strat := xorReplyStrategy) (env := some 0x51#8)
      (evs := [.stdoutByte 0x51#8, .stdinByte 0x04#8, .stdoutByte 0x04#8])
      (pc0 := pc0 + 72#64) hs18_run hs18_pc
      (by rw [hs18_mem]; simpa [BitVec.add_zero] using (hfetch s13.mem hRx13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hs18_mem, add_assoc_eq pc0 72#64 4#64 76#64 rfl]; exact (hfetch s13.mem hRx13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hs18_mem, add_assoc_eq pc0 72#64 8#64 80#64 rfl]; exact (hfetch s13.mem hRx13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have cAll : EnvDetChain StepObserver.channels xorReplyStrategy
      { state := s0, env := Option.none, events := [] }
      { state := s21, env := some 0x51#8, events := [.stdoutByte 0x51#8, .stdinByte 0x04#8, .stdoutByte 0x04#8] } 21 :=
    envDetChain_cons h0 (envDetChain_cons h1 (envDetChain_cons h2
      (envDetChain_trans c3_7 (envDetChain_cons h7
        (envDetChain_trans c8_12 (envDetChain_cons h12
          (envDetChain_trans c13_17 (envDetChain_cons h17 c18_21))))))))
  have hFsEntries : s21.os.fs.entries = s0.os.fs.entries := by
    rw [hs21_os]
    change s12.os.fs.entries = s0.os.fs.entries
    rw [hs12_os]; rfl
  have hUnread : unreadStdin s21.os.fs = [] := by
    rw [hs21_os]
    have hst : s18.os.fs.stdin = [0x04#8] := by
      change s12.os.fs.stdin ++ [0x04#8] = [0x04#8]; rw [hs12_os, hs8_stdin]; rfl
    have hpos : s18.os.fs.stdinPos = 1 := rfl
    have hq : s18.os.fs.stdinQueue = [] := by
      change s12.os.fs.stdinQueue = []; rw [hs12_os]; exact hQ0
    simp [unreadStdin, FsState.unreadStdin, FsState.allStdin, hst, hpos, hq]
  exact ⟨{ state := s21, env := some 0x51#8, events := [.stdoutByte 0x51#8, .stdinByte 0x04#8, .stdoutByte 0x04#8] },
    cAll, hs21_exit, rfl, by simp [StepObserver.channels, Observer.stdio, ProcessOutcome.ofOsState, hFsEntries, hUnread]⟩

private theorem adaptiveA_fetch (m : Memory) (hRx : PilotRxLoaded adaptiveAImg m) :
    Program.pureMem.fetchMem m (pilotEntry + 0#64)  = some (.moveWide .W64 .MOVZ (.gpr 3#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 4#64)  = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0x51#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 8#64)  = some (.str .B8 (.gpr 0#5) (.Offset (.gpr 3#5) 0#64)) ∧
    Program.pureMem.fetchMem m (pilotEntry + 12#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 16#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 20#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 24#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 28#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 32#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 36#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 40#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 44#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 48#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 52#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 56#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 60#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 64#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 68#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m (pilotEntry + 72#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 76#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0) ∧
    Program.pureMem.fetchMem m (pilotEntry + 80#64) = some (.system false 0#16) := by
  refine ⟨
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel)⟩

private theorem adaptiveB_fetch0 (m : Memory) (hRx : PilotRxLoaded adaptiveBImg m) :
    Program.pureMem.fetchMem m pilotEntry = some (.moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0) :=
  pilotFetch hRx (by decide) (by decide) (by decide +kernel)

private theorem adaptiveB_fetch_body (m : Memory) (hRx : PilotRxLoaded adaptiveBImg m) :
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 0#64)  = some (.moveWide .W64 .MOVZ (.gpr 3#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 4#64)  = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0x51#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 8#64)  = some (.str .B8 (.gpr 0#5) (.Offset (.gpr 3#5) 0#64)) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 12#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 16#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 20#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 24#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 28#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 32#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 36#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 40#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 44#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 48#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 52#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 56#64) = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 60#64) = some (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 64#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 64#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 68#64) = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 72#64) = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 76#64) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0) ∧
    Program.pureMem.fetchMem m ((pilotEntry + 4#64) + 80#64) = some (.system false 0#16) := by
  refine ⟨
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel),
    pilotFetch hRx (by decide) (by decide) (by decide +kernel)⟩

/-- **Pilot 2 (`ElfEnvRefines` + Adaptive `EnvStrategy`)**: in closed loop with `xorReplyStrategy`,
    `adaptiveBElf` (22 steps) refines `adaptiveAElf` (21 steps) with exact interactive channel
    trace `[.stdoutByte 0x51#8, .stdinByte 0x04#8, .stdoutByte 0x04#8]`. -/
public theorem pilot_adaptive_env_refines :
    ElfEnvRefines adaptiveBElf adaptiveAElf
      (fun inputs env0 => inputs.Valid ∧ inputs.stdin = [] ∧ env0 = Option.none)
      StepObserver.channels xorReplyStrategy := by
  refine elfEnvRefines_of_envHybridSim adaptiveAImg adaptiveBImg
    parse_adaptiveA parse_adaptiveB ?_
  rintro inputs env0 ⟨hval, hstdin, rfl⟩
  obtain ⟨s0A, hLA, _⟩ := pilot_load_ok adaptiveAImg_props.1 (pilot_brk_le adaptiveAImg_props.2.2.1) hval
  refine ⟨s0A, hLA, 0, trivial, fun mB _ => ?_⟩
  have hvalB := withPhysMem_valid hval mB
  obtain ⟨s0B, hLB, _⟩ := pilot_load_ok adaptiveBImg_props.1 (pilot_brk_le adaptiveBImg_props.2.2.1) hvalB
  have ⟨hPcA, hRunA, hEntA⟩ := loadState_basic hLA adaptiveAImg_props.2.1
  have ⟨hFdA, hStA⟩ := loadState_fd0 hLA
  have ⟨hPosA, hQA, hOpenA⟩ := loadState_stdio_meta hLA
  have ⟨hPcB, hRunB, hEntB⟩ := loadState_basic hLB adaptiveBImg_props.2.1
  have ⟨hFdB, hStB⟩ := loadState_fd0 hLB
  have ⟨hPosB, hQB, hOpenB⟩ := loadState_stdio_meta hLB
  have ⟨hRxA, hBufA⟩ := loadState_rx_buf hLA hval adaptiveAImg_props.2.2.1 adaptiveAImg_props.2.2.2
  obtain ⟨cfA, cA, hExA, hEvA, hOutA⟩ := adaptive_body_chain hRxA hBufA
    hRunA hPcA hFdA (hStA.trans hstdin) hPosA hQA hOpenA (loadState_trace_nil hLA) adaptiveA_fetch
  -- Step 0 on B: `movz x4, #0`
  let s1B := execInstPure (.moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0) s0B
  have hs1B : s1B = (s0B.writeReg64 (.gpr 4#5) 0#64).advancePC := exec_movz_x_eq s0B _ _ _ 0#64 (by decide)
  have ⟨hRxB, hBufB⟩ := loadState_rx_buf hLB hvalB adaptiveBImg_props.2.2.1 adaptiveBImg_props.2.2.2
  have hStep0B := step_pure_det_env (obs := StepObserver.channels) (strat := xorReplyStrategy)
    (cfg := { state := s0B, env := Option.none, events := [] })
    hRunB (by rw [hPcB]; exact adaptiveB_fetch0 s0B.mem hRxB) rfl (fun _ _ => rfl)
    (by rw [exec_movz_x]; exact stepEvents_channels_silent rfl rfl)
  obtain ⟨cfB, cB_rest, hExB, hEvB, hOutB⟩ := adaptive_body_chain (img := adaptiveBImg) (pc0 := pilotEntry + 4#64) (s0 := s1B)
    (by rw [hs1B]; exact hRxB) (by rw [hs1B]; exact hBufB)
    (by rw [hs1B]; exact hRunB) (by rw [hs1B]; simp [CpuState.advancePC, CpuState.writeReg64, hPcB])
    (by rw [hs1B]; exact hFdB) (by rw [hs1B]; exact hStB.trans hstdin)
    (by rw [hs1B]; exact hPosB) (by rw [hs1B]; exact hQB) (by rw [hs1B]; exact hOpenB)
    (by
      have hTrB : s0B.trace = [] := loadState_trace_nil hLB
      rw [hs1B]; exact hTrB) adaptiveB_fetch_body
  have cB := envDetChain_cons hStep0B cB_rest
  refine ⟨s0B, hLB, cB.noWrong hExB, fun _ _ => ?_⟩
  have hEntEq : s0A.os.fs.entries = s1B.os.fs.entries := by
    rw [hEntA, hs1B]
    change (initFsState inputs).entries = s0B.os.fs.entries
    rw [hEntB]; rfl
  obtain ⟨I, hSim, hInit⟩ := cA.sim_terminating cB hExA hExB (hEvA.trans hEvB.symm)
    (by rw [hOutA, hOutB, hEntEq])
  exact ⟨Nat, (· < ·), Nat.lt_wfRel.wf, I, 22, hSim, hInit⟩

/-- **Negative Witness**: calling `read(0)` before writing `'Q'` sees `xorReplyStrategy.nextChunk none = none`
    (EOF) and emits `[]` instead of `[.stdoutByte 0x51#8, .stdinByte 0x04#8, .stdoutByte 0x04#8]`,
    so `wrongOrderElf` does **not** refine `adaptiveAElf`. -/
public theorem pilot_adaptive_wrong_order_fails :
    ¬ ElfEnvRefines wrongOrderElf adaptiveAElf
      (fun inputs env0 => inputs.Valid ∧ inputs.stdin = [] ∧ env0 = Option.none)
      StepObserver.channels xorReplyStrategy := by
  rintro ⟨imgA, imgB, hPA, hPB, hAll⟩
  have hEqA : imgA = adaptiveAImg := by rw [parse_adaptiveA] at hPA; exact (Except.ok.inj hPA).symm
  have hEqB : imgB = wrongOrderImg := by rw [parse_wrongOrder] at hPB; exact (Except.ok.inj hPB).symm
  rw [hEqA, hEqB] at hAll
  rcases hAll pilotWitnessInputs Option.none ⟨pilotWitnessInputs_valid, rfl, rfl⟩ with
    ⟨s0A, hLA, mB, _, hForAll⟩
  rcases hForAll mB (Nat.le_refl mB) with ⟨s0B, hLB, _, hImpl⟩
  have ⟨hPcA, hRunA, _⟩ := loadState_basic hLA adaptiveAImg_props.2.1
  have ⟨hFdA, hStA⟩ := loadState_fd0 hLA
  have ⟨hPosA, hQA, hOpenA⟩ := loadState_stdio_meta hLA
  have ⟨hRxA, hBufA⟩ := loadState_rx_buf hLA pilotWitnessInputs_valid adaptiveAImg_props.2.2.1 adaptiveAImg_props.2.2.2
  obtain ⟨cfA, cA, hExA, hEvA, _⟩ := adaptive_body_chain hRxA hBufA
    hRunA hPcA hFdA hStA hPosA hQA hOpenA (loadState_trace_nil hLA) adaptiveA_fetch
  have hANoW := cA.noWrong hExA
  have hANoO := cA.noOom hExA
  have ⟨_, hRef⟩ := hImpl hANoW hANoO
  -- Step `wrongOrderElf` to termination with `events = []`
  have hvalB := withPhysMem_valid pilotWitnessInputs_valid mB
  have ⟨hPcB, hRunB, _⟩ := loadState_basic hLB wrongOrderImg_props.2.1
  have ⟨hFdB, hStB⟩ := loadState_fd0 hLB
  have ⟨hPosB, hQB, _⟩ := loadState_stdio_meta hLB
  have ⟨hRxB, hBufB⟩ := loadState_rx_buf hLB hvalB wrongOrderImg_props.2.2.1 wrongOrderImg_props.2.2.2
  have hMovzSilent : ∀ (s : State) (rd : Reg) (imm : BitVec 16) (sh : Nat),
      StepObserver.channels.stepEvents s (execInstPure (.moveWide .W64 .MOVZ rd imm sh) s) = [] := by
    intro s rd imm sh; rw [exec_movz_x]
    exact stepEvents_channels_silent rfl rfl
  let s1 := execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) s0B
  let s2 := execInstPure (.moveWide .W64 .MOVZ (.gpr 1#5) 0x41#16 16) s1
  let s3 := execInstPure (.moveWide .W64 .MOVZ (.gpr 2#5) 1#16 0) s2
  let s4 := execInstPure (.moveWide .W64 .MOVZ (.gpr 8#5) 63#16 0) s3
  have hs1 : s1 = (s0B.writeReg64 (.gpr 0#5) 0#64).advancePC := exec_movz_x_eq s0B _ _ _ 0#64 (by decide)
  have hs2 : s2 = (s1.writeReg64 (.gpr 1#5) pilotBufAddr).advancePC := exec_movz_x_eq s1 _ _ _ pilotBufAddr (by decide)
  have hs3 : s3 = (s2.writeReg64 (.gpr 2#5) 1#64).advancePC := exec_movz_x_eq s2 _ _ _ 1#64 (by decide)
  have hs4 : s4 = (s3.writeReg64 (.gpr 8#5) SYS_READ).advancePC := exec_movz_x_eq s3 _ _ _ SYS_READ (by decide)
  have hs4_mem : s4.mem = s0B.mem := by rw [hs4, hs3, hs2, hs1]; rfl
  have hs4_os : s4.os = s0B.os := by rw [hs4, hs3, hs2, hs1]; rfl
  have hs4_run : s4.status = .Running := by rw [hs4, hs3, hs2, hs1]; exact hRunB
  have hs4_pc : s4.pc = pilotEntry + 16#64 := by
    rw [hs4, hs3, hs2, hs1]; simp only [CpuState.advancePC, CpuState.writeReg64, hPcB]; bv_omega
  have hs4_x0 : s4.readReg64 Reg.x0 = 0#64 := by
    simp [hs4, hs3, hs2, hs1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hs4_x1 : s4.readReg64 Reg.x1 = pilotBufAddr := by
    simp [hs4, hs3, hs2, hs1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hs4_x2 : s4.readReg64 Reg.x2 = 1#64 := by
    simp [hs4, hs3, hs2, hs1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hs4_x8 : s4.readReg64 Reg.x8 = SYS_READ := by
    simp [hs4, hs3, hs2, hs1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  let d0 : FdEntry := { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio }
  let s5 := wrapSvcState s4 (applySyscallResult s4
    (AsmCore.SyscallResult.retVal s0B.mem s0B.os 0#64))
  have hStep4 : Step Program.pureMem s4 s5 := by
    have hIff := step_read_stdin_eof_iff (s := s4) (s' := s5) (buf := pilotBufAddr) (len := 1) (desc := d0)
      hs4_run
      (by rw [hs4_pc, hs4_mem]; exact pilotFetch hRxB (by decide) (by decide) (by decide +kernel))
      hs4_x8 hs4_x0 hs4_x1 hs4_x2 (by omega) (by unfold MAX_RW_COUNT; omega) (pilotBuf_va_le (by omega))
      (by rw [hs4_os]; exact hFdB) rfl rfl
      (by rw [hs4_os, hPosB])
      (by rw [hs4_os, hStB]; rfl)
      (by rw [hs4_os]; exact hQB) rfl
    exact hIff.mpr ⟨s4.sve, rfl, by
      dsimp only [s5]
      rw [hs4_mem, hs4_os]
      rfl⟩
  have hEv4 : StepObserver.channels.stepEvents s4 s5 = [] :=
    stepEvents_channels_silent
      (by
        have ho0 : stdinOffset s4.os.fs = 0 := by rw [hs4_os]; exact stdinOffset_of_fd0 hFdB rfl
        have ho1 : stdinOffset s5.os.fs = 0 := stdinOffset_of_fd0 hFdB rfl
        rw [ho0, ho1])
      (by change s0B.os.trace = s4.os.trace; rw [hs4_os])
  have hs5_pc : s5.pc = pilotEntry + 20#64 := by
    have := pc_wrapSvc_retVal s4 s0B.mem s0B.os 0#64
    rw [hs4_pc] at this; simpa [s5] using (by rw [this]; bv_omega : s5.pc = pilotEntry + 20#64)
  have hs5_mem : s5.mem = s0B.mem := wrapSvc_retVal_same_mem hs4_mem _ _
  have hs5_run : s5.status = .Running := hs4_run
  let s6 := execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) s5
  let s7 := execInstPure (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0) s6
  have hs6 : s6 = (s5.writeReg64 (.gpr 0#5) 0#64).advancePC := exec_movz_x_eq s5 _ _ _ 0#64 (by decide)
  have hs7 : s7 = (s6.writeReg64 (.gpr 8#5) SYS_EXIT_GROUP).advancePC := exec_movz_x_eq s6 _ _ _ SYS_EXIT_GROUP (by decide)
  have hs7_pc : s7.pc = pilotEntry + 28#64 := by
    rw [hs7, hs6]; simp only [CpuState.advancePC, CpuState.writeReg64, hs5_pc]; bv_omega
  have hs7_mem : s7.mem = s0B.mem := by rw [hs7, hs6]; exact hs5_mem
  have hs7_os : s7.os = s5.os := by rw [hs7, hs6]; rfl
  have hs7_run : s7.status = .Running := by rw [hs7, hs6]; exact hs5_run
  have hs7_x0 : s7.readReg64 Reg.x0 = 0#64 := by
    simp [hs7, hs6, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hs7_x8 : s7.readReg64 Reg.x8 = SYS_EXIT_GROUP := by
    simp [hs7, hs6, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  let s8 := wrapSvcState s7 (applySyscallResult s7 (AsmCore.SyscallResult.halt s0B.mem s5.os (.Exited 0#64)))
  have hStep7 : Step Program.pureMem s7 s8 := by
    have hIff := step_exitGroup_iff (s := s7) (s' := s8) hs7_run
      (by rw [hs7_pc, hs7_mem]; exact pilotFetch hRxB (by decide) (by decide) (by decide +kernel))
      hs7_x8
    exact hIff.mpr ⟨s7.sve, rfl, by
      dsimp only [s8]
      rw [hs7_mem, hs7_os, hs7_x0]
      rfl⟩
  have hEv7 : StepObserver.channels.stepEvents s7 s8 = [] :=
    stepEvents_channels_silent
      (by change stdinOffset s5.os.fs = stdinOffset s7.os.fs; rw [hs7_os])
      (by change s5.os.trace = s7.os.trace; rw [hs7_os])
  have hStepsB : EnvSteps StepObserver.channels xorReplyStrategy
      { state := s0B, env := Option.none, events := [] }
      { state := s8, env := Option.none, events := [] } := by
    have mkPure : ∀ (s : State) (rd : Reg) (imm : BitVec 16) (sh : Nat),
        s.status = .Running →
        Program.pureMem.fetchMem s.mem s.pc = some (.moveWide .W64 .MOVZ rd imm sh) →
        EnvStep StepObserver.channels xorReplyStrategy
          { state := s, env := Option.none, events := [] }
          { state := execInstPure (.moveWide .W64 .MOVZ rd imm sh) s, env := Option.none, events := [] } := by
      intro s rd imm sh hR hF
      have hNF : wantsStdinChunk s = false :=
        wantsStdinChunk_false_of_non_svc (by rw [show Program.linux.fetchMem s.mem s.pc = _ from hF]; intro h; cases h)
      have hp := EnvStep.plain (obs := StepObserver.channels) (strat := xorReplyStrategy)
        (cfg := { state := s, env := Option.none, events := [] }) (Or.inl hNF)
        (Step.exec hR hF (by intro h; cases h))
      simpa [hMovzSilent s rd imm sh] using hp
    refine .step (mkPure s0B (.gpr 0#5) 0#16 0 hRunB
      (by rw [hPcB]; exact pilotFetch hRxB (by decide) (by decide) (by decide +kernel))) ?_
    refine .step (mkPure s1 (.gpr 1#5) 0x41#16 16 (by rw [hs1]; exact hRunB)
      (by
        have hpc1 : s1.pc = pilotEntry + 4#64 := by rw [hs1, pc_writeReg64_adv, hPcB]
        have hm1 : s1.mem = s0B.mem := by rw [hs1]; rfl
        rw [hpc1, hm1]; exact pilotFetch hRxB (by decide) (by decide) (by decide +kernel))) ?_
    refine .step (mkPure s2 (.gpr 2#5) 1#16 0 (by rw [hs2, hs1]; exact hRunB)
      (by
        have hpc2 : s2.pc = pilotEntry + 8#64 := by rw [hs2, hs1]; simp only [CpuState.advancePC, CpuState.writeReg64, hPcB]; bv_omega
        have hm2 : s2.mem = s0B.mem := by rw [hs2, hs1]; rfl
        rw [hpc2, hm2]; exact pilotFetch hRxB (by decide) (by decide) (by decide +kernel))) ?_
    refine .step (mkPure s3 (.gpr 8#5) 63#16 0 (by rw [hs3, hs2, hs1]; exact hRunB)
      (by
        have hpc3 : s3.pc = pilotEntry + 12#64 := by rw [hs3, hs2, hs1]; simp only [CpuState.advancePC, CpuState.writeReg64, hPcB]; bv_omega
        have hm3 : s3.mem = s0B.mem := by rw [hs3, hs2, hs1]; rfl
        rw [hpc3, hm3]; exact pilotFetch hRxB (by decide) (by decide) (by decide +kernel))) ?_
    refine .step (by
      have hp := EnvStep.plain (obs := StepObserver.channels) (strat := xorReplyStrategy)
        (cfg := { state := s4, env := Option.none, events := [] }) (Or.inr rfl) hStep4
      simpa [hEv4] using hp) ?_
    refine .step (mkPure s5 (.gpr 0#5) 0#16 0 hs5_run
      (by rw [hs5_pc, hs5_mem]; exact pilotFetch hRxB (by decide) (by decide) (by decide +kernel))) ?_
    refine .step (mkPure s6 (.gpr 8#5) 94#16 0 (by rw [hs6]; exact hs5_run)
      (by
        have hpc6 : s6.pc = pilotEntry + 24#64 := by rw [hs6, pc_writeReg64_adv, hs5_pc]; decide
        have hm6 : s6.mem = s0B.mem := by rw [hs6]; exact hs5_mem
        rw [hpc6, hm6]; exact pilotFetch hRxB (by decide) (by decide) (by decide +kernel))) ?_
    refine .step (by
      have hp := EnvStep.plain (obs := StepObserver.channels) (strat := xorReplyStrategy)
        (cfg := { state := s7, env := Option.none, events := [] })
        (Or.inl (wantsStdinChunk_false_of_nr_exit hs7_x8)) hStep7
      simpa [hEv7] using hp) (.refl _)
  have hBehB : HasEnvBehavior StepObserver.channels xorReplyStrategy
      { state := s0B, env := Option.none, events := [] }
      (.terminates [] (StepObserver.channels.outcome (ProcessOutcome.ofOsState 0#64 s8.os))) :=
    ⟨{ state := s8, env := Option.none, events := [] }, ProcessOutcome.ofOsState 0#64 s8.os,
      hStepsB, terminated_of_exited rfl, rfl, rfl⟩
  have hBehA := hRef _ hBehB
  rcases hBehA with ⟨x, outA, hStA', hTermA, hEvX, _⟩
  obtain ⟨cfgA, _, hEndA, hStepA, k, sve, hk, rfl⟩ := cA.reachable_mem
    (fun sve c' hs => envStep_exited_false (c := { cfA with state := { cfA.state with sve := sve } }) hExA hs) hStA'
  by_cases hlt : k < 21
  · have hRun : (cfgA k).state.status = .Running := by
      simpa using envStep_running ((hStepA k hlt).1 sve)
    rcases hTermA with ⟨_, hEx, _⟩ | ⟨_, hSig, _⟩
    · change (cfgA k).state.status = _ at hEx; rw [hRun] at hEx; cases hEx
    · change (cfgA k).state.status = _ at hSig; rw [hRun] at hSig; cases hSig
  · have heq : k = 21 := by omega
    subst heq
    change (cfgA 21).events = [] at hEvX
    rw [hEndA, hEvA] at hEvX
    cases hEvX

/-! ## 5. Pilot 3: Conservation Law With Open-Loop `ElfInteractiveRefines` -/

/-- **Pilot 3 (Conservation Law)**: open-loop `ElfInteractiveRefines` (`HybridNondetPilot`)
    transfers directly into closed-loop `ElfEnvRefines` under `EnvStrategy.none`. -/
public theorem pilot_conservation_law :
    ElfEnvRefines HybridNondetPilot.canonBElf HybridNondetPilot.nondetAElf
      (fun inputs _ => inputs.Valid)
      Observer.stdio.toStepObserver EnvStrategy.none :=
  (elfEnvRefines_none_iff_elfInteractiveRefines traceMonotone_pureMem).mpr
    HybridNondetPilot.pilot1_nondet_refines_noLimit

/-! ## 6. Regression Witnesses: Failing `read`/`readv` & Empty-Chunk Normalization -/

/-- Regression witness: a `read(0, buf, count)` whose destination byte is unwritable (`-EFAULT`,
    e.g., `buf = NULL`) never triggers `wantsStdinChunk`, so it does not pop a chunk from `env`. -/
public theorem wantsStdinChunk_false_of_fault_read {s : State} {buf : BitVec 64}
    (hx8 : s.readReg64 Reg.x8 = SYS_READ)
    (hx1 : s.readReg64 Reg.x1 = buf)
    (hnowr : s.mem.canWrite buf 1 = false) :
    wantsStdinChunk s = false := by
  have hsys : (SYS_READ == SYS_READ) = true := rfl
  unfold wantsStdinChunk
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · split
          · rfl
          · simp only [show s.readReg64 (.gpr 8#5) = SYS_READ from hx8, hsys, ↓reduceIte,
              show s.readReg64 (.gpr 1#5) = buf from hx1, hnowr, Bool.and_false]
        · rfl

/-- Regression witness: a `readv(0, vec, 1)` whose `iovec` array has total length `0`
    (`iov[0].iov_len = 0`) never triggers `wantsStdinChunk`, so it does not pop a chunk from `env`. -/
public theorem wantsStdinChunk_false_of_readv_zero_total {s : State} {vec base : BitVec 64}
    (hx8 : s.readReg64 Reg.x8 = SYS_READV)
    (hx1 : s.readReg64 Reg.x1 = vec)
    (hx2 : s.readReg64 Reg.x2 = 1#64)
    (hiov : readIovecs s.mem s.os vec 1 = .ok [(base, 0#64)]) :
    wantsStdinChunk s = false := by
  have hne : (SYS_READV == SYS_READ) = false := by decide
  have heq : (SYS_READV == SYS_READV) = true := rfl
  unfold wantsStdinChunk
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · split
          · rfl
          · simp only [show s.readReg64 (.gpr 8#5) = SYS_READV from hx8,
              show s.readReg64 (.gpr 1#5) = vec from hx1,
              show s.readReg64 (.gpr 2#5) = 1#64 from hx2,
              hne, heq, Bool.false_eq_true, ↓reduceIte]
            split
            · rfl
            · change (match readIovecs s.mem s.os vec 1 with
                | .error _ => false
                | .ok segs =>
                  let total := (segs.map fun p => p.2.toNat).sum
                  if total == 0 || decide (total > MAX_RW_COUNT) ||
                      segs.any (fun p => decide (p.1.toNat + p.2.toNat > USER_VA_LIMIT)) then false
                  else match segs.find? (fun p => p.2 != 0#64) with
                    | some (base, _) => s.mem.canWrite base 1
                    | none => false) = false
              rw [hiov]; rfl
        · rfl

/-- Regression witness: empty `[]` placeholders are skipped symmetrically by both
    `loadStateInteractive` and `EnvStrategy.ofChunks` (no leading/mid-stream asymmetry). -/
public theorem chunked_empty_chunks_skipped (b0 b1 : BitVec 8) :
    nextNonEmptyChunk [[], [b0], [], [b1], []] = some ([b0], [[], [b1], []]) ∧
    (EnvStrategy.ofChunks (Ev := ChannelEvent)).nextChunk [[], [b1], []] = some ([b1], [[]]) ∧
    (EnvStrategy.ofChunks (Ev := ChannelEvent)).nextChunk [[]] = Option.none :=
  ⟨rfl, rfl, rfl⟩

end Equivalence.Testing.EnvInteractivePilot
