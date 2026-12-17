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
# `Equivalence.Testing.HybridStreamPilot`: Productive `.reacts` Chunking Refinement Pilot

- **Layer / Role**: `Equivalence` validation testing (`Role::Test`, `0` TCB).
- **Purpose & Key Exports**:
  End-to-end validation of `ObsLag` + `IsHybridSim` Sync Reset + `MemLimit.noLimit` (`∞`) on
  two real parsed static AArch64 `ET_EXEC` ELF64 binaries that produce an infinite `.reacts`
  `stdout` stream of `'A'` (`0x41#8`) bytes with differing write chunking:
  - `streamAElf` (`streamAWords`): writes `1` byte per `SYS_WRITE` loop iteration (`3` insns/byte);
  - `streamBElf` (`streamBWords`): writes `2` batched bytes per `SYS_WRITE` loop iteration;
  - `pilot2_streaming_chunking_refines`: proves `ElfInteractiveRefines streamBElf streamAElf
    ProcessInputs.Valid Observer.stdio` (default `MemLimit.noLimit`, `Program.pureMem`) via
    `elfInteractiveRefines_of_hybridSim`, buffering the 2-byte chunk in `ObsLag.aheadB` and
    draining it against 2 cycles of `A` on Sync Reset;
  - `pilot2_streamB_reacts_nonvacuous`: concrete non-vacuity witness proving `streamBElf`
    actually exhibits `HasBehavior Program.pureMem Observer.stdio s0B (.reacts (fun _ => .stdout 0x41#8))`.
-/

set_option autoImplicit false

namespace Equivalence.Testing.HybridStreamPilot

open Arm64 Arm64.Process AsmCore AtomSep AtomSep.Process Equivalence Equivalence.Proofs
open Equivalence.Testing

/-! ## 1. ELF Binaries (`streamAElf`: 1B writes, `streamBElf`: 2B batched writes) -/

/-- Reference binary `A`: writes `'A'` (`0x41#8`) at `pilotBufAddr`, configures `x1 = 0x410000`,
    `x2 = 1`, `x8 = SYS_WRITE`, then loops `movz x0, #1; svc #0; b -2` forever. -/
@[expose] public def streamAWords : List (BitVec 32) :=
  [ wMovzX 3 0x41 1, wMovzX 0 0x41 0, wStrb 0 3,
    wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 64 0,
    wMovzX 0 1 0, wSvc0, wB (-2) ]

/-- Candidate binary `B`: writes `'A'` (`0x41#8`) at `pilotBufAddr` and `pilotBufAddr + 1`,
    configures `x1 = 0x410000`, `x2 = 2`, `x8 = SYS_WRITE`, then loops
    `movz x0, #1; svc #0; b -2` forever. -/
@[expose] public def streamBWords : List (BitVec 32) :=
  [ wMovzX 3 0x41 1, wMovzX 0 0x41 0, wStrb 0 3, wStrb 0 3 1,
    wMovzX 1 0x41 1, wMovzX 2 2 0, wMovzX 8 64 0,
    wMovzX 0 1 0, wSvc0, wB (-2) ]

@[expose] public def streamAElf : List (BitVec 8) := mkPilotElf streamAWords
@[expose] public def streamBElf : List (BitVec 8) := mkPilotElf streamBWords

private def streamAImg : ElfImage :=
  match ElfImage.parse streamAElf with | .ok img => img | .error _ => default

private def streamBImg : ElfImage :=
  match ElfImage.parse streamBElf with | .ok img => img | .error _ => default

private theorem streamAElf_parse : ElfImage.parse streamAElf = .ok streamAImg := by
  have h : (ElfImage.parse streamAElf).isOk = true := by decide +kernel
  unfold streamAImg
  cases hE : ElfImage.parse streamAElf with
  | error e => rw [hE] at h; cases h
  | ok img => rfl

private theorem streamBElf_parse : ElfImage.parse streamBElf = .ok streamBImg := by
  have h : (ElfImage.parse streamBElf).isOk = true := by decide +kernel
  unfold streamBImg
  cases hE : ElfImage.parse streamBElf with
  | error e => rw [hE] at h; cases h
  | ok img => rfl

private theorem streamAImg_props :
    streamAImg.WellFormed = true ∧ streamAImg.entry = pilotEntry ∧
    streamAImg.brkStart = pilotBrkStart ∧
    PilotBufReady ⟨Snapshot.loadCellAt streamAImg.segments⟩ := by
  unfold PilotBufReady; decide +kernel

private theorem streamBImg_props :
    streamBImg.WellFormed = true ∧ streamBImg.entry = pilotEntry ∧
    streamBImg.brkStart = pilotBrkStart ∧
    PilotBufReady ⟨Snapshot.loadCellAt streamBImg.segments⟩ := by
  unfold PilotBufReady; decide +kernel

private theorem streamAImg_fetches :
    let m : Memory := ⟨Snapshot.loadCellAt streamAImg.segments⟩
    Program.pureMem.fetchMem m 0x400100#64 = some (.moveWide .W64 .MOVZ Reg.x3 0x41#16 16) ∧
    Program.pureMem.fetchMem m 0x400104#64 = some (.moveWide .W64 .MOVZ Reg.x0 0x41#16 0) ∧
    Program.pureMem.fetchMem m 0x400108#64 = some (.str .B8 Reg.x0 (.Offset Reg.x3 0#64)) ∧
    Program.pureMem.fetchMem m 0x40010c#64 = some (.moveWide .W64 .MOVZ Reg.x1 0x41#16 16) ∧
    Program.pureMem.fetchMem m 0x400110#64 = some (.moveWide .W64 .MOVZ Reg.x2 1#16 0) ∧
    Program.pureMem.fetchMem m 0x400114#64 = some (.moveWide .W64 .MOVZ Reg.x8 64#16 0) ∧
    Program.pureMem.fetchMem m 0x400118#64 = some (.moveWide .W64 .MOVZ Reg.x0 1#16 0) ∧
    Program.pureMem.fetchMem m 0x40011c#64 = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m 0x400120#64 = some (.b 0xfffffffffffffff8#64) := by
  decide +kernel

private theorem streamBImg_fetches :
    let m : Memory := ⟨Snapshot.loadCellAt streamBImg.segments⟩
    Program.pureMem.fetchMem m 0x400100#64 = some (.moveWide .W64 .MOVZ Reg.x3 0x41#16 16) ∧
    Program.pureMem.fetchMem m 0x400104#64 = some (.moveWide .W64 .MOVZ Reg.x0 0x41#16 0) ∧
    Program.pureMem.fetchMem m 0x400108#64 = some (.str .B8 Reg.x0 (.Offset Reg.x3 0#64)) ∧
    Program.pureMem.fetchMem m 0x40010c#64 = some (.str .B8 Reg.x0 (.Offset Reg.x3 1#64)) ∧
    Program.pureMem.fetchMem m 0x400110#64 = some (.moveWide .W64 .MOVZ Reg.x1 0x41#16 16) ∧
    Program.pureMem.fetchMem m 0x400114#64 = some (.moveWide .W64 .MOVZ Reg.x2 2#16 0) ∧
    Program.pureMem.fetchMem m 0x400118#64 = some (.moveWide .W64 .MOVZ Reg.x8 64#16 0) ∧
    Program.pureMem.fetchMem m 0x40011c#64 = some (.moveWide .W64 .MOVZ Reg.x0 1#16 0) ∧
    Program.pureMem.fetchMem m 0x400120#64 = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m 0x400124#64 = some (.b 0xfffffffffffffff8#64) := by
  decide +kernel

/-! ## 2. Trace Projection & Loop-State Helpers -/

private theorem trace_wrapSvc_retVal (s : State) (m : Memory) (os : LinuxOsState) (ret : BitVec 64) :
    (wrapSvcState s (applySyscallResult s (.retVal m os ret))).trace = os.trace := rfl

private theorem status_wrapSvc_retVal (s : State) (m : Memory) (os : LinuxOsState) (ret : BitVec 64) :
    (wrapSvcState s (applySyscallResult s (.retVal m os ret))).status = s.status := rfl

private theorem trace_appendTrace (os : LinuxOsState) (tr : List TraceEvent) :
    (os.appendTrace tr).trace = os.trace ++ tr := rfl

private theorem pc_setPC (s : State) (v : BitVec 64) : (s.setPC v).pc = v := rfl
private theorem status_setPC (s : State) (v : BitVec 64) : (s.setPC v).status = s.status := rfl
private theorem mem_setPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl
private theorem readReg64_setPC (s : State) (v : BitVec 64) (r : Reg) :
    (s.setPC v).readReg64 r = s.readReg64 r := rfl
private theorem trace_setPC (s : State) (v : BitVec 64) : (s.setPC v).trace = s.trace := rfl
private theorem os_setPC (s : State) (v : BitVec 64) : (s.setPC v).os = s.os := rfl

private theorem status_writeReg64_adv (s : State) (r : Reg) (v : BitVec 64) :
    ((s.writeReg64 r v).advancePC).status = s.status := rfl
private theorem status_setMem_adv (s : State) (m : Memory) :
    ((s.setMem m).advancePC).status = s.status := rfl
private theorem trace_writeReg64_adv (s : State) (r : Reg) (v : BitVec 64) :
    ((s.writeReg64 r v).advancePC).trace = s.trace := rfl
private theorem trace_setMem_adv (s : State) (m : Memory) :
    ((s.setMem m).advancePC).trace = s.trace := rfl
private theorem mem_writeReg64_adv (s : State) (r : Reg) (v : BitVec 64) :
    ((s.writeReg64 r v).advancePC).mem = s.mem := rfl
private theorem mem_setMem_adv (s : State) (m : Memory) :
    ((s.setMem m).advancePC).mem = m := rfl
private theorem readReg64_setMem_adv (s : State) (m : Memory) (r : Reg) :
    ((s.setMem m).advancePC).readReg64 r = s.readReg64 r := rfl
private theorem pilotBufAddr_add_one : pilotBufAddr + 1#64 = 0x410001#64 := by decide +kernel

private theorem projectTrace_append_stdout1 (tr : List TraceEvent) (b : BitVec 8) :
    Observer.stdio.projectTrace (tr ++ [.writeByte .stdout b]) =
      Observer.stdio.projectTrace tr ++ [.stdout b] := by
  rw [projectTrace_append]
  rfl

private theorem projectTrace_append_stdout2 (tr : List TraceEvent) (b1 b2 : BitVec 8) :
    Observer.stdio.projectTrace (tr ++ [.writeByte .stdout b1, .writeByte .stdout b2]) =
      Observer.stdio.projectTrace tr ++ [.stdout b1, .stdout b2] := by
  rw [projectTrace_append]
  rfl

private theorem replicate_add_two {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 2) x = List.replicate n x ++ [x, x] := by
  rw [show n + 2 = (n + 1) + 1 by omega, List.replicate_succ', List.replicate_succ',
      List.append_assoc]
  rfl

private theorem list_replicate_eq_range_map {α : Type} (m : Nat) (x : α) :
    List.replicate m x = (List.range m).map (fun _ => x) := by
  induction m with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih, List.map_singleton, List.replicate_succ']

private theorem not_terminated_of_running {s : State} {out : ProcessOutcome}
    (hrun : s.status = .Running) (hTerm : ProcessTerminatedOutcome s out) : False := by
  rcases hTerm with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> dsimp only [arm64Machine] at h <;> rw [hrun] at h <;> cases h

/-! ## 3. Reference Binary `A` Execution (Prologue & 1B Loop Cycle) -/

/-- Loop-header invariant for `streamAElf` at `pc = 0x400118`. -/
private structure LoopReadyA (s : State) : Prop where
  run : s.status = .Running
  pc  : s.pc = 0x400118#64
  rx  : PilotRxLoaded streamAImg s.mem
  buf : PilotBufReady s.mem
  b0  : s.mem.read8 pilotBufAddr = 0x41#8
  x1  : s.readReg64 Reg.x1 = pilotBufAddr
  x2  : s.readReg64 Reg.x2 = 1#64
  x8  : s.readReg64 Reg.x8 = SYS_WRITE
  open1 : StdoutOpen s.os.fs

private theorem streamA_prologue {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hload : streamAImg.loadState inputs = .ok s0) :
    ∃ sHdr, StepsPlus Program.pureMem s0 sHdr ∧
      LoopReadyA sHdr ∧
      Observer.stdio.projectTrace sHdr.trace = [] := by
  have hbrk : streamAImg.brkStart.toNat ≤ STACK_BASE_MIN := by
    rw [streamAImg_props.2.2.1]; decide +kernel
  have hp := loadState_state_props hvalid hbrk hload
  have hCells : ∀ a : BitVec 64, a.toNat < STACK_BASE_MIN →
      s0.mem.cells a = Snapshot.loadCellAt streamAImg.segments a :=
    fun a ha => loadState_cell_lt_stackBase hvalid hbrk hload ha
  have hRx0 : PilotRxLoaded streamAImg s0.mem := pilotRxLoaded_of_segments hCells
  have hBuf0 : PilotBufReady s0.mem := pilotBufReady_of_segments hCells streamAImg_props.2.2.2
  have hrun0 : s0.status = .Running := hp.2.1
  have hpc0 : s0.pc = 0x400100#64 := hp.2.2.1.trans streamAImg_props.2.1
  have htr0 : s0.trace = [] := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hf := streamAImg_fetches
  let s1 := (s0.writeReg64 Reg.x3 0x410000#64).advancePC
  let s2 := (s1.writeReg64 Reg.x0 0x41#64).advancePC
  let s3 := (s2.setMem (s2.mem.write8 pilotBufAddr 0x41#8)).advancePC
  let s4 := (s3.writeReg64 Reg.x1 0x410000#64).advancePC
  let s5 := (s4.writeReg64 Reg.x2 1#64).advancePC
  let s6 := (s5.writeReg64 Reg.x8 64#64).advancePC
  have hrun1 : s1.status = .Running := hrun0
  have hrun2 : s2.status = .Running := hrun1
  have hrun3 : s3.status = .Running := hrun2
  have hrun4 : s4.status = .Running := hrun3
  have hrun5 : s5.status = .Running := hrun4
  have hrun6 : s6.status = .Running := hrun5
  have hpc1 : s1.pc = 0x400104#64 := by rw [pc_writeReg64_adv, hpc0]; decide +kernel
  have hpc2 : s2.pc = 0x400108#64 := by rw [pc_writeReg64_adv, hpc1]; decide +kernel
  have hpc3 : s3.pc = 0x40010c#64 := by rw [pc_setMem_adv, hpc2]; decide +kernel
  have hpc4 : s4.pc = 0x400110#64 := by rw [pc_writeReg64_adv, hpc3]; decide +kernel
  have hpc5 : s5.pc = 0x400114#64 := by rw [pc_writeReg64_adv, hpc4]; decide +kernel
  have hpc6 : s6.pc = 0x400118#64 := by rw [pc_writeReg64_adv, hpc5]; decide +kernel
  have hRx1 : PilotRxLoaded streamAImg s1.mem := hRx0
  have hRx2 : PilotRxLoaded streamAImg s2.mem := hRx1
  have hRx3 : PilotRxLoaded streamAImg s3.mem :=
    pilotRxLoaded_write8_of_ge hRx2 (by decide +kernel) 0x41#8
  have hRx4 : PilotRxLoaded streamAImg s4.mem := hRx3
  have hRx5 : PilotRxLoaded streamAImg s5.mem := hRx4
  have hRx6 : PilotRxLoaded streamAImg s6.mem := hRx5
  have hBuf2 : PilotBufReady s2.mem := hBuf0
  have hBuf3 : PilotBufReady s3.mem := pilotBufReady_write8 hBuf2 0x41#8
  have hBuf6 : PilotBufReady s6.mem := hBuf3
  have hs0 : Step Program.pureMem s0 s1 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx0 (pc := 0x400100#64) (by decide +kernel) (by decide +kernel)).trans hf.1
    rw [← hpc0] at hF
    rw [step_pure_iff hrun0 hF (by decide), exec_movz_x_eq _ _ _ _ 0x410000#64 (by decide +kernel)]
  have hs1 : Step Program.pureMem s1 s2 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx1 (pc := 0x400104#64) (by decide +kernel) (by decide +kernel)).trans hf.2.1
    rw [← hpc1] at hF
    rw [step_pure_iff hrun1 hF (by decide), exec_movz_x_eq _ _ _ _ 0x41#64 (by decide +kernel)]
  have hs2 : Step Program.pureMem s2 s3 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx2 (pc := 0x400108#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.1
    rw [← hpc2] at hF
    have hx3 : s2.readReg64 Reg.x3 + 0#64 = pilotBufAddr := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide), BitVec.add_zero]; rfl
    have hx0 : (s2.readReg64 Reg.x0).setWidth 8 = 0x41#8 := by
      rw [readReg64_writeReg64_eq _ (by decide)]; decide +kernel
    rw [step_pure_iff hrun2 hF (by decide),
      exec_strb_imm _ _ _ _ (by decide) (by rw [hx3]; exact pilotBufReady_canWrite1 hBuf2)]
    rw [hx3, hx0]
  have hs3 : Step Program.pureMem s3 s4 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx3 (pc := 0x40010c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.1
    rw [← hpc3] at hF
    rw [step_pure_iff hrun3 hF (by decide), exec_movz_x_eq _ _ _ _ 0x410000#64 (by decide +kernel)]
  have hs4 : Step Program.pureMem s4 s5 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx4 (pc := 0x400110#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.1
    rw [← hpc4] at hF
    rw [step_pure_iff hrun4 hF (by decide), exec_movz_x_eq _ _ _ _ 1#64 (by decide +kernel)]
  have hs5 : Step Program.pureMem s5 s6 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx5 (pc := 0x400114#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.1
    rw [← hpc5] at hF
    rw [step_pure_iff hrun5 hF (by decide), exec_movz_x_eq _ _ _ _ 64#64 (by decide +kernel)]
  have hb0 : s6.mem.read8 pilotBufAddr = 0x41#8 := read8_write8_eq s2.mem pilotBufAddr 0x41#8
  have hx1 : s6.readReg64 Reg.x1 = pilotBufAddr := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_eq _ (by decide)]; rfl
  have hx2 : s6.readReg64 Reg.x2 = 1#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
  have hx8 : s6.readReg64 Reg.x8 = SYS_WRITE := readReg64_writeReg64_eq _ (by decide) _
  have htr1 : s1.trace = [] := htr0
  have htr2 : s2.trace = [] := htr1
  have htr3 : s3.trace = [] := htr2
  have htr4 : s4.trace = [] := htr3
  have htr5 : s5.trace = [] := htr4
  have htr6_raw : s6.trace = [] := htr5
  have htr6 : Observer.stdio.projectTrace s6.trace = [] := by rw [htr6_raw]; rfl
  have hopen6 : StdoutOpen s6.os.fs := by
    change StdoutOpen s0.fs
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact stdoutOpen_initFsState _
  exact ⟨s6, .step hs0 (.step hs1 (.step hs2 (.step hs3 (.step hs4 (.single hs5))))),
    ⟨hrun6, hpc6, hRx6, hBuf6, hb0, hx1, hx2, hx8, hopen6⟩, htr6⟩

/-- One 3-instruction loop iteration of `streamAElf` emits one `'A'` (`0x41#8`) on `stdout`. -/
private theorem streamA_loop_cycle {s : State} (h : LoopReadyA s) :
    ∃ s', StepsPlus Program.pureMem s s' ∧
      LoopReadyA s' ∧
      Observer.stdio.projectTrace s'.trace =
        Observer.stdio.projectTrace s.trace ++ [.stdout 0x41#8] := by
  have hf := streamAImg_fetches
  let s1 := (s.writeReg64 Reg.x0 1#64).advancePC
  let s2 := wrapSvcState s1 (applySyscallResult s1
    (AsmCore.SyscallResult.retVal s1.mem
      (s1.os.appendTrace [.writeByte .stdout 0x41#8]) (BitVec.ofNat 64 1)))
  let s3 := s2.setPC (s2.pc + 0xfffffffffffffff8#64)
  have hrun1 : s1.status = .Running := h.run
  have hrun2 : s2.status = .Running := (status_wrapSvc_retVal s1 s1.mem _ _).trans hrun1
  have hrun3 : s3.status = .Running := (status_setPC s2 _).trans hrun2
  have hpc1 : s1.pc = 0x40011c#64 := by rw [pc_writeReg64_adv, h.pc]; decide +kernel
  have hpc2 : s2.pc = 0x400120#64 := by rw [pc_wrapSvc_retVal, hpc1]; decide +kernel
  have hpc3 : s3.pc = 0x400118#64 := by rw [pc_setPC, hpc2]; decide +kernel
  have hRx1 : PilotRxLoaded streamAImg s1.mem := h.rx
  have hRx2 : PilotRxLoaded streamAImg s2.mem := pilotRxLoaded_wrapSvc hRx1 hRx1
  have hRx3 : PilotRxLoaded streamAImg s3.mem := by rw [mem_setPC]; exact hRx2
  have hBuf1 : PilotBufReady s1.mem := h.buf
  have hBuf2 : PilotBufReady s2.mem := pilotBufReady_wrapSvc hBuf1 hBuf1
  have hBuf3 : PilotBufReady s3.mem := by rw [mem_setPC]; exact hBuf2
  have hs0 : Step Program.pureMem s s1 := by
    have hF := (fetchMem_of_pilotRxLoaded h.rx (pc := 0x400118#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.1
    rw [← h.pc] at hF
    rw [step_pure_iff h.run hF (by decide), exec_movz_x_eq _ _ _ _ 1#64 (by decide +kernel)]
  have hs1 : Step Program.pureMem s1 s2 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx1 (pc := 0x40011c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.1
    rw [← hpc1] at hF
    have hx8 : s1.readReg64 Reg.x8 = SYS_WRITE := by
      rw [readReg64_writeReg64_ne _ (by decide)]; exact h.x8
    have hx0 : s1.readReg64 Reg.x0 = 1#64 := readReg64_writeReg64_eq _ (by decide) _
    have hx1 : s1.readReg64 Reg.x1 = pilotBufAddr := by
      rw [readReg64_writeReg64_ne _ (by decide)]; exact h.x1
    have hx2 : s1.readReg64 Reg.x2 = BitVec.ofNat 64 1 := by
      rw [readReg64_writeReg64_ne _ (by decide)]; exact h.x2
    have hrb : s1.mem.readBytes pilotBufAddr 1 = [0x41#8] := by
      change [s.mem.read8 pilotBufAddr] = [0x41#8]; rw [h.b0]
    rw [step_write_stdout_iff hrun1 hF hx8 hx0 hx1 hx2 (by omega) (by decide +kernel)
      (by decide +kernel) (pilotBufReady_canRead1 hBuf1) h.open1, hrb]
    simp only [TraceEvent.ofBytes, List.map_cons, List.map_nil]
    exact ⟨s1.sve, rfl, rfl⟩
  have hs2 : Step Program.pureMem s2 s3 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx2 (pc := 0x400120#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2
    rw [← hpc2] at hF
    rw [step_pure_iff hrun2 hF (by decide), exec_b_imm]
  have hb0' : s3.mem.read8 pilotBufAddr = 0x41#8 := by
    rw [mem_setPC, wrapSvcState_read8_of_rw hBuf1.1]; exact h.b0
  have hx1' : s3.readReg64 Reg.x1 = pilotBufAddr := by
    rw [readReg64_setPC, readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide),
        readReg64_writeReg64_ne _ (by decide)]
    exact h.x1
  have hx2' : s3.readReg64 Reg.x2 = 1#64 := by
    rw [readReg64_setPC, readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide),
        readReg64_writeReg64_ne _ (by decide)]
    exact h.x2
  have hx8' : s3.readReg64 Reg.x8 = SYS_WRITE := by
    rw [readReg64_setPC, readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide),
        readReg64_writeReg64_ne _ (by decide)]
    exact h.x8
  have htr' : Observer.stdio.projectTrace s3.trace =
      Observer.stdio.projectTrace s.trace ++ [.stdout 0x41#8] := by
    rw [trace_setPC, trace_wrapSvc_retVal, trace_appendTrace]
    exact projectTrace_append_stdout1 s.trace 0x41#8
  have hopen3 : StdoutOpen s3.os.fs := by
    have hfs3 : s3.os.fs = s.os.fs := rfl
    rw [hfs3]; exact h.open1
  exact ⟨s3, .step hs0 (.step hs1 (.single hs2)),
    ⟨hrun3, hpc3, hRx3, hBuf3, hb0', hx1', hx2', hx8', hopen3⟩, htr'⟩

/-- Two consecutive loop iterations of `streamAElf` (`6` instructions) emit `[.stdout 0x41#8, .stdout 0x41#8]`. -/
private theorem streamA_two_cycles {s : State} (h : LoopReadyA s) :
    ∃ s', StepsPlus Program.pureMem s s' ∧
      LoopReadyA s' ∧
      Observer.stdio.projectTrace s'.trace =
        Observer.stdio.projectTrace s.trace ++ [.stdout 0x41#8, .stdout 0x41#8] := by
  obtain ⟨s1, hst1, h1, htr1⟩ := streamA_loop_cycle h
  obtain ⟨s2, hst2, h2, htr2⟩ := streamA_loop_cycle h1
  refine ⟨s2, hst1.trans hst2, h2, ?_⟩
  rw [htr2, htr1, List.append_assoc]; rfl

/-! ## 4. Candidate Binary `B` Execution (Prologue & 2B Batched Loop) -/

/-- Loop-header invariant for `streamBElf` at `pc = 0x40011c`. -/
private structure LoopReadyB (s : State) : Prop where
  run : s.status = .Running
  pc  : s.pc = 0x40011c#64
  rx  : PilotRxLoaded streamBImg s.mem
  buf : PilotBufReady s.mem
  b0  : s.mem.read8 pilotBufAddr = 0x41#8
  b1  : s.mem.read8 (pilotBufAddr + 1#64) = 0x41#8
  x1  : s.readReg64 Reg.x1 = pilotBufAddr
  x2  : s.readReg64 Reg.x2 = 2#64
  x8  : s.readReg64 Reg.x8 = SYS_WRITE
  open1 : StdoutOpen s.os.fs

/-- Loop mid-state 1 of `streamBElf` at `pc = 0x400120` (after `movz x0, #1`, before `svc #0`). -/
private structure LoopMid1B (s : State) : Prop where
  run : s.status = .Running
  pc  : s.pc = 0x400120#64
  rx  : PilotRxLoaded streamBImg s.mem
  buf : PilotBufReady s.mem
  b0  : s.mem.read8 pilotBufAddr = 0x41#8
  b1  : s.mem.read8 (pilotBufAddr + 1#64) = 0x41#8
  x0  : s.readReg64 Reg.x0 = 1#64
  x1  : s.readReg64 Reg.x1 = pilotBufAddr
  x2  : s.readReg64 Reg.x2 = 2#64
  x8  : s.readReg64 Reg.x8 = SYS_WRITE
  open1 : StdoutOpen s.os.fs

/-- Loop mid-state 2 of `streamBElf` at `pc = 0x400124` (after `svc #0`, before `b -2`). -/
private structure LoopMid2B (s : State) : Prop where
  run : s.status = .Running
  pc  : s.pc = 0x400124#64
  rx  : PilotRxLoaded streamBImg s.mem
  buf : PilotBufReady s.mem
  b0  : s.mem.read8 pilotBufAddr = 0x41#8
  b1  : s.mem.read8 (pilotBufAddr + 1#64) = 0x41#8
  x1  : s.readReg64 Reg.x1 = pilotBufAddr
  x2  : s.readReg64 Reg.x2 = 2#64
  x8  : s.readReg64 Reg.x8 = SYS_WRITE
  open1 : StdoutOpen s.os.fs

private def loopBStep0 (s : State) : State :=
  (s.writeReg64 Reg.x0 1#64).advancePC

private def loopBStep1 (s : State) : State :=
  wrapSvcState s (applySyscallResult s
    (AsmCore.SyscallResult.retVal s.mem
      (s.os.appendTrace [.writeByte .stdout 0x41#8, .writeByte .stdout 0x41#8])
      (BitVec.ofNat 64 2)))

private def loopBStep2 (s : State) : State :=
  s.setPC (s.pc + 0xfffffffffffffff8#64)

private theorem streamB_step0 {s : State} (h : LoopReadyB s) :
    (∀ s', Step Program.pureMem s s' ↔ s' = loopBStep0 s) ∧
    LoopMid1B (loopBStep0 s) ∧
    (loopBStep0 s).trace = s.trace := by
  have hf := streamBImg_fetches
  have huniq : ∀ s', Step Program.pureMem s s' ↔ s' = loopBStep0 s := by
    intro s'
    have hF := (fetchMem_of_pilotRxLoaded h.rx (pc := 0x40011c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.1
    rw [← h.pc] at hF
    rw [step_pure_iff h.run hF (by decide), exec_movz_x_eq _ _ _ _ 1#64 (by decide +kernel)]
    rfl
  have hrun1 : (loopBStep0 s).status = .Running := h.run
  have hpc1 : (loopBStep0 s).pc = 0x400120#64 := by
    dsimp only [loopBStep0]; rw [pc_writeReg64_adv, h.pc]; decide +kernel
  have hx0 : (loopBStep0 s).readReg64 Reg.x0 = 1#64 := readReg64_writeReg64_eq _ (by decide) _
  have hx1 : (loopBStep0 s).readReg64 Reg.x1 = pilotBufAddr := by
    dsimp only [loopBStep0]; rw [readReg64_writeReg64_ne _ (by decide)]; exact h.x1
  have hx2 : (loopBStep0 s).readReg64 Reg.x2 = 2#64 := by
    dsimp only [loopBStep0]; rw [readReg64_writeReg64_ne _ (by decide)]; exact h.x2
  have hx8 : (loopBStep0 s).readReg64 Reg.x8 = SYS_WRITE := by
    dsimp only [loopBStep0]; rw [readReg64_writeReg64_ne _ (by decide)]; exact h.x8
  have hopen1 : StdoutOpen (loopBStep0 s).os.fs := by
    have hfs1 : (loopBStep0 s).os.fs = s.os.fs := rfl
    rw [hfs1]; exact h.open1
  exact ⟨huniq, ⟨hrun1, hpc1, h.rx, h.buf, h.b0, h.b1, hx0, hx1, hx2, hx8, hopen1⟩, rfl⟩

private theorem streamB_step1 {s : State} (h : LoopMid1B s) :
    (∀ s', Step Program.pureMem s s' ↔
      ∃ sve' : SveState, sve'.vlLen = s.sve.vlLen ∧ s' = { loopBStep1 s with sve := sve' }) ∧
    (∀ sve' : SveState, LoopMid2B { loopBStep1 s with sve := sve' }) ∧
    Observer.stdio.projectTrace (loopBStep1 s).trace =
      Observer.stdio.projectTrace s.trace ++ [.stdout 0x41#8, .stdout 0x41#8] := by
  have hf := streamBImg_fetches
  have huniq : ∀ s', Step Program.pureMem s s' ↔
      ∃ sve' : SveState, sve'.vlLen = s.sve.vlLen ∧ s' = { loopBStep1 s with sve := sve' } := by
    intro s'
    have hF := (fetchMem_of_pilotRxLoaded h.rx (pc := 0x400120#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.1
    rw [← h.pc] at hF
    have hx2 : s.readReg64 Reg.x2 = BitVec.ofNat 64 2 := h.x2
    have hrb : s.mem.readBytes pilotBufAddr 2 = [0x41#8, 0x41#8] := by
      change [s.mem.read8 pilotBufAddr, s.mem.read8 (pilotBufAddr + 1#64)] = [0x41#8, 0x41#8]
      rw [h.b0, h.b1]
    rw [step_write_stdout_iff h.run hF h.x8 h.x0 h.x1 hx2 (by omega) (by decide +kernel)
      (by decide +kernel) (pilotBufReady_canRead2 h.buf) h.open1, hrb]
    dsimp only [loopBStep1]
    simp only [TraceEvent.ofBytes, List.map_cons, List.map_nil]
  have hrun2 : (loopBStep1 s).status = .Running := by
    dsimp only [loopBStep1]; rw [status_wrapSvc_retVal]; exact h.run
  have hpc2 : (loopBStep1 s).pc = 0x400124#64 := by
    dsimp only [loopBStep1]; rw [pc_wrapSvc_retVal, h.pc]; decide +kernel
  have hRx2 : PilotRxLoaded streamBImg (loopBStep1 s).mem := pilotRxLoaded_wrapSvc h.rx h.rx
  have hBuf2 : PilotBufReady (loopBStep1 s).mem := pilotBufReady_wrapSvc h.buf h.buf
  have hb0' : (loopBStep1 s).mem.read8 pilotBufAddr = 0x41#8 := by
    dsimp only [loopBStep1]; rw [wrapSvcState_read8_of_rw h.buf.1]; exact h.b0
  have hb1' : (loopBStep1 s).mem.read8 (pilotBufAddr + 1#64) = 0x41#8 := by
    dsimp only [loopBStep1]; rw [wrapSvcState_read8_of_rw h.buf.2.2.1]; exact h.b1
  have hx1' : (loopBStep1 s).readReg64 Reg.x1 = pilotBufAddr := by
    dsimp only [loopBStep1]; rw [readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide)]; exact h.x1
  have hx2' : (loopBStep1 s).readReg64 Reg.x2 = 2#64 := by
    dsimp only [loopBStep1]; rw [readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide)]; exact h.x2
  have hx8' : (loopBStep1 s).readReg64 Reg.x8 = SYS_WRITE := by
    dsimp only [loopBStep1]; rw [readReg64_wrapSvc_retVal_ne _ _ _ _ (by decide)]; exact h.x8
  have htr' : Observer.stdio.projectTrace (loopBStep1 s).trace =
      Observer.stdio.projectTrace s.trace ++ [.stdout 0x41#8, .stdout 0x41#8] := by
    dsimp only [loopBStep1]
    rw [trace_wrapSvc_retVal, trace_appendTrace]
    exact projectTrace_append_stdout2 s.trace 0x41#8 0x41#8
  have hopen2 : StdoutOpen (loopBStep1 s).os.fs := by
    have hfs2 : (loopBStep1 s).os.fs = s.os.fs := rfl
    rw [hfs2]; exact h.open1
  exact ⟨huniq, fun _ => ⟨hrun2, hpc2, hRx2, hBuf2, hb0', hb1', hx1', hx2', hx8', hopen2⟩, htr'⟩

private theorem streamB_step2 {s : State} (h : LoopMid2B s) :
    (∀ s', Step Program.pureMem s s' ↔ s' = loopBStep2 s) ∧
    LoopReadyB (loopBStep2 s) ∧
    (loopBStep2 s).trace = s.trace := by
  have hf := streamBImg_fetches
  have huniq : ∀ s', Step Program.pureMem s s' ↔ s' = loopBStep2 s := by
    intro s'
    have hF := (fetchMem_of_pilotRxLoaded h.rx (pc := 0x400124#64)
      (by simp) (by simp)).trans hf.2.2.2.2.2.2.2.2.2
    rw [← h.pc] at hF
    rw [step_pure_iff h.run hF (by intro hc; cases hc), exec_b_imm]
    rfl
  have hrun3 : (loopBStep2 s).status = .Running := by
    dsimp only [loopBStep2]; exact (status_setPC s _).trans h.run
  have hpc3 : (loopBStep2 s).pc = 0x40011c#64 := by
    dsimp only [loopBStep2]; rw [pc_setPC, h.pc]; bv_omega
  have hRx3 : PilotRxLoaded streamBImg (loopBStep2 s).mem := by
    dsimp only [loopBStep2]; rw [mem_setPC]; exact h.rx
  have hBuf3 : PilotBufReady (loopBStep2 s).mem := by
    dsimp only [loopBStep2]; rw [mem_setPC]; exact h.buf
  have hb0' : (loopBStep2 s).mem.read8 pilotBufAddr = 0x41#8 := by
    dsimp only [loopBStep2]; rw [mem_setPC]; exact h.b0
  have hb1' : (loopBStep2 s).mem.read8 (pilotBufAddr + 1#64) = 0x41#8 := by
    dsimp only [loopBStep2]; rw [mem_setPC]; exact h.b1
  have hx1' : (loopBStep2 s).readReg64 Reg.x1 = pilotBufAddr := by
    dsimp only [loopBStep2]; rw [readReg64_setPC]; exact h.x1
  have hx2' : (loopBStep2 s).readReg64 Reg.x2 = 2#64 := by
    dsimp only [loopBStep2]; rw [readReg64_setPC]; exact h.x2
  have hx8' : (loopBStep2 s).readReg64 Reg.x8 = SYS_WRITE := by
    dsimp only [loopBStep2]; rw [readReg64_setPC]; exact h.x8
  have htr3 : (loopBStep2 s).trace = s.trace := by
    dsimp only [loopBStep2]; exact trace_setPC s _
  have hopen3 : StdoutOpen (loopBStep2 s).os.fs := by
    dsimp only [loopBStep2]; rw [os_setPC]; exact h.open1
  exact ⟨huniq, ⟨hrun3, hpc3, hRx3, hBuf3, hb0', hb1', hx1', hx2', hx8', hopen3⟩, htr3⟩

/-- Prologue summary exposing `LoopReadyB` and empty trace across all 8 states of the prologue chain. -/
private structure StreamBPrologue (s0 : State) where
  sHdr     : State
  chain    : DetChain s0 sHdr 7
  ready    : LoopReadyB sHdr
  trEmpty  : ∀ i : Fin 8, (chain.states i).trace = []

private def mkStreamBPrologue {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hload : streamBImg.loadState inputs = .ok s0) :
    StreamBPrologue s0 := by
  have hbrk : streamBImg.brkStart.toNat ≤ STACK_BASE_MIN := by
    rw [streamBImg_props.2.2.1]; decide +kernel
  have hp := loadState_state_props hvalid hbrk hload
  have hCells : ∀ a : BitVec 64, a.toNat < STACK_BASE_MIN →
      s0.mem.cells a = Snapshot.loadCellAt streamBImg.segments a :=
    fun a ha => loadState_cell_lt_stackBase hvalid hbrk hload ha
  have hRx0 : PilotRxLoaded streamBImg s0.mem := pilotRxLoaded_of_segments hCells
  have hBuf0 : PilotBufReady s0.mem := pilotBufReady_of_segments hCells streamBImg_props.2.2.2
  have hrun0 : s0.status = .Running := hp.2.1
  have hpc0 : s0.pc = 0x400100#64 := hp.2.2.1.trans streamBImg_props.2.1
  have htr0 : s0.trace = [] := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hf := streamBImg_fetches
  let s1 := (s0.writeReg64 Reg.x3 0x410000#64).advancePC
  let s2 := (s1.writeReg64 Reg.x0 0x41#64).advancePC
  let s3 := (s2.setMem (s2.mem.write8 0x410000#64 0x41#8)).advancePC
  let s4 := (s3.setMem (s3.mem.write8 0x410001#64 0x41#8)).advancePC
  let s5 := (s4.writeReg64 Reg.x1 0x410000#64).advancePC
  let s6 := (s5.writeReg64 Reg.x2 2#64).advancePC
  let s7 := (s6.writeReg64 Reg.x8 64#64).advancePC
  have hrun1 : s1.status = .Running := (status_writeReg64_adv s0 _ _).trans hrun0
  have hrun2 : s2.status = .Running := (status_writeReg64_adv s1 _ _).trans hrun1
  have hrun3 : s3.status = .Running := (status_setMem_adv s2 _).trans hrun2
  have hrun4 : s4.status = .Running := (status_setMem_adv s3 _).trans hrun3
  have hrun5 : s5.status = .Running := (status_writeReg64_adv s4 _ _).trans hrun4
  have hrun6 : s6.status = .Running := (status_writeReg64_adv s5 _ _).trans hrun5
  have hrun7 : s7.status = .Running := (status_writeReg64_adv s6 _ _).trans hrun6
  have hpc1 : s1.pc = 0x400104#64 := by rw [pc_writeReg64_adv, hpc0]; decide +kernel
  have hpc2 : s2.pc = 0x400108#64 := by rw [pc_writeReg64_adv, hpc1]; decide +kernel
  have hpc3 : s3.pc = 0x40010c#64 := by rw [pc_setMem_adv, hpc2]; decide +kernel
  have hpc4 : s4.pc = 0x400110#64 := by rw [pc_setMem_adv, hpc3]; decide +kernel
  have hpc5 : s5.pc = 0x400114#64 := by rw [pc_writeReg64_adv, hpc4]; decide +kernel
  have hpc6 : s6.pc = 0x400118#64 := by rw [pc_writeReg64_adv, hpc5]; decide +kernel
  have hpc7 : s7.pc = 0x40011c#64 := by rw [pc_writeReg64_adv, hpc6]; decide +kernel
  have hRx1 : PilotRxLoaded streamBImg s1.mem := by rw [mem_writeReg64_adv]; exact hRx0
  have hRx2 : PilotRxLoaded streamBImg s2.mem := by rw [mem_writeReg64_adv]; exact hRx1
  have hRx3 : PilotRxLoaded streamBImg s3.mem := by
    rw [mem_setMem_adv]; exact pilotRxLoaded_write8_of_ge hRx2 (by decide +kernel) 0x41#8
  have hRx4 : PilotRxLoaded streamBImg s4.mem := by
    rw [mem_setMem_adv]; exact pilotRxLoaded_write8_of_ge hRx3 (by decide +kernel) 0x41#8
  have hRx5 : PilotRxLoaded streamBImg s5.mem := by rw [mem_writeReg64_adv]; exact hRx4
  have hRx6 : PilotRxLoaded streamBImg s6.mem := by rw [mem_writeReg64_adv]; exact hRx5
  have hRx7 : PilotRxLoaded streamBImg s7.mem := by rw [mem_writeReg64_adv]; exact hRx6
  have hBuf1 : PilotBufReady s1.mem := by rw [mem_writeReg64_adv]; exact hBuf0
  have hBuf2 : PilotBufReady s2.mem := by rw [mem_writeReg64_adv]; exact hBuf1
  have hBuf3 : PilotBufReady s3.mem := by rw [mem_setMem_adv]; exact pilotBufReady_write8 hBuf2 0x41#8
  have hBuf4 : PilotBufReady s4.mem := by rw [mem_setMem_adv]; exact pilotBufReady_write8 hBuf3 0x41#8
  have hBuf5 : PilotBufReady s5.mem := by rw [mem_writeReg64_adv]; exact hBuf4
  have hBuf6 : PilotBufReady s6.mem := by rw [mem_writeReg64_adv]; exact hBuf5
  have hBuf7 : PilotBufReady s7.mem := by rw [mem_writeReg64_adv]; exact hBuf6
  have hs0 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx0 (pc := 0x400100#64) (by decide +kernel) (by decide +kernel)).trans hf.1
    rw [← hpc0] at hF
    exact step_pure_mod_sve_of_indep (s1 := s1) hrun0 hF rfl
      (exec_movz_x_eq s0 _ _ _ 0x410000#64 (by decide +kernel))
  have hs1 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx1 (pc := 0x400104#64) (by decide +kernel) (by decide +kernel)).trans hf.2.1
    rw [← hpc1] at hF
    exact step_pure_mod_sve_of_indep (s1 := s2) hrun1 hF rfl
      (exec_movz_x_eq s1 _ _ _ 0x41#64 (by decide +kernel))
  have hx3_s2 : s2.readReg64 Reg.x3 = 0x410000#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
  have hx0_s2 : (s2.readReg64 Reg.x0).setWidth 8 = 0x41#8 := by
    rw [readReg64_writeReg64_eq _ (by decide)]; decide +kernel
  have hs2 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx2 (pc := 0x400108#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.1
    rw [← hpc2] at hF
    have haddr : s2.readReg64 Reg.x3 + 0#64 = 0x410000#64 := by
      rw [hx3_s2, BitVec.add_zero]
    exact step_pure_mod_sve_of_indep (s1 := s3) hrun2 hF rfl (by
      rw [exec_strb_imm s2 _ _ _ (by decide) (by rw [haddr]; exact pilotBufReady_canWrite1 hBuf2),
        haddr, hx0_s2])
  have hs3 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx3 (pc := 0x40010c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.1
    rw [← hpc3] at hF
    have haddr : s3.readReg64 Reg.x3 + 1#64 = 0x410001#64 := by
      rw [readReg64_setMem_adv, hx3_s2]; decide +kernel
    have hx0_s3 : (s3.readReg64 Reg.x0).setWidth 8 = 0x41#8 := by
      rw [readReg64_setMem_adv]; exact hx0_s2
    have hcw : s3.mem.canWrite 0x410001#64 1 = true := by
      rw [← pilotBufAddr_add_one]; exact pilotBufReady_canWrite1_off1 hBuf3
    exact step_pure_mod_sve_of_indep (s1 := s4) hrun3 hF rfl (by
      rw [exec_strb_imm s3 _ _ _ (by decide) (by rw [haddr]; exact hcw), haddr, hx0_s3])
  have hs4 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx4 (pc := 0x400110#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.1
    rw [← hpc4] at hF
    exact step_pure_mod_sve_of_indep (s1 := s5) hrun4 hF rfl
      (exec_movz_x_eq s4 _ _ _ 0x410000#64 (by decide +kernel))
  have hs5 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx5 (pc := 0x400114#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.1
    rw [← hpc5] at hF
    exact step_pure_mod_sve_of_indep (s1 := s6) hrun5 hF rfl
      (exec_movz_x_eq s5 _ _ _ 2#64 (by decide +kernel))
  have hs6 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx6 (pc := 0x400118#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.1
    rw [← hpc6] at hF
    exact step_pure_mod_sve_of_indep (s1 := s7) hrun6 hF rfl
      (exec_movz_x_eq s6 _ _ _ 64#64 (by decide +kernel))
  have hb0_s3 : s3.mem.read8 0x410000#64 = 0x41#8 := by
    rw [mem_setMem_adv, read8_write8_eq]
  have hb0_s4 : s4.mem.read8 0x410000#64 = 0x41#8 := by
    rw [mem_setMem_adv, read8_write8_ne _ (by decide +kernel)]; exact hb0_s3
  have hb1_s4 : s4.mem.read8 0x410001#64 = 0x41#8 := by
    rw [mem_setMem_adv, read8_write8_eq]
  have hb0 : s7.mem.read8 pilotBufAddr = 0x41#8 := by
    rw [mem_writeReg64_adv, mem_writeReg64_adv, mem_writeReg64_adv]; exact hb0_s4
  have hb1 : s7.mem.read8 (pilotBufAddr + 1#64) = 0x41#8 := by
    rw [pilotBufAddr_add_one, mem_writeReg64_adv, mem_writeReg64_adv, mem_writeReg64_adv]
    exact hb1_s4
  have hx1 : s7.readReg64 Reg.x1 = pilotBufAddr := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_eq _ (by decide)]; rfl
  have hx2 : s7.readReg64 Reg.x2 = 2#64 := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
  have hx8 : s7.readReg64 Reg.x8 = SYS_WRITE := readReg64_writeReg64_eq _ (by decide) _
  let st : Fin 8 → State := fun i =>
    match i.val with
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6 | _ => s7
  let chain : DetChain s0 s7 7 :=
    { states := st
      h0 := rfl
      hf := rfl
      hstep := fun ⟨v, hv⟩ => by
        match v, hv with
        | 0, _ => exact ⟨hrun0, hs0⟩
        | 1, _ => exact ⟨hrun1, hs1⟩
        | 2, _ => exact ⟨hrun2, hs2⟩
        | 3, _ => exact ⟨hrun3, hs3⟩
        | 4, _ => exact ⟨hrun4, hs4⟩
        | 5, _ => exact ⟨hrun5, hs5⟩
        | 6, _ => exact ⟨hrun6, hs6⟩
        | _ + 7, hv => exact False.elim (by omega) }
  have htr1 : s1.trace = [] := (trace_writeReg64_adv s0 _ _).trans htr0
  have htr2 : s2.trace = [] := (trace_writeReg64_adv s1 _ _).trans htr1
  have htr3 : s3.trace = [] := (trace_setMem_adv s2 _).trans htr2
  have htr4 : s4.trace = [] := (trace_setMem_adv s3 _).trans htr3
  have htr5 : s5.trace = [] := (trace_writeReg64_adv s4 _ _).trans htr4
  have htr6 : s6.trace = [] := (trace_writeReg64_adv s5 _ _).trans htr5
  have htr7 : s7.trace = [] := (trace_writeReg64_adv s6 _ _).trans htr6
  have htrAll : ∀ i : Fin 8, (chain.states i).trace = [] := by
    intro ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact htr0
    | 1, _ => exact htr1
    | 2, _ => exact htr2
    | 3, _ => exact htr3
    | 4, _ => exact htr4
    | 5, _ => exact htr5
    | 6, _ => exact htr6
    | 7, _ => exact htr7
    | _ + 8, hv => exact False.elim (by omega)
  have hopen7 : StdoutOpen s7.os.fs := by
    change StdoutOpen s0.fs
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact stdoutOpen_initFsState _
  exact ⟨s7, chain, ⟨hrun7, hpc7, hRx7, hBuf7, hb0, hb1, hx1, hx2, hx8, hopen7⟩, htrAll⟩

/-! ## 5. Hybrid Simulation (`ObsLag` + Sync Reset) & Refinement Theorem -/

/-- Hybrid stuttering simulation invariant coupling `streamAElf` (1B writes) and `streamBElf`
    (2B batched writes) with explicit `ObsLag` tracking:
    - Prologue (`k = 7 - i`, `i < 7`): `A` waits at `s0A` while `B` runs its 7-instruction setup
      (`LagHolds Observer.stdio (.aheadB [])`); on `i = 6 -> 7`, `A` executes its prologue via
      `StepsPlus` and Sync-Resets to `k = 2`.
    - Loop Phase 0 (`k = 2`): both at loop headers, `LagHolds Observer.stdio (.aheadB [])`.
    - Loop Phase 1 (`k = 1`): `B` after `movz x0, #1`, `LagHolds Observer.stdio (.aheadB [])`.
    - Loop Phase 2 (`k = 0`): `B` after `svc #0` (2B write), `B` is ahead by
      `[.stdout 0x41#8, .stdout 0x41#8]` (`LagHolds Observer.stdio (.aheadB [0x41, 0x41])`); on
      `B`'s back-edge `b -2`, `A` executes 2 loop cycles (`6` insns, `StepsPlus`), draining the
      2-byte lag via `lagHolds_drainB` and Sync-Resetting to `k = 2`. -/
private def StreamSimInv (s0A : State) {s0B : State} (pB : StreamBPrologue s0B)
    (k : Nat) (progA : Bool) (sA sB : State) : Prop :=
  progA = false ∧
  ( (∃ (i : Fin 7) (sve : SveState), sA = s0A ∧
      sB = { pB.chain.states ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ with sve := sve } ∧
      k = 7 - i.val ∧ LagHolds Observer.stdio (.aheadB []) sA sB) ∨
    (k = 2 ∧ LoopReadyA sA ∧ LoopReadyB sB ∧
      LagHolds Observer.stdio (.aheadB []) sA sB) ∨
    (k = 1 ∧ LoopReadyA sA ∧ LoopMid1B sB ∧
      LagHolds Observer.stdio (.aheadB []) sA sB) ∨
    (k = 0 ∧ LoopReadyA sA ∧ LoopMid2B sB ∧
      LagHolds Observer.stdio (.aheadB [.stdout 0x41#8, .stdout 0x41#8]) sA sB) )

private theorem streamSim_isHybridSim {inputs : ProcessInputs} {s0A s0B : State}
    (hvalid : inputs.Valid)
    (hLoadA : streamAImg.loadState inputs = .ok s0A)
    (pB : StreamBPrologue s0B) :
    IsHybridSim (· < ·) Nat.lt_wfRel.wf Observer.stdio
      (StreamSimInv s0A pB) := by
  have hProA := streamA_prologue hvalid hLoadA
  refine ⟨fun _ _ h => h, ?_, ?_, ?_⟩
  · -- `noWrongB`: every reachable state of `B` in `StreamSimInv` is `.Running`.
    intro k progA sA sB ⟨_, hcase⟩
    rcases hcase with ⟨i, _, _, rfl, _, _⟩ | ⟨_, _, hB, _⟩ | ⟨_, _, hB, _⟩ | ⟨_, _, hB, _⟩
    · exact Or.inl (pB.chain.hstep i).1
    · exact Or.inl hB.run
    · exact Or.inl hB.run
    · exact Or.inl hB.run
  · -- `termMatch`: vacuous since `streamBElf` never terminates.
    intro k progA sA sB outB ⟨_, hcase⟩ hTerm
    rcases hcase with ⟨i, _, _, rfl, _, _⟩ | ⟨_, _, hB, _⟩ | ⟨_, _, hB, _⟩ | ⟨_, _, hB, _⟩
    · exact False.elim (not_terminated_of_running (pB.chain.hstep i).1 hTerm)
    · exact False.elim (not_terminated_of_running hB.run hTerm)
    · exact False.elim (not_terminated_of_running hB.run hTerm)
    · exact False.elim (not_terminated_of_running hB.run hTerm)
  · -- `stepMatch`
    intro k progA sA sB hI _
    rcases hI with ⟨rfl, hcase⟩
    rcases hcase with ⟨i, sve, rfl, rfl, rfl, hLag⟩ | ⟨rfl, hA, hB, hLag⟩ |
        ⟨rfl, hA, hB, hLag⟩ | ⟨rfl, hA, hB, hLag⟩
    · -- Case 1: Prologue step `i < 7`.
      have huniq := (pB.chain.hstep i).2 sve
      refine ⟨⟨{ pB.chain.states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ with sve := sve }, huniq.1⟩, ?_⟩
      intro sB' hStep
      obtain ⟨sve', rfl⟩ := huniq.2 sB' hStep
      by_cases hi : i.val + 1 < 7
      · -- Branch 2 (stutter): advance `B` within prologue, `k` drops by 1.
        right
        have hLag' : LagHolds Observer.stdio (.aheadB []) sA
            { pB.chain.states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ with sve := sve' } := by
          simp only [LagHolds, List.append_nil] at hLag ⊢
          change Observer.stdio.projectTrace sA.trace =
            Observer.stdio.projectTrace (pB.chain.states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).trace
          rw [hLag]
          change Observer.stdio.projectTrace (pB.chain.states ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).trace = _
          rw [pB.trEmpty ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
              pB.trEmpty ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩]
        exact ⟨7 - (i.val + 1), false, sA, by omega, Or.inr ⟨rfl, rfl⟩,
          rfl, Or.inl ⟨⟨i.val + 1, hi⟩, sve', rfl, rfl, rfl, hLag'⟩⟩
      · -- Branch 1 (Sync Reset): `i = 6`, `B` enters loop header; `A` runs prologue via `StepsPlus`.
        left
        have h7 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin 8) = ⟨7, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        obtain ⟨sHdrA, hStepsA, hReadyA, hTrA⟩ := hProA
        have hEqB : pB.chain.states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = pB.sHdr := by
          rw [h7]; exact pB.chain.hf
        have hTrB : Observer.stdio.projectTrace
            ({ pB.chain.states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ with sve := sve' } : State).trace = [] := by
          change Observer.stdio.projectTrace
            (pB.chain.states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).trace = []
          rw [pB.trEmpty ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩]; rfl
        have hAlign : Observer.stdio.projectTrace sHdrA.trace =
            Observer.stdio.projectTrace
              ({ pB.chain.states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ with sve := sve' } : State).trace := by
          rw [hTrA, hTrB]
        have hLag' : LagHolds Observer.stdio (.aheadB []) sHdrA
            { pB.chain.states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ with sve := sve' } := by
          simp only [LagHolds, List.append_nil]; exact hAlign
        have hReadyB : LoopReadyB { pB.chain.states ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ with sve := sve' } := by
          rw [hEqB]; exact ⟨pB.ready.run, pB.ready.pc, pB.ready.rx, pB.ready.buf, pB.ready.b0, pB.ready.b1,
            pB.ready.x1, pB.ready.x2, pB.ready.x8, pB.ready.open1⟩
        refine ⟨2, sHdrA, Or.inl hStepsA, hAlign, rfl,
          Or.inr (Or.inl ⟨rfl, hReadyA, hReadyB, hLag'⟩)⟩
    · -- Case 2: Loop Phase 0 (`k = 2`), `B` executes `movz x0, #1` -> Phase 1 (`k = 1`).
      obtain ⟨huniq, hMid1, htr⟩ := streamB_step0 hB
      refine ⟨⟨loopBStep0 sB, (huniq _).2 rfl⟩, ?_⟩
      intro sB' hStep
      have hsB' : sB' = loopBStep0 sB := (huniq sB').1 hStep
      subst hsB'
      right
      have hLag' : LagHolds Observer.stdio (.aheadB []) sA (loopBStep0 sB) := by
        simp only [LagHolds] at hLag ⊢; rw [htr]; exact hLag
      exact ⟨1, false, sA, by omega, Or.inr ⟨rfl, rfl⟩,
        rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hA, hMid1, hLag'⟩))⟩
    · -- Case 3: Loop Phase 1 (`k = 1`), `B` executes `svc #0` (2B write) -> Phase 2 (`k = 0`)
      -- with `ObsLag.aheadB [.stdout 0x41#8, .stdout 0x41#8]`.
      obtain ⟨huniq, hMid2, htr⟩ := streamB_step1 hB
      refine ⟨⟨loopBStep1 sB, (huniq _).2 ⟨sB.sve, rfl, rfl⟩⟩, ?_⟩
      intro sB' hStep
      obtain ⟨sve', _, rfl⟩ := (huniq sB').1 hStep
      right
      have hLag' : LagHolds Observer.stdio (.aheadB [.stdout 0x41#8, .stdout 0x41#8])
          sA { loopBStep1 sB with sve := sve' } := by
        simpa [LagHolds, CpuState.trace] using lagHolds_aheadB_appendB hLag htr
      exact ⟨0, false, sA, by omega, Or.inr ⟨rfl, rfl⟩,
        rfl, Or.inr (Or.inr (Or.inr ⟨rfl, hA, hMid2 sve', hLag'⟩))⟩
    · -- Case 4: Loop Phase 2 (`k = 0`), `B` executes `b -2` back to header; `A` runs 2 loop
      -- cycles (`StepsPlus`), draining `ObsLag.aheadB` via `lagHolds_drainB` and Sync-Resetting!
      obtain ⟨huniq, hReadyB', htrB⟩ := streamB_step2 hB
      refine ⟨⟨loopBStep2 sB, (huniq _).2 rfl⟩, ?_⟩
      intro sB' hStep
      have hsB' : sB' = loopBStep2 sB := (huniq sB').1 hStep
      subst hsB'
      left
      obtain ⟨sA', hStepsA, hReadyA', hTrA⟩ := streamA_two_cycles hA
      have hLagB' : LagHolds Observer.stdio (.aheadB [.stdout 0x41#8, .stdout 0x41#8])
          sA (loopBStep2 sB) := by
        simp only [LagHolds] at hLag ⊢; rw [htrB]; exact hLag
      have hLagDrain : LagHolds Observer.stdio (.aheadB []) sA' (loopBStep2 sB) :=
        lagHolds_drainB (rest := []) (by simpa using hLagB') hTrA
      have hAlign : Observer.stdio.projectTrace sA'.trace =
          Observer.stdio.projectTrace (loopBStep2 sB).trace := by
        simpa [LagHolds] using hLagDrain
      exact ⟨2, sA', Or.inl hStepsA, hAlign, rfl,
        Or.inr (Or.inl ⟨rfl, hReadyA', hReadyB', hLagDrain⟩)⟩

/-- **Pilot 2**: Candidate `streamBElf` (batched 2B stdout writes) refines reference `streamAElf`
    (1B stdout writes) under `Observer.stdio` and `MemLimit.noLimit` (`∞`). -/
public theorem pilot2_streaming_chunking_refines :
    ElfInteractiveRefines streamBElf streamAElf ProcessInputs.Valid Observer.stdio := by
  refine elfInteractiveRefines_of_hybridSim traceMonotone_pureMem streamAImg streamBImg
    streamAElf_parse streamBElf_parse ?_
  intro inputs hvalid
  have hbrkA : streamAImg.brkStart.toNat ≤ STACK_BASE_MIN := by
    rw [streamAImg_props.2.2.1]; decide +kernel
  have hbrkB : streamBImg.brkStart.toNat ≤ STACK_BASE_MIN := by
    rw [streamBImg_props.2.2.1]; decide +kernel
  obtain ⟨s0A, hLoadA, _, _, _, _, _, _, hTrA, _, _⟩ :=
    pilot_load_ok streamAImg_props.1 hbrkA hvalid
  refine ⟨s0A, hLoadA, 0, trivial, fun mB _ => ?_⟩
  have hvalidB := withPhysMem_valid hvalid mB
  obtain ⟨s0B, hLoadB, _, _, _, _, _, _, hTrB, _, _⟩ :=
    pilot_load_ok streamBImg_props.1 hbrkB hvalidB
  let pB := mkStreamBPrologue hvalidB hLoadB
  have hSim := streamSim_isHybridSim hvalid hLoadA pB
  have hInit : StreamSimInv s0A pB 7 false s0A s0B := by
    refine ⟨rfl, Or.inl ⟨⟨0, by omega⟩, s0B.sve, rfl, by rw [pB.chain.h0], rfl, ?_⟩⟩
    simp only [LagHolds, List.append_nil, hTrA, hTrB]
  have hNoW : ∀ tr, ¬ HasBehavior Observer.stdio s0B (.wrong tr) :=
    (hasBehavior_refines_of_hybridSim traceMonotone_pureMem hSim hInit).1
  exact ⟨s0B, hLoadB, hNoW, fun _ _ =>
    ⟨Nat, (· < ·), Nat.lt_wfRel.wf, StreamSimInv s0A pB, 7, hSim, hInit⟩⟩

/-! ## 6. Non-Vacuity Witness (`streamBElf` Exhibits `.reacts (fun _ => .stdout 0x41#8)`) -/

private def streamBLoopHdr (sHdr : State) : Nat → State
  | 0     => sHdr
  | q + 1 => loopBStep2 (loopBStep1 (loopBStep0 (streamBLoopHdr sHdr q)))

private theorem streamBLoopHdr_props {sHdr : State} (h0 : LoopReadyB sHdr)
    (htr0 : Observer.stdio.projectTrace sHdr.trace = []) :
    ∀ q, LoopReadyB (streamBLoopHdr sHdr q) ∧
      Observer.stdio.projectTrace (streamBLoopHdr sHdr q).trace =
        List.replicate (2 * q) (.stdout 0x41#8) := by
  intro q
  induction q with
  | zero => exact ⟨h0, htr0⟩
  | succ n ih =>
      obtain ⟨hR, hTr⟩ := ih
      obtain ⟨_, hM1, htr1⟩ := streamB_step0 hR
      obtain ⟨_, hM2, htr2⟩ := streamB_step1 hM1
      obtain ⟨_, hR', htr3⟩ := streamB_step2 (hM2 (loopBStep1 (loopBStep0 (streamBLoopHdr sHdr n))).sve)
      refine ⟨hR', ?_⟩
      change Observer.stdio.projectTrace (loopBStep2 _).trace = _
      rw [htr3, htr2, htr1, hTr]
      have h2 : 2 * (n + 1) = (2 * n) + 2 := by omega
      rw [h2, replicate_add_two]

private def streamBRun {s0 : State} (pB : StreamBPrologue s0) (n : Nat) : State :=
  if h : n < 7 then
    { pB.chain.states ⟨n, Nat.lt_succ_of_lt h⟩ with sve := s0.sve }
  else
    let q := (n - 7) / 3
    if (n - 7) % 3 = 0 then
      streamBLoopHdr { pB.sHdr with sve := s0.sve } q
    else if (n - 7) % 3 = 1 then
      loopBStep0 (streamBLoopHdr { pB.sHdr with sve := s0.sve } q)
    else
      loopBStep1 (loopBStep0 (streamBLoopHdr { pB.sHdr with sve := s0.sve } q))

private theorem streamBRun_loop0 {s0 : State} (pB : StreamBPrologue s0) (n : Nat)
    (hge : ¬ n < 7) (hm : (n - 7) % 3 = 0) :
    streamBRun pB n = streamBLoopHdr { pB.sHdr with sve := s0.sve } ((n - 7) / 3) := by
  simp only [streamBRun, hge, hm, ↓reduceDIte, ↓reduceIte]

private theorem streamBRun_loop1 {s0 : State} (pB : StreamBPrologue s0) (n : Nat)
    (hge : ¬ n < 7) (hm : (n - 7) % 3 = 1) :
    streamBRun pB n = loopBStep0 (streamBLoopHdr { pB.sHdr with sve := s0.sve } ((n - 7) / 3)) := by
  simp only [streamBRun, hge, hm, ↓reduceDIte, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]

private theorem streamBRun_loop2 {s0 : State} (pB : StreamBPrologue s0) (n : Nat)
    (hge : ¬ n < 7) (hm : (n - 7) % 3 = 2) :
    streamBRun pB n = loopBStep1 (loopBStep0 (streamBLoopHdr { pB.sHdr with sve := s0.sve } ((n - 7) / 3))) := by
  simp only [streamBRun, hge, hm, ↓reduceDIte, show (2 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, ↓reduceIte]

/-- **Non-vacuity witness**: on `pilotWitnessInputs`, `streamBElf` loads cleanly and genuinely
    exhibits the productive infinite reactive stream `.reacts (fun _ => .stdout 0x41#8)`. -/
public theorem pilot2_streamB_reacts_nonvacuous :
    ∃ s0B,
      (ElfImage.parse streamBElf).bind (·.loadState pilotWitnessInputs) = .ok s0B ∧
      HasBehavior Observer.stdio s0B (.reacts (fun _ => .stdout 0x41#8)) := by
  have hbrkB : streamBImg.brkStart.toNat ≤ STACK_BASE_MIN := by
    rw [streamBImg_props.2.2.1]; decide +kernel
  obtain ⟨s0B, hLoadB, _, _, _, _, _, _, _, _, _⟩ :=
    pilot_load_ok streamBImg_props.1 hbrkB pilotWitnessInputs_valid
  have hBeh : ∀ pB : StreamBPrologue s0B,
      HasBehavior Observer.stdio s0B (.reacts (fun _ => .stdout 0x41#8)) := by
    intro pB
    have hHdrTr : Observer.stdio.projectTrace ({ pB.sHdr with sve := s0B.sve } : State).trace = [] := by
      change Observer.stdio.projectTrace pB.sHdr.trace = []
      rw [← pB.chain.hf, pB.trEmpty ⟨7, by omega⟩]; rfl
    have hReadyHdr : LoopReadyB { pB.sHdr with sve := s0B.sve } :=
      ⟨pB.ready.run, pB.ready.pc, pB.ready.rx, pB.ready.buf, pB.ready.b0, pB.ready.b1,
        pB.ready.x1, pB.ready.x2, pB.ready.x8, pB.ready.open1⟩
    have hLoop := streamBLoopHdr_props hReadyHdr hHdrTr
    refine ⟨streamBRun pB, ?_, ?_, ?_, ?_⟩
    · -- `run 0 = s0B`
      simp only [streamBRun, show (0 : Nat) < 7 by omega, ↓reduceDIte]
      rw [pB.chain.h0]
    · -- `∀ n, Step Program.pureMem (run n) (run (n + 1))`
      intro n
      by_cases h6 : n < 6
      · have h7 : n < 7 := by omega
        have h7' : n + 1 < 7 := by omega
        simp only [streamBRun, h7, h7', ↓reduceDIte]
        exact ((pB.chain.hstep ⟨n, h7⟩).2 s0B.sve).1
      · by_cases hEq6 : n = 6
        · subst hEq6
          rw [streamBRun_loop0 pB 7 (by omega) (by omega)]
          simp only [streamBRun, show (6 : Nat) < 7 by omega, ↓reduceDIte,
            Nat.sub_self, Nat.zero_div, streamBLoopHdr]
          have hstep := ((pB.chain.hstep ⟨6, by omega⟩).2 s0B.sve).1
          rw [pB.chain.hf] at hstep
          exact hstep
        · have hge : ¬ (n < 7) := by omega
          have hge' : ¬ (n + 1 < 7) := by omega
          have hmod : (n - 7) % 3 = 0 ∨ (n - 7) % 3 = 1 ∨ (n - 7) % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · have hmod' : (n + 1 - 7) % 3 = 1 := by omega
            have hdiv' : (n + 1 - 7) / 3 = (n - 7) / 3 := by omega
            rw [streamBRun_loop0 pB n hge h0, streamBRun_loop1 pB (n + 1) hge' hmod', hdiv']
            exact ((streamB_step0 (hLoop ((n - 7) / 3)).1).1 _).2 rfl
          · have hmod' : (n + 1 - 7) % 3 = 2 := by omega
            have hdiv' : (n + 1 - 7) / 3 = (n - 7) / 3 := by omega
            rw [streamBRun_loop1 pB n hge h1, streamBRun_loop2 pB (n + 1) hge' hmod', hdiv']
            have hM1 := (streamB_step0 (hLoop ((n - 7) / 3)).1).2.1
            exact ((streamB_step1 hM1).1 _).2 ⟨_, rfl, rfl⟩
          · have hmod' : (n + 1 - 7) % 3 = 0 := by omega
            have hdiv' : (n + 1 - 7) / 3 = (n - 7) / 3 + 1 := by omega
            rw [streamBRun_loop2 pB n hge h2, streamBRun_loop0 pB (n + 1) hge' hmod', hdiv']
            dsimp only [streamBLoopHdr]
            have hM1 := (streamB_step0 (hLoop ((n - 7) / 3)).1).2.1
            have hM2 := (streamB_step1 hM1).2.1 (loopBStep1 (loopBStep0 (streamBLoopHdr { pB.sHdr with sve := s0B.sve } ((n - 7) / 3)))).sve
            exact ((streamB_step2 hM2).1 _).2 rfl
    · -- Prefix agreement with `fun _ => .stdout 0x41#8` at every step `n`.
      intro n
      have hRep : ∃ c, Observer.stdio.projectTrace (streamBRun pB n).trace =
          List.replicate c (.stdout 0x41#8) := by
        by_cases h7 : n < 7
        · simp only [streamBRun, h7, ↓reduceDIte]
          refine ⟨0, ?_⟩
          change Observer.stdio.projectTrace (pB.chain.states ⟨n, Nat.lt_succ_of_lt h7⟩).trace = _
          rw [pB.trEmpty ⟨n, Nat.lt_succ_of_lt h7⟩]; rfl
        · let q := (n - 7) / 3
          have hmod : (n - 7) % 3 = 0 ∨ (n - 7) % 3 = 1 ∨ (n - 7) % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · rw [streamBRun_loop0 pB n h7 h0]; exact ⟨2 * q, (hLoop q).2⟩
          · rw [streamBRun_loop1 pB n h7 h1]
            have htr1 := (streamB_step0 (hLoop q).1).2.2
            exact ⟨2 * q, by rw [htr1, (hLoop q).2]⟩
          · rw [streamBRun_loop2 pB n h7 h2]
            have h0s := streamB_step0 (hLoop q).1
            have h1s := streamB_step1 h0s.2.1
            refine ⟨2 * q + 2, ?_⟩
            rw [h1s.2.2, h0s.2.2, (hLoop q).2, replicate_add_two]
      rcases hRep with ⟨c, hc⟩
      rw [hc, List.length_replicate]
      exact list_replicate_eq_range_map c (StdioEvent.stdout 0x41#8)
    · -- Unbounded productivity: at step `n = 7 + 3 * k`, projected trace has length `2 * k ≥ k`.
      intro k
      refine ⟨7 + 3 * k, ?_⟩
      rw [streamBRun_loop0 pB (7 + 3 * k) (by omega) (by omega)]
      have hdiv : (7 + 3 * k - 7) / 3 = k := by omega
      rw [hdiv, (hLoop k).2, List.length_replicate]
      omega
  refine ⟨s0B, ?_, hBeh (mkStreamBPrologue pilotWitnessInputs_valid hLoadB)⟩
  rw [streamBElf_parse]; dsimp only [Except.bind]; exact hLoadB

end Equivalence.Testing.HybridStreamPilot
