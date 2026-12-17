/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Refinement
public import Equivalence.Proofs.HybridSim
public import Equivalence.Testing.HybridV4KernelPilot
public import Equivalence.Testing.HybridStreamPilot
public import Equivalence.Testing.HybridProphecyMemPilot
public import Equivalence.Testing.PilotElfKit

import ProofLib.Process.ElfInit

/-!
# `Equivalence.Testing.HybridNondetPilot`: 4-in-1 Validation Pilot for Hybrid Behavioral Refinement

- **Layer / Role**: `Equivalence` validation testing (`Role::Test`, `0` TCB).
- **Purpose & Key Exports**:
  End-to-end validation of the hybrid relational + single-behavior refinement architecture over
  real parsed static AArch64 `ET_EXEC` ELF64 binaries and kernel-checked ProofLib V4 `CodeAtom`s:
  1. **Pilot 1 (`pilot1_nondet_refines_scaled`, `pilot1_nondet_refines_noLimit`,
     `pilot1_not_symmetric_equiv`)**: Genuine internal non-determinism via `SYS_GETRANDOM` on
     reference `A` vs canonical deterministic candidate `B`, proving both scaled (`1 * mA + 0`)
     and unlimited (`MemLimit.noLimit`, `∞`) refinement while proving symmetric equivalence is
     strictly **false**.
  2. **Pilot 2 (`Equivalence.Testing.HybridStreamPilot`)**: Productive infinite `.reacts` stdout
     stream with differing write chunking (`1`-byte writes in `A` vs `2`-byte batched writes in
     `B`) absorbed by `ObsLag` and `IsHybridSim` Sync Reset.
  3. **Pilot 3 (`Equivalence.Testing.HybridV4KernelPilot`)**: `2:1` unrolled ProofLib V4 SSA IR
     coupling (`scalarKernelAtom` vs `unrolledKernelAtom`) with **zero** intermediate mathematical
     specification (`RelV4Sim` + `relV4BlockSim_loop` + `bigStep_syncKernel_v4_noTpidr`).
  4. **Pilot 4a & 4b (`Equivalence.Testing.HybridProphecyMemPilot`)**: Zero-TCB `prophecy_elim` on
     an early-choice-in-`A` / late-choice-in-`B` pair, plus relative peak-memory scaling
     (`MemLimit.scaled 2 0` with ghost `peakA` `MemCoupling` and lifting to `MemLimit.noLimit`).
-/

set_option autoImplicit false

namespace Equivalence.Testing.HybridNondetPilot

open Arm64 Arm64.Process AsmCore AtomSep AtomSep.Process Equivalence Equivalence.Proofs
open Equivalence.Testing

/-! ## Pilot 1: Genuine Non-Determinism (`SYS_GETRANDOM`) + `MemLimit` + Negative Symmetry Witness -/

@[expose] public def canonBWords : List (BitVec 32) :=
  [ wMovzX 3 0x41 1, wMovzX 0 0x30 0, wStrb 0 3,
    wMovzX 0 1 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 64 0, wSvc0,
    wMovzX 0 0 0, wMovzX 8 94 0, wSvc0 ]

@[expose] public def nondetAWords : List (BitVec 32) :=
  [ wMovzX 0 0x41 1, wMovzX 1 1 0, wMovzX 2 0 0, wMovzX 8 278 0, wSvc0,
    wMovzX 3 0x41 1, wLdrb 0 3, wAndX0_1, wAddXImm 0 0 0x30, wStrb 0 3,
    wMovzX 0 1 0, wMovzX 1 0x41 1, wMovzX 2 1 0, wMovzX 8 64 0, wSvc0,
    wMovzX 0 0 0, wMovzX 8 94 0, wSvc0 ]

@[expose] public def canonBElf : List (BitVec 8) := mkPilotElf canonBWords
@[expose] public def nondetAElf : List (BitVec 8) := mkPilotElf nondetAWords

private def canonBImg : ElfImage :=
  match ElfImage.parse canonBElf with | .ok img => img | .error _ => default

private def nondetAImg : ElfImage :=
  match ElfImage.parse nondetAElf with | .ok img => img | .error _ => default

private theorem canonBElf_parse : ElfImage.parse canonBElf = .ok canonBImg := by
  have h : (ElfImage.parse canonBElf).isOk = true := by decide +kernel
  unfold canonBImg
  cases hE : ElfImage.parse canonBElf with
  | error e => rw [hE] at h; cases h
  | ok img => rfl

private theorem nondetAElf_parse : ElfImage.parse nondetAElf = .ok nondetAImg := by
  have h : (ElfImage.parse nondetAElf).isOk = true := by decide +kernel
  unfold nondetAImg
  cases hE : ElfImage.parse nondetAElf with
  | error e => rw [hE] at h; cases h
  | ok img => rfl

private theorem canonBImg_props :
    canonBImg.WellFormed = true ∧ canonBImg.entry = pilotEntry ∧
    canonBImg.brkStart = pilotBrkStart ∧
    PilotBufReady ⟨Snapshot.loadCellAt canonBImg.segments⟩ := by
  unfold PilotBufReady; decide +kernel

private theorem nondetAImg_props :
    nondetAImg.WellFormed = true ∧ nondetAImg.entry = pilotEntry ∧
    nondetAImg.brkStart = pilotBrkStart ∧
    PilotBufReady ⟨Snapshot.loadCellAt nondetAImg.segments⟩ := by
  unfold PilotBufReady; decide +kernel

private theorem canonBImg_fetches :
    let m : Memory := ⟨Snapshot.loadCellAt canonBImg.segments⟩
    Program.pureMem.fetchMem m 0x400100#64 = some (.moveWide .W64 .MOVZ Reg.x3 0x41#16 16) ∧
    Program.pureMem.fetchMem m 0x400104#64 = some (.moveWide .W64 .MOVZ Reg.x0 0x30#16 0) ∧
    Program.pureMem.fetchMem m 0x400108#64 = some (.str .B8 Reg.x0 (.Offset Reg.x3 0#64)) ∧
    Program.pureMem.fetchMem m 0x40010c#64 = some (.moveWide .W64 .MOVZ Reg.x0 1#16 0) ∧
    Program.pureMem.fetchMem m 0x400110#64 = some (.moveWide .W64 .MOVZ Reg.x1 0x41#16 16) ∧
    Program.pureMem.fetchMem m 0x400114#64 = some (.moveWide .W64 .MOVZ Reg.x2 1#16 0) ∧
    Program.pureMem.fetchMem m 0x400118#64 = some (.moveWide .W64 .MOVZ Reg.x8 64#16 0) ∧
    Program.pureMem.fetchMem m 0x40011c#64 = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m 0x400120#64 = some (.moveWide .W64 .MOVZ Reg.x0 0#16 0) ∧
    Program.pureMem.fetchMem m 0x400124#64 = some (.moveWide .W64 .MOVZ Reg.x8 94#16 0) ∧
    Program.pureMem.fetchMem m 0x400128#64 = some (.system false 0#16) := by
  decide +kernel

private theorem nondetAImg_fetches :
    let m : Memory := ⟨Snapshot.loadCellAt nondetAImg.segments⟩
    Program.pureMem.fetchMem m 0x400100#64 = some (.moveWide .W64 .MOVZ Reg.x0 0x41#16 16) ∧
    Program.pureMem.fetchMem m 0x400104#64 = some (.moveWide .W64 .MOVZ Reg.x1 1#16 0) ∧
    Program.pureMem.fetchMem m 0x400108#64 = some (.moveWide .W64 .MOVZ Reg.x2 0#16 0) ∧
    Program.pureMem.fetchMem m 0x40010c#64 = some (.moveWide .W64 .MOVZ Reg.x8 278#16 0) ∧
    Program.pureMem.fetchMem m 0x400110#64 = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m 0x400114#64 = some (.moveWide .W64 .MOVZ Reg.x3 0x41#16 16) ∧
    Program.pureMem.fetchMem m 0x400118#64 = some (.ldr .W32 .B8 false Reg.x0 (.Offset Reg.x3 0#64)) ∧
    Program.pureMem.fetchMem m 0x40011c#64 = some (.logicalImm .W64 .AND Reg.x0 Reg.x0 1#64) ∧
    Program.pureMem.fetchMem m 0x400120#64 = some (.addSubImm .W64 .ADD Reg.x0 Reg.x0 0x30#12 false) ∧
    Program.pureMem.fetchMem m 0x400124#64 = some (.str .B8 Reg.x0 (.Offset Reg.x3 0#64)) ∧
    Program.pureMem.fetchMem m 0x400128#64 = some (.moveWide .W64 .MOVZ Reg.x0 1#16 0) ∧
    Program.pureMem.fetchMem m 0x40012c#64 = some (.moveWide .W64 .MOVZ Reg.x1 0x41#16 16) ∧
    Program.pureMem.fetchMem m 0x400130#64 = some (.moveWide .W64 .MOVZ Reg.x2 1#16 0) ∧
    Program.pureMem.fetchMem m 0x400134#64 = some (.moveWide .W64 .MOVZ Reg.x8 64#16 0) ∧
    Program.pureMem.fetchMem m 0x400138#64 = some (.system false 0#16) ∧
    Program.pureMem.fetchMem m 0x40013c#64 = some (.moveWide .W64 .MOVZ Reg.x0 0#16 0) ∧
    Program.pureMem.fetchMem m 0x400140#64 = some (.moveWide .W64 .MOVZ Reg.x8 94#16 0) ∧
    Program.pureMem.fetchMem m 0x400144#64 = some (.system false 0#16) := by
  decide +kernel

/-- Deterministic 11-step execution of `canonBElf`: always writes `'0'` (`0x30#8`) to
    stdout and terminates with exit code `0`. -/
private def canonB_run {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hload : canonBImg.loadState inputs = .ok s0) :
    Σ sf : State, DetChain s0 sf 11 ×
      PLift (sf.status = .Exited 0#64 ∧
        sf.trace = [.stdout 0x30#8] ∧
        sf.os.fs = initFsState inputs) := by
  have hbrk : canonBImg.brkStart.toNat ≤ STACK_BASE_MIN := by
    rw [canonBImg_props.2.2.1]; decide +kernel
  have hp := loadState_state_props hvalid hbrk hload
  have hCells : ∀ a : BitVec 64, a.toNat < STACK_BASE_MIN →
      s0.mem.cells a = Snapshot.loadCellAt canonBImg.segments a :=
    fun a ha => loadState_cell_lt_stackBase hvalid hbrk hload ha
  have hRx0 : PilotRxLoaded canonBImg s0.mem := pilotRxLoaded_of_segments hCells
  have hBuf0 : PilotBufReady s0.mem := pilotBufReady_of_segments hCells canonBImg_props.2.2.2
  have hrun0 : s0.status = .Running := hp.2.1
  have hpc0 : s0.pc = 0x400100#64 := hp.2.2.1.trans canonBImg_props.2.1
  have hfs0 : s0.os.fs = initFsState inputs := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htr0 : s0.trace = [] := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hf := canonBImg_fetches
  let s1 := (s0.writeReg64 Reg.x3 0x410000#64).advancePC
  let s2 := (s1.writeReg64 Reg.x0 0x30#64).advancePC
  let s3 := (s2.setMem (s2.mem.write8 0x410000#64 0x30#8)).advancePC
  let s4 := (s3.writeReg64 Reg.x0 1#64).advancePC
  let s5 := (s4.writeReg64 Reg.x1 0x410000#64).advancePC
  let s6 := (s5.writeReg64 Reg.x2 1#64).advancePC
  let s7 := (s6.writeReg64 Reg.x8 64#64).advancePC
  let s8 := wrapSvcState s7 (applySyscallResult s7
    (AsmCore.SyscallResult.retVal s7.mem (s7.os.appendTrace [.stdout 0x30#8]) 1#64))
  let s9 := (s8.writeReg64 Reg.x0 0#64).advancePC
  let s10 := (s9.writeReg64 Reg.x8 94#64).advancePC
  let s11 := wrapSvcState s10 (applySyscallResult s10
    (AsmCore.SyscallResult.halt s10.mem s10.os (.Exited 0#64)))
  have hrun1 : s1.status = .Running := hrun0
  have hrun2 : s2.status = .Running := hrun1
  have hrun3 : s3.status = .Running := hrun2
  have hrun4 : s4.status = .Running := hrun3
  have hrun5 : s5.status = .Running := hrun4
  have hrun6 : s6.status = .Running := hrun5
  have hrun7 : s7.status = .Running := hrun6
  have hrun8 : s8.status = .Running := hrun7
  have hrun9 : s9.status = .Running := hrun8
  have hrun10 : s10.status = .Running := hrun9
  have hpc1 : s1.pc = 0x400104#64 := by rw [pc_writeReg64_adv, hpc0]; decide +kernel
  have hpc2 : s2.pc = 0x400108#64 := by rw [pc_writeReg64_adv, hpc1]; decide +kernel
  have hpc3 : s3.pc = 0x40010c#64 := by rw [pc_setMem_adv, hpc2]; decide +kernel
  have hpc4 : s4.pc = 0x400110#64 := by rw [pc_writeReg64_adv, hpc3]; decide +kernel
  have hpc5 : s5.pc = 0x400114#64 := by rw [pc_writeReg64_adv, hpc4]; decide +kernel
  have hpc6 : s6.pc = 0x400118#64 := by rw [pc_writeReg64_adv, hpc5]; decide +kernel
  have hpc7 : s7.pc = 0x40011c#64 := by rw [pc_writeReg64_adv, hpc6]; decide +kernel
  have hpc8 : s8.pc = 0x400120#64 := by rw [pc_wrapSvc_retVal, hpc7]; decide +kernel
  have hpc9 : s9.pc = 0x400124#64 := by rw [pc_writeReg64_adv, hpc8]; decide +kernel
  have hpc10 : s10.pc = 0x400128#64 := by rw [pc_writeReg64_adv, hpc9]; decide +kernel
  have hRx1 : PilotRxLoaded canonBImg s1.mem := hRx0
  have hRx2 : PilotRxLoaded canonBImg s2.mem := hRx1
  have hRx3 : PilotRxLoaded canonBImg s3.mem :=
    pilotRxLoaded_write8_of_ge hRx2 (by decide +kernel) 0x30#8
  have hRx4 : PilotRxLoaded canonBImg s4.mem := hRx3
  have hRx5 : PilotRxLoaded canonBImg s5.mem := hRx4
  have hRx6 : PilotRxLoaded canonBImg s6.mem := hRx5
  have hRx7 : PilotRxLoaded canonBImg s7.mem := hRx6
  have hRx8 : PilotRxLoaded canonBImg s8.mem := pilotRxLoaded_wrapSvc hRx7 hRx7
  have hRx9 : PilotRxLoaded canonBImg s9.mem := hRx8
  have hRx10 : PilotRxLoaded canonBImg s10.mem := hRx9
  have hBuf2 : PilotBufReady s2.mem := hBuf0
  have hBuf3 : PilotBufReady s3.mem := pilotBufReady_write8 hBuf2 0x30#8
  have hBuf7 : PilotBufReady s7.mem := hBuf3
  have hs0 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx0 (pc := 0x400100#64) (by decide +kernel) (by decide +kernel)).trans hf.1
    rw [← hpc0] at hF
    exact step_pure_mod_sve_of_indep (s1 := s1) hrun0 hF rfl
      (exec_movz_x_eq s0 _ _ _ 0x410000#64 (by decide +kernel))
  have hs1 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx1 (pc := 0x400104#64) (by decide +kernel) (by decide +kernel)).trans hf.2.1
    rw [← hpc1] at hF
    exact step_pure_mod_sve_of_indep (s1 := s2) hrun1 hF rfl
      (exec_movz_x_eq s1 _ _ _ 0x30#64 (by decide +kernel))
  have hs2 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx2 (pc := 0x400108#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.1
    rw [← hpc2] at hF
    have hx3 : s2.readReg64 Reg.x3 + 0#64 = pilotBufAddr := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide), BitVec.add_zero]; rfl
    have hx0 : (s2.readReg64 Reg.x0).setWidth 8 = 0x30#8 := by
      rw [readReg64_writeReg64_eq _ (by decide)]; decide +kernel
    exact step_pure_mod_sve_of_indep (s1 := s3) hrun2 hF rfl (by
      rw [exec_strb_imm s2 _ _ _ (by decide) (by rw [hx3]; exact pilotBufReady_canWrite1 hBuf2),
        hx3, hx0]; rfl)
  have hs3 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx3 (pc := 0x40010c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.1
    rw [← hpc3] at hF
    exact step_pure_mod_sve_of_indep (s1 := s4) hrun3 hF rfl
      (exec_movz_x_eq s3 _ _ _ 1#64 (by decide +kernel))
  have hs4 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx4 (pc := 0x400110#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.1
    rw [← hpc4] at hF
    exact step_pure_mod_sve_of_indep (s1 := s5) hrun4 hF rfl
      (exec_movz_x_eq s4 _ _ _ 0x410000#64 (by decide +kernel))
  have hs5 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx5 (pc := 0x400114#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.1
    rw [← hpc5] at hF
    exact step_pure_mod_sve_of_indep (s1 := s6) hrun5 hF rfl
      (exec_movz_x_eq s5 _ _ _ 1#64 (by decide +kernel))
  have hs6 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx6 (pc := 0x400118#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.1
    rw [← hpc6] at hF
    exact step_pure_mod_sve_of_indep (s1 := s7) hrun6 hF rfl
      (exec_movz_x_eq s6 _ _ _ 64#64 (by decide +kernel))
  have hs7 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx7 (pc := 0x40011c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.1
    rw [← hpc7] at hF
    have hrb : s7.mem.readBytes pilotBufAddr 1 = [0x30#8] := by
      change [s3.mem.read8 pilotBufAddr] = [0x30#8]
      have hm3 : s3.mem = s2.mem.write8 pilotBufAddr 0x30#8 := rfl
      rw [hm3, read8_write8_eq]
    have hx8 : s7.readReg64 Reg.x8 = SYS_WRITE := readReg64_writeReg64_eq _ (by decide) _
    have hx0 : s7.readReg64 Reg.x0 = 1#64 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
    have hx1 : s7.readReg64 Reg.x1 = pilotBufAddr := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_eq _ (by decide)]; rfl
    have hx2 : s7.readReg64 Reg.x2 = BitVec.ofNat 64 1 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
    have hopen7 : StdoutOpen s7.os.fs := by
      have hfs7 : s7.os.fs = s0.os.fs := rfl
      rw [hfs7, hfs0]; exact stdoutOpen_initFsState _
    exact step_svc_mod_sve (s := s7) (s1 := s8) (fun sve s' => by
      have hrb' : ({ s7 with sve := sve } : State).mem.readBytes pilotBufAddr 1 = [0x30#8] := hrb
      rw [step_write_stdout_iff (s := { s7 with sve := sve }) hrun7 hF hx8 hx0 hx1 hx2
        (by omega) (by decide +kernel) (by decide +kernel) (pilotBufReady_canRead1 hBuf7) hopen7]
      rw [hrb']; simp only [TraceEvent.ofBytes, List.map_cons, List.map_nil]; rfl)
  have hs8 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx8 (pc := 0x400120#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.1
    rw [← hpc8] at hF
    exact step_pure_mod_sve_of_indep (s1 := s9) hrun8 hF rfl
      (exec_movz_x_eq s8 _ _ _ 0#64 (by decide +kernel))
  have hs9 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx9 (pc := 0x400124#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.1
    rw [← hpc9] at hF
    exact step_pure_mod_sve_of_indep (s1 := s10) hrun9 hF rfl
      (exec_movz_x_eq s9 _ _ _ 94#64 (by decide +kernel))
  have hs10 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx10 (pc := 0x400128#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.2
    rw [← hpc10] at hF
    have hx8 : s10.readReg64 Reg.x8 = SYS_EXIT_GROUP := readReg64_writeReg64_eq _ (by decide) _
    have hx0 : s10.readReg64 Reg.x0 = 0#64 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
    exact step_svc_mod_sve (s := s10) (s1 := s11) (fun sve s' => by
      have hx0' : ({ s10 with sve := sve } : State).readReg64 Reg.x0 = 0#64 := hx0
      rw [step_exitGroup_iff (s := { s10 with sve := sve }) hrun10 hF hx8, hx0']
      rfl)
  refine ⟨s11,
    detChain_cons hrun0 hs0 (detChain_cons hrun1 hs1 (detChain_cons hrun2 hs2
      (detChain_cons hrun3 hs3 (detChain_cons hrun4 hs4 (detChain_cons hrun5 hs5
        (detChain_cons hrun6 hs6 (detChain_cons hrun7 hs7 (detChain_cons hrun8 hs8
          (detChain_cons hrun9 hs9 (detChain_cons hrun10 hs10 (detChain_nil s11))))))))))),
    ⟨rfl, ?_, hfs0⟩⟩
  change s0.os.trace ++ [.stdout 0x30#8] = [.stdout 0x30#8]
  rw [show s0.os.trace = [] from htr0]; rfl

/-- Phase 1 of `nondetAElf` (steps 0–4): `SYS_GETRANDOM` writes chosen byte `b` at `pilotBufAddr`. -/
private theorem nondetA_phase1 {s0 : State}
    (hrun0 : s0.status = .Running) (hpc0 : s0.pc = 0x400100#64)
    (hRx0 : PilotRxLoaded nondetAImg s0.mem) (hBuf0 : PilotBufReady s0.mem) (b : BitVec 8) :
    ∃ s5 : State, Steps Program.pureMem s0 s5 ∧
      s5.status = .Running ∧ s5.pc = 0x400114#64 ∧
      PilotRxLoaded nondetAImg s5.mem ∧ PilotBufReady s5.mem ∧
      s5.mem.read8 pilotBufAddr = b ∧ s5.os = s0.os := by
  have hf := nondetAImg_fetches
  let s1 := (s0.writeReg64 Reg.x0 0x410000#64).advancePC
  let s2 := (s1.writeReg64 Reg.x1 1#64).advancePC
  let s3 := (s2.writeReg64 Reg.x2 0#64).advancePC
  let s4 := (s3.writeReg64 Reg.x8 278#64).advancePC
  let s5 := wrapSvcState s4 (applySyscallResult s4
    (AsmCore.SyscallResult.retVal (s4.mem.writeBytes pilotBufAddr [b]) s4.os 1#64))
  have hrun1 : s1.status = .Running := hrun0
  have hrun2 : s2.status = .Running := hrun1
  have hrun3 : s3.status = .Running := hrun2
  have hrun4 : s4.status = .Running := hrun3
  have hrun5 : s5.status = .Running := hrun4
  have hpc1 : s1.pc = 0x400104#64 := by rw [pc_writeReg64_adv, hpc0]; decide +kernel
  have hpc2 : s2.pc = 0x400108#64 := by rw [pc_writeReg64_adv, hpc1]; decide +kernel
  have hpc3 : s3.pc = 0x40010c#64 := by rw [pc_writeReg64_adv, hpc2]; decide +kernel
  have hpc4 : s4.pc = 0x400110#64 := by rw [pc_writeReg64_adv, hpc3]; decide +kernel
  have hpc5 : s5.pc = 0x400114#64 := by rw [pc_wrapSvc_retVal, hpc4]; decide +kernel
  have hRx1 : PilotRxLoaded nondetAImg s1.mem := hRx0
  have hRx2 : PilotRxLoaded nondetAImg s2.mem := hRx1
  have hRx3 : PilotRxLoaded nondetAImg s3.mem := hRx2
  have hRx4 : PilotRxLoaded nondetAImg s4.mem := hRx3
  have hBuf4 : PilotBufReady s4.mem := hBuf0
  have hRx5 : PilotRxLoaded nondetAImg s5.mem :=
    pilotRxLoaded_wrapSvc hRx4 (pilotRxLoaded_write8_of_ge hRx4 (by decide +kernel) b)
  have hBuf5 : PilotBufReady s5.mem := pilotBufReady_wrapSvc hBuf4 (pilotBufReady_write8 hBuf4 b)
  have hstep0 : Step Program.pureMem s0 s1 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx0 (pc := 0x400100#64) (by decide +kernel) (by decide +kernel)).trans hf.1
    rw [← hpc0] at hF
    rw [step_pure_iff hrun0 hF (by decide), exec_movz_x_eq _ _ _ _ 0x410000#64 (by decide +kernel)]
  have hstep1 : Step Program.pureMem s1 s2 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx1 (pc := 0x400104#64) (by decide +kernel) (by decide +kernel)).trans hf.2.1
    rw [← hpc1] at hF
    rw [step_pure_iff hrun1 hF (by decide), exec_movz_x_eq _ _ _ _ 1#64 (by decide +kernel)]
  have hstep2 : Step Program.pureMem s2 s3 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx2 (pc := 0x400108#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.1
    rw [← hpc2] at hF
    rw [step_pure_iff hrun2 hF (by decide), exec_movz_x_eq _ _ _ _ 0#64 (by decide +kernel)]
  have hstep3 : Step Program.pureMem s3 s4 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx3 (pc := 0x40010c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.1
    rw [← hpc3] at hF
    rw [step_pure_iff hrun3 hF (by decide), exec_movz_x_eq _ _ _ _ 278#64 (by decide +kernel)]
  have hstep4 : Step Program.pureMem s4 s5 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx4 (pc := 0x400110#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.1
    rw [← hpc4] at hF
    have hx8 : s4.readReg64 Reg.x8 = SYS_GETRANDOM := readReg64_writeReg64_eq _ (by decide) _
    have hx0 : s4.readReg64 Reg.x0 = pilotBufAddr := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]; rfl
    have hx1 : s4.readReg64 Reg.x1 = 1#64 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_eq _ (by decide)]
    have hx2 : s4.readReg64 Reg.x2 = 0#64 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
    rw [step_getrandom1_iff hrun4 hF hx8 hx0 hx1 hx2 (pilotBufReady_canWrite1 hBuf4)]
    exact ⟨b, s4.sve, rfl, rfl⟩
  have hread5 : s5.mem.read8 pilotBufAddr = b := by
    rw [wrapSvcState_read8_of_rw hBuf4.1]
    exact read8_write8_eq s4.mem pilotBufAddr b
  exact ⟨s5, .step hstep0 (.step hstep1 (.step hstep2 (.step hstep3 (.step hstep4 (.refl s5))))),
    hrun5, hpc5, hRx5, hBuf5, hread5, rfl⟩

/-- Phase 2 of `nondetAElf` (steps 5–9): loads `b`, masks bit 0, adds `'0'`, stores `outByte`. -/
private theorem nondetA_phase2 {s5 : State} {b : BitVec 8}
    (hrun5 : s5.status = .Running) (hpc5 : s5.pc = 0x400114#64)
    (hRx5 : PilotRxLoaded nondetAImg s5.mem) (hBuf5 : PilotBufReady s5.mem)
    (hread5 : s5.mem.read8 pilotBufAddr = b) :
    ∃ s10 : State, Steps Program.pureMem s5 s10 ∧
      s10.status = .Running ∧ s10.pc = 0x400128#64 ∧
      PilotRxLoaded nondetAImg s10.mem ∧ PilotBufReady s10.mem ∧
      s10.mem.read8 pilotBufAddr = 0x30#8 + (b &&& 1#8) ∧ s10.os = s5.os := by
  have hf := nondetAImg_fetches
  let outByte : BitVec 8 := 0x30#8 + (b &&& 1#8)
  let s6 := (s5.writeReg64 Reg.x3 0x410000#64).advancePC
  let s7 := (s6.writeReg64 Reg.x0 (b.zeroExtend 64)).advancePC
  let s8 := (s7.writeReg64 Reg.x0 (b.zeroExtend 64 &&& 1#64)).advancePC
  let s9 := (s8.writeReg64 Reg.x0 ((b.zeroExtend 64 &&& 1#64) + 0x30#64)).advancePC
  let s10 := (s9.setMem (s9.mem.write8 pilotBufAddr outByte)).advancePC
  have hrun6 : s6.status = .Running := hrun5
  have hrun7 : s7.status = .Running := hrun6
  have hrun8 : s8.status = .Running := hrun7
  have hrun9 : s9.status = .Running := hrun8
  have hrun10 : s10.status = .Running := hrun9
  have hpc6 : s6.pc = 0x400118#64 := by rw [pc_writeReg64_adv, hpc5]; decide +kernel
  have hpc7 : s7.pc = 0x40011c#64 := by rw [pc_writeReg64_adv, hpc6]; decide +kernel
  have hpc8 : s8.pc = 0x400120#64 := by rw [pc_writeReg64_adv, hpc7]; decide +kernel
  have hpc9 : s9.pc = 0x400124#64 := by rw [pc_writeReg64_adv, hpc8]; decide +kernel
  have hpc10 : s10.pc = 0x400128#64 := by rw [pc_setMem_adv, hpc9]; decide +kernel
  have hRx6 : PilotRxLoaded nondetAImg s6.mem := hRx5
  have hRx7 : PilotRxLoaded nondetAImg s7.mem := hRx6
  have hRx8 : PilotRxLoaded nondetAImg s8.mem := hRx7
  have hRx9 : PilotRxLoaded nondetAImg s9.mem := hRx8
  have hBuf6 : PilotBufReady s6.mem := hBuf5
  have hBuf9 : PilotBufReady s9.mem := hBuf5
  have hRx10 : PilotRxLoaded nondetAImg s10.mem :=
    pilotRxLoaded_write8_of_ge hRx9 (by decide +kernel) outByte
  have hBuf10 : PilotBufReady s10.mem := pilotBufReady_write8 hBuf9 outByte
  have hstep5 : Step Program.pureMem s5 s6 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx5 (pc := 0x400114#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.1
    rw [← hpc5] at hF
    rw [step_pure_iff hrun5 hF (by decide), exec_movz_x_eq _ _ _ _ 0x410000#64 (by decide +kernel)]
  have hstep6 : Step Program.pureMem s6 s7 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx6 (pc := 0x400118#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.1
    rw [← hpc6] at hF
    have hx3 : s6.readReg64 Reg.x3 + 0#64 = pilotBufAddr := by
      rw [readReg64_writeReg64_eq _ (by decide), BitVec.add_zero]; rfl
    rw [step_pure_iff hrun6 hF (by decide),
      exec_ldrb_imm _ _ _ _ (by decide) (by rw [hx3]; exact pilotBufReady_canRead1 hBuf6)]
    rw [hx3, show s6.mem.read8 pilotBufAddr = b from hread5]
  have hstep7 : Step Program.pureMem s7 s8 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx7 (pc := 0x40011c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.1
    rw [← hpc7] at hF; rw [step_pure_iff hrun7 hF (by decide), exec_and_x0_1]
    rw [readReg64_writeReg64_eq _ (by decide)]
  have hstep8 : Step Program.pureMem s8 s9 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx8 (pc := 0x400120#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.1
    rw [← hpc8] at hF
    rw [step_pure_iff hrun8 hF (by decide), exec_add_imm_x_eq _ _ _ _ _ 0x30#64 (by decide +kernel)]
    rw [readReg64_writeReg64_eq _ (by decide)]
  have hstep9 : Step Program.pureMem s9 s10 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx9 (pc := 0x400124#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.1
    rw [← hpc9] at hF
    have hx3 : s9.readReg64 Reg.x3 + 0#64 = pilotBufAddr := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide), BitVec.add_zero]; rfl
    have hx0 : (s9.readReg64 Reg.x0).setWidth 8 = outByte := by
      rw [readReg64_writeReg64_eq _ (by decide)]
      apply BitVec.eq_of_toNat_eq
      dsimp only [outByte]
      have hb1 : (b &&& 1#8).toNat < 2 := by
        rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
      have hb64 : (b.zeroExtend 64 &&& 1#64).toNat = (b &&& 1#8).toNat := by
        rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth]
        have := b.isLt
        rw [Nat.mod_eq_of_lt (by omega)]; rfl
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, hb64]
      have h30 : (0x30#64 : BitVec 64).toNat = 0x30 := by decide +kernel
      have h30_8 : (0x30#8 : BitVec 8).toNat = 0x30 := by decide
      rw [h30, h30_8]; omega
    rw [step_pure_iff hrun9 hF (by decide),
      exec_strb_imm _ _ _ _ (by decide) (by rw [hx3]; exact pilotBufReady_canWrite1 hBuf9)]
    rw [hx3, hx0]
  have hread10 : s10.mem.read8 pilotBufAddr = outByte := read8_write8_eq s9.mem pilotBufAddr outByte
  exact ⟨s10, .step hstep5 (.step hstep6 (.step hstep7 (.step hstep8 (.step hstep9 (.refl s10))))),
    hrun10, hpc10, hRx10, hBuf10, hread10, rfl⟩

/-- Phase 3 of `nondetAElf` (steps 10–17): `SYS_WRITE` of `outByte` followed by `SYS_EXIT_GROUP 0`. -/
private theorem nondetA_phase3 {s10 : State} {outByte : BitVec 8}
    (hrun10 : s10.status = .Running) (hpc10 : s10.pc = 0x400128#64)
    (hRx10 : PilotRxLoaded nondetAImg s10.mem) (hBuf10 : PilotBufReady s10.mem)
    (hread10 : s10.mem.read8 pilotBufAddr = outByte)
    (hopen10 : StdoutOpen s10.os.fs) :
    ∃ s18 : State, Steps Program.pureMem s10 s18 ∧
      s18.status = .Exited 0#64 ∧
      s18.os = s10.os.appendTrace [.stdout outByte] := by
  have hf := nondetAImg_fetches
  let s11 := (s10.writeReg64 Reg.x0 1#64).advancePC
  let s12 := (s11.writeReg64 Reg.x1 0x410000#64).advancePC
  let s13 := (s12.writeReg64 Reg.x2 1#64).advancePC
  let s14 := (s13.writeReg64 Reg.x8 64#64).advancePC
  let s15 := wrapSvcState s14 (applySyscallResult s14
    (AsmCore.SyscallResult.retVal s14.mem (s14.os.appendTrace [.stdout outByte]) 1#64))
  let s16 := (s15.writeReg64 Reg.x0 0#64).advancePC
  let s17 := (s16.writeReg64 Reg.x8 94#64).advancePC
  let s18 := wrapSvcState s17 (applySyscallResult s17
    (AsmCore.SyscallResult.halt s17.mem s17.os (.Exited 0#64)))
  have hrun11 : s11.status = .Running := hrun10
  have hrun12 : s12.status = .Running := hrun11
  have hrun13 : s13.status = .Running := hrun12
  have hrun14 : s14.status = .Running := hrun13
  have hrun15 : s15.status = .Running := hrun14
  have hrun16 : s16.status = .Running := hrun15
  have hrun17 : s17.status = .Running := hrun16
  have hpc11 : s11.pc = 0x40012c#64 := by rw [pc_writeReg64_adv, hpc10]; decide +kernel
  have hpc12 : s12.pc = 0x400130#64 := by rw [pc_writeReg64_adv, hpc11]; decide +kernel
  have hpc13 : s13.pc = 0x400134#64 := by rw [pc_writeReg64_adv, hpc12]; decide +kernel
  have hpc14 : s14.pc = 0x400138#64 := by rw [pc_writeReg64_adv, hpc13]; decide +kernel
  have hpc15 : s15.pc = 0x40013c#64 := by rw [pc_wrapSvc_retVal, hpc14]; decide +kernel
  have hpc16 : s16.pc = 0x400140#64 := by rw [pc_writeReg64_adv, hpc15]; decide +kernel
  have hpc17 : s17.pc = 0x400144#64 := by rw [pc_writeReg64_adv, hpc16]; decide +kernel
  have hRx11 : PilotRxLoaded nondetAImg s11.mem := hRx10
  have hRx12 : PilotRxLoaded nondetAImg s12.mem := hRx11
  have hRx13 : PilotRxLoaded nondetAImg s13.mem := hRx12
  have hRx14 : PilotRxLoaded nondetAImg s14.mem := hRx13
  have hBuf14 : PilotBufReady s14.mem := hBuf10
  have hRx15 : PilotRxLoaded nondetAImg s15.mem := pilotRxLoaded_wrapSvc hRx14 hRx14
  have hRx16 : PilotRxLoaded nondetAImg s16.mem := hRx15
  have hRx17 : PilotRxLoaded nondetAImg s17.mem := hRx16
  have hstep10 : Step Program.pureMem s10 s11 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx10 (pc := 0x400128#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.2.1
    rw [← hpc10] at hF
    rw [step_pure_iff hrun10 hF (by decide), exec_movz_x_eq _ _ _ _ 1#64 (by decide +kernel)]
  have hstep11 : Step Program.pureMem s11 s12 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx11 (pc := 0x40012c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← hpc11] at hF
    rw [step_pure_iff hrun11 hF (by decide), exec_movz_x_eq _ _ _ _ 0x410000#64 (by decide +kernel)]
  have hstep12 : Step Program.pureMem s12 s13 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx12 (pc := 0x400130#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← hpc12] at hF
    rw [step_pure_iff hrun12 hF (by decide), exec_movz_x_eq _ _ _ _ 1#64 (by decide +kernel)]
  have hstep13 : Step Program.pureMem s13 s14 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx13 (pc := 0x400134#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← hpc13] at hF
    rw [step_pure_iff hrun13 hF (by decide), exec_movz_x_eq _ _ _ _ 64#64 (by decide +kernel)]
  have hstep14 : Step Program.pureMem s14 s15 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx14 (pc := 0x400138#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← hpc14] at hF
    have hrb : s14.mem.readBytes pilotBufAddr 1 = [outByte] := by
      change [s10.mem.read8 pilotBufAddr] = [outByte]; rw [hread10]
    have hx8 : s14.readReg64 Reg.x8 = SYS_WRITE := readReg64_writeReg64_eq _ (by decide) _
    have hx0 : s14.readReg64 Reg.x0 = 1#64 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
    have hx1 : s14.readReg64 Reg.x1 = pilotBufAddr := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
          readReg64_writeReg64_eq _ (by decide)]; rfl
    have hx2 : s14.readReg64 Reg.x2 = BitVec.ofNat 64 1 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
    have hopen14 : StdoutOpen s14.os.fs := by
      have hfs14 : s14.os.fs = s10.os.fs := rfl
      rw [hfs14]; exact hopen10
    rw [step_write_stdout_iff hrun14 hF hx8 hx0 hx1 hx2 (by omega) (by decide +kernel) (by decide +kernel)
      (pilotBufReady_canRead1 hBuf14) hopen14]
    rw [hrb]; simp only [TraceEvent.ofBytes, List.map_cons, List.map_nil]
    exact ⟨s14.sve, rfl, rfl⟩
  have hstep15 : Step Program.pureMem s15 s16 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx15 (pc := 0x40013c#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← hpc15] at hF
    rw [step_pure_iff hrun15 hF (by decide), exec_movz_x_eq _ _ _ _ 0#64 (by decide +kernel)]
  have hstep16 : Step Program.pureMem s16 s17 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx16 (pc := 0x400140#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← hpc16] at hF
    rw [step_pure_iff hrun16 hF (by decide), exec_movz_x_eq _ _ _ _ 94#64 (by decide +kernel)]
  have hstep17 : Step Program.pureMem s17 s18 := by
    have hF := (fetchMem_of_pilotRxLoaded hRx17 (pc := 0x400144#64) (by decide +kernel) (by decide +kernel)).trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [← hpc17] at hF
    have hx8 : s17.readReg64 Reg.x8 = SYS_EXIT_GROUP := readReg64_writeReg64_eq _ (by decide) _
    have hx0 : s17.readReg64 Reg.x0 = 0#64 := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq _ (by decide)]
    rw [step_exitGroup_iff hrun17 hF hx8, hx0]
    exact ⟨s17.sve, rfl, rfl⟩
  exact ⟨s18,
    .step hstep10 (.step hstep11 (.step hstep12 (.step hstep13 (.step hstep14 (.step hstep15
      (.step hstep16 (.step hstep17 (.refl s18)))))))),
    rfl, rfl⟩

/-- Angelic 18-step execution of `nondetAElf` parameterized by the chosen random byte `b : BitVec 8`
    returned by `SYS_GETRANDOM`: outputs `0x30 + (b &&& 1)` (`'0'` or `'1'`) and exits `0`. -/
private theorem nondetA_run {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hload : nondetAImg.loadState inputs = .ok s0) (b : BitVec 8) :
    ∃ sf : State, Steps Program.pureMem s0 sf ∧
      sf.status = .Exited 0#64 ∧
      sf.trace = [.stdout (0x30#8 + (b &&& 1#8))] ∧
      sf.os.fs = initFsState inputs := by
  have hbrk : nondetAImg.brkStart.toNat ≤ STACK_BASE_MIN := by
    rw [nondetAImg_props.2.2.1]; decide +kernel
  have hp := loadState_state_props hvalid hbrk hload
  have hCells : ∀ a : BitVec 64, a.toNat < STACK_BASE_MIN →
      s0.mem.cells a = Snapshot.loadCellAt nondetAImg.segments a :=
    fun a ha => loadState_cell_lt_stackBase hvalid hbrk hload ha
  have hRx0 : PilotRxLoaded nondetAImg s0.mem := pilotRxLoaded_of_segments hCells
  have hBuf0 : PilotBufReady s0.mem := pilotBufReady_of_segments hCells nondetAImg_props.2.2.2
  have hrun0 : s0.status = .Running := hp.2.1
  have hpc0 : s0.pc = 0x400100#64 := hp.2.2.1.trans nondetAImg_props.2.1
  have hfs0 : s0.os.fs = initFsState inputs := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htr0 : s0.trace = [] := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨s5, hSt1, hrun5, hpc5, hRx5, hBuf5, hread5, hos5⟩ :=
    nondetA_phase1 hrun0 hpc0 hRx0 hBuf0 b
  obtain ⟨s10, hSt2, hrun10, hpc10, hRx10, hBuf10, hread10, hos10⟩ :=
    nondetA_phase2 hrun5 hpc5 hRx5 hBuf5 hread5
  have hopen10 : StdoutOpen s10.os.fs := by
    rw [hos10, hos5, hfs0]; exact stdoutOpen_initFsState _
  obtain ⟨s18, hSt3, hEx18, hos18⟩ :=
    nondetA_phase3 hrun10 hpc10 hRx10 hBuf10 hread10 hopen10
  refine ⟨s18, steps_trans (steps_trans hSt1 hSt2) hSt3, hEx18, ?_, ?_⟩
  · change s18.os.trace = [.stdout (0x30#8 + (b &&& 1#8))]
    rw [hos18, hos10, hos5]
    change s0.os.trace ++ [.stdout (0x30#8 + (b &&& 1#8))] = _
    rw [show s0.os.trace = [] from htr0]; rfl
  · rw [hos18, hos10, hos5]; exact hfs0

/-- **Pilot 1 (Scaled Budget `1 * mA + 0`)**: Canonical deterministic `canonBElf` refines
    non-deterministic `nondetAElf` (which calls `SYS_GETRANDOM`) under `Observer.stdio`. -/
public theorem pilot1_nondet_refines_scaled :
    ElfInteractiveRefines canonBElf nondetAElf ProcessInputs.Valid Observer.stdio
      (MemLimit.scaled 1 0) := by
  refine elfInteractiveRefines_of_hybridSim traceMonotone_pureMem
    nondetAImg canonBImg nondetAElf_parse canonBElf_parse ?_
  intro inputs hvalid
  have hbrkA : nondetAImg.brkStart.toNat ≤ STACK_BASE_MIN := by
    rw [nondetAImg_props.2.2.1]; decide +kernel
  have hbrkB : canonBImg.brkStart.toNat ≤ STACK_BASE_MIN := by
    rw [canonBImg_props.2.2.1]; decide +kernel
  obtain ⟨s0A, hLoadA⟩ := loadState_ok_of_valid nondetAImg_props.1 hbrkA hvalid
  refine ⟨s0A, hLoadA, inputs.init.physMemAvail,
    by change inputs.init.physMemAvail ≤ 1 * inputs.init.physMemAvail + 0; omega,
    fun mB _ => ?_⟩
  have hvalidB := withPhysMem_valid hvalid mB
  obtain ⟨s0B, hLoadB⟩ := loadState_ok_of_valid canonBImg_props.1 hbrkB hvalidB
  refine ⟨s0B, hLoadB, ?_, ?_⟩
  · rcases canonB_run hvalidB hLoadB with ⟨sfB, cB, ⟨hExB, _, _⟩⟩
    exact cB.noWrong (exited_no_step hExB) (not_isWrongState_exited hExB)
  · intro _ _
    rcases canonB_run hvalidB hLoadB with ⟨sfB, cB, ⟨hExB, hTrB, hFsB⟩⟩
    obtain ⟨sfA, hStA, hExA, hTrA, hFsA⟩ := nondetA_run hvalid hLoadA 0#8
    have hTrEq : Observer.stdio.projectTrace sfA.trace = Observer.stdio.projectTrace sfB.trace := by
      rw [hTrA, hTrB]; rfl
    have hOutEq : Observer.stdio.outcome (ProcessOutcome.ofOsState 0#64 sfA.os) =
        Observer.stdio.outcome (ProcessOutcome.ofOsState 0#64 sfB.os) := by
      simp only [Observer.stdio, ProcessOutcome.ofOsState, unreadStdin, hFsA, hFsB]
      rfl
    obtain ⟨I, hSim, hInit⟩ := cB.hybridSim_terminating
      (terminated_of_exited hExB) hStA (terminated_of_exited hExA) hTrEq hOutEq
    exact ⟨Nat, (· < ·), Nat.lt_wfRel.wf, I, 11, hSim, hInit⟩

/-- **Pilot 1 (Unlimited Memory `MemLimit.noLimit`, `∞`)**: Derived in one line from
    `pilot1_nondet_refines_scaled` via `elfInteractiveRefines_to_noLimit`. -/
public theorem pilot1_nondet_refines_noLimit :
    ElfInteractiveRefines canonBElf nondetAElf ProcessInputs.Valid Observer.stdio :=
  elfInteractiveRefines_to_noLimit pilot1_nondet_refines_scaled

/-- **Pilot 1 (Negative Witness — Symmetric Equivalence Fails)**: `nondetAElf` does **not**
    refine `canonBElf` (and hence universal symmetric equivalence is false), because `nondetAElf`
    has a valid execution where `SYS_GETRANDOM` returns `1#8`, emitting `'1'`, which `canonBElf`
    can never emit. -/
public theorem pilot1_not_symmetric_equiv :
    ¬ ElfInteractiveRefines nondetAElf canonBElf ProcessInputs.Valid Observer.stdio := by
  rintro ⟨imgB, imgA, hPB, hPA, hAll⟩
  rw [canonBElf_parse] at hPB; injection hPB with hB; subst hB
  rw [nondetAElf_parse] at hPA; injection hPA with hA; subst hA
  rcases hAll pilotWitnessInputs pilotWitnessInputs_valid with ⟨s0B, hLoadB, minA, _, hForAll⟩
  rcases hForAll minA (Nat.le_refl minA) with ⟨s0A, hLoadA, _, hRef⟩
  have hvalidA := withPhysMem_valid pilotWitnessInputs_valid minA
  rcases canonB_run pilotWitnessInputs_valid hLoadB with ⟨sfB, cB, ⟨hExB, hTrB, _⟩⟩
  have hBNoW := cB.noWrong (obs := Observer.stdio) (exited_no_step hExB) (not_isWrongState_exited hExB)
  have hBNoO : ∀ tr, ¬ HasBehavior Observer.stdio s0B (.oom tr) := by
    rintro tr ⟨u, hSt, hOom, _⟩
    rcases cB.reachable_mem (fun sve => exited_no_step (s := { sfB with sve := sve }) hExB) hSt with ⟨i, sve, rfl⟩
    by_cases hlt : i.1 < 11
    · have hrun := (cB.hstep ⟨i.1, hlt⟩).1
      change (cB.states i).status = .OutOfMemory at hOom
      rw [hrun] at hOom; cases hOom
    · have hi : i.1 = 11 := by have := i.2; omega
      have hin : i = ⟨11, Nat.lt_succ_self 11⟩ := Fin.ext hi
      change (cB.states i).status = .OutOfMemory at hOom
      rw [hin, cB.hf, hExB] at hOom; cases hOom
  obtain ⟨_, hSub⟩ := hRef hBNoW hBNoO
  obtain ⟨sfA, hStA, hExA, hTrA, _⟩ := nondetA_run hvalidA hLoadA 1#8
  have hBehA : HasBehavior Observer.stdio s0A
      (.terminates (Observer.stdio.projectTrace sfA.trace)
        (Observer.stdio.outcome (ProcessOutcome.ofOsState 0#64 sfA.os))) :=
    ⟨sfA, ProcessOutcome.ofOsState 0#64 sfA.os, hStA, terminated_of_exited hExA, rfl, rfl⟩
  have hBehB := hSub _ hBehA
  rcases hBehB with ⟨uB, _, hStB, hTB, hTrEq, _⟩
  rcases cB.reachable_mem (fun sve => exited_no_step (s := { sfB with sve := sve }) hExB) hStB with ⟨i, sve, rfl⟩
  by_cases hlt : i.1 < 11
  · have hrun : (cB.states i).status = .Running := (cB.hstep ⟨i.1, hlt⟩).1
    rcases hTB with ⟨_, hS, _⟩ | ⟨_, hS, _⟩
    · change (cB.states i).status = _ at hS; rw [hrun] at hS; cases hS
    · change (cB.states i).status = _ at hS; rw [hrun] at hS; cases hS
  · have hi : i.1 = 11 := by have := i.2; omega
    have hin : i = ⟨11, Nat.lt_succ_self 11⟩ := Fin.ext hi
    change Observer.stdio.projectTrace (cB.states i).trace = _ at hTrEq
    rw [hin, cB.hf] at hTrEq
    rw [hTrA, hTrB] at hTrEq
    have hNe : Observer.stdio.projectTrace [.stdout 0x30#8] ≠
        Observer.stdio.projectTrace [.stdout (0x30#8 + (1#8 &&& 1#8))] := by decide
    exact hNe hTrEq

end Equivalence.Testing.HybridNondetPilot
