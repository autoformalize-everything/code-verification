/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted
import Arm64.Trusted.Process

/-!
# SVE Process Nondeterminism Regression Tests (`Arm64.Testing.Regression.SveProcessNondeterminism`)

Kernel-checked regression suite covering:
1. **`ProcessInit.sveVl` → `ElfImage.loadState`**:
   - All five architectural power-of-two vector lengths (`128..2048` bits) map to the exact
     `ZCR_EL1.LEN[3:0]` selector (`vlBits`, `vlBytes`).
   - `ElfImage.loadState` initializes `CpuState.sve` to `SveState.ofVlLen inputs.init.sveVl.toVlLen`.
2. **Linux SVE syscall ABI havoc in `evalSvcRel`**:
   - Every `evalSvcRel` transition preserves `sve.vlLen`; `Syscall.standard` also preserves `vregs`
     (`V0..V31`).
   - Every arbitrary post-syscall `(zHigh', pregs', ffr')` is a valid `Step Program.pureMem`
     successor across `SVC #0` (`SYS_GETPID`).
   - Demonic negative disproof (`¬ StepReaches`): a program expecting `P0` to survive `SVC #0`
     (`PTRUE P0.B, ALL; SVC #0; CNTP X0, P0, P0.B; exit(X0)` expecting `exit(16)`) is unprovable
     because `evalSvcRel` can havoc `P0` to `0`.
3. **Fail-closed first-fault / non-fault SVE loads**:
   - Contiguous `LDFF1*`, `LDNF1*` (both immediate and register-offset forms) and first-fault
     gather loads (`ld1GatherScalarVec`, `ld1GatherVecImm` with `firstFault = true`) always trap
     with `.Exception "unmodeled nondeterministic SVE load"`, regardless of memory or `SP`.
-/

set_option autoImplicit false

namespace Arm64.Testing.Regression.SveProcessNondeterminism

open Arm64 Arm64.Process

/-! ## 1. `SveVl` Power-of-Two Vector Lengths & `ElfImage.loadState` -/

theorem sveVl_params_exact :
    (SveState.ofVlLen (SveVl.toVlLen .vl128)).vlBits = 128 ∧
    (SveState.ofVlLen (SveVl.toVlLen .vl128)).vlBytes = 16 ∧
    (SveState.ofVlLen (SveVl.toVlLen .vl256)).vlBits = 256 ∧
    (SveState.ofVlLen (SveVl.toVlLen .vl256)).vlBytes = 32 ∧
    (SveState.ofVlLen (SveVl.toVlLen .vl512)).vlBits = 512 ∧
    (SveState.ofVlLen (SveVl.toVlLen .vl512)).vlBytes = 64 ∧
    (SveState.ofVlLen (SveVl.toVlLen .vl1024)).vlBits = 1024 ∧
    (SveState.ofVlLen (SveVl.toVlLen .vl1024)).vlBytes = 128 ∧
    (SveState.ofVlLen (SveVl.toVlLen .vl2048)).vlBits = 2048 ∧
    (SveState.ofVlLen (SveVl.toVlLen .vl2048)).vlBytes = 256 := by
  decide

theorem sveVl_bits_bytes_consistent (vl : SveVl) :
    (SveState.ofVlLen vl.toVlLen).vlBits = vl.bits ∧
    (SveState.ofVlLen vl.toVlLen).vlBytes = vl.bytes := by
  cases vl <;> decide

theorem loadState_sets_sveVl {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) :
    s0.sve = SveState.ofVlLen inputs.init.sveVl.toVlLen := by
  unfold ElfImage.loadState at hload
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hload
  repeat (first
    | (cases hload; rfl)
    | cases hload
    | split at hload)

/-! ## 2. SVE Syscall Havoc Across `SVC #0` (`evalSvcRel`) -/

theorem evalSvcRel_preserves_vlLen {OsExt VmExt : Type}
    {svc : SvcRel OsExt VmExt} {s s' : CpuState OsExt VmExt}
    (h : evalSvcRel svc s s') :
    s'.sve.vlLen = s.sve.vlLen := by
  rcases h with ⟨_, _, _, hvl, rfl⟩
  exact hvl

private def loadRxWords (base : BitVec 64) (ws : List (BitVec 32)) (m : Memory) : Memory :=
  match ws with
  | [] => m
  | w :: rest =>
    let bs := leBytes32 w
    let m1 : Memory := ⟨fun a =>
      if (a - base).toNat < 4 then
        some (some (Perm.rx, VmMeta.defaultMeta), bs.getD (a - base).toNat 0#8)
      else m.cells a⟩
    loadRxWords (base + 4#64) rest m1

/-- 1-instruction `SVC #0` (`SYS_GETPID = 172`) with `VL = 256` (`vlLen = 1#4`), non-zero `V0`,
    non-zero `Z0[255:128]`, non-zero `P0`, and non-zero `FFR`. -/
private def sveSvcInit : State :=
  let m := loadRxWords 0x10000#64 [0xd4000001#32] Mem.empty
  let s0 : State := {
    pc     := 0x10000#64
    mem    := m
    sve    := SveState.ofVlLen (SveVl.toVlLen .vl256)
    status := .Running
    os     := {}
  }
  ((((s0.writeReg64 .x8 SYS_GETPID).writeZReg 0#5
      ((0xdeadbeef#2048 <<< 128) ||| 0x0123456789abcdef0123456789abcdef#2048))
    |>.writePReg 0#4 0xffffffff#256)
    |>.writeFfr 0xffffffff#256)

/-- `SVC #0` (`SYS_GETPID`) allows arbitrary post-syscall `Z[VL-1:128]`, `P0..P15`, and `FFR`
    while preserving `vlLen` (`VL = 256`) and `V0..V31` (`vregs`). -/
theorem sve_svc_havocs_upper_z_p_ffr_preserves_vl_vregs
    (zHigh' : ZHighFile) (pregs' : PRegFile) (ffr' : BitVec 256) :
    ∃ s', Step Program.pureMem sveSvcInit s' ∧
      s'.sve.vlLen = SveVl.toVlLen .vl256 ∧
      s'.sve.zHigh = zHigh' ∧
      s'.sve.pregs = pregs' ∧
      s'.sve.ffr = ffr' ∧
      s'.vregs = sveSvcInit.vregs := by
  have hfetch : Program.pureMem.fetchMem sveSvcInit.mem sveSvcInit.pc =
      some (.system false 0#16) := by decide
  let sRaw := execGetpid sveSvcInit
  let sve' : SveState :=
    { vlLen := sveSvcInit.sve.vlLen, zHigh := zHigh', pregs := pregs', ffr := ffr' }
  refine ⟨{ wrapSvcState sveSvcInit sRaw with sve := sve' },
    Step.exec_svc rfl hfetch ⟨sRaw, sve', ?_, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  have hnr : sveSvcInit.readReg64 .x8 = SYS_GETPID := by decide
  change Syscall.standard sveSvcInit sRaw
  unfold Syscall.standard Syscall.dispatch
  rw [hnr]
  rfl

/-- Program that expects `P0` to survive `SVC #0` (`SYS_GETPID`):
    - `0x10000`: `SVC #0` (`SYS_GETPID`, returns `1` in `X0`, havocs `P0`)
    - `0x10004`: `CNTP X0, P0, P0.B` (`0x25208000`)
    - `0x10008`: `MOVZ X8, #93` (`SYS_EXIT`, `0xd2800ba8`)
    - `0x1000c`: `SVC #0` (`exit(X0)`) -/
private def svePredAcrossSvcInit : State :=
  let words : List (BitVec 32) := [0xd4000001#32, 0x25208000#32, 0xd2800ba8#32, 0xd4000001#32]
  let m := loadRxWords 0x10000#64 words Mem.empty
  let s0 : State := {
    pc     := 0x10000#64
    mem    := m
    sve    := SveState.ofVlLen (SveVl.toVlLen .vl128)
    status := .Running
    os     := {}
  }
  ((s0.writeReg64 .x8 SYS_GETPID).writePReg 0#4 0xffff#256)

/-- **Demonic negative disproof (`¬ StepReaches`)**: a program that relies on `P0`
    surviving `SVC #0` (`CNTP X0, P0, P0.B; exit(X0)` expecting `exit(16)`) cannot be proved,
    because `evalSvcRel` can havoc `P0` to `0`, making the program exit with `0`. -/
theorem sve_pred_not_preserved_across_svc :
    ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 16#64) svePredAcrossSvcInit := by
  intro hreach
  cases hreach with
  | here hdone => cases hdone
  | step _ _ hnext1 =>
    have hfetch0 : Program.pureMem.fetchMem svePredAcrossSvcInit.mem svePredAcrossSvcInit.pc =
        some (.system false 0#16) := by decide
    let s1Raw := execGetpid svePredAcrossSvcInit
    let sveZero : SveState := SveState.ofVlLen (SveVl.toVlLen .vl128)
    let s1 := { wrapSvcState svePredAcrossSvcInit s1Raw with sve := sveZero }
    have hstep1 : Step Program.pureMem svePredAcrossSvcInit s1 := by
      refine Step.exec_svc rfl hfetch0 ⟨s1Raw, sveZero, ?_, rfl, rfl⟩
      have hnr : svePredAcrossSvcInit.readReg64 .x8 = SYS_GETPID := by decide
      change Syscall.standard svePredAcrossSvcInit s1Raw
      unfold Syscall.standard Syscall.dispatch
      rw [hnr]; rfl
    cases hnext1 s1 hstep1 with
    | here hdone => cases hdone
    | step _ _ hnext2 =>
      have hfetch1 : Program.pureMem.fetchMem s1.mem s1.pc =
          some (.sve (.cntp .B8 0#4 0#4 0#5)) := by decide
      let s2 := execInstPure (.sve (.cntp .B8 0#4 0#4 0#5)) s1
      have hstep2 : Step Program.pureMem s1 s2 :=
        Step.exec rfl hfetch1 (by intro h; cases h)
      cases hnext2 s2 hstep2 with
      | here hdone => cases hdone
      | step _ _ hnext3 =>
        have hfetch2 : Program.pureMem.fetchMem s2.mem s2.pc =
            some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) := by decide
        let s3 := execInstPure (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) s2
        have hstep3 : Step Program.pureMem s2 s3 :=
          Step.exec rfl hfetch2 (by intro h; cases h)
        cases hnext3 s3 hstep3 with
        | here hdone => cases hdone
        | step _ _ hnext4 =>
          have hfetch3 : Program.pureMem.fetchMem s3.mem s3.pc =
              some (.system false 0#16) := by decide
          let s4Raw := execExit s3
          let s4 := { wrapSvcState s3 s4Raw with sve := s3.sve }
          have hstep4 : Step Program.pureMem s3 s4 := by
            refine Step.exec_svc rfl hfetch3 ⟨s4Raw, s3.sve, ?_, rfl, rfl⟩
            have hnr : s3.readReg64 .x8 = SYS_EXIT := by decide
            change Syscall.standard s3 s4Raw
            unfold Syscall.standard Syscall.dispatch
            rw [hnr]; rfl
          have hs4_exit : s4.status = .Exited 0#64 := by decide
          cases hnext4 s4 hstep4 with
          | here hdone => rw [hs4_exit] at hdone; cases hdone
          | step hrun _ _ => rw [hs4_exit] at hrun; cases hrun

/-! ## 3. Fail-Closed `LDFF1*`, `LDNF1*`, and First-Fault Gathers -/

theorem ldff1_imm_fail_closed (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (rn zt : BitVec 5) (imm4 : BitVec 4) (s : State) :
    execInstPure (.sve (.ld1Imm .firstFault es msz signed pg rn zt imm4)) s =
      s.setStatus (.Exception "unmodeled nondeterministic SVE load") := rfl

theorem ldnf1_imm_fail_closed (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (rn zt : BitVec 5) (imm4 : BitVec 4) (s : State) :
    execInstPure (.sve (.ld1Imm .nonFault es msz signed pg rn zt imm4)) s =
      s.setStatus (.Exception "unmodeled nondeterministic SVE load") := rfl

theorem ldff1_reg_fail_closed (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (rn rm zt : BitVec 5) (s : State) :
    execInstPure (.sve (.ld1Reg .firstFault es msz signed pg rn rm zt)) s =
      s.setStatus (.Exception "unmodeled nondeterministic SVE load") := rfl

theorem ldnf1_reg_fail_closed (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (rn rm zt : BitVec 5) (s : State) :
    execInstPure (.sve (.ld1Reg .nonFault es msz signed pg rn rm zt)) s =
      s.setStatus (.Exception "unmodeled nondeterministic SVE load") := rfl

theorem ldff1_gather_scalar_vec_fail_closed (is64 : Bool) (msz : SveElemSize)
    (signed scaled offSigned offIs64 : Bool) (pg : BitVec 3) (rn zm zt : BitVec 5) (s : State) :
    execInstPure (.sve (.ld1GatherScalarVec is64 msz signed true scaled offSigned offIs64 pg rn zm zt)) s =
      s.setStatus (.Exception "unmodeled nondeterministic SVE load") := rfl

theorem ldff1_gather_vec_imm_fail_closed (is64 : Bool) (msz : SveElemSize)
    (signed : Bool) (pg : BitVec 3) (zn zt : BitVec 5) (imm5 : BitVec 5) (s : State) :
    execInstPure (.sve (.ld1GatherVecImm is64 msz signed true pg zn zt imm5)) s =
      s.setStatus (.Exception "unmodeled nondeterministic SVE load") := rfl

end Arm64.Testing.Regression.SveProcessNondeterminism
