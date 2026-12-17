/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec
import ProofLib.Logic.World
meta import ProofLib.Core.FastExec

/-!
# Regression & Integration Tests for `ProofLib.Arm64.FastExec`

Covers the core invariants and end-to-end composition theorems of `ProofLibFastExecCore` and
`ProofLibFastExecArm64`:
1. $O(1)$ 32 MiB `FastMem` (`mapZero`, `fastCanMap`, `fastCountRw`, `write64`, `read64?`,
   `unmapNonFrozen`) and `PartialMemTags` (`markUninitRange`, `clearRange`, byte/range queries).
2. Byte-granular partial evaluation (`MOV w23, w0` + `CBNZ w23` from a 32-bit partial return
   value, `STP`/`LDP` spilling and refilling `.relPtr`, `.unknown`, and mixed-byte tags, and
   Tier 2 `evalPureFallbackPartial` on `MUL`, `MOVI`, and `FADD` with `.unknown` caller-saved
   registers and active relocatable `mmap` regions).
3. Whole-binary `Arm64.Process.ElfRunsTo` proofs on minimal synthetic AArch64 ELF64 binaries:
   - 100-iteration sum loop (`5050`) exercising warm `DecCache` and constant-time trace
     certification (`(AsmCore.ctTrace? tr).isSome = true`).
   - Relocatable anonymous `SYS_mmap` + `.relPtr` `SYS_write` (`"OK\n"`) + `SYS_brk(0)` +
     `SYS_munmap` + `SYS_exit_group(0)`.
4. End-to-end ProofLib V4 `Arm64CcCallOk` → `HoareHookBridge.arm64CcCallOk_stepReaches_nosvc_exact`
   → `applyHookReturn_agrees_of_maskedPostRel` → `elfRunsTo_of_fastRunWithHook` integration on a
   synthetic caller/callee ELF.
5. Negative sound fail-closed checks (`fastStep1Partial`, `evalPureFallbackPartial`,
   `fastStep1PartialCt`, `guardedStatic`, and `#guard_msgs` rejections).
6. `CkptMacro` round-trip verification (`fast_hex_chunks`, `fastexec_r32_bv64`,
   `fastexec_dirty_cells`, `fastexec_partial_mem_tags`).
7. Signal & futex syscalls (`SYS_tkill`, `SYS_tgkill`, `SYS_rt_sigprocmask` mask/unblock delivery,
   `SYS_sigaltstack`, `SYS_rt_sigaction`, and `SYS_futex` `FUTEX_WAKE` / `FUTEX_WAKE_PRIVATE`).
8. `Chunked` execution (`fastRunChunkPartial`, `fastRunChunkPartialAvoidPcs`,
   `fastRunChunkPartialGuarded`, `PartialReachable.trans`, `PartialReachableGuarded.trans`,
   and `checkPartialAbortedNonEmptyStdout`).
9. Partial-tag precision (`ORR w8, w9, w8, LSL #16` on `.bytes`, `BFXIL` on `.bytes`, 64-bit
   `MOVK` on `.relPtr`, and `simdThreeSame` `ORR`/`EOR` on `.hiUnknown`).
10. `ReconvergentDiamond` (`tryStepZeroSlackDiamond` fast-fail, matched diamond merge via
    `fastStep1Partial`, and `tryStepZeroSlackDiamond_sound` witness).
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Testing.FastExec.UnitTests

open _root_.Arm64
open _root_.Arm64.Process
open AsmCore
open AsmCore.Process
open AtomSep
open ProofLib.Core.FastExec
open ProofLib.Core.FastExec.CkptMacro
open ProofLib.Arm64.FastExec
open ProofLib.Arm64.V4
open ProofLib.V4

/-! ## 1. `FastMem` & `PartialOverlay` $O(1)$ 32 MiB Tests -/

def testBase32MiB : BitVec 64 := 0x10000000#64
def testSize32MiB : Nat := 32 * 1024 * 1024

def fmMapped32MiB : FastMem :=
  FastMem.empty.mapZero testBase32MiB testSize32MiB Perm.rw true

def fmWritten32MiB : FastMem :=
  fmMapped32MiB.write64 (testBase32MiB + 0x1234560#64) 0x0123456789abcdef#64

def fmUnmapped32MiB : FastMem :=
  fmWritten32MiB.unmapNonFrozen testBase32MiB testSize32MiB

theorem fastMem_32MiB_canMap_initial :
    FastMem.empty.fastCanMap testBase32MiB testSize32MiB = true := by
  rfl_kernel

theorem fastMem_32MiB_mapZero_canMap_false :
    fmMapped32MiB.fastCanMap testBase32MiB testSize32MiB = false := by
  rfl_kernel

theorem fastMem_32MiB_mapZero_countRw :
    fmMapped32MiB.fastCountRw testBase32MiB testSize32MiB = testSize32MiB := by
  rfl_kernel

theorem fastMem_32MiB_write64_read64 :
    fmWritten32MiB.read64? (testBase32MiB + 0x1234560#64) = some 0x0123456789abcdef#64 := by
  rfl_kernel

theorem fastMem_32MiB_untouched_zero :
    fmWritten32MiB.read64? (testBase32MiB + 0x0010000#64) = some 0#64 := by
  rfl_kernel

theorem fastMem_32MiB_unmap_canMap :
    fmUnmapped32MiB.fastCanMap testBase32MiB testSize32MiB = true := by
  rfl_kernel

theorem fastMem_32MiB_unmap_countRw :
    fmUnmapped32MiB.fastCountRw testBase32MiB testSize32MiB = 0 := by
  rfl_kernel

theorem fastMem_32MiB_unmap_read64_none :
    fmUnmapped32MiB.read64? (testBase32MiB + 0x1234560#64) = none := by
  rfl_kernel

def mtUninit32MiB : PartialMemTags :=
  PartialMemTags.empty.markUninitRange testBase32MiB testSize32MiB

def mtClearedSlice : PartialMemTags :=
  mtUninit32MiB.clearRange (testBase32MiB + 0x100000#64) 4096

theorem partialMemTags_32MiB_inside_unknown :
    mtUninit32MiB.get testBase32MiB = .unknown ∧
    mtUninit32MiB.get (testBase32MiB + 0x1ffffff#64) = .unknown :=
  ⟨by rfl_kernel, by rfl_kernel⟩

theorem partialMemTags_32MiB_outside_conc :
    mtUninit32MiB.get (testBase32MiB - 1#64) = .conc ∧
    mtUninit32MiB.get (testBase32MiB + BitVec.ofNat 64 testSize32MiB) = .conc :=
  ⟨by rfl_kernel, by rfl_kernel⟩

theorem partialMemTags_32MiB_clearRange_slice :
    mtClearedSlice.get (testBase32MiB + 0x100000#64) = .conc ∧
    mtClearedSlice.get (testBase32MiB + 0x100fff#64) = .conc ∧
    mtClearedSlice.get (testBase32MiB + 0x101000#64) = .unknown ∧
    mtClearedSlice.get (testBase32MiB + 0x0fffff#64) = .unknown :=
  ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel⟩

theorem partialMemTags_32MiB_clearRange_isRangeAllConc :
    mtClearedSlice.isRangeAllConc (testBase32MiB + 0x100000#64) 8 = true ∧
    mtClearedSlice.isRangeAllConc (testBase32MiB + 0x100ffc#64) 8 = false :=
  ⟨by rfl_kernel, by rfl_kernel⟩

/-! ## 2. Byte-Granular `PartialEval` & `.relPtr` Propagation Tests -/

def low32ConcHi32Unknown : RegTag :=
  .bytes ⟨.conc, .conc, .conc, .conc, .unknown, .unknown, .unknown, .unknown⟩

def mixedByteTag : RegTag :=
  .bytes ⟨.conc, .conc, .unknown, .unknown, .conc, .unknown, .unknown, .conc⟩

def mkCodeFastState (pc : BitVec 64) (words : List (BitVec 32))
    (stackBase : BitVec 64 := 0x7ffe0000#64) (stackLen : Nat := 0x20000) :
    Arm64PartialFastState :=
  let bytes := words.flatMap AsmCore.leBytes32
  let codeReg : FastRegion :=
    { start := pc, len := bytes.length, perm := Perm.rx, nonAnonLen := bytes.length,
      tree := takeSmallBytesTree bytes.length bytes }
  let fm := FastMem.initEmpty [codeReg] stackBase stackLen
  let fs : Arm64FastState :=
    { sp := stackBase + BitVec.ofNat 64 stackLen
      pc := pc
      mem := fm }
  Arm64PartialFastState.ofConcrete fs (pc.toNat + 0x1000) stackBase.toNat

-- `MOV w23, w0` (`ORR w23, wzr, w0` = `0x2a0003f7`) followed by `CBNZ w23, #0x10` (`0x35000097`).
def partialCbnzWords : List (BitVec 32) := [0x2a0003f7#32, 0x35000097#32]

def psPartialRet (lowVal : BitVec 64) : Arm64PartialFastState :=
  (mkCodeFastState 0x410000#64 partialCbnzWords).setReg64 .x0
    (0xdeadbeef00000000#64 ||| lowVal) low32ConcHi32Unknown

theorem partial_mov_w23_cbnz_fallthrough :
    (fastStep1Partial (psPartialRet 0#64) >>= fun ps1 =>
      (fastStep1Partial ps1).map fun ps2 =>
        (ps1.getGprTag (.gpr 23#5), ps1.fs.readReg64 (.gpr 23#5), ps2.fs.pc)) =
      some (.conc, 0#64, 0x410008#64) := by
  rfl_kernel

theorem partial_mov_w23_cbnz_taken :
    (fastStep1Partial (psPartialRet 7#64) >>= fun ps1 =>
      (fastStep1Partial ps1).map fun ps2 =>
        (ps1.getGprTag (.gpr 23#5), ps1.fs.readReg64 (.gpr 23#5), ps2.fs.pc)) =
      some (.conc, 7#64, 0x410014#64) := by
  rfl_kernel

-- `STP x19, x20, [sp, #-16]!` (`0xa9bf53f3`), `MOVZ x19, #0` (`0xd2800013`),
-- `MOVZ x20, #0` (`0xd2800014`), `LDP x21, x22, [sp], #16` (`0xa8c15bf5`).
def spillFillWords : List (BitVec 32) :=
  [0xa9bf53f3#32, 0xd2800013#32, 0xd2800014#32, 0xa8c15bf5#32]

def psSpillInit (x20Val : BitVec 64) (x20Tag : RegTag) : Arm64PartialFastState :=
  let base := mkCodeFastState 0x410000#64 spillFillWords
  let mmapReg : MmapRegion := { id := 0, len := 4096, active := true, perm := Perm.rw }
  let fm1 := base.fs.mem.mapZero (shadowBaseOfId 0) 4096 Perm.rw true
  let ps0 : Arm64PartialFastState :=
    { base with fs := base.fs.withMem fm1, mmaps := [mmapReg], nextMmapId := 1 }
  let ps1 := ps0.setReg64 (.gpr 19#5) (shadowBaseOfId 0 + 0x40#64) (.relPtr 0 0x40#64)
  ps1.setReg64 (.gpr 20#5) x20Val x20Tag

theorem partial_stp_ldp_relPtr_and_unknown :
    ((fastRunStepsPartial 4 (psSpillInit 0x1122334455667788#64 .unknown)).map fun ps4 =>
      (ps4.getGprTag (.gpr 21#5), ps4.fs.readReg64 (.gpr 21#5),
       ps4.getGprTag (.gpr 22#5), ps4.fs.sp)) =
      some (.relPtr 0 0x40#64, shadowBaseOfId 0 + 0x40#64, .unknown, 0x80000000#64) := by
  rfl_kernel

theorem partial_stp_ldp_mixed_bytes :
    ((fastRunStepsPartial 4 (psSpillInit 0xaa0000bb0000ccdd#64 mixedByteTag)).map fun ps4 =>
      (ps4.getGprTag (.gpr 21#5), ps4.getGprTag (.gpr 22#5), ps4.fs.readReg64 (.gpr 22#5))) =
      some (.relPtr 0 0x40#64, mixedByteTag, 0xaa0000bb0000ccdd#64) := by
  rfl_kernel

-- Tier 2 `evalPureFallbackPartial` with poisoned caller-saved regs, poisoned PSTATE, and active `mmap`.
def psTier2Base : Arm64PartialFastState :=
  let base := mkCodeFastState 0x410000#64 []
  let mmapReg : MmapRegion := { id := 0, len := 4096, active := true, perm := Perm.rw }
  let fm1 := base.fs.mem.mapZero (shadowBaseOfId 0) 4096 Perm.rw true
  let ps0 : Arm64PartialFastState :=
    { base with
      fs := base.fs.withMem fm1
      pstatePoison := true
      mmaps := [mmapReg]
      nextMmapId := 1 }
  let ps1 := ps0.setReg64 .x0 0xbad#64 .unknown
  let ps2 := ps1.setReg64 (.gpr 9#5) 0xbad#64 .unknown
  let ps3 := ps2.setVReg 3#5 0xdead#128 .unknown
  let ps4 := ps3.setReg64Conc .x1 6#64
  let ps5 := ps4.setReg64Conc .x2 7#64
  let ps6 := ps5.setVReg 0#5 0x3ff8000000000000#128 .conc -- IEEE-754 f64 1.5
  ps6.setVReg 1#5 0x4002000000000000#128 .conc             -- IEEE-754 f64 2.25

-- `MUL x3, x1, x2` (`MADD x3, x1, x2, xzr`), `MOVI v0.16b, #0x5a`, `FADD d2, d0, d1`.
def instMul : Arm64.Instr := .dataProc3 .W64 .MADD .x3 .x1 .x2 .xzr
def instMovi : Arm64.Instr := .simdImmShift true false 0#4 2#3 0b11100#5 26#5 0#5
def instFadd : Arm64.Instr := .fpDataProc2 1#2 1#5 2#4 0#5 2#5

theorem tier2_evalPureFallback_mul_movi_fadd :
    (evalPureFallbackPartial psTier2Base instMul >>= fun ps1 =>
      evalPureFallbackPartial ps1 instFadd >>= fun ps2 =>
        (evalPureFallbackPartial ps2 instMovi).map fun ps3 =>
          (ps1.getGprTag .x3, ps1.fs.readReg64 .x3, ps1.getGprTag .x0,
           ps2.getVRegTag 2#5, ps2.fs.readVReg 2#5, ps2.getVRegTag 3#5,
           ps3.getVRegTag 0#5, ps3.fs.readVReg 0#5, ps3.getGprTag (.gpr 9#5),
           ps3.mmaps.length)) =
      some (.conc, 42#64, .unknown,
            .conc, 0x400e000000000000#128, .unknown,
            .conc, 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a#128, .unknown, 1) := by
  rfl_kernel

/-! ## 3. Synthetic Static ELF64 Builder, Loop + `ctTrace?`, & Relocatable `SYS_mmap` Tests -/

private def u16le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (n % 256), BitVec.ofNat 8 ((n / 256) % 256)]

private def u32le (n : Nat) : List (BitVec 8) :=
  u16le (n % 65536) ++ u16le ((n / 65536) % 65536)

private def u64le (n : Nat) : List (BitVec 8) :=
  u32le (n % 4294967296) ++ u32le ((n / 4294967296) % 4294967296)

/-- Minimal static AArch64 ELF64 with one `PT_LOAD` `RX` segment at `0x400000` and code starting at
    entry point `0x400080` (file offset `0x80`). -/
private def mkSingleRxElf (codeWords : List (BitVec 32)) : List (BitVec 8) :=
  let codeBytes := codeWords.flatMap AsmCore.leBytes32
  let fileLen := 0x80 + codeBytes.length
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8,
     0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
    u16le 2 ++ u16le 183 ++ u32le 1 ++
    u64le 0x400080 ++ u64le 64 ++ u64le 0 ++
    u32le 0 ++ u16le 64 ++ u16le 56 ++ u16le 1 ++
    u16le 64 ++ u16le 0 ++ u16le 0
  let phdr : List (BitVec 8) :=
    u32le 1 ++ u32le 5 ++ u64le 0 ++ u64le 0x400000 ++
    u64le 0x400000 ++ u64le fileLen ++ u64le fileLen ++ u64le 0x1000
  let pad8 : List (BitVec 8) := List.replicate 8 0#8
  ehdr ++ phdr ++ pad8 ++ codeBytes

private def mkSingleRxDesc (codeWords : List (BitVec 32)) : FastElfCore.FastElfDesc :=
  let fileLen := 0x80 + 4 * codeWords.length
  { entry := 0x400080#64
    phdrVaddr := 0x400040#64
    phent := 56
    phnum := 1
    segments :=
      [ { start := 0x400000#64
          perm := Perm.rx
          regionSize := 0x1000
          fileStart := 0
          fileLen := fileLen
          padLen := 0x1000 - fileLen
          nonAnonLen := 0x1000 } ]
    brkStart := 0x401000#64 }

private def isExitedWith (code : BitVec 64) : AsmCore.ExecStatus → Bool
  | .Exited c => c == code
  | _ => false

private theorem eq_exited_of_isExitedWith {code : BitVec 64} {st : AsmCore.ExecStatus}
    (h : isExitedWith code st = true) : st = .Exited code := by
  cases st with
  | Exited c => simp only [isExitedWith, beq_iff_eq] at h; rw [h]
  | _ => cases h

def defaultInputs : ProcessInputs := {}

/-! ### 3a. 100-Iteration Sum Loop (`5050`) + Warm `DecCache` + `ctTrace?` -/

-- `0x400080`: movz x0, #0; movz x1, #100
-- `0x400088`: add x0, x0, x1; subs x1, x1, #1; b.ne -8
-- `0x400094`: movz x8, #94 (SYS_exit_group); svc #0
private def loopCodeWords : List (BitVec 32) :=
  [ 0xd2800000#32, 0xd2800c81#32,
    0x8b010000#32, 0xf1000421#32, 0x54ffffc1#32,
    0xd2800bc8#32, 0xd4000001#32 ]

def loopElfBytes : List (BitVec 8) := mkSingleRxElf loopCodeWords
private def loopElfDesc : FastElfCore.FastElfDesc := mkSingleRxDesc loopCodeWords

private theorem loopElf_desc_ok :
    FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg loopElfBytes loopElfDesc = true := by
  rfl_kernel

private theorem loopElf_run_ct_check :
    (match initElfPartialState loopElfDesc loopElfBytes defaultInputs 0x401000 with
     | none => false
     | some ps0 =>
       match fastRunUntilExitPartialCt 9 ps0 with
       | none => false
       | some psFinal =>
         -- Linux `exit_group` masks status to the low 8 bits (`5050 &&& 0xff = 186`).
         isExitedWith 186#64 psFinal.fs.status &&
         FastFs.checkStdout psFinal.fs.trace [] &&
         (psFinal.fs.decCache.get? 0x400088#64).isSome) = true := by
  rfl_kernel

/-- Whole-binary `ElfRunsTo` with constant-time trace certification on a 100-iteration sum loop. -/
theorem loopElf_elfRunsTo_ct :
    Arm64.Process.ElfRunsTo loopElfBytes (· = defaultInputs)
      (fun _ out => out.exitCode = 186#64 ∧ out.signal = none ∧ out.stdout = [])
      (fun _ _ => False)
      Arm64.Program.pureMem
      (fun _ _ tr => (AsmCore.ctTrace? tr).isSome = true) := by
  have hchk := loopElf_run_ct_check
  cases hinit : initElfPartialState loopElfDesc loopElfBytes defaultInputs 0x401000 with
  | none => rw [hinit] at hchk; cases hchk
  | some ps0 =>
    rw [hinit] at hchk; dsimp only at hchk
    cases hrun : fastRunUntilExitPartialCt 9 ps0 with
    | none => rw [hrun] at hchk; cases hchk
    | some psFinal =>
      rw [hrun] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hstB, hstdout⟩, _⟩ := hchk
      have hst : psFinal.fs.status = .Exited 186#64 := eq_exited_of_isExitedWith hstB
      refine elfRunsTo_of_fastRunUntilExitCt loopElf_desc_ok hinit hrun (Or.inl ⟨?_, ?_⟩)
      · rw [hst]; rfl
      · intro out hoag
        obtain ⟨hexit, hsig⟩ := hoag.exitCode_of_exited hst
        exact ⟨hexit, hsig, hoag.checkStdout_sound hstdout⟩

/-! ### 3b. Relocatable `SYS_mmap` + `.relPtr` `SYS_write` + `SYS_brk(0)` + `SYS_munmap` -/

private def mmapCodeWords : List (BitVec 32) :=
  [ -- SYS_mmap(0, 4096, PROT_READ|PROT_WRITE=3, MAP_PRIVATE|MAP_ANON=0x22, -1, 0)
    0xd2800000#32, -- movz x0, #0
    0xd2820001#32, -- movz x1, #4096
    0xd2800062#32, -- movz x2, #3
    0xd2800443#32, -- movz x3, #0x22
    0x92800004#32, -- movn x4, #0  (-1)
    0xd2800005#32, -- movz x5, #0
    0xd2801bc8#32, -- movz x8, #222 (SYS_mmap)
    0xd4000001#32, -- svc  #0
    -- Save relocatable pointer in x19 and store "OK\n" (`0x4f, 0x4b, 0x0a`) at `[x19]`
    0xaa0003f3#32, -- orr  x19, xzr, x0
    0x528969e0#32, -- movz w0, #0x4b4f
    0x72a00140#32, -- movk w0, #0x000a, lsl #16
    0xb9000260#32, -- str  w0, [x19]
    -- SYS_write(1, x19, 3)
    0xd2800020#32, -- movz x0, #1
    0xaa1303e1#32, -- orr  x1, xzr, x19
    0xd2800062#32, -- movz x2, #3
    0xd2800808#32, -- movz x8, #64 (SYS_write)
    0xd4000001#32, -- svc  #0
    -- SYS_brk(0)
    0xd2800000#32, -- movz x0, #0
    0xd2801ac8#32, -- movz x8, #214 (SYS_brk)
    0xd4000001#32, -- svc  #0
    -- SYS_munmap(x19, 4096)
    0xaa1303e0#32, -- orr  x0, xzr, x19
    0xd2820001#32, -- movz x1, #4096
    0xd2801ae8#32, -- movz x8, #215 (SYS_munmap)
    0xd4000001#32, -- svc  #0
    -- SYS_exit_group(0)
    0xd2800000#32, -- movz x0, #0
    0xd2800bc8#32, -- movz x8, #94 (SYS_exit_group)
    0xd4000001#32 ]

def mmapElfBytes : List (BitVec 8) := mkSingleRxElf mmapCodeWords
private def mmapElfDesc : FastElfCore.FastElfDesc := mkSingleRxDesc mmapCodeWords
def okNewlineBytes : List (BitVec 8) := [0x4f#8, 0x4b#8, 0x0a#8]

private theorem mmapElf_desc_ok :
    FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg mmapElfBytes mmapElfDesc = true := by
  rfl_kernel

private theorem mmapElf_run_check :
    (match initElfPartialState mmapElfDesc mmapElfBytes defaultInputs 0x401000 with
     | none => false
     | some ps0 =>
       match fastRunUntilExitPartial 6 ps0 with
       | none => false
       | some psFinal =>
         isExitedWith 0#64 psFinal.fs.status &&
         FastFs.checkStdout psFinal.fs.trace okNewlineBytes &&
         (psFinal.nextMmapId == 1) &&
         noActiveMmaps psFinal.mmaps) = true := by
  rfl_kernel

/-- Whole-binary `ElfRunsTo` proving demonic relocatable `SYS_mmap`, `.relPtr` `SYS_write`,
    `SYS_brk(0)`, `SYS_munmap`, and `SYS_exit_group(0)` end to end. -/
theorem mmapElf_elfRunsTo :
    Arm64.Process.ElfRunsTo mmapElfBytes (· = defaultInputs)
      (fun _ out => out.stdout = okNewlineBytes ∧ out.exitCode = 0#64 ∧ out.signal = none)
      (fun _ _ => False)
      Arm64.Program.pureMem := by
  have hchk := mmapElf_run_check
  cases hinit : initElfPartialState mmapElfDesc mmapElfBytes defaultInputs 0x401000 with
  | none => rw [hinit] at hchk; cases hchk
  | some ps0 =>
    rw [hinit] at hchk; dsimp only at hchk
    cases hrun : fastRunUntilExitPartial 6 ps0 with
    | none => rw [hrun] at hchk; cases hchk
    | some psFinal =>
      rw [hrun] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨hstB, hstdout⟩, _⟩, _⟩ := hchk
      have hst : psFinal.fs.status = .Exited 0#64 := eq_exited_of_isExitedWith hstB
      refine elfRunsTo_of_fastRunUntilExit mmapElf_desc_ok hinit hrun (Or.inl ⟨?_, ?_⟩)
      · rw [hst]; rfl
      · intro out hoag
        obtain ⟨hexit, hsig⟩ := hoag.exitCode_of_exited hst
        exact ⟨hoag.checkStdout_sound hstdout, hexit, hsig⟩

/-! ## 4. ProofLib V4 `Arm64CcCallOk` → `FastExec` Hoare-Hook Integration Test -/

-- Caller at `0x400080`: `movz x0, #41; bl +16 (0x400094); movz x8, #94; svc #0; nop`
-- Leaf `leafInc` at `0x400094` (8 bytes): `add x0, x0, #1; ret`
private def hookCodeWords : List (BitVec 32) :=
  [ 0xd2800520#32, -- 0x400080: movz x0, #41
    0x94000004#32, -- 0x400084: bl   0x400094
    0xd2800bc8#32, -- 0x400088: movz x8, #94 (SYS_exit_group)
    0xd4000001#32, -- 0x40008c: svc  #0
    0xd503201f#32, -- 0x400090: nop
    0x91000400#32, -- 0x400094: add  x0, x0, #1
    0xd65f03c0#32 ] -- 0x400098: ret

def hookElfBytes : List (BitVec 8) := mkSingleRxElf hookCodeWords
private def hookElfDesc : FastElfCore.FastElfDesc := mkSingleRxDesc hookCodeWords

def leafIncAddr : BitVec 64 := 0x400094#64
private def leafIncBytes : List (BitVec 8) :=
  AsmCore.leBytes32 0x91000400#32 ++ AsmCore.leBytes32 0xd65f03c0#32

def leafIncCtx : SepProp :=
  codeAt 0x400094#64 (AsmCore.leBytes32 0x91000400#32) ∗
  codeAt 0x400098#64 (AsmCore.leBytes32 0xd65f03c0#32)

def leafIncCc : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false

def leafIncSpec : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => emp
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x], [.int .w64 y] => ⌜y = x + 1#64⌝
    | _, _ => ⌜False⌝

private theorem leafIncSpec_post_eq (rb rb' : MachineRegs) :
    (V4CallSpec.toAbiSpec leafIncCc 0 leafIncSpec).post rb rb' =
      ⌜rb'.x0 = rb.x0 + 1#64⌝ := rfl

private instance instSepNoStopLeafIncPost (rb rb' : MachineRegs) :
    SepNoStop ((V4CallSpec.toAbiSpec leafIncCc 0 leafIncSpec).post rb rb') := by
  rw [leafIncSpec_post_eq]
  infer_instance

private theorem exec_add_x0_1_regs (s : Arm64.State) :
    MachineRegs.ofState (Arm64.execInstPure (.addSubImm .W64 .ADD .x0 .x0 1#12 false) s) =
      { MachineRegs.ofState s with x0 := s.readReg64 .x0 + 1#64 } := by
  cases s with
  | mk regs vregs sp pc pstate mem tpidr fpsr dit excl sve status os =>
    simp only [Arm64.execInstPure, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.CpuState.readReg,
      Arm64.CpuState.writeReg, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg64,
      Arm64.CpuState.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, MachineRegs.ofState,
      Bool.false_eq_true, ↓reduceIte]
    have h1 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
    rw [h1]
    congr 1
    simp

/-- ProofLib V4 `Arm64CcCallOk` contract for the 2-instruction leaf function `add x0, x0, #1; ret`. -/
theorem leafInc_ccCallOk :
    Arm64CcCallOk (fun _ => False) leafIncAddr leafIncCtx leafIncCc 0 leafIncSpec := by
  intro rb cap _ _
  let rb1 : MachineRegs := { rb with x0 := rb.x0 + 1#64 }
  have hstep1 :
      Reaches (fun _ => False) 0x400094#64
        (codeAt 0x400094#64 (AsmCore.leBytes32 0x91000400#32) ∗ regsOwn rb)
        (fun pc' => ⌜pc' = 0x400098#64⌝ ∗ regsOwn rb1) := by
    refine Reaches.step_pure_instr (by decide)
      (show Arm64.decode 0x91000400#32 = some (.addSubImm .W64 .ADD .x0 .x0 1#12 false) by decide)
      (fun s hrun hpc hrb => ?_)
    subst hrb
    refine ⟨hrun, ?_, exec_add_x0_1_regs s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [Arm64.execInstPure, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.CpuState.writeReg,
      Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC, hpc]
  have hstep2 :
      Reaches (fun _ => False) 0x400098#64
        (codeAt 0x400098#64 (AsmCore.leBytes32 0xd65f03c0#32) ∗ regsOwn rb1)
        (fun pc' => ⌜pc' = rb1.x30⌝ ∗ regsOwn rb1) := by
    refine Reaches.step_pure_instr (by decide)
      (show Arm64.decode 0xd65f03c0#32 = some (.ret .x30) by decide)
      (fun s hrun _ hrb => ?_)
    refine ⟨hrun, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [Arm64.execInstPure, Arm64.CpuState.setPC, ← hrb, MachineRegs.ofState,
        Arm64.CpuState.readReg64, Arm64.RegFile.read]
      rfl
    · simpa only [Arm64.execInstPure, Arm64.CpuState.setPC, MachineRegs.ofState] using hrb
  have h1f := Reaches.frame
    (codeAt 0x400098#64 (AsmCore.leBytes32 0xd65f03c0#32) ∗ StackBelow rb.sp cap) hstep1
  refine Reaches.mono_pre ?_ (Reaches.bind h1f fun pc1 => ?_)
  · dsimp only [leafIncCtx, leafIncSpec]
    rw [sepConj_emp]
    exact Entails.of_eq (by ac_rfl)
  · refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hpc1 => ?_)
    subst hpc1
    have h2f := Reaches.frame (StackBelow rb.sp cap) hstep2
    refine Reaches.conseq ?_ (fun pc' => ?_) h2f
    · exact Entails.of_eq (by ac_rfl)
    · have hpres : CallConvPreserved leafIncCc rb rb1 := by
        intro loc hloc
        simp only [leafIncCc, aapcs64CallConv, mkArm64CallConv, Arm64Loc.aapcs64Preserved,
          List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hx30 : rb1.x30 = rb.x30 := rfl
      rw [hx30]
      refine Entails.trans (Entails.of_eq (by ac_rfl :
        (⌜pc' = rb.x30⌝ ∗ regsOwn rb1) ∗ StackBelow rb.sp cap =
        ⌜pc' = rb.x30⌝ ∗ (regsOwn rb1 ∗ StackBelow rb.sp cap))) ?_
      refine sepConj_mono_right _ ?_
      refine Entails.trans ?_ (sepExists_intro _ rb1)
      have hpost_eq : leafIncSpec.post (readCallConvArgs leafIncCc rb)
          (readCallConvRets leafIncCc rb1) = ⌜rb1.x0 = rb.x0 + 1#64⌝ := rfl
      rw [hpost_eq]
      refine Entails.trans ?_ (pure_sepConj_intro_left hpres (Entails.refl _))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_intro (P := emp) (rfl : rb1.x0 = rb.x0 + 1#64))))
      rw [sepConj_emp]
      exact Entails.refl _

private theorem regTag_eq_conc_of_isConc {t : RegTag} (h : t.isConc = true) : t = .conc := by
  cases t <;> first | rfl | cases h

private theorem hookElf_desc_ok :
    FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg hookElfBytes hookElfDesc = true := by
  rfl_kernel

private def hookReturnState (ps1 : Arm64PartialFastState) : Arm64PartialFastState :=
  ps1.applyHookReturn 0x400088#64 [{ reg := 0#5, val := 42#64, tag := .conc }] [] []

private def checkRxBytesAt (fm : FastMem) (addr : BitVec 64) : List (BitVec 8) → Bool
  | [] => true
  | b :: rest =>
    (fm.perm addr == some Perm.rx) &&
    (fm.read8 addr == b) &&
    checkRxBytesAt fm (addr + 1#64) rest

private theorem checkRxBytesAt_sound :
    ∀ (bs : List (BitVec 8)) (fm : FastMem) (addr : BitVec 64),
      checkRxBytesAt fm addr bs = true →
      ∀ (i : Nat) (hi : i < bs.length),
        fm.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
        fm.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | b :: rest, fm, addr, h, 0, _ => by
    simp only [checkRxBytesAt, Bool.and_eq_true, beq_iff_eq] at h
    simpa using h.1
  | b :: rest, fm, addr, h, i + 1, hi => by
    simp only [checkRxBytesAt, Bool.and_eq_true, beq_iff_eq] at h
    have ih := checkRxBytesAt_sound rest fm (addr + 1#64) h.2 i (Nat.lt_of_succ_lt_succ hi)
    have haddr : addr + BitVec.ofNat 64 (i + 1) = (addr + 1#64) + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_comm]
    rw [haddr]
    exact ih

private theorem hookElf_run_check :
    (match initElfPartialState hookElfDesc hookElfBytes defaultInputs 0x401000 with
     | none => false
     | some ps0 =>
       match fastRunUntilPcPartial leafIncAddr 4 ps0 with
       | none => false
       | some ps1 =>
         match fastRunUntilExitPartial 4 (hookReturnState ps1) with
         | none => false
         | some psFinal =>
           (ps1.fs.sp.toNat % 16 == 0) &&
           (ps1.fs.readReg64 .x0 == 41#64) &&
           (ps1.getGprTag .x0).isConc &&
           (ps1.fs.readReg64 .x30 == 0x400088#64) &&
           (ps1.getGprTag .x30).isConc &&
           ps1.mmaps.isEmpty &&
           ps1.memTags.isEmpty &&
           ps1.fs.exclFails.isEmpty &&
           checkRxBytesAt ps1.fs.mem leafIncAddr leafIncBytes &&
           isExitedWith 42#64 psFinal.fs.status) = true := by
  rfl_kernel

private theorem read32_of_bytes {m : AsmCore.Memory} {a : BitVec 64} {w : BitVec 32}
    (hb : ∀ i (hi : i < 4), m.read8 (a + BitVec.ofNat 64 i) = (AsmCore.leBytes32 w)[i]'hi) :
    m.read32 a = w := by
  rw [AsmCore.Mem.read32, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i - 8 < 8
    · simp [h1, h2, show 8 + (i - 8) = i by omega]
    · by_cases h3 : i - 8 - 8 < 8
      · simp [h1, h2, h3, show 16 + (i - 8 - 8) = i by omega]
      · have h4 : i - 8 - 8 - 8 < 8 := by omega
        simp [h1, h2, h3, h4, show 24 + (i - 8 - 8 - 8) = i by omega]

/-- End-to-end integration test plugging a ProofLib V4 `Arm64CcCallOk` contract (`leafInc_ccCallOk`)
    into `FastExec` via `arm64CcCallOk_stepReaches_nosvc_exact`,
    `applyHookReturn_agrees_of_maskedPostRel`, and `elfRunsTo_of_fastRunWithHook`. -/
theorem hookElf_v4_elfRunsTo :
    Arm64.Process.ElfRunsTo hookElfBytes (· = defaultInputs)
      (fun _ out => out.exitCode = 42#64 ∧ out.signal = none)
      (fun _ _ => False)
      Arm64.Program.pureMem := by
  have hchk := hookElf_run_check
  cases hinit : initElfPartialState hookElfDesc hookElfBytes defaultInputs 0x401000 with
  | none => rw [hinit] at hchk; cases hchk
  | some ps0 =>
    rw [hinit] at hchk; dsimp only at hchk
    cases hpre : fastRunUntilPcPartial leafIncAddr 4 ps0 with
    | none => rw [hpre] at hchk; cases hchk
    | some ps1 =>
      rw [hpre] at hchk; dsimp only at hchk
      cases hpostRun : fastRunUntilExitPartial 4 (hookReturnState ps1) with
      | none => rw [hpostRun] at hchk; cases hchk
      | some psFinal =>
        rw [hpostRun] at hchk; dsimp only at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp16_ps, hx0_val⟩, hx0_c⟩, hx30_val⟩, hx30_c⟩,
          hmmaps_empty⟩, hmt_empty⟩, hexcl_empty⟩, hleaf_rx⟩, hst_finalB⟩ := hchk
        have hst_final : psFinal.fs.status = .Exited 42#64 := eq_exited_of_isExitedWith hst_finalB
        have hmmaps_nil : ps1.mmaps = [] := List.isEmpty_iff.mp hmmaps_empty
        have hexcl_nil : ps1.fs.exclFails = [] := List.isEmpty_iff.mp hexcl_empty
        refine elfRunsTo_of_fastRunWithHook hookElf_desc_ok hinit hpre
          (ps2 := hookReturnState ps1) ?_ hpostRun (Or.inl ⟨by rw [hst_final]; rfl, ?_⟩)
        · intro _ _ ρ1 s1 _ _ hag1 hrun1 hpc1 _
          have hleaf_len : leafIncBytes.length = 8 := rfl
          have hleaf_s1 : ∀ i (hi : i < leafIncBytes.length),
              s1.mem.perm (leafIncAddr + BitVec.ofNat 64 i) = some Perm.rx ∧
              s1.mem.isLazyFree (leafIncAddr + BitVec.ofNat 64 i) = false ∧
              s1.mem.read8 (leafIncAddr + BitVec.ofNat 64 i) = leafIncBytes[i]'hi := by
            intro i hi
            obtain ⟨hp, hr⟩ := checkRxBytesAt_sound leafIncBytes ps1.fs.mem leafIncAddr hleaf_rx i hi
            have hi8 : i < 8 := by omega
            have hva : (leafIncAddr + BitVec.ofNat 64 i).toNat < Arm64.USER_VA_LIMIT := by
              unfold leafIncAddr Arm64.USER_VA_LIMIT
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            have hno : ∀ r ∈ ps1.mmaps, ¬ InActiveMmap ρ1 r (leafIncAddr + BitVec.ofNat 64 i) := by
              intro r hr'; rw [hmmaps_nil] at hr'; cases hr'
            obtain ⟨hp1, _, hbyte⟩ := hag1.staticMem _ hva hno
            have hmt_conc : ps1.memTags.get (leafIncAddr + BitVec.ofNat 64 i) = .conc :=
              PartialMemTags.get_of_isEmpty hmt_empty _
            have hmap : (ps1.fs.mem.perm (leafIncAddr + BitVec.ofNat 64 i)).mapped = true := by
              rw [hp]; rfl
            have hba := hbyte hmap
            rw [hmt_conc] at hba
            exact ⟨hp1.trans hp, hag1.actual_isLazyFree_false _, hba.trans hr⟩
          let frozenDom : BitVec 64 → Bool := addrRangeDom leafIncAddr 8
          have hfrozen : ∀ a, frozenDom a = true →
              (s1.mem.perm a = some Perm.rx ∨ s1.mem.perm a = some Perm.ro) ∧
              s1.mem.isLazyFree a = false := by
            intro a ha
            have hlt : (a - leafIncAddr).toNat < 8 := by simpa [frozenDom, addrRangeDom] using ha
            have heq : leafIncAddr + BitVec.ofNat 64 (a - leafIncAddr).toNat = a := by
              have hbv : BitVec.ofNat 64 (a - leafIncAddr).toNat = a - leafIncAddr := by
                apply BitVec.eq_of_toNat_eq; simp
              rw [hbv, BitVec.add_comm]; exact BitVec.sub_add_cancel a leafIncAddr
            obtain ⟨hp, hnlf, _⟩ := hleaf_s1 (a - leafIncAddr).toNat (by omega)
            rw [heq] at hp hnlf
            exact ⟨Or.inl hp, hnlf⟩
          have hns_svc : NoSvcInMem (maskMem s1.mem frozenDom) := by
            intro pc halign hce
            have hmod := (bv64_and3_eq_zero_iff pc).mp halign
            have hp0 : ((maskMem s1.mem frozenDom).perm pc).x = true := by
              have h1 := hce
              simp only [AsmCore.Mem.canExec, AsmCore.Mem.allPerm, Bool.and_eq_true] at h1
              exact h1.1
            have hfd : frozenDom pc = true := by
              cases h : frozenDom pc with
              | true => rfl
              | false => rw [maskMem_perm_of_not_mem h] at hp0; cases hp0
            have hlt : (pc - leafIncAddr).toNat < 8 := by simpa [frozenDom, addrRangeDom] using hfd
            have hsub_eq : leafIncAddr + BitVec.ofNat 64 (pc - leafIncAddr).toNat = pc := by
              have hbv : BitVec.ofNat 64 (pc - leafIncAddr).toNat = pc - leafIncAddr := by
                apply BitVec.eq_of_toNat_eq; simp
              rw [hbv, BitVec.add_comm]; exact BitVec.sub_add_cancel pc leafIncAddr
            have hpc_cases : pc = 0x400094#64 ∨ pc = 0x400098#64 := by
              have hpc_toNat : pc.toNat = 0x400094 + (pc - leafIncAddr).toNat := by
                have h1 := congrArg BitVec.toNat hsub_eq
                rw [← h1]; unfold leafIncAddr at hlt ⊢
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                omega
              have hsub_toNat : (pc - leafIncAddr).toNat = 0 ∨ (pc - leafIncAddr).toNat = 4 := by
                omega
              rcases hsub_toNat with h0 | h4
              · left; rw [← hsub_eq, h0]; rfl
              · right; rw [← hsub_eq, h4]; rfl
            rcases hpc_cases with rfl | rfl
            · have hr32 : (maskMem s1.mem frozenDom).read32 0x400094#64 = 0x91000400#32 := by
                refine read32_of_bytes fun i hi => ?_
                have hfd_i : frozenDom (0x400094#64 + BitVec.ofNat 64 i) = true := by
                  unfold frozenDom leafIncAddr addrRangeDom
                  rw [show (0x400094#64 + BitVec.ofNat 64 i) - 0x400094#64 = BitVec.ofNat 64 i by
                    bv_omega, BitVec.toNat_ofNat]
                  exact decide_eq_true (by omega)
                rw [maskMem_read8_of_mem hfd_i]
                have hbyte := (hleaf_s1 i (by omega)).2.2
                have heq_b : leafIncBytes[i]'(by omega) = (AsmCore.leBytes32 0x91000400#32)[i]'hi := by
                  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
                exact hbyte.trans heq_b
              rw [hr32]; decide
            · have hr32 : (maskMem s1.mem frozenDom).read32 0x400098#64 = 0xd65f03c0#32 := by
                refine read32_of_bytes fun i hi => ?_
                have hfd_i : frozenDom (0x400098#64 + BitVec.ofNat 64 i) = true := by
                  unfold frozenDom leafIncAddr addrRangeDom
                  have hsub : (0x400098#64 + BitVec.ofNat 64 i) - 0x400094#64 =
                      BitVec.ofNat 64 (4 + i) := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
                    omega
                  rw [hsub, BitVec.toNat_ofNat]
                  exact decide_eq_true (by omega)
                rw [maskMem_read8_of_mem hfd_i]
                have hidx : 0x400098#64 + BitVec.ofNat 64 i =
                    leafIncAddr + BitVec.ofNat 64 (4 + i) := by
                  unfold leafIncAddr; apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                  omega
                rw [hidx]
                have hbyte := (hleaf_s1 (4 + i) (by omega)).2.2
                have heq_b : leafIncBytes[4 + i]'(by omega) =
                    (AsmCore.leBytes32 0xd65f03c0#32)[i]'hi := by
                  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
                exact hbyte.trans heq_b
              rw [hr32]; decide
          have hctx : memPool (maskMem s1.mem (fun a => frozenDom a || false)) frozenDom ⊢
              |==> leafIncCtx := by
            have hpool := memPool_range_rx
              (maskMem s1.mem (fun a => frozenDom a || false)) leafIncAddr leafIncBytes
              (by decide) (fun i hi => by
                have hfd_i : frozenDom (leafIncAddr + BitVec.ofNat 64 i) = true := by
                  unfold frozenDom leafIncAddr addrRangeDom
                  rw [show (0x400094#64 + BitVec.ofNat 64 i) - 0x400094#64 = BitVec.ofNat 64 i by
                    bv_omega, BitVec.toNat_ofNat]
                  exact decide_eq_true (by omega)
                have hk_i : (frozenDom (leafIncAddr + BitVec.ofNat 64 i) || false) = true := by
                  simp [hfd_i]
                rw [maskMem_perm_of_mem hk_i, maskMem_isLazyFree_of_mem hk_i,
                  maskMem_read8_of_mem hk_i]
                exact hleaf_s1 i hi)
            have hdom_eq : addrRangeDom leafIncAddr leafIncBytes.length = frozenDom := rfl
            rw [hdom_eq] at hpool
            rw [hpool]
            have hsplit : codeAt leafIncAddr leafIncBytes = leafIncCtx := by
              unfold leafIncBytes leafIncCtx leafIncAddr
              exact codeAt_append (by decide)
            rw [hsplit]
            exact Entails.trans (sepConj_elim_left _ _) (bupd_intro _)
          have hsp16_s1 : s1.sp.toNat % 16 = 0 := by rw [hag1.sp]; exact hsp16_ps
          have hx30_s1 : s1.readReg64 .x30 = 0x400088#64 :=
            (hag1.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hx30_c)).trans hx30_val
          have hx0_s1 : s1.readReg64 .x0 = 41#64 :=
            (hag1.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hx0_c)).trans hx0_val
          have hreach_v4 :=
            arm64CcCallOk_stepReaches_nosvc_exact
              (s0 := s1) (entryPc := leafIncAddr) (cap := 0)
              (frozenDom := frozenDom) (preDom := fun _ => false) (writableDom := fun _ => false)
              (ctx := leafIncCtx) (P_exact := emp) (cc := leafIncCc) (stackNeed := 0)
              (spec := leafIncSpec) (h_pre := GroundHeap.empty)
              hrun1 hpc1 hsp16_s1 (Nat.le_refl 0) hag1.userVa hag1.sigInv
              hfrozen (fun _ h => by cases h) (fun _ h _ => by cases h)
              hns_svc hctx
              ⟨(fun _ _ h => nomatch h), GroundHeap.empty_ghostValid⟩
              GroundHoldsExact.emp
              (by
                dsimp only [V4CallSpec.toAbiSpec, leafIncSpec]
                rw [stackBelow_zero, sepConj_emp]
                exact Entails.trans (sepConj_elim_left _ _) (bupd_intro _))
              (fun _ _ h => calleeSavedPreserved_of_aapcs64CallConv 1 1 0 0 false h)
              leafInc_ccCallOk
          refine stepReaches_mono ?_ hreach_v4
          intro sf ⟨h_post, hrel, hsf_run, hsf_pc, hsf_tp, hcs, _, _, _, hpost_at⟩
          have hx0_sf : sf.regs.read 0#5 = 42#64 := by
            have hspec_post : GroundHoldsAt { sf with mem := maskMem sf.mem (fun a => frozenDom a || false) }
                h_post ⌜(MachineRegs.ofState sf).x0 = (MachineRegs.ofState s1).x0 + 1#64⌝ := by
              have h1 := hpost_at.entails (sepConj_elim_right _ _)
              rwa [leafIncSpec_post_eq] at h1
            have heq := GroundHoldsAt.pure_elim hspec_post
            have hx0_eq : (MachineRegs.ofState s1).x0 = 41#64 := hx0_s1
            rw [hx0_eq] at heq
            exact heq
          refine ⟨ρ1, ?_, hrel.keeps_frozen⟩
          exact Arm64PartialFastState.applyHookReturn_agrees_of_maskedPostRel
            hag1 hrel (hsf_run.trans hrun1.symm) (hsf_pc.trans hx30_s1) hcs hsf_tp
            hexcl_nil (fun _ _ _ _ => rfl)
            (fun w hw _ => by
              simp only [List.mem_singleton] at hw
              subst hw
              exact ⟨by simpa [RegTag.agrees] using hx0_sf, trivial⟩)
            (fun _ hw => by cases hw)
            (fun _ _ _ _ _ => rfl)
        · intro out hoag
          exact hoag.exitCode_of_exited hst_final

/-! ## 5. Negative Tests (Sound Fail-Closed & `#guard_msgs` Checks) -/

-- `CBZ x0, #0x10` (`0xb4000080`) on `.unknown` `x0` must fail closed (`none`).
theorem neg_cbz_unknown_gpr_none :
    fastStep1Partial ((mkCodeFastState 0x410000#64 [0xb4000080#32]).setReg64 .x0 0#64 .unknown) =
      none := by
  rfl_kernel

-- `LDR x1, [x0]` (`0xf9400001`) with `.unknown` pointer base `x0` must fail closed (`none`).
theorem neg_ldr_unknown_ptr_none :
    fastStep1Partial
      ((mkCodeFastState 0x410000#64 [0xf9400001#32]).setReg64 .x0 0x7fff0000#64 .unknown) =
      none := by
  rfl_kernel

-- `B.NE +8` (`0x54000041`) with `pstatePoison = true` must fail closed (`none`).
theorem neg_bcond_poisoned_pstate_none :
    fastStep1Partial ((mkCodeFastState 0x410000#64 [0x54000041#32]).poisonPState) = none := by
  rfl_kernel

-- Tier 2 `evalPureFallbackPartial` on `MUL x3, x1, x2` with `.unknown` `x2` must fail closed.
theorem neg_fallback_unknown_operand_none :
    evalPureFallbackPartial (psTier2Base.setReg64 .x2 7#64 .unknown) instMul = none := by
  rfl_kernel

-- Constant-time `fastStep1PartialCt` must reject `.varTime` `FADD d2, d0, d1` (`0x1e612802`).
theorem neg_ct_varTime_fadd_none :
    fastStep1PartialCt (mkCodeFastState 0x410000#64 [0x1e612802#32]) = none := by
  rfl_kernel

-- Static `STR x1, [x0]` (`0xf9000001`) overlapping a `guardedStatic` range must fail closed (`none`).
theorem neg_guardedStatic_str_overlap_none :
    fastStep1Partial
      (((mkCodeFastState 0x410000#64 [0xf9000001#32]).setReg64Conc .x0 0x7fff0000#64).withGuardedStatic
        [(0x7fff0000#64, 8)]) = none := by
  rfl_kernel

-- Static `STR x1, [x0]` (`0xf9000001`) disjoint from `guardedStatic` succeeds and preserves `guardedStatic`.
theorem pos_guardedStatic_str_disjoint_some :
    ((fastStep1Partial
      (((mkCodeFastState 0x410000#64 [0xf9000001#32]).setReg64Conc .x0 0x7fff0008#64).withGuardedStatic
        [(0x7fff0000#64, 8)])).map (·.guardedStatic)) = some [(0x7fff0000#64, 8)] := by
  rfl_kernel

-- Static `SYS_munmap` (`215`) overlapping a `guardedStatic` range must fail closed (`none`).
theorem neg_guardedStatic_munmap_overlap_none :
    fastStep1Partial
      (((((mkCodeFastState 0x410000#64 [0xd4000001#32]).setReg64Conc .x8 Arm64.SYS_MUNMAP).setReg64Conc
          .x0 0x7fff0000#64).setReg64Conc .x1 0x1000#64).withGuardedStatic
        [(0x7fff0000#64, 8)]) = none := by
  rfl_kernel

-- Negative `#guard_msgs` test: `rfl_kernel` rejects a non-equality goal cleanly.
/-- error: rfl_kernel: expected equality goal -/
#guard_msgs in
example : True := by
  rfl_kernel

/-! ## 6. `CkptMacro` Round-Trip Tests -/

def ckptHexSample : List (BitVec 8) :=
  [0x00#8, 0x4f#8, 0x4b#8, 0x0a#8, 0xde#8, 0xad#8, 0xbe#8, 0xef#8]

#guard encodeHexChunks (fast_hex_chunks ["004f4b0a", "deadbeef"]) 8 == ["004f4b0a", "deadbeef"]

theorem ckptMacro_hex_chunks_roundtrip :
    (fast_hex_chunks ["004f4b0a", "deadbeef"]) = ckptHexSample := by
  rfl_kernel

def ckptR32Sample : R32 (BitVec 64) :=
  ((R32.const 0#64).set 0#5 0x2a#64).set 31#5 0xdeadbeefcafebabe#64

#guard encodeR32Bv64
  (fastexec_r32_bv64
    "2a;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;deadbeefcafebabe;") ==
  "2a;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;deadbeefcafebabe;"

theorem ckptMacro_r32_bv64_roundtrip :
    (fastexec_r32_bv64
      "2a;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;deadbeefcafebabe;") =
      ckptR32Sample := by
  rfl_kernel

def ckptDirtyCellsSample : DirtyMap Cell :=
  let dm := (DirtyMap.empty : DirtyMap Cell)
  let dm := dm.set 0x0#64 none
  let dm := dm.set 0x1#64 (some (some (Perm.rw, { lazyFree := false, anon := true }), 0x55#8))
  dm.set 0x2000#64 (some (none, 0xaa#8))

#guard encodeDirtyCells (fastexec_dirty_cells ["00B051;0;000B03-", "T551;2;0000_aa"]) 16 ==
  ["00B051;0;000B03-", "T551;2;0000_aa"]

theorem ckptMacro_dirty_cells_roundtrip :
    (fastexec_dirty_cells ["00B051;0;000B03-", "T551;2;0000_aa"]) = ckptDirtyCellsSample := by
  rfl_kernel

def ckptPartialMemTagsSample : PartialMemTags :=
  { top := (DirtyMap.empty : DirtyMap ByteTag).set 0x1000#64 (.relByte 1 2 0x18#64)
    layers := [
      .uninitRange 0x7ffe0000#64 0x1000,
      .clearRange 0x7ffe0100#64 0x40,
      .snapshot ((DirtyMap.empty : DirtyMap ByteTag).set 0x400008#64 .unknown),
    ] }

#guard encodePartialMemTags
  (fastexec_partial_mem_tags
    ["0011;1;0000R1;2;18;3;U7ffe0000;1", "000;C7ffe0100;40;S0001;400;0010U"]) 32 ==
  ["0011;1;0000R1;2;18;3;U7ffe0000;1", "000;C7ffe0100;40;S0001;400;0010U"]

theorem ckptMacro_partial_mem_tags_roundtrip :
    (fastexec_partial_mem_tags
      ["0011;1;0000R1;2;18;3;U7ffe0000;1", "000;C7ffe0100;40;S0001;400;0010U"]) =
      ckptPartialMemTagsSample := by
  rfl_kernel

/-! ## 7. Signal & Futex Syscall Tests -/

def sigMaskBufAddr : BitVec 64 := 0x7fffff00#64
def sigOldBufAddr : BitVec 64 := 0x7fffff20#64

def psSigBase : Arm64PartialFastState :=
  let base := mkCodeFastState 0x410000#64 [0xd4000001#32, 0xd4000001#32, 0xd4000001#32]
  let fm1 := base.fs.mem.write64 sigMaskBufAddr AsmCore.SIGABRT_MASK
  { base with fs := base.fs.withMem fm1 }

-- Block `SIGABRT` via `rt_sigprocmask(SIG_BLOCK)`, raise via `tkill(1, SIGABRT)` (queued),
-- then unblock via `rt_sigprocmask(SIG_UNBLOCK)` -> synchronously delivers `.Signaled 6#7`.
theorem signal_tkill_masked_then_sigprocmask_unblock :
    let psBlock :=
      ((((psSigBase.setReg64Conc .x8 Arm64.SYS_RT_SIGPROCMASK).setReg64Conc .x0 0#64).setReg64Conc
        .x1 sigMaskBufAddr).setReg64Conc .x2 sigOldBufAddr).setReg64Conc .x3 8#64
    (fastStep1Partial psBlock >>= fun ps1 =>
      let psTkill :=
        (((ps1.setReg64Conc .x8 Arm64.SYS_TKILL).setReg64Conc .x0 1#64).setReg64Conc
          .x1 (AsmCore.LINUX_SIGABRT.zeroExtend 64))
      fastStep1Partial psTkill >>= fun ps2 =>
        let psUnblock :=
          ((((ps2.setReg64Conc .x8 Arm64.SYS_RT_SIGPROCMASK).setReg64Conc .x0 1#64).setReg64Conc
            .x1 sigMaskBufAddr).setReg64Conc .x2 sigOldBufAddr).setReg64Conc .x3 8#64
        (fastStep1Partial psUnblock).map fun ps3 =>
          (ps1.fs.sigMask, ps2.fs.status, ps2.fs.sigPending,
           ps3.fs.status, ps3.fs.sigMask, ps3.fs.sigPending,
           ps3.fs.mem.read64 sigOldBufAddr)) =
      some (AsmCore.SIGABRT_MASK, .Running, AsmCore.SIGABRT_MASK,
            .Signaled 6#7, 0#64, 0#64, AsmCore.SIGABRT_MASK) := by
  rfl_kernel

-- Same masked queue + unblock delivery via `tgkill(1, 1, SIGABRT)`.
theorem signal_tgkill_masked_then_sigprocmask_unblock :
    let psBlock :=
      ((((psSigBase.setReg64Conc .x8 Arm64.SYS_RT_SIGPROCMASK).setReg64Conc .x0 0#64).setReg64Conc
        .x1 sigMaskBufAddr).setReg64Conc .x2 0#64).setReg64Conc .x3 8#64
    (fastStep1Partial psBlock >>= fun ps1 =>
      let psTgkill :=
        ((((ps1.setReg64Conc .x8 Arm64.SYS_TGKILL).setReg64Conc .x0 1#64).setReg64Conc
          .x1 1#64).setReg64Conc .x2 (AsmCore.LINUX_SIGABRT.zeroExtend 64))
      fastStep1Partial psTgkill >>= fun ps2 =>
        let psUnblock :=
          ((((ps2.setReg64Conc .x8 Arm64.SYS_RT_SIGPROCMASK).setReg64Conc .x0 1#64).setReg64Conc
            .x1 sigMaskBufAddr).setReg64Conc .x2 0#64).setReg64Conc .x3 8#64
        (fastStep1Partial psUnblock).map fun ps3 =>
          (ps2.fs.status, ps2.fs.sigPending, ps3.fs.status, ps3.fs.sigPending)) =
      some (.Running, AsmCore.SIGABRT_MASK, .Signaled 6#7, 0#64) := by
  rfl_kernel

-- `SYS_sigaltstack` installs a 16 KiB alternate stack (tolerating `.unknown` padding at `+12..+16`)
-- and writes the previous `SS_DISABLE` `stack_t` to `uoss`.
theorem signal_sigaltstack_install_and_save_old :
    let ussAddr : BitVec 64 := 0x7ffffe00#64
    let uossAddr : BitVec 64 := 0x7ffffe40#64
    let base := mkCodeFastState 0x410000#64 [0xd4000001#32]
    let fm1 := ((base.fs.mem.write64 ussAddr 0x7fff0000#64).write32 (ussAddr + 8#64) 0#32).write64
      (ussAddr + 16#64) 0x4000#64
    let mt1 := base.memTags.markUninitRange (ussAddr + 12#64) 4
    let ps0 : Arm64PartialFastState :=
      (((( { base with fs := base.fs.withMem fm1, memTags := mt1 }
        ).setReg64Conc .x8 Arm64.SYS_SIGALTSTACK).setReg64Conc .x0 ussAddr).setReg64Conc
        .x1 uossAddr)
    ((fastStep1Partial ps0).map fun ps1 =>
      (ps1.fs.readReg64 .x0, ps1.fs.sigAltStack, ps1.fs.mem.read32 (uossAddr + 8#64))) =
      some (0#64, { sp := 0x7fff0000#64, size := 0x4000#64, ssFlags := 0#32 },
            AsmCore.SS_DISABLE) := by
  rfl_kernel

-- `SYS_rt_sigaction` installs `SIG_IGN` for `SIGABRT` (clearing pending `SIGABRT`) and writes old `SIG_DFL`.
theorem signal_rt_sigaction_ign_clears_pending :
    let actAddr : BitVec 64 := 0x7ffffe00#64
    let oldAddr : BitVec 64 := 0x7ffffe40#64
    let base := mkCodeFastState 0x410000#64 [0xd4000001#32]
    let fm1 := base.fs.mem.write64 actAddr AsmCore.SIG_IGN
    let fs1 := ((base.fs.withMem fm1).withSigMask AsmCore.SIGABRT_MASK).withSigPending
      AsmCore.SIGABRT_MASK
    let ps0 : Arm64PartialFastState :=
      ((((({ base with fs := fs1 }).setReg64Conc .x8 Arm64.SYS_RT_SIGACTION).setReg64Conc
        .x0 (AsmCore.LINUX_SIGABRT.zeroExtend 64)).setReg64Conc .x1 actAddr).setReg64Conc
        .x2 oldAddr).setReg64Conc .x3 8#64
    ((fastStep1Partial ps0).map fun ps1 =>
      (ps1.fs.readReg64 .x0,
       (ps1.fs.getSigAction AsmCore.LINUX_SIGABRT).handler,
       ps1.fs.sigPending,
       ps1.fs.mem.read64 oldAddr)) =
      some (0#64, AsmCore.SIG_IGN, 0#64, AsmCore.SIG_DFL) := by
  rfl_kernel

-- `SYS_futex` (`FUTEX_WAKE` on static stack, `FUTEX_WAKE_PRIVATE` on `.relPtr`, and unaligned `-EINVAL`).
theorem syscall_futex_wake_static_relptr_and_unaligned :
    let base := mkCodeFastState 0x410000#64 [0xd4000001#32, 0xd4000001#32, 0xd4000001#32]
    let mmapReg : MmapRegion := { id := 0, len := 4096, active := true, perm := Perm.rw }
    let fm1 := base.fs.mem.mapZero (shadowBaseOfId 0) 4096 Perm.rw true
    let psInit : Arm64PartialFastState :=
      { base with fs := base.fs.withMem fm1, mmaps := [mmapReg], nextMmapId := 1 }
    let ps1 :=
      (((psInit.setReg64Conc .x8 Arm64.SYS_FUTEX).setReg64Conc .x0 0x7fffff00#64).setReg64Conc
        .x1 (AsmCore.FUTEX_WAKE.zeroExtend 64))
    (fastStep1Partial ps1 >>= fun ps2 =>
      let ps2' :=
        (((ps2.setReg64Conc .x8 Arm64.SYS_FUTEX).setReg64 .x0 (shadowBaseOfId 0 + 0x10#64)
          (.relPtr 0 0x10#64)).setReg64Conc .x1 (AsmCore.FUTEX_WAKE_PRIVATE.zeroExtend 64))
      fastStep1Partial ps2' >>= fun ps3 =>
        let ps3' :=
          (((ps3.setReg64Conc .x8 Arm64.SYS_FUTEX).setReg64Conc .x0 0x7fffff01#64).setReg64Conc
            .x1 (AsmCore.FUTEX_WAKE.zeroExtend 64))
        (fastStep1Partial ps3').map fun ps4 =>
          (ps2.fs.readReg64 .x0, ps3.fs.readReg64 .x0, ps4.fs.readReg64 .x0, ps4.fs.pc)) =
      some (0#64, 0#64, -AsmCore.EINVAL, 0x41000c#64) := by
  rfl_kernel

/-! ## 8. `Chunked` Execution, Composition, & Outcome Checker Tests -/

private def chunkCodeWords : List (BitVec 32) :=
  [ 0xd2800140#32, -- 0x400080: movz x0, #10
    0x91008000#32, -- 0x400084: add  x0, x0, #32  (x0 = 42)
    0xd2800bc8#32, -- 0x400088: movz x8, #94 (SYS_exit_group)
    0xd4000001#32, -- 0x40008c: svc  #0
    0xd503201f#32 ] -- 0x400090: nop (unreachable bad PC)

def chunkElfBytes : List (BitVec 8) := mkSingleRxElf chunkCodeWords
private def chunkElfDesc : FastElfCore.FastElfDesc := mkSingleRxDesc chunkCodeWords

private theorem chunkElf_desc_ok :
    FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg chunkElfBytes chunkElfDesc = true := by
  rfl_kernel

def chunkPs0 : Option Arm64PartialFastState :=
  initElfPartialState chunkElfDesc chunkElfBytes defaultInputs 0x401000

-- Two `fastRunChunkPartial 1` (2-step) chunks compose cleanly and strip `decCache`.
private theorem chunkElf_two_chunk_check :
    (match chunkPs0 with
     | none => false
     | some ps0 =>
       match fastRunChunkPartial 1 ps0 with
       | none => false
       | some ps1 =>
         (ps1.fs.pc == 0x400088#64) &&
         (ps1.fs.decCache.get? 0x400080#64).isNone &&
         match fastRunChunkPartial 1 ps1 with
         | none => false
         | some ps2 => checkExitedWith ps2 42#64) = true := by
  rfl_kernel

/-- End-to-end two-chunk `PartialReachable.trans` → `elfRunsTo_of_partialReachable` test. -/
theorem chunkElf_partialReachable_trans_elfRunsTo :
    Arm64.Process.ElfRunsTo chunkElfBytes (· = defaultInputs)
      (fun _ out => out.exitCode = 42#64 ∧ out.signal = none)
      (fun _ _ => False)
      Arm64.Program.pureMem := by
  have hchk := chunkElf_two_chunk_check
  unfold chunkPs0 at hchk
  cases hinit : initElfPartialState chunkElfDesc chunkElfBytes defaultInputs 0x401000 with
  | none => rw [hinit] at hchk; cases hchk
  | some ps0 =>
    rw [hinit] at hchk; dsimp only at hchk
    cases hc1 : fastRunChunkPartial 1 ps0 with
    | none => rw [hc1] at hchk; cases hchk
    | some ps1 =>
      rw [hc1] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨_, hc2_chk⟩ := hchk
      cases hc2 : fastRunChunkPartial 1 ps1 with
      | none => rw [hc2] at hc2_chk; cases hc2_chk
      | some ps2 =>
        rw [hc2] at hc2_chk; dsimp only at hc2_chk
        obtain ⟨hst, hterm⟩ := checkExitedWith_sound hc2_chk
        have hreach : PartialReachable ps0 ps2 :=
          PartialReachable.trans
            (PartialReachable.of_fastRunChunkPartial hc1)
            (PartialReachable.of_fastRunChunkPartial hc2)
        refine elfRunsTo_of_partialReachable chunkElf_desc_ok hinit hreach (Or.inl ⟨hterm, ?_⟩)
        intro out hoag
        exact hoag.exitCode_of_exited hst

/-- Two-chunk `PartialReachableGuarded.trans` preserving `guardedStatic` across chunks. -/
theorem chunkElf_partialReachableGuarded_trans_witness :
    ∃ ps0 ps2,
      chunkPs0 = some ps0 ∧
      PartialReachableGuarded
        (ps0.withGuardedStatic [(0x7fff0000#64, 8)])
        ps2 ∧
      ps2.guardedStatic = [(0x7fff0000#64, 8)] ∧
      checkExitedWith ps2 42#64 = true := by
  have hchk :
      (match chunkPs0 with
       | none => false
       | some ps0 =>
         let ps0g := ps0.withGuardedStatic [(0x7fff0000#64, 8)]
         match fastRunChunkPartial 1 ps0g with
         | none => false
         | some ps1g =>
           match fastRunChunkPartial 1 ps1g with
           | none => false
           | some ps2g =>
             (ps2g.guardedStatic == [(0x7fff0000#64, 8)]) && checkExitedWith ps2g 42#64) = true := by
    rfl_kernel
  cases h0 : chunkPs0 with
  | none => rw [h0] at hchk; cases hchk
  | some ps0 =>
    rw [h0] at hchk; dsimp only at hchk
    cases hc1 : fastRunChunkPartial 1 (ps0.withGuardedStatic [(0x7fff0000#64, 8)]) with
    | none => rw [hc1] at hchk; cases hchk
    | some ps1g =>
      rw [hc1] at hchk; dsimp only at hchk
      cases hc2 : fastRunChunkPartial 1 ps1g with
      | none => rw [hc2] at hchk; cases hchk
      | some ps2g =>
        rw [hc2] at hchk; dsimp only at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨ps0, ps2g, rfl,
          PartialReachableGuarded.trans
            (PartialReachableGuarded.of_fastRunChunkPartial hc1)
            (PartialReachableGuarded.of_fastRunChunkPartial hc2),
          hchk.1, hchk.2⟩

-- Positive & negative tests for `fastRunChunkPartialAvoidPcs` and `fastRunChunkPartialGuarded`.
theorem chunk_avoidPcs_and_guarded_checks :
    (match chunkPs0 with
     | none => false
     | some ps0 =>
       (match fastRunChunkPartialAvoidPcs [0x400090#64] 2 ps0 with
        | some psF => checkExitedWith psF 42#64
        | none => false) &&
       (fastRunChunkPartialAvoidPcs [0x400084#64] 2 ps0).isNone &&
       (match fastRunChunkPartialGuarded (guardAvoidPcs [0x400090#64]) 2 ps0 with
        | some psF => checkExitedWith psF 42#64
        | none => false) &&
       (fastRunChunkPartialGuarded (guardAvoidPcs [0x400084#64]) 2 ps0).isNone) = true := by
  rfl_kernel

/-- Whole-binary `ElfRunsTo` + universal PC avoidance certified via `fastRunChunkPartialAvoidPcs`
    and `elfRunsTo_of_partialReachableSafe_terminated`. -/
theorem chunkElf_avoidPcs_safe_elfRunsTo :
    Arm64.Process.ElfRunsTo chunkElfBytes (· = defaultInputs)
      (fun _ out => out.exitCode = 42#64 ∧ out.signal = none)
      (fun _ _ => False)
      Arm64.Program.pureMem ∧
    (∀ img s0,
      Arm64.Process.ElfImage.parse chunkElfBytes = .ok img →
      img.loadState defaultInputs = .ok s0 →
      ∀ u, Arm64.Steps Arm64.Program.pureMem s0 u → u.status = .Running →
        ∀ va ∈ ([0x400090#64] : List (BitVec 64)), u.pc ≠ va) := by
  have hchk := chunk_avoidPcs_and_guarded_checks
  unfold chunkPs0 at hchk
  cases hinit : initElfPartialState chunkElfDesc chunkElfBytes defaultInputs 0x401000 with
  | none => rw [hinit] at hchk; cases hchk
  | some ps0 =>
    rw [hinit] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    have havoid := hchk.1.1.1
    cases hrun : fastRunChunkPartialAvoidPcs [0x400090#64] 2 ps0 with
    | none => rw [hrun] at havoid; cases havoid
    | some psF =>
      rw [hrun] at havoid; dsimp only at havoid
      obtain ⟨hst, hterm⟩ := checkExitedWith_sound havoid
      exact elfRunsTo_of_partialReachableSafe_terminated chunkElf_desc_ok hinit
        (PartialReachableSafe.of_fastRunChunkPartialAvoidPcs hrun) hterm
        fun _ hoag => hoag.exitCode_of_exited hst

-- Abort binary writing `"ERR\n"` to stdout before `SYS_tkill(1, SIGABRT)`.
private def abortCodeWords : List (BitVec 32) :=
  [ 0xd10043ff#32, -- 0x400080: sub  sp, sp, #16
    0x528a48a0#32, -- 0x400084: movz w0, #0x5245 ("ER")
    0x72a14a40#32, -- 0x400088: movk w0, #0x0a52, lsl #16 ("R\n")
    0xb90003e0#32, -- 0x40008c: str  w0, [sp]
    0xd2800020#32, -- 0x400090: movz x0, #1 (stdout)
    0x910003e1#32, -- 0x400094: add  x1, sp, #0
    0xd2800082#32, -- 0x400098: movz x2, #4
    0xd2800808#32, -- 0x40009c: movz x8, #64 (SYS_write)
    0xd4000001#32, -- 0x4000a0: svc  #0
    0xd2800020#32, -- 0x4000a4: movz x0, #1 (tid)
    0xd28000c1#32, -- 0x4000a8: movz x1, #6 (SIGABRT)
    0xd2801048#32, -- 0x4000ac: movz x8, #130 (SYS_tkill)
    0xd4000001#32 ] -- 0x4000b0: svc #0

def abortElfBytes : List (BitVec 8) := mkSingleRxElf abortCodeWords
private def abortElfDesc : FastElfCore.FastElfDesc := mkSingleRxDesc abortCodeWords

private theorem abortElf_desc_ok :
    FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg abortElfBytes abortElfDesc = true := by
  rfl_kernel

private theorem abortElf_run_check :
    (match initElfPartialState abortElfDesc abortElfBytes defaultInputs 0x401000 with
     | none => false
     | some ps0 =>
       match fastRunChunkPartial 4 ps0 with
       | none => false
       | some psF => checkPartialAbortedNonEmptyStdout psF) = true := by
  rfl_kernel

/-- Whole-binary `ElfRunsTo` proving `checkPartialAbortedNonEmptyStdout` certifies `SIGABRT`
    (`exitCode = 134`, `signal = some 6`, `stdout ≠ []`). -/
theorem abortElf_checkPartialAbortedNonEmptyStdout_elfRunsTo :
    Arm64.Process.ElfRunsTo abortElfBytes (· = defaultInputs)
      (fun _ out => out.exitCode = 134#64 ∧ out.signal = some 6 ∧ out.stdout ≠ [])
      (fun _ _ => False)
      Arm64.Program.pureMem := by
  have hchk := abortElf_run_check
  cases hinit : initElfPartialState abortElfDesc abortElfBytes defaultInputs 0x401000 with
  | none => rw [hinit] at hchk; cases hchk
  | some ps0 =>
    rw [hinit] at hchk; dsimp only at hchk
    cases hrun : fastRunChunkPartial 4 ps0 with
    | none => rw [hrun] at hchk; cases hchk
    | some psF =>
      rw [hrun] at hchk; dsimp only at hchk
      obtain ⟨_, hterm, hout⟩ := checkPartialAbortedNonEmptyStdout_sound hchk
      exact elfRunsTo_of_partialReachable abortElf_desc_ok hinit
        (PartialReachable.of_fastRunChunkPartial hrun) (Or.inl ⟨hterm, hout⟩)

-- Negative check: `checkPartialAbortedNonEmptyStdout` returns `false` when stdout is empty.
theorem neg_checkPartialAbortedNonEmptyStdout_empty_stdout :
    checkPartialAbortedNonEmptyStdout
      ((mkCodeFastState 0x410000#64 []).setStatus (.Signaled 6#7)) = false := by
  rfl_kernel

/-! ## 9. Partial-Tag Precision Tests -/

-- `ORR w8, w9, w8, LSL #16` (`0x2a084128`) on `.bytes` preserves byte-granular `.relByte` tags
-- while discarding `.unknown` upper bytes of `w8` and zero-extending bytes `4..7` to `.conc`.
theorem partial_orr_w8_w9_w8_lsl16_bytes :
    let ps0 := mkCodeFastState 0x410000#64 [0x2a084128#32]
    let mmapReg : MmapRegion := { id := 0, len := 4096, active := true, perm := Perm.rw }
    let fm1 := ps0.fs.mem.mapZero (shadowBaseOfId 0) 4096 Perm.rw true
    let psM : Arm64PartialFastState :=
      { ps0 with fs := ps0.fs.withMem fm1, mmaps := [mmapReg], nextMmapId := 1 }
    let tW8 : RegTag :=
      .bytes ⟨.conc, .conc, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown⟩
    let tW9 : RegTag :=
      .bytes ⟨.conc, .relByte 0 2 0x80#64, .conc, .conc, .unknown, .unknown, .unknown, .unknown⟩
    let ps1 :=
      (psM.setReg64 (.gpr 8#5) 0xdead5678#64 tW8).setReg64 (.gpr 9#5) 0xbeef00000000aa34#64 tW9
    ((fastStep1Partial ps1).map fun ps2 =>
      (ps2.getGprTag (.gpr 8#5), ps2.fs.readReg64 (.gpr 8#5))) =
      some (.bytes ⟨.conc, .relByte 0 2 0x80#64, .conc, .conc, .conc, .conc, .conc, .conc⟩,
            0x000000005678aa34#64) := by
  rfl_kernel

-- `BFXIL w3, w1, #0, #5` (`0x33001023`, non-byte-aligned) and `BFXIL w3, w1, #8, #8`
-- (`0x33083c23`, byte-aligned) on `.bytes` preserve unaffected byte tags and `.relByte`.
theorem partial_bfxil_bytes_precision :
    let ps0 := mkCodeFastState 0x410000#64 [0x33001023#32, 0x33083c23#32]
    let mmapReg : MmapRegion := { id := 0, len := 4096, active := true, perm := Perm.rw }
    let fm1 := ps0.fs.mem.mapZero (shadowBaseOfId 0) 4096 Perm.rw true
    let psM : Arm64PartialFastState :=
      { ps0 with fs := ps0.fs.withMem fm1, mmaps := [mmapReg], nextMmapId := 1 }
    let tW1 : RegTag :=
      .bytes ⟨.conc, .relByte 0 1 0x40#64, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown⟩
    let tW3 : RegTag :=
      .bytes ⟨.conc, .conc, .unknown, .conc, .unknown, .unknown, .unknown, .unknown⟩
    let ps1 :=
      (psM.setReg64 (.gpr 1#5) 0xdeadbb15#64 tW1).setReg64 (.gpr 3#5) 0x99cc42e0#64 tW3
    (fastStep1Partial ps1 >>= fun ps2 =>
      (fastStep1Partial ps2).map fun ps3 =>
        (ps2.getGprTag (.gpr 3#5), ps2.fs.readReg64 (.gpr 3#5),
         ps3.getGprTag (.gpr 3#5), ps3.fs.readReg64 (.gpr 3#5))) =
      some (.bytes ⟨.conc, .conc, .unknown, .conc, .conc, .conc, .conc, .conc⟩,
            0x0000000099cc42f5#64,
            .bytes ⟨.relByte 0 1 0x40#64, .conc, .unknown, .conc, .conc, .conc, .conc, .conc⟩,
            0x0000000099cc42bb#64) := by
  rfl_kernel

-- 64-bit `MOVK x1, #0xbeef, LSL #48` (`0xf2f7dde1`) on `.relPtr 0 0x40#64` sets bytes `6..7`
-- to `.conc` (`0xbeef`) while preserving `.relByte 0 0..5 0x40#64` in bytes `0..5`.
theorem partial_movk64_on_relPtr :
    let ps0 := mkCodeFastState 0x410000#64 [0xf2f7dde1#32]
    let mmapReg : MmapRegion := { id := 0, len := 4096, active := true, perm := Perm.rw }
    let fm1 := ps0.fs.mem.mapZero (shadowBaseOfId 0) 4096 Perm.rw true
    let psM : Arm64PartialFastState :=
      { ps0 with fs := ps0.fs.withMem fm1, mmaps := [mmapReg], nextMmapId := 1 }
    let shPtr := shadowBaseOfId 0 + 0x40#64
    let ps1 := psM.setReg64 (.gpr 1#5) shPtr (.relPtr 0 0x40#64)
    ((fastStep1Partial ps1).map fun ps2 =>
      (ps2.getGprTag (.gpr 1#5), ps2.fs.readReg64 (.gpr 1#5))) =
      some (.bytes ⟨.relByte 0 0 0x40#64, .relByte 0 1 0x40#64, .relByte 0 2 0x40#64,
                    .relByte 0 3 0x40#64, .relByte 0 4 0x40#64, .relByte 0 5 0x40#64,
                    .conc, .conc⟩,
            (shPtr &&& 0x0000ffffffffffff#64) ||| 0xbeef000000000000#64) := by
  rfl_kernel

-- `simdThreeSame` register moves (`ORR v2.16b, v1.16b, v1.16b` = `0x4ea11c22`,
-- `ORR v3.8b, v1.8b, v1.8b` = `0x0ea11c23`) and self-zeroing (`EOR v4.16b, v1.16b, v1.16b` =
-- `0x6e211c24`) on `.hiUnknown` `v1`.
theorem partial_simdThreeSame_orr_eor_hiUnknown :
    let ps0 := mkCodeFastState 0x410000#64 [0x4ea11c22#32, 0x0ea11c23#32, 0x6e211c24#32]
    let v1Val : BitVec 128 := 0xdeadbeefcafebabe0123456789abcdef#128
    let ps1 := ps0.setVReg 1#5 v1Val .hiUnknown
    ((fastRunStepsPartial 3 ps1).map fun ps4 =>
      (ps4.getVRegTag 2#5, ps4.fs.readVReg 2#5,
       ps4.getVRegTag 3#5, ps4.fs.readVReg 3#5,
       ps4.getVRegTag 4#5, ps4.fs.readVReg 4#5)) =
      some (.hiUnknown, v1Val,
            .conc, 0x00000000000000000123456789abcdef#128,
            .conc, 0#128) := by
  rfl_kernel

/-! ## 10. `ReconvergentDiamond` (`tryStepZeroSlackDiamond`) Tests -/

private def zeroSlackDiamondWords : List (BitVec 32) :=
  [ 0x34000084#32, -- +0x00: cbz   w4, +0x10
    0x785fe001#32, -- +0x04: ldurh w1, [x0, #-2]
    0x11000421#32, -- +0x08: add   w1, w1, #1
    0x12001c21#32, -- +0x0c: and   w1, w1, #0xff
    0x385fc004#32, -- +0x10: ldurb w4, [x0, #-4]
    0x34000084#32, -- +0x14: cbz   w4, +0x10
    0xd503201f#32, -- +0x18: nop (bypassed when mem[x0-4] = 0)
    0xd503201f#32, -- +0x1c: nop
    0xd503201f#32, -- +0x20: nop
    0xeb21c0bf#32, -- +0x24: cmp   x5, w1, sxtw
    0x54000182#32, -- +0x28: b.cs  +0x30
    0xaa4314a3#32, -- +0x2c: orr   x3, x5, x3, lsr #5
    0x2a2503e7#32, -- +0x30: orn   w7, wzr, w5
    0xaa430863#32, -- +0x34: orr   x3, x3, x3, lsr #2
    0xaa431063#32, -- +0x38: orr   x3, x3, x3, lsr #4
    0x0a030028#32, -- +0x3c: and   w8, w1, w3
    0x0a030021#32, -- +0x40: and   w1, w1, w3
    0xeb0100bf#32, -- +0x44: cmp   x5, x1
    0x0b070101#32, -- +0x48: add   w1, w8, w7
    0x1a883021#32, -- +0x4c: csel  w1, w1, w8, cc
    0xeb21c0bf#32, -- +0x50: cmp   x5, w1, sxtw
    0x54fffe23#32 ] -- +0x54: b.cc -0x3c

def psZeroSlackDiamond : Arm64PartialFastState :=
  let base := mkCodeFastState 0x410000#64 zeroSlackDiamondWords
  let mmapReg : MmapRegion := { id := 0, len := 4096, active := true, perm := Perm.rw }
  let fm1 := base.fs.mem.mapZero (shadowBaseOfId 0) 4096 Perm.rw true
  let psM : Arm64PartialFastState :=
    { base with fs := base.fs.withMem fm1, mmaps := [mmapReg], nextMmapId := 1 }
  let tW1 : RegTag :=
    .bytes ⟨.unknown, .unknown, .unknown, .unknown, .conc, .conc, .conc, .conc⟩
  let tW4 : RegTag :=
    .bytes ⟨.relByte 0 1 0x40#64, .conc, .conc, .conc, .conc, .conc, .conc, .conc⟩
  ((((psM.setReg64Conc (.gpr 0#5) 0x7ffff010#64).setReg64 (.gpr 1#5) 0x00000000deadbeef#64 tW1
    ).setReg64Conc (.gpr 3#5) 17#64).setReg64 (.gpr 4#5) 0#64 tW4).setReg64Conc (.gpr 5#5) 0#64

-- Fast-fail check: `tryStepZeroSlackDiamond` rejects non-zero `x5` immediately.
theorem neg_tryStepZeroSlackDiamond_fast_fail :
    tryStepZeroSlackDiamond (psZeroSlackDiamond.setReg64Conc (.gpr 5#5) 1#64) = none := by
  rfl_kernel

-- Matched zero-slack diamond path: `fastStep1PartialCore` fails closed on the `.relByte` `cbz w4`,
-- while `tryStepZeroSlackDiamond` (and `fastStep1Partial` fallback) merges cleanly to `pc + 0x58`.
theorem pos_tryStepZeroSlackDiamond_matched :
    fastStep1PartialCore psZeroSlackDiamond = none ∧
    tryStepZeroSlackDiamond psZeroSlackDiamond =
      some (zeroSlackDiamondPostState psZeroSlackDiamond) ∧
    ((fastStep1Partial psZeroSlackDiamond).map fun ps' =>
      (ps'.fs.pc, ps'.getGprTag (.gpr 1#5), ps'.fs.readReg64 (.gpr 1#5),
       ps'.getGprTag (.gpr 4#5), ps'.fs.readReg64 (.gpr 4#5),
       ps'.getGprTag (.gpr 3#5), ps'.getGprTag (.gpr 7#5), ps'.getGprTag (.gpr 8#5),
       ps'.pstatePoison)) =
      some (0x410058#64, .conc, 0#64, .conc, 0#64, .unknown, .unknown, .unknown, true) :=
  ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel⟩

/-- Direct soundness witness applying `tryStepZeroSlackDiamond_sound` to `psZeroSlackDiamond`. -/
theorem zeroSlackDiamond_sound_witness {ρ : Nat → BitVec 64} {s : Arm64.State}
    (hag : psZeroSlackDiamond.Agrees ρ s) (hrun : s.status = .Running) :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', (zeroSlackDiamondPostState psZeroSlackDiamond).Agrees ρ' s' ∧
        s.mem.KeepsFrozen s'.mem) s :=
  tryStepZeroSlackDiamond_sound hag hrun pos_tryStepZeroSlackDiamond_matched.2.1

/-! ## 11. `module`-Mode `DecidableEq` & `FastSimdPure` Kernel-Reduction Tests -/

-- Derived `DecidableEq`/`BEq` instances must remain kernel-reducible across `module` boundaries.
theorem module_mode_decidableEq_rfl_kernel :
    ((RegTag.conc == RegTag.conc) &&
     !(RegTag.conc == RegTag.unknown) &&
     (ByteTag.relByte 1 3 0x10#64 == ByteTag.relByte 1 3 0x10#64) &&
     (VRegTag.hiUnknown == VRegTag.hiUnknown) &&
     (({} : PureFootprint) == ({} : PureFootprint)) &&
     (FastFs.empty == FastFs.empty)) = true := by
  rfl_kernel

def psSimdModuleTest : Arm64PartialFastState :=
  let ps0 := ((mkCodeFastState 0x420000#64 []).setReg64Conc (.gpr 0#5) 0x8000000000000001#64
    ).setVReg 0#5 0x0102030405060708090a0b0c0d0e0f10#128 .conc
  ps0.setVReg 1#5 0x01010101010101010101010101010101#128 .conc

-- `evalPureFallbackPartial` must reduce by `rfl_kernel` in `module` mode on range-loop-free
-- SIMD, AES, RBIT, and CRC32 instructions (zero `Std.Legacy.Range.forIn'` stalls).
theorem module_mode_fastSimdPure_rfl_kernel :
    ((match evalPureFallbackPartial psSimdModuleTest (.dataProc1 .W64 .RBIT (.gpr 2#5) (.gpr 0#5)) with
      | some ps1 => ps1.fs.readReg64 (.gpr 2#5) == 0x8000000000000001#64
      | none => false) = true) ∧
    ((match evalPureFallbackPartial psSimdModuleTest (.simdThreeSame true false 0#2 1#5 0b10000#5 0#5 2#5) with
      | some ps1 => ps1.fs.readVReg 2#5 == 0x02030405060708090a0b0c0d0e0f1011#128
      | none => false) = true) ∧
    ((match evalPureFallbackPartial psSimdModuleTest (.aes .AESE 0#5 1#5) with
      | some ps1 => ps1.fs.readVReg 0#5 != 0#128
      | none => false) = true) ∧
    ((match evalPureFallbackPartial psSimdModuleTest (.crc32 false .B8 (.gpr 3#5) (.gpr 0#5) (.gpr 1#5)) with
      | some ps1 => ps1.fs.readReg64 (.gpr 3#5) != 0#64
      | none => false) = true) :=
  ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel⟩

end ProofLib.Arm64.Testing.FastExec.UnitTests
