/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Basic
public import Equivalence.Proofs.FnEquivAdequacy
public import Equivalence.Testing.PilotElfKit

/-!
# `Equivalence.Testing.FnEquivExtendedTest`: End-to-End Tests for Extended `FnEquivSyms`

- **Layer / Role**: `Equivalence` validation testing (`Role::Test`, `0` TCB).
- **Purpose**: Exercises all extended `Equivalence.Spec.Basic` features on real static AArch64
  `ET_EXEC` ELF64 binaries parsed by `ElfImage.parse` with genuine `.symtab` / `.strtab`
  section tables:
  1. Dual symbol names (`FnEquivSyms`), `ArgKind.inScalar`, and GPR `ret` (`add_scalar_a` vs
     `add_scalar_b`).
  2. SIMD/FP input arguments (`FnIO.fArgs`) and FP return registers (`FnIO.fRet`) (`fp_copy_a` vs
     `fp_copy_b`, bit-exact 64-bit IEEE-754 transfer including NaNs and `-0.0`).
  3. In-place read-write buffers (`ArgKind.inOutBuf`) combined with `ArgKind.inScalar`
     (`xor_inplace_a` vs `xor_inplace_b`).
-/

set_option autoImplicit false

namespace Equivalence.Testing.FnEquivExtended

open Arm64 Arm64.Process AsmCore Equivalence Equivalence.Testing

/-! ## 1. Compact Static ELF64 Builder With Named `STT_FUNC` Symbol -/

@[expose] public def symEntry : BitVec 64 := 0x400080#64

/-- Build a valid compact static AArch64 `ET_EXEC` ELF64 binary with:
    - RX segment `[0x400000, 0x401000)` carrying `codeWords` (≤ 4 insns) at `symEntry = 0x400080`;
    - a 3-entry section header table (`SHT_NULL`, `SHT_SYMTAB`, `SHT_STRTAB`) exporting global
      `STT_FUNC` symbol `sym` at `symEntry`. -/
@[expose] public def mkSymElf (sym : String) (codeWords : List (BitVec 32)) : List (BitVec 8) :=
  let codeBytes := codeWords.flatMap AsmCore.leBytes32
  let rxFileSz := 0x80 + codeBytes.length
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8] ++ List.replicate 9 0#8 ++
    le16 2 ++ le16 183 ++ le32 1 ++
    le64 symEntry.toNat ++ le64 64 ++ le64 0x90 ++
    le32 0 ++ le16 64 ++ le16 56 ++ le16 1 ++ le16 64 ++ le16 3 ++ le16 0
  let phRx : List (BitVec 8) :=
    le32 1 ++ le32 5 ++
    le64 0 ++ le64 pilotCodeBase.toNat ++ le64 pilotCodeBase.toNat ++
    le64 rxFileSz ++ le64 rxFileSz ++ le64 0x1000
  let pad1 := List.replicate (0x80 - 64 - 56) 0#8
  let pad2 := List.replicate (0x10 - codeBytes.length) 0#8
  let strtab : List (BitVec 8) := [0#8] ++ bytesOfString sym ++ [0#8]
  let shNull : List (BitVec 8) := List.replicate 64 0#8
  let shSym : List (BitVec 8) :=
    le32 0 ++ le32 2 ++ le64 0 ++ le64 0 ++
    le64 0x150 ++ le64 48 ++ le32 2 ++ le32 1 ++ le64 8 ++ le64 24
  let shStr : List (BitVec 8) :=
    le32 0 ++ le32 3 ++ le64 0 ++ le64 0 ++
    le64 0x180 ++ le64 strtab.length ++ le32 0 ++ le32 0 ++ le64 1 ++ le64 0
  let sym0 : List (BitVec 8) := List.replicate 24 0#8
  let sym1 : List (BitVec 8) :=
    le32 1 ++ [0x12#8, 0#8] ++ le16 1 ++ le64 symEntry.toNat ++ le64 codeBytes.length
  ehdr ++ phRx ++ pad1 ++ codeBytes ++ pad2 ++ shNull ++ shSym ++ shStr ++ sym0 ++ sym1 ++ strtab

/-! ## 2. Instruction Words, Decode Certificates, & Single-Instruction Stepping Lemmas -/

@[expose] public def wAddW0_W0_W1 : BitVec 32 := 0x0b010000#32
@[expose] public def wAddW0_W1_W0 : BitVec 32 := 0x0b000020#32
@[expose] public def wFmovD0_D1   : BitVec 32 := 0x1e604020#32
@[expose] public def wFmovX0_D1   : BitVec 32 := 0x9e660020#32
@[expose] public def wFmovD0_X0   : BitVec 32 := 0x9e670000#32
@[expose] public def wEorW2_W2_W1 : BitVec 32 := 0x4a010042#32
@[expose] public def wEorW2_W1_W2 : BitVec 32 := 0x4a020022#32

private theorem dec_addW0_W0_W1 :
    Arm64.decode wAddW0_W0_W1 =
      some (.addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) := by decide

private theorem dec_addW0_W1_W0 :
    Arm64.decode wAddW0_W1_W0 =
      some (.addSubShift .W32 .ADD (.gpr 0#5) (.gpr 1#5) (.gpr 0#5) .LSL 0) := by decide

private theorem dec_fmovD0_D1 :
    Arm64.decode wFmovD0_D1 = some (.fpDataProc1 1#2 0#6 1#5 0#5) := by decide

private theorem dec_fmovX0_D1 :
    Arm64.decode wFmovX0_D1 = some (.fmovGprVec true 1#2 0#2 6#3 1#5 0#5) := by decide

private theorem dec_fmovD0_X0 :
    Arm64.decode wFmovD0_X0 = some (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) := by decide

private theorem dec_ldrbW2_X0 :
    Arm64.decode (wLdrb 2 0 0) =
      some (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) := by decide

private theorem dec_strbW2_X0 :
    Arm64.decode (wStrb 2 0 0) =
      some (.str .B8 (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) := by decide

private theorem dec_eorW2_W2_W1 :
    Arm64.decode wEorW2_W2_W1 =
      some (.logicalShift .W32 .EOR (.gpr 2#5) (.gpr 2#5) (.gpr 1#5) .LSL 0) := by decide

private theorem dec_eorW2_W1_W2 :
    Arm64.decode wEorW2_W1_W2 =
      some (.logicalShift .W32 .EOR (.gpr 2#5) (.gpr 1#5) (.gpr 2#5) .LSL 0) := by decide

private theorem dec_ret :
    Arm64.decode wRet = some (.ret (.gpr 30#5)) := by decide

private theorem exec_ret_state (s : State) :
    execInstPure (.ret (.gpr 30#5)) s = s.setPC (s.readReg64 (.gpr 30#5)) := rfl

private theorem exec_add32_lsl0 (s : State) (rd rn rm : Reg) :
    execInstPure (.addSubShift .W32 .ADD rd rn rm .LSL 0) s =
      (s.writeReg64 rd (((s.readReg64 rn).setWidth 32 + (s.readReg64 rm).setWidth 32).zeroExtend 64)).advancePC := by
  simp only [execInstPure, execAddSubShift, shiftVal, shift32, evalAddSub, AddWithCarry32,
    CpuState.readReg, CpuState.readReg32, CpuState.writeReg, BitVec.truncate, BitVec.zeroExtend,
    Nat.zero_mod, BitVec.shiftLeft_zero, ↓reduceIte, Bool.false_eq_true]
  congr 2; bv_omega

private theorem exec_eor32_lsl0 (s : State) (rd rn rm : Reg) :
    execInstPure (.logicalShift .W32 .EOR rd rn rm .LSL 0) s =
      (s.writeReg64 rd (((s.readReg64 rn).setWidth 32 ^^^ (s.readReg64 rm).setWidth 32).zeroExtend 64)).advancePC := by
  simp only [execInstPure, execLogicalShift, shiftVal, shift32, evalLogical, CpuState.readReg,
    CpuState.readReg32, CpuState.writeReg, BitVec.truncate, BitVec.zeroExtend,
    ↓reduceIte, Bool.false_eq_true]
  congr 2
  ext i
  simp [BitVec.getLsbD_setWidth]

private theorem exec_fmov_d (s : State) (rd rn : VReg) :
    execInstPure (.fpDataProc1 1#2 0#6 rn rd) s =
      (s.writeVReg64 rd (s.readVReg64 rn)).advancePC := by
  simp [execInstPure]

private theorem exec_fmov_x0_d1 (s : State) :
    execInstPure (.fmovGprVec true 1#2 0#2 6#3 1#5 0#5) s =
      (s.writeReg64 (.gpr 0#5) (s.readVReg64 1#5)).advancePC := by
  simp [execInstPure, Reg.fromZRBits]

private theorem exec_fmov_d0_x0 (s : State) :
    execInstPure (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) s =
      (s.writeVReg64 0#5 (s.readReg64 (.gpr 0#5))).advancePC := by
  simp [execInstPure, Reg.fromZRBits]

/-! ## 3. Generic Code-Fetch & Stop Helpers for `FnEntry` -/

private theorem leBytes32_pack (w : BitVec 32) (b0 b1 b2 b3 : BitVec 8)
    (h : [b0, b1, b2, b3] = AsmCore.leBytes32 w) :
    b3 ++ b2 ++ b1 ++ b0 = w := by
  simp only [AsmCore.leBytes32, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp [*]
  · split
    · simp [*, show 8 + (i - 8) = i by omega]
    · split
      · simp [*, show 16 + (i - 8 - 8) = i by omega]
      · simp [show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem fetchMem_of_elfCodeLoaded {img : ElfImage} {m : Memory}
    {reg : Snapshot.Region} (hreg : reg ∈ img.segments) (hrx : reg.perm = Perm.rx)
    (hcode : ElfCodeLoaded img m) {off : Nat} {w : BitVec 32} {inst : Instr}
    (hoff_align : (reg.start + BitVec.ofNat 64 off).toNat % 4 = 0)
    (hoff_lt : off + 3 < reg.bytes.length)
    (hbytes :
      [reg.bytes[off]'(by omega), reg.bytes[off + 1]'(by omega),
       reg.bytes[off + 2]'(by omega), reg.bytes[off + 3]'(by omega)] = AsmCore.leBytes32 w)
    (hdec : Arm64.decode w = some inst) :
    Program.pureMem.fetchMem m (reg.start + BitVec.ofNat 64 off) = some inst := by
  have hb0 := hcode reg hreg (Or.inl hrx) off (by omega)
  have hb1 := hcode reg hreg (Or.inl hrx) (off + 1) (by omega)
  have hb2 := hcode reg hreg (Or.inl hrx) (off + 2) (by omega)
  have hb3 := hcode reg hreg (Or.inl hrx) (off + 3) (by omega)
  have ha1 : reg.start + BitVec.ofNat 64 off + 1#64 = reg.start + BitVec.ofNat 64 (off + 1) := by bv_omega
  have ha2 : reg.start + BitVec.ofNat 64 off + 2#64 = reg.start + BitVec.ofNat 64 (off + 2) := by bv_omega
  have ha3 : reg.start + BitVec.ofNat 64 off + 3#64 = reg.start + BitVec.ofNat 64 (off + 3) := by bv_omega
  have ha11 : reg.start + BitVec.ofNat 64 (off + 1) + 1#64 = reg.start + BitVec.ofNat 64 (off + 2) := by bv_omega
  have ha21 : reg.start + BitVec.ofNat 64 (off + 2) + 1#64 = reg.start + BitVec.ofNat 64 (off + 3) := by bv_omega
  have hcanExec : m.canExec (reg.start + BitVec.ofNat 64 off) 4 = true := by
    simp only [Mem.canExec, Mem.allPerm, ha1, ha11, ha21, hb0.1, hb1.1, hb2.1, hb3.1, hrx]
    rfl
  have hread32 : m.read32 (reg.start + BitVec.ofNat 64 off) = w := by
    simp only [Mem.read32, BitVec.add_zero, ha1, ha2, ha3, hb0.2.2, hb1.2.2, hb2.2.2, hb3.2.2]
    exact leBytes32_pack w _ _ _ _ hbytes
  unfold CpuProgram.fetchMem
  simp only [hoff_align, ne_eq, not_true_eq_false, ↓reduceIte, hcanExec, Bool.not_true,
    Bool.false_eq_true, hread32, hdec]

private theorem canExec_of_fetchMem {m : Memory} {pc : BitVec 64} {ins : Instr}
    (hf : Program.pureMem.fetchMem m pc = some ins) : m.canExec pc 4 = true := by
  unfold CpuProgram.fetchMem at hf
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · cases hce : m.canExec pc 4
      · simp [hce] at *
      · rfl

private theorem not_subroutineStop_of_exec {s0 s : State}
    (hrun : s.status = .Running)
    (hcan : s.mem.canExec s.pc 4 = true)
    (hlr : s0.mem.canExec (s0.readReg64 Reg.lr) 4 = false)
    (hperm : s.mem.perm = s0.mem.perm) :
    ¬ SubroutineStop s0 s := by
  intro hstop
  rcases hstop with ⟨hpc, _, _⟩ | hP | ⟨_, hE⟩ | hO
  · have hcan' : s0.mem.canExec (s0.readReg64 Reg.lr) 4 = true := by
      have : s.mem.canExec s.pc 4 = s0.mem.canExec s.pc 4 := by
        simp [Mem.canExec, Mem.allPerm, hperm]
      rw [← hpc, ← this]; exact hcan
    rw [hlr] at hcan'; cases hcan'
  · rw [hrun] at hP; cases hP
  · rw [hrun] at hE; cases hE
  · rw [hrun] at hO; cases hO

private theorem parse_isOk_eq {bytes : List (BitVec 8)}
    (h : (ElfImage.parse bytes).isOk = true) :
    ElfImage.parse bytes = .ok (match ElfImage.parse bytes with | .ok img => img | .error _ => default) := by
  cases hE : ElfImage.parse bytes with
  | error e => rw [hE] at h; cases h
  | ok img => rfl

/-! ## 4. Test 1: Dual Symbol Names + `inScalar` + GPR `ret` -/

@[expose] public def addScalarElfA : List (BitVec 8) :=
  mkSymElf "add_scalar_a" [wAddW0_W0_W1, wRet]

@[expose] public def addScalarElfB : List (BitVec 8) :=
  mkSymElf "add_scalar_b" [wAddW0_W1_W0, wRet]

/-- Interface: `w0 : u32`, `w1 : u32` scalar inputs; `w0 : u32` scalar return. -/
@[expose] public def addScalarIO : FnIO where
  args := [(.gpr 0#5, .inScalar 32), (.gpr 1#5, .inScalar 32)]
  ret  := [(.gpr 0#5, 32)]

private def addScalarImgA : ElfImage :=
  match ElfImage.parse addScalarElfA with | .ok img => img | .error _ => default

private def addScalarImgB : ElfImage :=
  match ElfImage.parse addScalarElfB with | .ok img => img | .error _ => default

set_option maxRecDepth 20000 in
private theorem parse_addScalarA : ElfImage.parse addScalarElfA = .ok addScalarImgA :=
  parse_isOk_eq (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem parse_addScalarB : ElfImage.parse addScalarElfB = .ok addScalarImgB :=
  parse_isOk_eq (by decide +kernel)

private theorem sym_addScalarA : findSymbolAddr? addScalarImgA "add_scalar_a" = some symEntry := by
  decide +kernel

private theorem sym_addScalarB : findSymbolAddr? addScalarImgB "add_scalar_b" = some symEntry := by
  decide +kernel

private theorem addScalar_run_common {img : ElfImage} {r1 r2 : Reg} {s0 : State}
    (he : FnEntry img symEntry addScalarIO 0 s0)
    (hf0 : Program.pureMem.fetchMem s0.mem symEntry =
      some (.addSubShift .W32 .ADD (.gpr 0#5) r1 r2 .LSL 0))
    (hf1 : Program.pureMem.fetchMem s0.mem (symEntry + 4#64) = some (.ret (.gpr 30#5)))
    (hcomm : (r1 = .gpr 0#5 ∧ r2 = .gpr 1#5) ∨ (r1 = .gpr 1#5 ∧ r2 = .gpr 0#5)) :
    ∃ s',
      StepsUntil Program.pureMem (SubroutineStop s0) s0 s' ∧
      Returned s0 s' ∧
      (s'.readReg64 (.gpr 0#5)).setWidth 32 =
        (s0.readReg64 (.gpr 0#5)).setWidth 32 + (s0.readReg64 (.gpr 1#5)).setWidth 32 ∧
      s'.trace = s0.trace ∧
      Unchanged s0 s' (addScalarIO.regions img 0 s0) := by
  let s1 := execInstPure (.addSubShift .W32 .ADD (.gpr 0#5) r1 r2 .LSL 0) s0
  let s2 := execInstPure (.ret (.gpr 30#5)) s1
  have hs1 : s1 = (s0.writeReg64 (.gpr 0#5)
      (((s0.readReg64 r1).setWidth 32 + (s0.readReg64 r2).setWidth 32).zeroExtend 64)).advancePC :=
    exec_add32_lsl0 s0 (.gpr 0#5) r1 r2
  have hs1_pc : s1.pc = symEntry + 4#64 := by
    rw [hs1]; simp [CpuState.advancePC, CpuState.writeReg64, he.aapcs.1]
  have hs1_run : s1.status = .Running := by
    rw [hs1]; simp [CpuState.advancePC, CpuState.writeReg64, he.aapcs.2.1]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1]; rfl
  have hStep0 : Step Program.pureMem s0 s1 :=
    .exec he.aapcs.2.1 (by rw [he.aapcs.1]; exact hf0) (by intro h; cases h)
  have hStep1 : Step Program.pureMem s1 s2 :=
    .exec hs1_run (by rw [hs1_pc, hs1_mem]; exact hf1) (by intro h; cases h)
  have hNot0 : ¬ SubroutineStop s0 s0 :=
    not_subroutineStop_of_exec he.aapcs.2.1 (by rw [he.aapcs.1]; exact canExec_of_fetchMem hf0) he.lrNoExec rfl
  have hNot1 : ¬ SubroutineStop s0 s1 :=
    not_subroutineStop_of_exec hs1_run (by rw [hs1_pc, hs1_mem]; exact canExec_of_fetchMem hf1)
      he.lrNoExec (by rw [hs1_mem])
  refine ⟨s2, .step hNot0 hStep0 (.step hNot1 hStep1 (.refl s2)), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [s2, exec_ret_state, hs1, CpuState.setPC, CpuState.advancePC,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s2, exec_ret_state, hs1, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64]
    · simp [s2, exec_ret_state, hs1, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, he.aapcs.2.1]
  · rcases hcomm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [s2, exec_ret_state, hs1, CpuState.setPC, CpuState.advancePC,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write, BitVec.zeroExtend]
    · simp [s2, exec_ret_state, hs1, CpuState.setPC, CpuState.advancePC,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write, BitVec.zeroExtend,
        BitVec.add_comm]
  · rfl
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [s2, exec_ret_state, hs1, CpuState.setPC, CpuState.advancePC, calleeSavedVRegs,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]

/-- **Test 1 (`FnEquivSyms` + `inScalar` + GPR `ret`)**: `"add_scalar_a"` and `"add_scalar_b"`
    are observationally equivalent on `addScalarIO`. -/
public theorem addScalar_fnEquivSyms :
    FnEquivSyms addScalarElfA addScalarElfB "add_scalar_a" "add_scalar_b" addScalarIO 0 0 := by
  refine ⟨addScalarImgA, symEntry, addScalarImgB, symEntry,
    parse_addScalarA, sym_addScalarA, parse_addScalarB, sym_addScalarB,
    fun sA sB heA heB hag => ?_⟩
  have hsegA : addScalarImgA.segments[0]'(by decide +kernel) ∈ addScalarImgA.segments := List.getElem_mem _
  have hrxA : (addScalarImgA.segments[0]'(by decide +kernel)).perm = Perm.rx := by decide +kernel
  have hsegB : addScalarImgB.segments[0]'(by decide +kernel) ∈ addScalarImgB.segments := List.getElem_mem _
  have hrxB : (addScalarImgB.segments[0]'(by decide +kernel)).perm = Perm.rx := by decide +kernel
  obtain ⟨sA', huA, hrA, hretA, htA, hunA⟩ := addScalar_run_common heA
    (by
      have hpc : (addScalarImgA.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x80 = symEntry := by decide +kernel
      rw [← hpc]
      exact fetchMem_of_elfCodeLoaded hsegA hrxA heA.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_addW0_W0_W1)
    (by
      have hpc : (addScalarImgA.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x84 = symEntry + 4#64 := by decide +kernel
      rw [← hpc]
      exact fetchMem_of_elfCodeLoaded hsegA hrxA heA.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_ret)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨sB', huB, hrB, hretB, htB, hunB⟩ := addScalar_run_common heB
    (by
      have hpc : (addScalarImgB.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x80 = symEntry := by decide +kernel
      rw [← hpc]
      exact fetchMem_of_elfCodeLoaded hsegB hrxB heB.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_addW0_W1_W0)
    (by
      have hpc : (addScalarImgB.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x84 = symEntry + 4#64 := by decide +kernel
      rw [← hpc]
      exact fetchMem_of_elfCodeLoaded hsegB hrxB heB.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_ret)
    (Or.inr ⟨rfl, rfl⟩)
  have h0 : (sA.readReg64 (.gpr 0#5)).setWidth 32 = (sB.readReg64 (.gpr 0#5)).setWidth 32 :=
    hag.2.1 (.gpr 0#5) 32 (by simp [addScalarIO])
  have h1 : (sA.readReg64 (.gpr 1#5)).setWidth 32 = (sB.readReg64 (.gpr 1#5)).setWidth 32 :=
    hag.2.1 (.gpr 1#5) 32 (by simp [addScalarIO])
  refine ⟨sA', sB', huA, hrA, huB, hrB, ?_, ?_, ?_, ?_, ?_, hunA, hunB⟩
  · intro r k hm hk; simp only [addScalarIO, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ArgKind.isOut] at hk
  · intro r k hm hk; simp only [addScalarIO, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ArgKind.isReadOnly] at hk
  · intro r w hm; simp only [addScalarIO, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩; rw [hretA, hretB, h0, h1]
  · intro v w hm; simp [addScalarIO] at hm
  · rw [htA, htB, List.drop_length, List.drop_length]

/-! ## 5. Test 2: SIMD/FP `fArgs` + `fRet` + Dual Symbol Names -/

@[expose] public def fpCopyElfA : List (BitVec 8) :=
  mkSymElf "fp_copy_a" [wFmovD0_D1, wRet]

@[expose] public def fpCopyElfB : List (BitVec 8) :=
  mkSymElf "fp_copy_b" [wFmovX0_D1, wFmovD0_X0, wRet]

/-- Interface: `d1 : f64` input register; `d0 : f64` return register. -/
@[expose] public def fpCopyIO : FnIO where
  args  := []
  fArgs := [(1#5, 64)]
  fRet  := [(0#5, 64)]

private def fpCopyImgA : ElfImage :=
  match ElfImage.parse fpCopyElfA with | .ok img => img | .error _ => default

private def fpCopyImgB : ElfImage :=
  match ElfImage.parse fpCopyElfB with | .ok img => img | .error _ => default

set_option maxRecDepth 20000 in
private theorem parse_fpCopyA : ElfImage.parse fpCopyElfA = .ok fpCopyImgA :=
  parse_isOk_eq (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem parse_fpCopyB : ElfImage.parse fpCopyElfB = .ok fpCopyImgB :=
  parse_isOk_eq (by decide +kernel)

private theorem sym_fpCopyA : findSymbolAddr? fpCopyImgA "fp_copy_a" = some symEntry := by
  decide +kernel

private theorem sym_fpCopyB : findSymbolAddr? fpCopyImgB "fp_copy_b" = some symEntry := by
  decide +kernel

/-- **Test 2 (`FnEquivSyms` + `fArgs` + `fRet`)**: direct `fmov d0, d1` and GPR-roundtrip
    `fmov x0, d1; fmov d0, x0` are bit-for-bit equivalent on `fpCopyIO` across all 64-bit IEEE-754
    bit patterns (including NaNs and `-0.0`). -/
public theorem fpCopy_fnEquivSyms :
    FnEquivSyms fpCopyElfA fpCopyElfB "fp_copy_a" "fp_copy_b" fpCopyIO 0 0 := by
  refine ⟨fpCopyImgA, symEntry, fpCopyImgB, symEntry,
    parse_fpCopyA, sym_fpCopyA, parse_fpCopyB, sym_fpCopyB,
    fun sA sB heA heB hag => ?_⟩
  -- Side A: `fmov d0, d1; ret`
  have hsegA : fpCopyImgA.segments[0]'(by decide +kernel) ∈ fpCopyImgA.segments := List.getElem_mem _
  have hrxA : (fpCopyImgA.segments[0]'(by decide +kernel)).perm = Perm.rx := by decide +kernel
  have hfA0 : Program.pureMem.fetchMem sA.mem symEntry = some (.fpDataProc1 1#2 0#6 1#5 0#5) := by
    have hpc : (fpCopyImgA.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x80 = symEntry := by decide +kernel
    rw [← hpc]
    exact fetchMem_of_elfCodeLoaded hsegA hrxA heA.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_fmovD0_D1
  have hfA1 : Program.pureMem.fetchMem sA.mem (symEntry + 4#64) = some (.ret (.gpr 30#5)) := by
    have hpc : (fpCopyImgA.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x84 = symEntry + 4#64 := by decide +kernel
    rw [← hpc]
    exact fetchMem_of_elfCodeLoaded hsegA hrxA heA.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_ret
  let sA1 := execInstPure (.fpDataProc1 1#2 0#6 1#5 0#5) sA
  let sA2 := execInstPure (.ret (.gpr 30#5)) sA1
  have hsA1 : sA1 = (sA.writeVReg64 0#5 (sA.readVReg64 1#5)).advancePC := exec_fmov_d sA 0#5 1#5
  have hsA1_pc : sA1.pc = symEntry + 4#64 := by
    rw [hsA1]; simp [CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, heA.aapcs.1]
  have hsA1_run : sA1.status = .Running := by
    rw [hsA1]; simp [CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, heA.aapcs.2.1]
  have hsA1_mem : sA1.mem = sA.mem := by
    rw [hsA1]; simp [CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128]
  have hStA0 : Step Program.pureMem sA sA1 :=
    .exec heA.aapcs.2.1 (by rw [heA.aapcs.1]; exact hfA0) (by intro h; cases h)
  have hStA1 : Step Program.pureMem sA1 sA2 :=
    .exec hsA1_run (by rw [hsA1_pc, hsA1_mem]; exact hfA1) (by intro h; cases h)
  have hNotA0 : ¬ SubroutineStop sA sA :=
    not_subroutineStop_of_exec heA.aapcs.2.1 (by rw [heA.aapcs.1]; exact canExec_of_fetchMem hfA0) heA.lrNoExec rfl
  have hNotA1 : ¬ SubroutineStop sA sA1 :=
    not_subroutineStop_of_exec hsA1_run (by rw [hsA1_pc, hsA1_mem]; exact canExec_of_fetchMem hfA1)
      heA.lrNoExec (by rw [hsA1_mem])
  -- Side B: `fmov x0, d1; fmov d0, x0; ret`
  have hsegB : fpCopyImgB.segments[0]'(by decide +kernel) ∈ fpCopyImgB.segments := List.getElem_mem _
  have hrxB : (fpCopyImgB.segments[0]'(by decide +kernel)).perm = Perm.rx := by decide +kernel
  have hfB0 : Program.pureMem.fetchMem sB.mem symEntry = some (.fmovGprVec true 1#2 0#2 6#3 1#5 0#5) := by
    have hpc : (fpCopyImgB.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x80 = symEntry := by decide +kernel
    rw [← hpc]
    exact fetchMem_of_elfCodeLoaded hsegB hrxB heB.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_fmovX0_D1
  have hfB1 : Program.pureMem.fetchMem sB.mem (symEntry + 4#64) = some (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) := by
    have hpc : (fpCopyImgB.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x84 = symEntry + 4#64 := by decide +kernel
    rw [← hpc]
    exact fetchMem_of_elfCodeLoaded hsegB hrxB heB.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_fmovD0_X0
  have hfB2 : Program.pureMem.fetchMem sB.mem (symEntry + 8#64) = some (.ret (.gpr 30#5)) := by
    have hpc : (fpCopyImgB.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x88 = symEntry + 8#64 := by decide +kernel
    rw [← hpc]
    exact fetchMem_of_elfCodeLoaded hsegB hrxB heB.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_ret
  let sB1 := execInstPure (.fmovGprVec true 1#2 0#2 6#3 1#5 0#5) sB
  let sB2 := execInstPure (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) sB1
  let sB3 := execInstPure (.ret (.gpr 30#5)) sB2
  have hsB1 : sB1 = (sB.writeReg64 (.gpr 0#5) (sB.readVReg64 1#5)).advancePC := exec_fmov_x0_d1 sB
  have hsB2 : sB2 = (sB1.writeVReg64 0#5 (sB1.readReg64 (.gpr 0#5))).advancePC := exec_fmov_d0_x0 sB1
  have hsB1_pc : sB1.pc = symEntry + 4#64 := by
    rw [hsB1]; simp [CpuState.advancePC, CpuState.writeReg64, heB.aapcs.1]
  have hsB2_pc : sB2.pc = symEntry + 8#64 := by
    rw [hsB2]; simp only [CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hsB1_pc]; bv_omega
  have hsB1_run : sB1.status = .Running := by
    rw [hsB1]; simp [CpuState.advancePC, CpuState.writeReg64, heB.aapcs.2.1]
  have hsB2_run : sB2.status = .Running := by
    rw [hsB2]; simp [CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hsB1_run]
  have hsB1_mem : sB1.mem = sB.mem := by rw [hsB1]; rfl
  have hsB2_mem : sB2.mem = sB.mem := by
    rw [hsB2]; simp [CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hsB1_mem]
  have hStB0 : Step Program.pureMem sB sB1 :=
    .exec heB.aapcs.2.1 (by rw [heB.aapcs.1]; exact hfB0) (by intro h; cases h)
  have hStB1 : Step Program.pureMem sB1 sB2 :=
    .exec hsB1_run (by rw [hsB1_pc, hsB1_mem]; exact hfB1) (by intro h; cases h)
  have hStB2 : Step Program.pureMem sB2 sB3 :=
    .exec hsB2_run (by rw [hsB2_pc, hsB2_mem]; exact hfB2) (by intro h; cases h)
  have hNotB0 : ¬ SubroutineStop sB sB :=
    not_subroutineStop_of_exec heB.aapcs.2.1 (by rw [heB.aapcs.1]; exact canExec_of_fetchMem hfB0) heB.lrNoExec rfl
  have hNotB1 : ¬ SubroutineStop sB sB1 :=
    not_subroutineStop_of_exec hsB1_run (by rw [hsB1_pc, hsB1_mem]; exact canExec_of_fetchMem hfB1)
      heB.lrNoExec (by rw [hsB1_mem])
  have hNotB2 : ¬ SubroutineStop sB sB2 :=
    not_subroutineStop_of_exec hsB2_run (by rw [hsB2_pc, hsB2_mem]; exact canExec_of_fetchMem hfB2)
      heB.lrNoExec (by rw [hsB2_mem])
  have hd1Eq : (sA.vregs.read 1#5).setWidth 64 = (sB.vregs.read 1#5).setWidth 64 :=
    hag.2.2 1#5 64 (by simp [fpCopyIO])
  refine ⟨sA2, sB3,
    .step hNotA0 hStA0 (.step hNotA1 hStA1 (.refl sA2)),
    ⟨by simp [sA2, exec_ret_state, hsA1, CpuState.setPC, CpuState.advancePC, CpuState.readReg64,
        CpuState.writeVReg64, CpuState.writeVReg128],
     by simp [sA2, exec_ret_state, hsA1, CpuState.setPC, CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128],
     by simp [sA2, exec_ret_state, CpuState.setPC, hsA1_run]⟩,
    .step hNotB0 hStB0 (.step hNotB1 hStB1 (.step hNotB2 hStB2 (.refl sB3))),
    ⟨by simp [sB3, exec_ret_state, hsB2, hsB1, CpuState.setPC, CpuState.advancePC, CpuState.writeVReg64,
        CpuState.writeVReg128, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write],
     by simp [sB3, exec_ret_state, hsB2, hsB1, CpuState.setPC, CpuState.advancePC, CpuState.writeVReg64,
        CpuState.writeVReg128, CpuState.writeReg64],
     by simp [sB3, exec_ret_state, CpuState.setPC, hsB2_run]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r k hm; simp [fpCopyIO] at hm
  · intro r k hm; simp [fpCopyIO] at hm
  · intro r w hm; simp [fpCopyIO] at hm
  · intro v w hm
    simp only [fpCopyIO, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩
    simp only [VRegFile.read] at hd1Eq
    simp [sA2, sB3, exec_ret_state, hsA1, hsB2, hsB1, CpuState.setPC, CpuState.advancePC,
      CpuState.writeVReg64, CpuState.writeVReg128, CpuState.readVReg64, CpuState.readVReg128,
      CpuState.readReg64, CpuState.writeReg64, VRegFile.read, VRegFile.write, RegFile.read,
      RegFile.write, BitVec.truncate, BitVec.zeroExtend, hd1Eq]
  · simp [sA2, sB3, exec_ret_state, hsA1, hsB2, hsB1, CpuState.trace, CpuState.setPC,
      CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, CpuState.writeReg64]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [sA2, exec_ret_state, hsA1, CpuState.setPC, CpuState.advancePC,
        CpuState.readReg64, calleeSavedVRegs, CpuState.writeVReg64, CpuState.writeVReg128,
        VRegFile.read, VRegFile.write]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [sB3, exec_ret_state, hsB2, hsB1, CpuState.setPC, CpuState.advancePC,
        calleeSavedVRegs, CpuState.readReg64, CpuState.writeReg64, CpuState.writeVReg64,
        CpuState.writeVReg128, RegFile.read, RegFile.write, VRegFile.read, VRegFile.write]

/-! ## 6. Test 3: `inOutBuf` + `inScalar` + Dual Symbol Names -/

@[expose] public def xorInOutElfA : List (BitVec 8) :=
  mkSymElf "xor_inplace_a" [wLdrb 2 0 0, wEorW2_W2_W1, wStrb 2 0 0, wRet]

@[expose] public def xorInOutElfB : List (BitVec 8) :=
  mkSymElf "xor_inplace_b" [wLdrb 2 0 0, wEorW2_W1_W2, wStrb 2 0 0, wRet]

/-- Interface: `x0` points to a 1-byte `inOutBuf`, `w1` is an 8-bit `inScalar` XOR key. -/
@[expose] public def xorInOutIO : FnIO where
  args := [(.gpr 0#5, .inOutBuf 1), (.gpr 1#5, .inScalar 8)]

private def xorInOutImgA : ElfImage :=
  match ElfImage.parse xorInOutElfA with | .ok img => img | .error _ => default

private def xorInOutImgB : ElfImage :=
  match ElfImage.parse xorInOutElfB with | .ok img => img | .error _ => default

set_option maxRecDepth 20000 in
private theorem parse_xorInOutA : ElfImage.parse xorInOutElfA = .ok xorInOutImgA :=
  parse_isOk_eq (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem parse_xorInOutB : ElfImage.parse xorInOutElfB = .ok xorInOutImgB :=
  parse_isOk_eq (by decide +kernel)

private theorem sym_xorInOutA : findSymbolAddr? xorInOutImgA "xor_inplace_a" = some symEntry := by
  decide +kernel

private theorem sym_xorInOutB : findSymbolAddr? xorInOutImgB "xor_inplace_b" = some symEntry := by
  decide +kernel

private theorem write8_perm_eq (m : Memory) (addr : BitVec 64) (v : BitVec 8) :
    (m.write8 addr v).perm = m.perm := by
  funext a
  simp only [Mem.perm, Mem.write8]
  by_cases h : a = addr
  · subst h; simp only [↓reduceIte]
    cases hc : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some p => rfl
  · simp only [h, ↓reduceIte]

private theorem xorInOut_run_common {img : ElfImage} {r1 r2 : Reg} {s0 : State}
    (he : FnEntry img symEntry xorInOutIO 0 s0)
    (hf0 : Program.pureMem.fetchMem s0.mem symEntry =
      some (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)))
    (hf1 : Program.pureMem.fetchMem s0.mem (symEntry + 4#64) =
      some (.logicalShift .W32 .EOR (.gpr 2#5) r1 r2 .LSL 0))
    (hf2 : Program.pureMem.fetchMem s0.mem (symEntry + 8#64) =
      some (.str .B8 (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)))
    (hf3 : Program.pureMem.fetchMem s0.mem (symEntry + 12#64) = some (.ret (.gpr 30#5)))
    (hcomm : (r1 = .gpr 2#5 ∧ r2 = .gpr 1#5) ∨ (r1 = .gpr 1#5 ∧ r2 = .gpr 2#5)) :
    ∃ s',
      StepsUntil Program.pureMem (SubroutineStop s0) s0 s' ∧
      Returned s0 s' ∧
      s'.mem.readBytes (s0.readReg64 (.gpr 0#5)) 1 =
        [s0.mem.read8 (s0.readReg64 (.gpr 0#5)) ^^^ (s0.readReg64 (.gpr 1#5)).setWidth 8] ∧
      s'.trace = s0.trace ∧
      Unchanged s0 s' (xorInOutIO.regions img 0 s0) := by
  have hrw0 : s0.mem.perm (s0.readReg64 (.gpr 0#5)) = some Perm.rw ∧
      s0.mem.isLazyFree (s0.readReg64 (.gpr 0#5)) = false :=
    he.rw (s0.readReg64 (.gpr 0#5))
      (Or.inr ⟨.gpr 0#5, .inOutBuf 1, by simp [xorInOutIO], by simp [InRegion, ArgKind.size]⟩)
  have hcanR : s0.mem.canRead (s0.readReg64 (.gpr 0#5) + 0#64) 1 = true := by
    have hlf := hrw0.2
    simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Mem.metaReadable, BitVec.add_zero,
      hrw0.1, Perm.rw, Bool.and_true]
    simp only [Mem.isLazyFree] at hlf
    cases hc : s0.mem.cells (s0.readReg64 (.gpr 0#5)) with
    | none => simp [Mem.perm, hc] at hrw0
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => simp [Mem.perm, hc] at hrw0
      | some p =>
        simp only [hc] at hlf ⊢
        change (!p.2.lazyFree) = true
        simp [hlf]
  have hcanW : s0.mem.canWrite (s0.readReg64 (.gpr 0#5) + 0#64) 1 = true := by
    simp [Mem.canWrite, Mem.allPerm, hrw0.1, Perm.rw]
  let s1 := execInstPure (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) s0
  let s2 := execInstPure (.logicalShift .W32 .EOR (.gpr 2#5) r1 r2 .LSL 0) s1
  let s3 := execInstPure (.str .B8 (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) s2
  let s4 := execInstPure (.ret (.gpr 30#5)) s3
  have hs1 : s1 = (s0.writeReg64 (.gpr 2#5)
      ((s0.mem.read8 (s0.readReg64 (.gpr 0#5) + 0#64)).zeroExtend 64)).advancePC :=
    exec_ldrb_imm s0 (.gpr 2#5) (.gpr 0#5) 0#64 (by intro h; cases h) hcanR
  have hs2 : s2 = (s1.writeReg64 (.gpr 2#5)
      (((s1.readReg64 r1).setWidth 32 ^^^ (s1.readReg64 r2).setWidth 32).zeroExtend 64)).advancePC :=
    exec_eor32_lsl0 s1 (.gpr 2#5) r1 r2
  have hs2_mem : s2.mem = s0.mem := by rw [hs2, hs1]; rfl
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = s0.readReg64 (.gpr 0#5) := by
    simp [hs2, hs1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hs3 : s3 = (s2.setMem (s2.mem.write8 (s2.readReg64 (.gpr 0#5) + 0#64)
      ((s2.readReg64 (.gpr 2#5)).setWidth 8))).advancePC :=
    exec_strb_imm s2 (.gpr 2#5) (.gpr 0#5) 0#64 (by intro h; cases h) (by rw [hs2_mem, hs2_x0]; exact hcanW)
  have hbyte : (s2.readReg64 (.gpr 2#5)).setWidth 8 =
      s0.mem.read8 (s0.readReg64 (.gpr 0#5)) ^^^ (s0.readReg64 (.gpr 1#5)).setWidth 8 := by
    have htr8 : ∀ (b : BitVec 8) (x : BitVec 64),
        (((b.zeroExtend 64).setWidth 32 ^^^ x.setWidth 32).zeroExtend 64).setWidth 8 =
          b ^^^ x.setWidth 8 := by
      intro b x; ext i
      simp [BitVec.zeroExtend]
    have htr8' : ∀ (b : BitVec 8) (x : BitVec 64),
        ((x.setWidth 32 ^^^ (b.zeroExtend 64).setWidth 32).zeroExtend 64).setWidth 8 =
          b ^^^ x.setWidth 8 := by
      intro b x; rw [BitVec.xor_comm]; exact htr8 b x
    rcases hcomm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hs2, hs1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64,
        RegFile.read, RegFile.write, BitVec.add_zero]
      exact htr8 _ _
    · simp only [hs2, hs1, CpuState.advancePC, CpuState.readReg64, CpuState.writeReg64,
        RegFile.read, RegFile.write, BitVec.add_zero]
      exact htr8' _ _
  have hs1_pc : s1.pc = symEntry + 4#64 := by
    rw [hs1]; simp [CpuState.advancePC, CpuState.writeReg64, he.aapcs.1]
  have hs2_pc : s2.pc = symEntry + 8#64 := by
    rw [hs2]; simp only [CpuState.advancePC, CpuState.writeReg64, hs1_pc]; bv_omega
  have hs3_pc : s3.pc = symEntry + 12#64 := by
    rw [hs3]; simp only [CpuState.advancePC, CpuState.setMem, hs2_pc]; bv_omega
  have hs3_mem : s3.mem = s0.mem.write8 (s0.readReg64 (.gpr 0#5))
      (s0.mem.read8 (s0.readReg64 (.gpr 0#5)) ^^^ (s0.readReg64 (.gpr 1#5)).setWidth 8) := by
    rw [hs3]; simp [CpuState.advancePC, CpuState.setMem, hs2_mem, hs2_x0, hbyte]
  have hperm3 : s3.mem.perm = s0.mem.perm := by
    rw [hs3_mem]; exact write8_perm_eq s0.mem _ _
  have hs1_run : s1.status = .Running := by rw [hs1]; exact he.aapcs.2.1
  have hs2_run : s2.status = .Running := by rw [hs2]; exact hs1_run
  have hs3_run : s3.status = .Running := by rw [hs3]; exact hs2_run
  have hSt0 : Step Program.pureMem s0 s1 :=
    .exec he.aapcs.2.1 (by rw [he.aapcs.1]; exact hf0) (by intro h; cases h)
  have hSt1 : Step Program.pureMem s1 s2 :=
    .exec hs1_run (by rw [hs1_pc]; simpa [hs1, CpuState.advancePC, CpuState.writeReg64] using hf1)
      (by intro h; cases h)
  have hSt2 : Step Program.pureMem s2 s3 :=
    .exec hs2_run (by rw [hs2_pc, hs2_mem]; exact hf2) (by intro h; cases h)
  have hSt3 : Step Program.pureMem s3 s4 := by
    have hcan3 := canExec_of_fetchMem hf3
    have hf3' : Program.pureMem.fetchMem s3.mem s3.pc = some (.ret (.gpr 30#5)) := by
      rw [hs3_pc]
      have hne_exec : ∀ off : Nat, off < 4 →
          symEntry + 12#64 + BitVec.ofNat 64 off ≠ s0.readReg64 (.gpr 0#5) := by
        intro off hoff heq
        have hex : (s0.mem.perm (symEntry + 12#64 + BitVec.ofNat 64 off)).x = true := by
          simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hcan3
          match off with
          | 0 => simpa using hcan3.1
          | 1 => simpa using hcan3.2.1
          | 2 =>
            have h2 : symEntry + 12#64 + 1#64 + 1#64 = symEntry + 12#64 + 2#64 := by bv_omega
            rw [h2] at hcan3; exact hcan3.2.2.1
          | 3 =>
            have h3 : symEntry + 12#64 + 1#64 + 1#64 + 1#64 = symEntry + 12#64 + 3#64 := by bv_omega
            rw [h3] at hcan3; exact hcan3.2.2.2.1
        rw [heq, hrw0.1] at hex; simp [Perm.rw] at hex
      unfold CpuProgram.fetchMem at hf3 ⊢
      have hce3 : s3.mem.canExec (symEntry + 12#64) 4 = s0.mem.canExec (symEntry + 12#64) 4 := by
        simp [Mem.canExec, Mem.allPerm, hperm3]
      have hr32 : s3.mem.read32 (symEntry + 12#64) = s0.mem.read32 (symEntry + 12#64) := by
        rw [hs3_mem]
        simp only [Mem.read32]
        rw [read8_write8_ne _ (hne_exec 0 (by omega)),
            read8_write8_ne _ (hne_exec 1 (by omega)),
            read8_write8_ne _ (hne_exec 2 (by omega)),
            read8_write8_ne _ (hne_exec 3 (by omega))]
      rw [hce3, hr32]; exact hf3
    exact .exec hs3_run hf3' (by intro h; cases h)
  have hNot0 : ¬ SubroutineStop s0 s0 :=
    not_subroutineStop_of_exec he.aapcs.2.1 (by rw [he.aapcs.1]; exact canExec_of_fetchMem hf0) he.lrNoExec rfl
  have hNot1 : ¬ SubroutineStop s0 s1 :=
    not_subroutineStop_of_exec hs1_run
      (by rw [hs1_pc]; simpa [hs1, CpuState.advancePC, CpuState.writeReg64] using canExec_of_fetchMem hf1)
      he.lrNoExec (by rw [hs1]; rfl)
  have hNot2 : ¬ SubroutineStop s0 s2 :=
    not_subroutineStop_of_exec hs2_run (by rw [hs2_pc, hs2_mem]; exact canExec_of_fetchMem hf2)
      he.lrNoExec (by rw [hs2_mem])
  have hNot3 : ¬ SubroutineStop s0 s3 :=
    not_subroutineStop_of_exec hs3_run
      (by
        rw [hs3_pc]
        have : s3.mem.canExec (symEntry + 12#64) 4 = s0.mem.canExec (symEntry + 12#64) 4 := by
          simp [Mem.canExec, Mem.allPerm, hperm3]
        rw [this]; exact canExec_of_fetchMem hf3) he.lrNoExec hperm3
  refine ⟨s4,
    .step hNot0 hSt0 (.step hNot1 hSt1 (.step hNot2 hSt2 (.step hNot3 hSt3 (.refl s4)))),
    ⟨by simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write],
     by simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem, CpuState.writeReg64],
     by simp [s4, exec_ret_state, CpuState.setPC, hs3_run]⟩,
    ?_, ?_, ?_⟩
  · simp [s4, exec_ret_state, CpuState.setPC, hs3_mem, Mem.readBytes, read8_write8_eq]
  · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.trace, CpuState.setPC, CpuState.advancePC, CpuState.setMem, CpuState.writeReg64]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem,
        CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem, CpuState.writeReg64]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem, CpuState.writeReg64, calleeSavedVRegs]
    · simp [s4, exec_ret_state, hs3, hs2, hs1, CpuState.setPC, CpuState.advancePC, CpuState.setMem, CpuState.writeReg64]
    · exact hperm3
    · intro a hout _
      have hne : a ≠ s0.readReg64 (.gpr 0#5) := by
        intro heq; subst heq
        exact hout (s0.readReg64 (.gpr 0#5), 1)
          (by simp [FnIO.regions, xorInOutIO, ArgKind.size]) (by simp [InRegion])
      simp only [s4, exec_ret_state, CpuState.setPC, hs3_mem]
      exact read8_write8_ne s0.mem hne _

/-- **Test 3 (`FnEquivSyms` + `inOutBuf` + `inScalar`)**: `"xor_inplace_a"` and
    `"xor_inplace_b"` update their 1-byte `inOutBuf` identically in place. -/
public theorem xorInOut_fnEquivSyms :
    FnEquivSyms xorInOutElfA xorInOutElfB "xor_inplace_a" "xor_inplace_b" xorInOutIO 0 0 := by
  refine ⟨xorInOutImgA, symEntry, xorInOutImgB, symEntry,
    parse_xorInOutA, sym_xorInOutA, parse_xorInOutB, sym_xorInOutB,
    fun sA sB heA heB hag => ?_⟩
  have hsegA : xorInOutImgA.segments[0]'(by decide +kernel) ∈ xorInOutImgA.segments := List.getElem_mem _
  have hrxA : (xorInOutImgA.segments[0]'(by decide +kernel)).perm = Perm.rx := by decide +kernel
  have hsegB : xorInOutImgB.segments[0]'(by decide +kernel) ∈ xorInOutImgB.segments := List.getElem_mem _
  have hrxB : (xorInOutImgB.segments[0]'(by decide +kernel)).perm = Perm.rx := by decide +kernel
  obtain ⟨sA', huA, hrA, hbufA, htA, hunA⟩ :=
    xorInOut_run_common heA
      (by
        have hpc : (xorInOutImgA.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x80 = symEntry := by decide +kernel
        rw [← hpc]; exact fetchMem_of_elfCodeLoaded hsegA hrxA heA.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_ldrbW2_X0)
      (by
        have hpc : (xorInOutImgA.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x84 = symEntry + 4#64 := by decide +kernel
        rw [← hpc]; exact fetchMem_of_elfCodeLoaded hsegA hrxA heA.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_eorW2_W2_W1)
      (by
        have hpc : (xorInOutImgA.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x88 = symEntry + 8#64 := by decide +kernel
        rw [← hpc]; exact fetchMem_of_elfCodeLoaded hsegA hrxA heA.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_strbW2_X0)
      (by
        have hpc : (xorInOutImgA.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x8c = symEntry + 12#64 := by decide +kernel
        rw [← hpc]; exact fetchMem_of_elfCodeLoaded hsegA hrxA heA.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_ret)
      (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨sB', huB, hrB, hbufB, htB, hunB⟩ :=
    xorInOut_run_common heB
      (by
        have hpc : (xorInOutImgB.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x80 = symEntry := by decide +kernel
        rw [← hpc]; exact fetchMem_of_elfCodeLoaded hsegB hrxB heB.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_ldrbW2_X0)
      (by
        have hpc : (xorInOutImgB.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x84 = symEntry + 4#64 := by decide +kernel
        rw [← hpc]; exact fetchMem_of_elfCodeLoaded hsegB hrxB heB.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_eorW2_W1_W2)
      (by
        have hpc : (xorInOutImgB.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x88 = symEntry + 8#64 := by decide +kernel
        rw [← hpc]; exact fetchMem_of_elfCodeLoaded hsegB hrxB heB.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_strbW2_X0)
      (by
        have hpc : (xorInOutImgB.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 0x8c = symEntry + 12#64 := by decide +kernel
        rw [← hpc]; exact fetchMem_of_elfCodeLoaded hsegB hrxB heB.code (by decide +kernel) (by decide +kernel) (by decide +kernel) dec_ret)
      (Or.inr ⟨rfl, rfl⟩)
  have hInByte : sA.mem.read8 (sA.readReg64 (.gpr 0#5)) = sB.mem.read8 (sB.readReg64 (.gpr 0#5)) := by
    have hb := hag.1 (.gpr 0#5) (.inOutBuf 1) (by simp [xorInOutIO]) (by simp [ArgKind.isIn])
    simpa [ArgKind.size, Mem.readBytes] using hb
  have hKey : (sA.readReg64 (.gpr 1#5)).setWidth 8 = (sB.readReg64 (.gpr 1#5)).setWidth 8 :=
    hag.2.1 (.gpr 1#5) 8 (by simp [xorInOutIO])
  refine ⟨sA', sB', huA, hrA, huB, hrB, ?_, ?_, ?_, ?_, ?_, hunA, hunB⟩
  · intro r k hm hk
    simp only [xorInOutIO, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ArgKind.size]
      rw [hbufA, hbufB, hInByte, hKey]
    · simp [ArgKind.isOut] at hk
  · intro r k hm hk
    simp only [xorInOutIO, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ArgKind.isReadOnly] at hk
  · intro r w hm; simp [xorInOutIO] at hm
  · intro v w hm; simp [xorInOutIO] at hm
  · rw [htA, htB, List.drop_length, List.drop_length]

end Equivalence.Testing.FnEquivExtended
