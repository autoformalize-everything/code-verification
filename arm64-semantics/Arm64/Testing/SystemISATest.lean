/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA
public import Arm64.Trusted.SystemISA
public import Arm64.Testing.Harness.Encode

/-!
# Privileged AArch64 System ISA Conformance & `EL0t` Embedding Tests (`Arm64.Testing.SystemISATest`)

Kernel-checked (`decide +kernel`), `#guard_msgs`, and symbolic `SystemStep` / `Arm64.Step`
conformance tests for `Arm64.Trusted.SystemISA`:
1. Positive & negative encoding/decoding round-trips across all 35 `SysRegId` constants, `MRS`/`MSR`,
   `MSR <PStateField>, #imm4`, `ERET`, `SVC`/`HVC`/`SMC`/`BRK`, `SYS` (`TLBI`, `IC`, `DC`, `AT`),
   `HINT` (`NOP`, `YIELD`, `WFE`, `WFI`, `SEV`, `SEVL`), barriers (`CLREX`, `DSB`, `DMB`, `ISB`),
   and delegated `Arm64.Instr` encodings.
2. `EL2 -> EL1h` `ERET` privilege drop and illegal-`ERET` traps (`EL0` `Undefined` `EC = 0x00` and
   `EL1 -> EL2` elevation `IllegalState` `EC = 0x0e`).
3. `VBAR_EL1 + 0x400` `SVC #0` entry (`ELR_EL1`, `SPSR_EL1`, `ESR_EL1.EC = 0x15`) + `EL1h` handler
   execution + `ERET` return to `EL0t`.
4. `VBAR_EL1 + 0x480` asynchronous `IRQ` preemption when `DAIF.I = 0` vs masked execution when
   `DAIF.I = 1`.
5. `EL0t` fixed-privilege `UNDEFINED` trap (`EC = 0x00`) on `MRS X0, VBAR_EL1`, configurable traps
   (`EC = 0x18`) on `DAIF`/`CTR_EL0`/`DC ZVA`, `CPACR_EL1.ZEN` trap (`EC = 0x19`) on SVE, and
   `CPACR_EL1.FPEN` trap (`EC = 0x07`) on SIMD/FP instructions.
6. `DABORT_LOWER_EL` (`EC = 0x24`, `FAR_EL1`) on `bus.load` fault and `IABORT_LOWER_EL`
   (`EC = 0x20`, `FAR_EL1`) on `bus.fetch` fault.
7. `TLBI VMALLE1IS` bus maintenance emission at `EL1h` vs privilege trap at `EL0t`.
8. `EL0t` flat-memory embedding theorems relating `SystemStep SystemBus.flatMem` to `Arm64.Step`.
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64.Testing.SystemISATest

open Arm64
open Arm64.SystemISA

/-! ## 1. Untrusted System Instruction Encoder & Positive/Negative Decode Conformance -/

/-- Encode a general-purpose register field (`X0..X30` -> `0..30`, `XZR` -> `31`, `SP` rejected). -/
def encodeZrField (r : Reg) : Option (BitVec 5) :=
  match r with
  | .gpr i => if i.toNat < 31 then some i else none
  | .xzr   => some 31#5
  | .sp    => none

/-- Untrusted 32-bit encoder for `SystemInstr`, delegating `.base` to `Arm64.encode`. -/
def encodeSystem : SystemInstr → Option (BitVec 32)
  | .mrs rt reg =>
    if reg.op0 != 2#2 && reg.op0 != 3#2 then none
    else
      (encodeZrField rt).map fun rtBits =>
        0xd5300000#32 ||| ((reg.toSys15.zeroExtend 32) <<< 5) ||| rtBits.zeroExtend 32
  | .msrReg reg rt =>
    if reg.op0 != 2#2 && reg.op0 != 3#2 then none
    else
      (encodeZrField rt).map fun rtBits =>
        0xd5100000#32 ||| ((reg.toSys15.zeroExtend 32) <<< 5) ||| rtBits.zeroExtend 32
  | .msrImm field imm4 =>
    let (op1, op2) : BitVec 3 × BitVec 3 :=
      match field with
      | .SPSel   => (0b000#3, 0b101#3)
      | .DAIFSet => (0b011#3, 0b110#3)
      | .DAIFClr => (0b011#3, 0b111#3)
      | .DIT     => (0b011#3, 0b010#3)
    some (0xd500401f#32 ||| ((op1.zeroExtend 32) <<< 16) |||
          ((imm4.zeroExtend 32) <<< 8) ||| ((op2.zeroExtend 32) <<< 5))
  | .eret =>
    some 0xd69f03e0#32
  | .svc imm16 =>
    some (0xd4000001#32 ||| ((imm16.zeroExtend 32) <<< 5))
  | .hvc imm16 =>
    some (0xd4000002#32 ||| ((imm16.zeroExtend 32) <<< 5))
  | .smc imm16 =>
    some (0xd4000003#32 ||| ((imm16.zeroExtend 32) <<< 5))
  | .brk imm16 =>
    some (0xd4200000#32 ||| ((imm16.zeroExtend 32) <<< 5))
  | .sys kind op1 crn crm op2 rt =>
    if classifySysMaint op1 crn crm op2 != kind then none
    else
      (encodeZrField rt).map fun rtBits =>
        0xd5080000#32 ||| ((op1.zeroExtend 32) <<< 16) ||| ((crn.zeroExtend 32) <<< 12) |||
        ((crm.zeroExtend 32) <<< 8) ||| ((op2.zeroExtend 32) <<< 5) ||| rtBits.zeroExtend 32
  | .hint op =>
    let imm7 : BitVec 7 :=
      match op with
      | .nop        => 0#7
      | .yield      => 1#7
      | .wfe        => 2#7
      | .wfi        => 3#7
      | .sev        => 4#7
      | .sevl       => 5#7
      | .other imm  => imm
    match op with
    | .other imm => if imm.toNat ≤ 5 then none else some (0xd503201f#32 ||| ((imm7.zeroExtend 32) <<< 5))
    | _ => some (0xd503201f#32 ||| ((imm7.zeroExtend 32) <<< 5))
  | .barrier op crm =>
    let op2 : BitVec 3 :=
      match op with
      | .clrex => 2#3
      | .dsb   => 4#3
      | .dmb   => 5#3
      | .isb   => 6#3
    some (0xd503301f#32 ||| ((crm.zeroExtend 32) <<< 8) ||| ((op2.zeroExtend 32) <<< 5))
  | .base inst =>
    Arm64.encode inst

/-- Check that a 32-bit word decodes to `expected` and re-encodes back to `w`. -/
def roundTripsAs (w : BitVec 32) (expected : SystemInstr) : Bool :=
  decodeSystem w == some expected && encodeSystem expected == some w

/-- All 35 canonical `SysRegId` constants match official ARMv8-A `(MRS X0, <reg>)` encodings and
    expected `minEL` privilege levels. -/
theorem sysreg_catalog_and_minEL_conformance :
    roundTripsAs 0xd5381000#32 (.mrs (.gpr 0#5) SysRegId.SCTLR_EL1) = true ∧
    roundTripsAs 0xd5381040#32 (.mrs (.gpr 0#5) SysRegId.CPACR_EL1) = true ∧
    roundTripsAs 0xd5382000#32 (.mrs (.gpr 0#5) SysRegId.TTBR0_EL1) = true ∧
    roundTripsAs 0xd5382020#32 (.mrs (.gpr 0#5) SysRegId.TTBR1_EL1) = true ∧
    roundTripsAs 0xd5382040#32 (.mrs (.gpr 0#5) SysRegId.TCR_EL1) = true ∧
    roundTripsAs 0xd538a200#32 (.mrs (.gpr 0#5) SysRegId.MAIR_EL1) = true ∧
    roundTripsAs 0xd538c000#32 (.mrs (.gpr 0#5) SysRegId.VBAR_EL1) = true ∧
    roundTripsAs 0xd5385200#32 (.mrs (.gpr 0#5) SysRegId.ESR_EL1) = true ∧
    roundTripsAs 0xd5386000#32 (.mrs (.gpr 0#5) SysRegId.FAR_EL1) = true ∧
    roundTripsAs 0xd5384020#32 (.mrs (.gpr 0#5) SysRegId.ELR_EL1) = true ∧
    roundTripsAs 0xd5384000#32 (.mrs (.gpr 0#5) SysRegId.SPSR_EL1) = true ∧
    roundTripsAs 0xd5384100#32 (.mrs (.gpr 0#5) SysRegId.SP_EL0) = true ∧
    roundTripsAs 0xd53c4100#32 (.mrs (.gpr 0#5) SysRegId.SP_EL1) = true ∧
    roundTripsAs 0xd53bd040#32 (.mrs (.gpr 0#5) SysRegId.TPIDR_EL0) = true ∧
    roundTripsAs 0xd538d080#32 (.mrs (.gpr 0#5) SysRegId.TPIDR_EL1) = true ∧
    roundTripsAs 0xd5384240#32 (.mrs (.gpr 0#5) SysRegId.CurrentEL) = true ∧
    roundTripsAs 0xd53b4220#32 (.mrs (.gpr 0#5) SysRegId.DAIF) = true ∧
    roundTripsAs 0xd53b4200#32 (.mrs (.gpr 0#5) SysRegId.NZCV) = true ∧
    roundTripsAs 0xd53b4400#32 (.mrs (.gpr 0#5) SysRegId.FPCR) = true ∧
    roundTripsAs 0xd53b4420#32 (.mrs (.gpr 0#5) SysRegId.FPSR) = true ∧
    roundTripsAs 0xd5384200#32 (.mrs (.gpr 0#5) SysRegId.SPSel) = true ∧
    roundTripsAs 0xd53be000#32 (.mrs (.gpr 0#5) SysRegId.CNTFRQ_EL0) = true ∧
    roundTripsAs 0xd53be040#32 (.mrs (.gpr 0#5) SysRegId.CNTVCT_EL0) = true ∧
    roundTripsAs 0xd53be320#32 (.mrs (.gpr 0#5) SysRegId.CNTV_CTL_EL0) = true ∧
    roundTripsAs 0xd53be340#32 (.mrs (.gpr 0#5) SysRegId.CNTV_CVAL_EL0) = true ∧
    roundTripsAs 0xd53c1100#32 (.mrs (.gpr 0#5) SysRegId.HCR_EL2) = true ∧
    roundTripsAs 0xd53c1140#32 (.mrs (.gpr 0#5) SysRegId.CPTR_EL2) = true ∧
    roundTripsAs 0xd53ce100#32 (.mrs (.gpr 0#5) SysRegId.CNTHCTL_EL2) = true ∧
    roundTripsAs 0xd53ce060#32 (.mrs (.gpr 0#5) SysRegId.CNTVOFF_EL2) = true ∧
    roundTripsAs 0xd53c1000#32 (.mrs (.gpr 0#5) SysRegId.SCTLR_EL2) = true ∧
    roundTripsAs 0xd53c4020#32 (.mrs (.gpr 0#5) SysRegId.ELR_EL2) = true ∧
    roundTripsAs 0xd53c4000#32 (.mrs (.gpr 0#5) SysRegId.SPSR_EL2) = true ∧
    roundTripsAs 0xd53b0020#32 (.mrs (.gpr 0#5) SysRegId.CTR_EL0) = true ∧
    roundTripsAs 0xd53b00e0#32 (.mrs (.gpr 0#5) SysRegId.DCZID_EL0) = true ∧
    roundTripsAs 0xd53b42a0#32 (.mrs (.gpr 0#5) SysRegId.DIT) = true ∧
    SysRegId.TPIDR_EL0.minEL = .EL0 ∧
    SysRegId.NZCV.minEL = .EL0 ∧
    SysRegId.CNTFRQ_EL0.minEL = .EL0 ∧
    SysRegId.DAIF.minEL = .EL0 ∧
    SysRegId.VBAR_EL1.minEL = .EL1 ∧
    SysRegId.SCTLR_EL1.minEL = .EL1 ∧
    SysRegId.SPSel.minEL = .EL1 ∧
    SysRegId.CurrentEL.minEL = .EL1 ∧
    SysRegId.SP_EL0.minEL = .EL1 ∧
    SysRegId.SP_EL1.minEL = .EL2 ∧
    SysRegId.HCR_EL2.minEL = .EL2 ∧
    SysRegId.ELR_EL2.minEL = .EL2 := by
  decide +kernel

/-- Privileged instructions (`MSR`, `ERET`, `SVC`, `HVC`, `SMC`, `BRK`, `TLBI`, `IC`, `DC`, `AT`,
    `WFI`, `WFE`, `SEV`, `SEVL`, `YIELD`, `NOP`, `CLREX`, `DSB`, `DMB`, `ISB`) and delegated GP
    instructions decode and round-trip identically to LLVM AArch64 encodings. -/
theorem privileged_decode_encode_conformance :
    roundTripsAs 0xd518c001#32 (.msrReg SysRegId.VBAR_EL1 (.gpr 1#5)) = true ∧
    roundTripsAs 0xd50041bf#32 (.msrImm .SPSel 1#4) = true ∧
    roundTripsAs 0xd5034fdf#32 (.msrImm .DAIFSet 0xf#4) = true ∧
    roundTripsAs 0xd50342ff#32 (.msrImm .DAIFClr 0x2#4) = true ∧
    roundTripsAs 0xd503415f#32 (.msrImm .DIT 1#4) = true ∧
    roundTripsAs 0xd69f03e0#32 .eret = true ∧
    roundTripsAs 0xd4000001#32 (.svc 0#16) = true ∧
    roundTripsAs 0xd4024681#32 (.svc 0x1234#16) = true ∧
    roundTripsAs 0xd4000002#32 (.hvc 0#16) = true ∧
    roundTripsAs 0xd4000842#32 (.hvc 0x42#16) = true ∧
    roundTripsAs 0xd4000003#32 (.smc 0#16) = true ∧
    roundTripsAs 0xd4200020#32 (.brk 1#16) = true ∧
    roundTripsAs 0xd508831f#32 (.sys .tlbi 0#3 8#4 3#4 0#3 .xzr) = true ∧
    roundTripsAs 0xd5088323#32 (.sys .tlbi 0#3 8#4 3#4 1#3 (.gpr 3#5)) = true ∧
    roundTripsAs 0xd508751f#32 (.sys .ic 0#3 7#4 5#4 0#3 .xzr) = true ∧
    roundTripsAs 0xd50b7524#32 (.sys .ic 3#3 7#4 5#4 1#3 (.gpr 4#5)) = true ∧
    roundTripsAs 0xd50b7e25#32 (.sys .dc 3#3 7#4 14#4 1#3 (.gpr 5#5)) = true ∧
    roundTripsAs 0xd50b7426#32 (.sys .dc 3#3 7#4 4#4 1#3 (.gpr 6#5)) = true ∧
    roundTripsAs 0xd5087807#32 (.sys .at 0#3 7#4 8#4 0#3 (.gpr 7#5)) = true ∧
    roundTripsAs 0xd503207f#32 (.hint .wfi) = true ∧
    roundTripsAs 0xd503205f#32 (.hint .wfe) = true ∧
    roundTripsAs 0xd503209f#32 (.hint .sev) = true ∧
    roundTripsAs 0xd50320bf#32 (.hint .sevl) = true ∧
    roundTripsAs 0xd503203f#32 (.hint .yield) = true ∧
    roundTripsAs 0xd503201f#32 (.hint .nop) = true ∧
    roundTripsAs 0xd5033f5f#32 (.barrier .clrex 0xf#4) = true ∧
    roundTripsAs 0xd5033b9f#32 (.barrier .dsb 0xb#4) = true ∧
    roundTripsAs 0xd5033bbf#32 (.barrier .dmb 0xb#4) = true ∧
    roundTripsAs 0xd5033fdf#32 (.barrier .isb 0xf#4) = true ∧
    roundTripsAs 0x9100a800#32 (.base (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 42#12 false)) = true := by
  decide +kernel

private theorem bv_ext_fin {n : Nat} {x y : BitVec n}
    (h : ∀ k : Fin n, x.getLsbD k.val = y.getLsbD k.val) : x = y := by
  ext i hi
  have hk := h ⟨i, hi⟩
  simpa only [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD] using hk

private theorem getLsbD_zeroExtend_eq {v w : Nat} (x : BitVec v) (i : Nat) :
    (x.zeroExtend w).getLsbD i = (decide (i < w) && decide (i < v) && x.getLsbD i) := by
  change (x.setWidth w).getLsbD i = _
  rw [BitVec.getLsbD_setWidth]
  cases hx : x.getLsbD i
  · simp
  · have hlt : i < v := BitVec.lt_of_getLsbD hx
    simp [hlt]

private theorem getLsbD_ofNat_eq (w n i : Nat) :
    (BitVec.ofNat w n).getLsbD i = decide (Nat.testBit (n % 2 ^ w) i = true) := by
  simp [BitVec.getLsbD, BitVec.toNat_ofNat]

local macro "bv_bit_step" : tactic =>
  `(tactic| (
    simp +decide only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      getLsbD_zeroExtend_eq, BitVec.getLsbD_extractLsb', getLsbD_ofNat_eq, decide_true,
      decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false]
    try rfl))

local macro "bv_bit_blast32" : tactic =>
  `(tactic| (
    apply bv_ext_fin
    rintro ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => bv_bit_step
    | _ + 32 => omega))

local macro "bv_bit_blast16" : tactic =>
  `(tactic| (
    apply bv_ext_fin
    rintro ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => bv_bit_step
    | _ + 16 => omega))

local macro "bv_bit_blast15" : tactic =>
  `(tactic| (
    apply bv_ext_fin
    rintro ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => bv_bit_step
    | _ + 15 => omega))

local macro "bv_bit_blast5" : tactic =>
  `(tactic| (
    apply bv_ext_fin
    rintro ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 => bv_bit_step
    | _ + 5 => omega))

local macro "bv_bit_blast4" : tactic =>
  `(tactic| (
    apply bv_ext_fin
    rintro ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 => bv_bit_step
    | _ + 4 => omega))

local macro "bv_bit_blast3" : tactic =>
  `(tactic| (
    apply bv_ext_fin
    rintro ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 => bv_bit_step
    | _ + 3 => omega))

private theorem roundtrip_zr (rt : Reg) (b : BitVec 5) (hb : encodeZrField rt = some b) :
    Reg.fromZRBits b = rt := by
  cases rt with
  | gpr i => revert i b hb; decide +kernel
  | xzr => simp only [encodeZrField, Option.some.injEq] at hb; subst hb; rfl
  | sp => simp [encodeZrField] at hb

private theorem roundtrip_sys15 (reg : SysRegId)
    (hop0 : (reg.op0 != 2#2 && reg.op0 != 3#2) = false) :
    SysRegId.ofSys15 reg.toSys15 = reg := by
  rcases reg with ⟨op0, op1, crn, crm, op2⟩
  dsimp only at hop0
  have hop0_cases : op0 = 2#2 ∨ op0 = 3#2 := by revert op0 hop0; decide +kernel
  rcases hop0_cases with rfl | rfl <;>
    · clear hop0; revert op1 crn crm op2; decide +kernel

private theorem ne_of_mask_ne {w mask m0 c : BitVec 32}
    (_hm : w &&& m0 = w &&& m0)
    (h_sub : (w &&& mask) &&& m0 = (w &&& m0) &&& mask)
    (hne : (w &&& m0) &&& mask ≠ c &&& m0) :
    ((w &&& mask) == c) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  apply hne
  have h1 := congrArg (· &&& m0) h
  exact h_sub.symm.trans h1

private theorem mask_comm_assoc (w mask m0 : BitVec 32) :
    (w &&& mask) &&& m0 = (w &&& m0) &&& mask := by
  rw [BitVec.and_assoc, BitVec.and_comm mask, ← BitVec.and_assoc]

private theorem roundtrip_mrs (rt : Reg) (reg : SysRegId) (w : BitVec 32)
    (hw : encodeSystem (.mrs rt reg) = some w) : decodeSystem w = some (.mrs rt reg) := by
  simp only [encodeSystem] at hw
  split at hw
  · cases hw
  rename_i hop0
  have hop0' : (reg.op0 != 2#2 && reg.op0 != 3#2) = false := Bool.eq_false_iff.mpr hop0
  cases hrt : encodeZrField rt with
  | none => simp [hrt] at hw
  | some rtBits =>
    simp only [hrt, Option.map_some, Option.some.injEq] at hw
    have m6 : w &&& 0xfff00000#32 = 0xd5300000#32 := by rw [← hw]; bv_bit_blast32
    have ne_mask : ∀ (mask c : BitVec 32),
        (0xd5300000#32 &&& mask) ≠ (c &&& 0xfff00000#32) → ((w &&& mask) == c) = false := by
      intro mask c hne
      apply ne_of_mask_ne (m0 := 0xfff00000#32) rfl (mask_comm_assoc w mask 0xfff00000#32)
      rw [m6]; exact hne
    have g1 : (w == 0xd69f03e0#32) = false := by
      apply beq_eq_false_iff_ne.mpr; intro h
      have := congrArg (· &&& 0xfff00000#32) h; rw [m6] at this; revert this; decide
    have g2 := ne_mask 0xffe0001f#32 0xd4000001#32 (by decide)
    have g3 := ne_mask 0xffe0001f#32 0xd4000002#32 (by decide)
    have g4 := ne_mask 0xffe0001f#32 0xd4000003#32 (by decide)
    have g5 := ne_mask 0xffe0001f#32 0xd4200000#32 (by decide)
    have g6 : ((w &&& 0xfff00000#32) == 0xd5300000#32) = true := beq_iff_eq.mpr m6
    have e1 : w.extractLsb' 5 15 = reg.toSys15 := by rw [← hw]; bv_bit_blast15
    have e2 : w.extractLsb' 0 5 = rtBits := by rw [← hw]; bv_bit_blast5
    simp only [decodeSystem, SystemISA.decode, g1, g2, g3, g4, g5, g6,
      Bool.false_eq_true, ↓reduceIte, e1, e2, roundtrip_sys15 reg hop0', roundtrip_zr rt rtBits hrt]

private theorem roundtrip_msrReg (reg : SysRegId) (rt : Reg) (w : BitVec 32)
    (hw : encodeSystem (.msrReg reg rt) = some w) : decodeSystem w = some (.msrReg reg rt) := by
  simp only [encodeSystem] at hw
  split at hw
  · cases hw
  rename_i hop0
  have hop0' : (reg.op0 != 2#2 && reg.op0 != 3#2) = false := Bool.eq_false_iff.mpr hop0
  cases hrt : encodeZrField rt with
  | none => simp [hrt] at hw
  | some rtBits =>
    simp only [hrt, Option.map_some, Option.some.injEq] at hw
    have m7 : w &&& 0xfff00000#32 = 0xd5100000#32 := by rw [← hw]; bv_bit_blast32
    have ne_mask : ∀ (mask c : BitVec 32),
        (0xd5100000#32 &&& mask) ≠ (c &&& 0xfff00000#32) → ((w &&& mask) == c) = false := by
      intro mask c hne
      apply ne_of_mask_ne (m0 := 0xfff00000#32) rfl (mask_comm_assoc w mask 0xfff00000#32)
      rw [m7]; exact hne
    have g1 : (w == 0xd69f03e0#32) = false := by
      apply beq_eq_false_iff_ne.mpr; intro h
      have := congrArg (· &&& 0xfff00000#32) h; rw [m7] at this; revert this; decide
    have g2 := ne_mask 0xffe0001f#32 0xd4000001#32 (by decide)
    have g3 := ne_mask 0xffe0001f#32 0xd4000002#32 (by decide)
    have g4 := ne_mask 0xffe0001f#32 0xd4000003#32 (by decide)
    have g5 := ne_mask 0xffe0001f#32 0xd4200000#32 (by decide)
    have g6 := ne_mask 0xfff00000#32 0xd5300000#32 (by decide)
    have g7 : ((w &&& 0xfff00000#32) == 0xd5100000#32) = true := beq_iff_eq.mpr m7
    have e1 : w.extractLsb' 5 15 = reg.toSys15 := by rw [← hw]; bv_bit_blast15
    have e2 : w.extractLsb' 0 5 = rtBits := by rw [← hw]; bv_bit_blast5
    simp only [decodeSystem, SystemISA.decode, g1, g2, g3, g4, g5, g6, g7,
      Bool.false_eq_true, ↓reduceIte, e1, e2, roundtrip_sys15 reg hop0', roundtrip_zr rt rtBits hrt]
private theorem roundtrip_svc (imm16 : BitVec 16) (w : BitVec 32)
    (hw : encodeSystem (.svc imm16) = some w) : decodeSystem w = some (.svc imm16) := by
  simp only [encodeSystem, Option.some.injEq] at hw
  have m : w &&& 0xffe0001f#32 = 0xd4000001#32 := by rw [← hw]; bv_bit_blast32
  have h1 : (w == 0xd69f03e0#32) = false := by
    apply beq_eq_false_iff_ne.mpr; intro h
    have := congrArg (· &&& 0xffe0001f#32) h; rw [m] at this; revert this; decide
  have h2 : ((w &&& 0xffe0001f#32) == 0xd4000001#32) = true := beq_iff_eq.mpr m
  have e : w.extractLsb' 5 16 = imm16 := by rw [← hw]; bv_bit_blast16
  simp only [decodeSystem, SystemISA.decode, h1, h2, Bool.false_eq_true, ↓reduceIte, e]

private theorem roundtrip_hvc (imm16 : BitVec 16) (w : BitVec 32)
    (hw : encodeSystem (.hvc imm16) = some w) : decodeSystem w = some (.hvc imm16) := by
  simp only [encodeSystem, Option.some.injEq] at hw
  have m : w &&& 0xffe0001f#32 = 0xd4000002#32 := by rw [← hw]; bv_bit_blast32
  have h1 : (w == 0xd69f03e0#32) = false := by
    apply beq_eq_false_iff_ne.mpr; intro h
    have := congrArg (· &&& 0xffe0001f#32) h; rw [m] at this; revert this; decide
  have g2 : ((w &&& 0xffe0001f#32) == 0xd4000001#32) = false := by rw [m]; decide
  have g3 : ((w &&& 0xffe0001f#32) == 0xd4000002#32) = true := beq_iff_eq.mpr m
  have e : w.extractLsb' 5 16 = imm16 := by rw [← hw]; bv_bit_blast16
  simp only [decodeSystem, SystemISA.decode, h1, g2, g3, Bool.false_eq_true, ↓reduceIte, e]

private theorem roundtrip_smc (imm16 : BitVec 16) (w : BitVec 32)
    (hw : encodeSystem (.smc imm16) = some w) : decodeSystem w = some (.smc imm16) := by
  simp only [encodeSystem, Option.some.injEq] at hw
  have m : w &&& 0xffe0001f#32 = 0xd4000003#32 := by rw [← hw]; bv_bit_blast32
  have h1 : (w == 0xd69f03e0#32) = false := by
    apply beq_eq_false_iff_ne.mpr; intro h
    have := congrArg (· &&& 0xffe0001f#32) h; rw [m] at this; revert this; decide
  have g2 : ((w &&& 0xffe0001f#32) == 0xd4000001#32) = false := by rw [m]; decide
  have g3 : ((w &&& 0xffe0001f#32) == 0xd4000002#32) = false := by rw [m]; decide
  have g4 : ((w &&& 0xffe0001f#32) == 0xd4000003#32) = true := beq_iff_eq.mpr m
  have e : w.extractLsb' 5 16 = imm16 := by rw [← hw]; bv_bit_blast16
  simp only [decodeSystem, SystemISA.decode, h1, g2, g3, g4, Bool.false_eq_true, ↓reduceIte, e]

private theorem roundtrip_brk (imm16 : BitVec 16) (w : BitVec 32)
    (hw : encodeSystem (.brk imm16) = some w) : decodeSystem w = some (.brk imm16) := by
  simp only [encodeSystem, Option.some.injEq] at hw
  have m : w &&& 0xffe0001f#32 = 0xd4200000#32 := by rw [← hw]; bv_bit_blast32
  have h1 : (w == 0xd69f03e0#32) = false := by
    apply beq_eq_false_iff_ne.mpr; intro h
    have := congrArg (· &&& 0xffe0001f#32) h; rw [m] at this; revert this; decide
  have g2 : ((w &&& 0xffe0001f#32) == 0xd4000001#32) = false := by rw [m]; decide
  have g3 : ((w &&& 0xffe0001f#32) == 0xd4000002#32) = false := by rw [m]; decide
  have g4 : ((w &&& 0xffe0001f#32) == 0xd4000003#32) = false := by rw [m]; decide
  have g5 : ((w &&& 0xffe0001f#32) == 0xd4200000#32) = true := beq_iff_eq.mpr m
  have e : w.extractLsb' 5 16 = imm16 := by rw [← hw]; bv_bit_blast16
  simp only [decodeSystem, SystemISA.decode, h1, g2, g3, g4, g5, Bool.false_eq_true, ↓reduceIte, e]
private theorem roundtrip_sys (kind : SysMaintKind) (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (rt : Reg) (w : BitVec 32)
    (hw : encodeSystem (.sys kind op1 crn crm op2 rt) = some w) :
    decodeSystem w = some (.sys kind op1 crn crm op2 rt) := by
  simp only [encodeSystem] at hw
  split at hw
  · cases hw
  rename_i hkind
  have hkind_eq : classifySysMaint op1 crn crm op2 = kind := by
    cases h : classifySysMaint op1 crn crm op2 <;> cases kind <;>
      first | rfl | exact False.elim (hkind (by rw [h]; rfl))
  cases hrt : encodeZrField rt with
  | none => simp [hrt] at hw
  | some rtBits =>
    simp only [hrt, Option.map_some, Option.some.injEq] at hw
    have m9 : w &&& 0xfff80000#32 = 0xd5080000#32 := by rw [← hw]; bv_bit_blast32
    have ne_mask : ∀ (mask target : BitVec 32),
        (0xd5080000#32 &&& mask) ≠ (target &&& 0xfff80000#32) →
        ((w &&& mask) == target) = false := by
      intro mask target hne
      apply ne_of_mask_ne (m0 := 0xfff80000#32) rfl (mask_comm_assoc w mask 0xfff80000#32)
      rw [m9]; exact hne
    have g1 : (w == 0xd69f03e0#32) = false := by
      apply beq_eq_false_iff_ne.mpr; intro h
      have := congrArg (· &&& 0xfff80000#32) h; rw [m9] at this; revert this; decide
    have g2 := ne_mask 0xffe0001f#32 0xd4000001#32 (by decide)
    have g3 := ne_mask 0xffe0001f#32 0xd4000002#32 (by decide)
    have g4 := ne_mask 0xffe0001f#32 0xd4000003#32 (by decide)
    have g5 := ne_mask 0xffe0001f#32 0xd4200000#32 (by decide)
    have g6 := ne_mask 0xfff00000#32 0xd5300000#32 (by decide)
    have g7 := ne_mask 0xfff00000#32 0xd5100000#32 (by decide)
    have g8 := ne_mask 0xfff8f01f#32 0xd500401f#32 (by decide)
    have g9 : ((w &&& 0xfff80000#32) == 0xd5080000#32) = true := beq_iff_eq.mpr m9
    have e1 : w.extractLsb' 16 3 = op1 := by rw [← hw]; bv_bit_blast3
    have e2 : w.extractLsb' 12 4 = crn := by rw [← hw]; bv_bit_blast4
    have e3 : w.extractLsb' 8 4 = crm := by rw [← hw]; bv_bit_blast4
    have e4 : w.extractLsb' 5 3 = op2 := by rw [← hw]; bv_bit_blast3
    have e5 : w.extractLsb' 0 5 = rtBits := by rw [← hw]; bv_bit_blast5
    simp only [decodeSystem, SystemISA.decode, g1, g2, g3, g4, g5, g6, g7, g8, g9,
      Bool.false_eq_true, ↓reduceIte, e1, e2, e3, e4, e5, hkind_eq, roundtrip_zr rt rtBits hrt]

/-- Symbolic `decodeSystem` / `encodeSystem` round-trip across all privileged `SystemInstr`
    constructors (`mrs`, `msrReg`, `msrImm`, `eret`, `svc`, `hvc`, `smc`, `brk`, `sys`, `hint`,
    `barrier`). -/
theorem decodeSystem_of_encodeSystem_privileged :
    (∀ rt reg w, encodeSystem (.mrs rt reg) = some w → decodeSystem w = some (.mrs rt reg)) ∧
    (∀ reg rt w, encodeSystem (.msrReg reg rt) = some w → decodeSystem w = some (.msrReg reg rt)) ∧
    (∀ imm4 f w, encodeSystem (.msrImm f imm4) = some w → decodeSystem w = some (.msrImm f imm4)) ∧
    (∀ w, encodeSystem .eret = some w → decodeSystem w = some .eret) ∧
    (∀ imm16 w, encodeSystem (.svc imm16) = some w → decodeSystem w = some (.svc imm16)) ∧
    (∀ imm16 w, encodeSystem (.hvc imm16) = some w → decodeSystem w = some (.hvc imm16)) ∧
    (∀ imm16 w, encodeSystem (.smc imm16) = some w → decodeSystem w = some (.smc imm16)) ∧
    (∀ imm16 w, encodeSystem (.brk imm16) = some w → decodeSystem w = some (.brk imm16)) ∧
    (∀ kind op1 crn crm op2 rt w,
      encodeSystem (.sys kind op1 crn crm op2 rt) = some w →
      decodeSystem w = some (.sys kind op1 crn crm op2 rt)) ∧
    (∀ op w, encodeSystem (.hint op) = some w → decodeSystem w = some (.hint op)) ∧
    (∀ op crm w, encodeSystem (.barrier op crm) = some w → decodeSystem w = some (.barrier op crm)) := by
  refine ⟨roundtrip_mrs, roundtrip_msrReg, ?_, ?_, roundtrip_svc, roundtrip_hvc, roundtrip_smc,
    roundtrip_brk, roundtrip_sys, ?_, ?_⟩
  · intro imm4 f w hw
    cases f <;> simp only [encodeSystem, Option.some.injEq] at hw <;> subst hw <;> revert imm4 <;> decide +kernel
  · intro w hw
    simp only [encodeSystem, Option.some.injEq] at hw; subst hw; decide +kernel
  · intro op w hw
    cases op with
    | other imm7 =>
      simp only [encodeSystem] at hw
      split at hw
      · cases hw
      rename_i hgt5
      simp only [Option.some.injEq] at hw
      subst hw
      revert imm7 hgt5
      decide +kernel
    | _ =>
      simp only [encodeSystem, Option.some.injEq] at hw; subst hw; decide +kernel
  · intro op crm w hw
    cases op <;> simp only [encodeSystem, Option.some.injEq] at hw <;> subst hw <;> revert crm <;> decide +kernel

/-- Negative decode/mode tests: `UDF #0` (`0x00000000`), `UDF #1` (`0x00000001`), reserved
    `MSR (immediate)` (`op1 = 010, op2 = 000`), reserved barrier (`op2 = 000`), non-`Rn=31` `ERET`
    variant, and illegal `SPSR.M[4:0]` encodings (`AArch32`, `M[1] = 1`, `EL0h`) all fail closed. -/
theorem negative_decode_and_mode_rejection :
    decodeSystem 0x00000000#32 = none ∧
    decodeSystem 0x00000001#32 = none ∧
    decodeSystem 0xd502401f#32 = none ∧
    decodeSystem 0xd503301f#32 = none ∧
    decodeSystem 0xd69f0000#32 = none ∧
    ExceptionMode.decodeM5 0b10000#5 = none ∧
    ExceptionMode.decodeM5 0b00010#5 = none ∧
    ExceptionMode.decodeM5 0b00001#5 = none ∧
    illegalExceptionReturn .EL1 0x00000009#64 = none := by
  decide +kernel

-- Negative `#guard_msgs` regression checks confirming invalid encodings, privilege violations,
-- and masked IRQs are rejected by the kernel evaluator.

/-- error: Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
example : (decodeSystem 0x00000001#32).isSome = true := by
  decide

/-- error: Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
example : (decodeSystem 0xd502401f#32).isSome = true := by
  decide

/-- error: Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
example : (encodeSystem (.mrs .sp SysRegId.VBAR_EL1)).isSome = true := by
  decide

/-- error: Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
example : (encodeSystem (.sys .tlbi 0#3 7#4 8#4 0#3 .xzr)).isSome = true := by
  decide

/-- error: Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
example :
    let cpu0 : SystemCpuState := { el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    (execSystemInst SystemBus.flatMem (.mrs (.gpr 0#5) SysRegId.VBAR_EL1) cpu0 Mem.empty).1.el = .EL0 := by
  decide

/-! ## 2. Privileged Execution & Exception Architecture Tests -/

/-- Write a sequence of 32-bit little-endian instruction words into `Mem Unit` with `Perm.rx`. -/
def loadWordsRx (m : Mem Unit) (base : BitVec 64) : List (BitVec 32) → Mem Unit
  | [] => m
  | w :: rest =>
    let b0 := w.extractLsb' 0 8
    let b1 := w.extractLsb' 8 8
    let b2 := w.extractLsb' 16 8
    let b3 := w.extractLsb' 24 8
    let m1 : Mem Unit :=
      ⟨fun a =>
        if a == base + 0#64 then some (some (Perm.rx, ()), b0)
        else if a == base + 1#64 then some (some (Perm.rx, ()), b1)
        else if a == base + 2#64 then some (some (Perm.rx, ()), b2)
        else if a == base + 3#64 then some (some (Perm.rx, ()), b3)
        else m.cells a⟩
    loadWordsRx m1 (base + 4#64) rest

/-- Equivalence between the inductive `SystemStep` relation and executable `stepSystem?`. -/
theorem systemStep_iff_stepSystem? {Hw : Type} (bus : SystemBus Hw)
    (st st' : SystemCpuState × Hw) :
    SystemStep bus st st' ↔ stepSystem? bus st = some st' := by
  rcases st with ⟨cpu, hw⟩
  constructor
  · intro h
    cases h with
    | el3_unmodeled h_run h_el3 =>
      simp [stepSystem?, h_run, h_el3]
    | irq h_run h_not_el3 h_irq =>
      simp [stepSystem?, h_run, h_not_el3, h_irq]
    | pc_align h_run h_not_el3 h_no_irq h_mis =>
      simp [stepSystem?, h_run, h_not_el3, h_no_irq, h_mis]
    | fetch_fault h_run h_not_el3 h_no_irq h_al h_fetch =>
      simp [stepSystem?, h_run, h_not_el3, h_no_irq, h_al, h_fetch]
    | illegal_state h_run h_not_el3 h_no_irq h_al h_fetch h_il =>
      simp [stepSystem?, h_run, h_not_el3, h_no_irq, h_al, h_fetch, h_il]
    | undef h_run h_not_el3 h_no_irq h_no_il h_al h_fetch h_dec =>
      simp [stepSystem?, h_run, h_not_el3, h_no_irq, h_no_il, h_al, h_fetch, h_dec]
    | exec h_run h_not_el3 h_no_irq h_no_il h_al h_fetch h_dec =>
      simp [stepSystem?, h_run, h_not_el3, h_no_irq, h_no_il, h_al, h_fetch, h_dec]
  · intro h
    unfold stepSystem? at h
    by_cases hrun : cpu.status = .Running
    · simp only [ne_eq, hrun, not_true_eq_false, ↓reduceIte] at h
      by_cases hel3 : cpu.el = .EL3
      · simp only [hel3, ↓reduceIte] at h
        injection h with hEq
        rw [← hEq]
        exact SystemStep.el3_unmodeled hrun hel3
      · simp only [hel3, ↓reduceIte] at h
        by_cases hirq : irqPreempts bus cpu hw = true
        · simp only [hirq, ↓reduceIte] at h
          injection h with hEq
          rw [← hEq]
          exact SystemStep.irq hrun hel3 hirq
        · have hnoirq : irqPreempts bus cpu hw = false :=
            Bool.eq_false_iff.mpr hirq
          simp only [hnoirq, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hmis : ((cpu.pc &&& 3#64) != 0#64) = true
          · simp only [hmis, ↓reduceIte] at h
            injection h with hEq
            rw [← hEq]
            exact SystemStep.pc_align hrun hel3 hnoirq hmis
          · have hal : ((cpu.pc &&& 3#64) != 0#64) = false :=
              Bool.eq_false_iff.mpr hmis
            simp only [hal, Bool.false_eq_true, ↓reduceIte] at h
            cases hfetch : bus.fetch cpu.pc cpu.el hw with
            | fault info =>
              rcases info with ⟨iss, far⟩
              simp only [hfetch] at h
              injection h with hEq
              rw [← hEq]
              exact SystemStep.fetch_fault hrun hel3 hnoirq hal hfetch
            | ok word =>
              simp only [hfetch] at h
              by_cases hil : cpu.il = true
              · simp only [hil, ↓reduceIte] at h
                injection h with hEq
                rw [← hEq]
                exact SystemStep.illegal_state hrun hel3 hnoirq hal hfetch hil
              · have hnoil : cpu.il = false := Bool.eq_false_iff.mpr hil
                simp only [hnoil, Bool.false_eq_true, ↓reduceIte] at h
                cases hdec : SystemISA.decode word with
                | none =>
                  simp only [hdec] at h
                  injection h with hEq
                  rw [← hEq]
                  exact SystemStep.undef hrun hel3 hnoirq hnoil hal hfetch hdec
                | some inst =>
                  simp only [hdec] at h
                  injection h with hEq
                  rw [← hEq]
                  exact SystemStep.exec hrun hel3 hnoirq hnoil hal hfetch hdec
    · simp [hrun] at h

/-- Lift `runSystemSteps` into `SystemSteps`. -/
theorem systemSteps_of_stepSystem?_chain {Hw : Type} (bus : SystemBus Hw) :
    ∀ {n : Nat} {st st' : SystemCpuState × Hw},
      runSystemSteps bus n st = st' →
      SystemSteps bus st st'
  | 0, _, _, h => by subst h; exact .refl _
  | k + 1, st, st', h => by
    unfold runSystemSteps at h
    cases hs : stepSystem? bus st with
    | none =>
      simp only [hs] at h
      subst h
      exact .refl _
    | some mid =>
      simp only [hs] at h
      exact .step ((systemStep_iff_stepSystem? bus st mid).mpr hs)
        (systemSteps_of_stepSystem?_chain bus h)

/-! ### 2A. `EL2 -> EL1h` `ERET` Drop & Illegal-`ERET` Traps -/

/-- `EL2h` executing `ERET` (`0xd69f03e0`) drops to `EL1h` (`SPSR_EL2.M = 0b00101`), restoring
    `PC := ELR_EL2`, `DAIF`, `NZCV`, `DIT`, switching `activeSP` from `spEl2` to `spEl1`, and
    clearing `exclLocal`. -/
def el2BootMem : Mem Unit :=
  loadWordsRx Mem.empty 0x00001000#64 [0xd69f03e0#32]

def el2BootCpu : SystemCpuState :=
  { pc        := 0x00001000#64
    el        := .EL2
    spsel     := true
    daif      := DaifFlags.allMasked
    exclLocal := true
    spEl0     := 0x00007000#64
    spEl1     := 0x40010000#64
    spEl2     := 0x80020000#64
    elrEl2    := 0x40000000#64
    spsrEl2   := (0b1010#64 <<< 28) ||| (1#64 <<< 24) ||| (0b1100#64 <<< 6) ||| 0b00101#64 }

theorem el2_to_el1h_eret_drop :
    ∃ cpu',
      SystemStep SystemBus.flatMem (el2BootCpu, el2BootMem) (cpu', el2BootMem) ∧
      cpu'.el = .EL1 ∧
      cpu'.spsel = true ∧
      cpu'.activeSP = 0x40010000#64 ∧
      cpu'.pc = 0x40000000#64 ∧
      cpu'.daif = { d := true, a := true, i := false, f := false } ∧
      cpu'.pstate = { n := true, z := false, c := true, v := false } ∧
      cpu'.dit = true ∧
      cpu'.exclLocal = false := by
  refine ⟨(runSystemSteps SystemBus.flatMem 1 (el2BootCpu, el2BootMem)).1, ?_, by decide +kernel⟩
  exact (systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl

/-- Negative `ERET` and `PSTATE.IL` two-phase illegal-return tests (`AArch64_ExceptionReturn`,
    `SetPSTATEFromPSR`, and `AArch64_CheckIllegalState`):
    1. `ERET` at `EL0t` traps immediately to `EL1h` at `VBAR_EL1 + 0x400` with `EC = 0x00`;
    2. `ERET` at `EL1h` (`pc = 0x1000`) with forged `SPSR_EL1` targeting `EL2h` (`M = 0b01001`,
       `ELR_EL1 = 0x2000`) sets `PSTATE.IL = true`, keeps `EL1h`, reinstates `NZCV`/`DAIF`/`DIT`,
       and branches to `0x2000` on step 1; step 2 traps via `AArch64_CheckIllegalState` after the
       aligned, non-faulting fetch (before decode) to `VBAR_EL1 + 0x200` with `EC = 0x0e`, `ELR_EL1 = 0x2000`,
       `SPSR_EL1[20] = 1`, and `cpu.il = false`;
    3. `ERET` at `EL1h` (`pc = 0x1000`) with a legal `EL0t` mode (`M = 0b00000`) and `SPSR_EL1[20] = 1`
       (`IL = 1`, `ELR_EL1 = 0x3000`) drops to `EL0t` at `0x3000` with `il = true` on step 1, and
       step 2 traps to `VBAR_EL1 + 0x400` with `EC = 0x0e`, `ELR_EL1 = 0x3000`, `SPSR_EL1[20] = 1`,
       and `cpu.il = false` without executing the instruction at `0x3000`. -/
theorem negative_eret_and_pstate_il_traps :
    let m0 := loadWordsRx Mem.empty 0x1000#64 [0xd69f03e0#32]
    let m1 := loadWordsRx m0 0x2000#64 [0x91000400#32]
    let m  := loadWordsRx m1 0x3000#64 [0x91000400#32]
    let cpuEl0 : SystemCpuState :=
      { pc := 0x1000#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let (cpuEl0', _) := execSystemInst SystemBus.flatMem .eret cpuEl0 m
    let cpuEl1Bad : SystemCpuState :=
      { pc := 0x1000#64, el := .EL1, spsel := true, vbarEl1 := 0x80000000#64,
        elrEl1 := 0x2000#64,
        spsrEl1 := (0b1010#64 <<< 28) ||| (1#64 <<< 24) ||| (0b0101#64 <<< 6) ||| 0b01001#64 }
    let stBad1 := runSystemSteps SystemBus.flatMem 1 (cpuEl1Bad, m)
    let stBad2 := runSystemSteps SystemBus.flatMem 2 (cpuEl1Bad, m)
    let cpuEl1LegalIl1 : SystemCpuState :=
      { pc := 0x1000#64, el := .EL1, spsel := true, vbarEl1 := 0x80000000#64,
        elrEl1 := 0x3000#64, spsrEl1 := (1#64 <<< 20) ||| 0b00000#64 }
    let stIl1 := runSystemSteps SystemBus.flatMem 1 (cpuEl1LegalIl1, m)
    let stIl2 := runSystemSteps SystemBus.flatMem 2 (cpuEl1LegalIl1, m)
    SystemSteps SystemBus.flatMem (cpuEl1Bad, m) stBad2 ∧
    SystemSteps SystemBus.flatMem (cpuEl1LegalIl1, m) stIl2 ∧
    -- 1. EL0 ERET -> UNDEFINED (EC = 0x00)
    cpuEl0'.el = .EL1 ∧ cpuEl0'.spsel = true ∧ cpuEl0'.pc = 0x80000400#64 ∧
    cpuEl0'.esrEl1.extractLsb' 26 6 = ExceptionClass.uncategorized ∧
    -- 2. Illegal target ERET -> step 1 sets IL=1 at ELR=0x2000; step 2 takes EC=0x0e with SPSR.IL=1
    stBad1.1.el = .EL1 ∧ stBad1.1.spsel = true ∧ stBad1.1.il = true ∧ stBad1.1.pc = 0x2000#64 ∧
    stBad1.1.pstate = { n := true, z := false, c := true, v := false } ∧
    stBad1.1.daif = { d := false, a := true, i := false, f := true } ∧ stBad1.1.dit = true ∧
    stBad2.1.el = .EL1 ∧ stBad2.1.il = false ∧ stBad2.1.pc = 0x80000200#64 ∧
    stBad2.1.elrEl1 = 0x2000#64 ∧ stBad2.1.spsrEl1.getLsbD 20 = true ∧
    stBad2.1.esrEl1.extractLsb' 26 6 = ExceptionClass.illegalState ∧
    stBad2.1.readReg64 (.gpr 0#5) = 0#64 ∧
    -- 3. Legal SPSR with IL=1 -> step 1 enters EL0t with IL=1; step 2 traps to +0x400 with EC=0x0e
    stIl1.1.el = .EL0 ∧ stIl1.1.spsel = false ∧ stIl1.1.il = true ∧ stIl1.1.pc = 0x3000#64 ∧
    stIl2.1.el = .EL1 ∧ stIl2.1.spsel = true ∧ stIl2.1.il = false ∧ stIl2.1.pc = 0x80000400#64 ∧
    stIl2.1.elrEl1 = 0x3000#64 ∧ stIl2.1.spsrEl1.getLsbD 20 = true ∧
    stIl2.1.spsrEl1.truncate 5 = 0b00000#5 ∧
    stIl2.1.esrEl1.extractLsb' 26 6 = ExceptionClass.illegalState ∧
    stIl2.1.readReg64 (.gpr 0#5) = 0#64 := by
  refine ⟨systemSteps_of_stepSystem?_chain SystemBus.flatMem rfl,
          systemSteps_of_stepSystem?_chain SystemBus.flatMem rfl,
          by decide +kernel⟩

/-- Synchronous exception priority with `PSTATE.IL = 1`: a misaligned `PC` takes the PC alignment
    fault (`EC = 0x22`, `FAR_EL1 = pc`) and an unmapped `PC` takes the Instruction Abort
    (`EC = 0x21`, `FAR_EL1 = pc`) rather than the Illegal Execution state trap (`EC = 0x0e`), since
    both outrank `AArch64_CheckIllegalState`; an aligned mapped `PC` still takes `EC = 0x0e`. -/
theorem pstate_il_lower_priority_than_pc_align_and_iabort :
    let m := loadWordsRx Mem.empty 0x2000#64 [0x91000400#32]
    let base : SystemCpuState :=
      { pc := 0x2000#64, el := .EL1, spsel := true, il := true, vbarEl1 := 0x80000000#64 }
    let cpuMis : SystemCpuState := { base with pc := 0x2002#64 }
    let cpuUnmapped : SystemCpuState := { base with pc := 0xbad00000#64 }
    let stMis := runSystemSteps SystemBus.flatMem 1 (cpuMis, m)
    let stAbort := runSystemSteps SystemBus.flatMem 1 (cpuUnmapped, m)
    let stIl := runSystemSteps SystemBus.flatMem 1 (base, m)
    SystemStep SystemBus.flatMem (cpuMis, m) stMis ∧
    SystemStep SystemBus.flatMem (cpuUnmapped, m) stAbort ∧
    SystemStep SystemBus.flatMem (base, m) stIl ∧
    stMis.1.esrEl1.extractLsb' 26 6 = ExceptionClass.pcAlignment ∧
    stMis.1.farEl1 = 0x2002#64 ∧ stMis.1.spsrEl1.getLsbD 20 = true ∧
    stAbort.1.esrEl1.extractLsb' 26 6 = ExceptionClass.iabortSameEL ∧
    stAbort.1.farEl1 = 0xbad00000#64 ∧ stAbort.1.spsrEl1.getLsbD 20 = true ∧
    stIl.1.esrEl1.extractLsb' 26 6 = ExceptionClass.illegalState ∧
    stIl.1.elrEl1 = 0x2000#64 ∧ stIl.1.readReg64 (.gpr 0#5) = 0#64 := by
  refine ⟨(systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          (systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          (systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          by decide +kernel⟩

/-! ### 2B. `VBAR_EL1 + 0x400` `SVC #0` Entry + `EL1h` Handler + `ERET` Return to `EL0t` -/

/-- Memory image with `EL0t` user code at `0x1000` (`SVC #0`; `ADD X0, X0, #1`) and `EL1h`
    synchronous lower-EL vector at `0x8000_0400` (`ADD X0, X0, #42`; `ERET`). -/
def svcRoundTripMem : Mem Unit :=
  let m0 := loadWordsRx Mem.empty 0x00001000#64 [0xd4000001#32, 0x91000400#32]
  loadWordsRx m0 0x80000400#64 [0x9100a800#32, 0xd69f03e0#32]

def svcInitCpu : SystemCpuState :=
  { regs    := RegFile.empty.write 0#5 100#64
    pc      := 0x00001000#64
    pstate  := { n := false, z := true, c := true, v := false }
    el      := .EL0
    spsel   := false
    daif    := { d := false, a := false, i := false, f := false }
    spEl0   := 0x00007fff0000#64
    spEl1   := 0xffff00001000#64
    vbarEl1 := 0x80000000#64 }

/-- Step 1 (`SVC #0`): enters `EL1h` at `VBAR_EL1 + 0x400`, `ELR_EL1 = 0x1004`, `SPSR_EL1` saving
    `EL0t` + `NZCV`, `ESR_EL1.EC = 0x15` (`IL = 1`, `ISS = 0`), `DAIF = 0b1111`, `activeSP = spEl1`.
    Steps 2–4 (`ADD X0, X0, #42` -> `ERET` -> user `ADD X0, X0, #1`): returns to `EL0t` at
    `0x1008` with `X0 = 143`, `activeSP = spEl0`, and restored `DAIF` and `NZCV`. -/
theorem svc0_entry_and_eret_return_to_el0t :
    let stEntry := runSystemSteps SystemBus.flatMem 1 (svcInitCpu, svcRoundTripMem)
    let stFinal := runSystemSteps SystemBus.flatMem 4 (svcInitCpu, svcRoundTripMem)
    SystemStep SystemBus.flatMem (svcInitCpu, svcRoundTripMem) stEntry ∧
    SystemSteps SystemBus.flatMem (svcInitCpu, svcRoundTripMem) stFinal ∧
    stEntry.1.el = .EL1 ∧
    stEntry.1.spsel = true ∧
    stEntry.1.activeSP = 0xffff00001000#64 ∧
    stEntry.1.pc = 0x80000400#64 ∧
    stEntry.1.elrEl1 = 0x00001004#64 ∧
    stEntry.1.esrEl1.extractLsb' 26 6 = 0x15#6 ∧
    stEntry.1.esrEl1.getLsbD 25 = true ∧
    stEntry.1.esrEl1.truncate 25 = 0#25 ∧
    stEntry.1.spsrEl1 = ((0b0110#64 <<< 28) ||| 0b00000#64) ∧
    stEntry.1.daif = DaifFlags.allMasked ∧
    stFinal.1.el = .EL0 ∧
    stFinal.1.spsel = false ∧
    stFinal.1.activeSP = 0x00007fff0000#64 ∧
    stFinal.1.pc = 0x00001008#64 ∧
    stFinal.1.readReg64 (.gpr 0#5) = 143#64 ∧
    stFinal.1.daif = DaifFlags.unmasked ∧
    stFinal.1.pstate = { n := false, z := true, c := true, v := false } := by
  refine ⟨(systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          systemSteps_of_stepSystem?_chain SystemBus.flatMem rfl,
          by decide +kernel⟩

/-! ### 2C. `VBAR_EL1 + 0x480` Asynchronous `IRQ` Preemption (`DAIF.I = 0` vs `DAIF.I = 1`) -/

/-- Simple SoC test state pairing flat `Mem Unit` with an external `irqLine : Bool`. -/
structure IrqTestHw where
  mem     : Mem Unit
  irqLine : Bool

def irqTestBus : SystemBus IrqTestHw where
  fetch pc el hw := SystemBus.flatMem.fetch pc el hw.mem
  load addr sz el hw :=
    match SystemBus.flatMem.load addr sz el hw.mem with
    | .ok (v, m') => .ok (v, { hw with mem := m' })
    | .fault f => .fault f
  store addr sz val el hw :=
    match SystemBus.flatMem.store addr sz val el hw.mem with
    | .ok m' => .ok { hw with mem := m' }
    | .fault f => .fault f
  pendingIrq hw := hw.irqLine

/-- When `irqLine = true` and `DAIF.I = 0` (`EL0t` at `0x2000`), `SystemStep` preempts before
    executing `ADD X0, X0, #1`, jumping to `VBAR_EL1 + 0x480` with `ELR_EL1 = 0x2000` and
    `DAIF = 0b1111` (and from `EL1h` with `DAIF.I = 0` jumps to `VBAR_EL1 + 0x280`); when
    `DAIF.I = 1` (masked at `EL1h`), `SystemStep` executes `ADD X0, X0, #1` normally. -/
theorem async_irq_preemption_vs_masked :
    let m := loadWordsRx Mem.empty 0x2000#64 [0x91000400#32]
    let hw : IrqTestHw := { mem := m, irqLine := true }
    let cpuEl0Unmasked : SystemCpuState :=
      { pc := 0x2000#64, el := .EL0, spsel := false, daif := { i := false },
        vbarEl1 := 0x80000000#64, esrEl1 := 0xfeed#64 }
    let cpuEl1Masked : SystemCpuState :=
      { pc := 0x2000#64, el := .EL1, spsel := true, daif := { i := true },
        vbarEl1 := 0x80000000#64 }
    let cpuEl1Unmasked : SystemCpuState :=
      { pc := 0x2000#64, el := .EL1, spsel := true, daif := { i := false },
        vbarEl1 := 0x80000000#64 }
    let cpuEl2Unmasked : SystemCpuState :=
      { pc := 0x2000#64, el := .EL2, spsel := true, daif := { i := false },
        vbarEl1 := 0x80000000#64 }
    let stEl0 := runSystemSteps irqTestBus 1 (cpuEl0Unmasked, hw)
    let stMasked := runSystemSteps irqTestBus 1 (cpuEl1Masked, hw)
    let stEl1Irq := runSystemSteps irqTestBus 1 (cpuEl1Unmasked, hw)
    let stEl2ImplicitMask := runSystemSteps irqTestBus 1 (cpuEl2Unmasked, hw)
    SystemStep irqTestBus (cpuEl0Unmasked, hw) stEl0 ∧
    SystemStep irqTestBus (cpuEl1Masked, hw) stMasked ∧
    SystemStep irqTestBus (cpuEl1Unmasked, hw) stEl1Irq ∧
    SystemStep irqTestBus (cpuEl2Unmasked, hw) stEl2ImplicitMask ∧
    stEl0.1.el = .EL1 ∧ stEl0.1.spsel = true ∧ stEl0.1.pc = 0x80000480#64 ∧
    stEl0.1.elrEl1 = 0x2000#64 ∧ stEl0.1.daif = DaifFlags.allMasked ∧
    stEl0.1.readReg64 (.gpr 0#5) = 0#64 ∧ stEl0.1.esrEl1 = 0xfeed#64 ∧
    stMasked.1.el = .EL1 ∧ stMasked.1.pc = 0x2004#64 ∧
    stMasked.1.readReg64 (.gpr 0#5) = 1#64 ∧
    stEl1Irq.1.pc = 0x80000280#64 ∧ stEl1Irq.1.elrEl1 = 0x2000#64 ∧
    stEl2ImplicitMask.1.el = .EL2 ∧ stEl2ImplicitMask.1.pc = 0x2004#64 ∧
    stEl2ImplicitMask.1.readReg64 (.gpr 0#5) = 1#64 := by
  refine ⟨(systemStep_iff_stepSystem? irqTestBus _ _).mpr rfl,
          (systemStep_iff_stepSystem? irqTestBus _ _).mpr rfl,
          (systemStep_iff_stepSystem? irqTestBus _ _).mpr rfl,
          (systemStep_iff_stepSystem? irqTestBus _ _).mpr rfl,
          by decide +kernel⟩

/-! ### 2D. Fixed Privilege / `SP_EL0` `UNDEFINED` (`EC = 0x00`), Configurable `EC = 0x18`, & `CPACR_EL1.FPEN` (`EC = 0x07`) -/

/-- `MRS X0, VBAR_EL1` (`0xd538c000`) at `EL0t` raises `UNDEFINED` (`EC = 0x00`, `VBAR_EL1 + 0x400`)
    with `ELR_EL1 = pc` and `X0` untouched (no leak of `VBAR_EL1`), whereas at `EL1h` it writes
    `VBAR_EL1` into `X0`. -/
theorem el0t_mrs_vbar_el1_undef_trap :
    let m := loadWordsRx Mem.empty 0x3000#64 [0xd538c000#32]
    let cpuEl0 : SystemCpuState :=
      { regs := RegFile.empty.write 0#5 0x77#64,
        pc := 0x3000#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let cpuEl1 : SystemCpuState :=
      { pc := 0x3000#64, el := .EL1, spsel := true, vbarEl1 := 0x80000000#64 }
    let st0 := runSystemSteps SystemBus.flatMem 1 (cpuEl0, m)
    let st1 := runSystemSteps SystemBus.flatMem 1 (cpuEl1, m)
    SystemStep SystemBus.flatMem (cpuEl0, m) st0 ∧
    SystemStep SystemBus.flatMem (cpuEl1, m) st1 ∧
    st0.1.el = .EL1 ∧ st0.1.spsel = true ∧ st0.1.pc = 0x80000400#64 ∧
    st0.1.elrEl1 = 0x3000#64 ∧ st0.1.esrEl1.extractLsb' 26 6 = ExceptionClass.uncategorized ∧
    st0.1.readReg64 (.gpr 0#5) = 0x77#64 ∧
    st1.1.el = .EL1 ∧ st1.1.pc = 0x3004#64 ∧
    st1.1.readReg64 (.gpr 0#5) = 0x80000000#64 := by
  refine ⟨(systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          (systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          by decide +kernel⟩

/-- Distinguishing `EC = 0x18` configurable system-access traps from `EC = 0x00` `UNDEFINED`, plus
    `SP_EL0` access at `EL1t` (`SPSel = 0`):
    1. `MRS X0, DAIF` (`0xd53b4220`) and `MSR DAIFSet, #0xf` (`0xd5034fdf`) at `EL0t` trap with
       `EC = 0x18` (`SCTLR_EL1.UMA = 0`);
    2. Bus returning `.trapSys18` on `MRS X0, CTR_EL0` (`0xd53b0020`, `SCTLR_EL1.UCT = 0`) traps
       with `EC = 0x18`, while an unallocated register returning `.undef` on `SystemBus.flatMem`
       raises `EC = 0x00`;
    3. `MRS X0, SP_EL0` (`0xd5384100`) and `MSR SP_EL0, X0` (`0xd5184100`) at `EL1t` (`spsel = false`)
       raise `EC = 0x00` (`VBAR_EL1 + 0x000`), whereas at `EL1h` (`spsel = true`) they succeed. -/
theorem configurable_ec18_vs_undef_ec00_and_sp_el0_el1t :
    let trapCtrBus : SystemBus (Mem Unit) :=
      { SystemBus.flatMem with
        readSysReg := fun reg _el m =>
          if reg == SysRegId.CTR_EL0 then .trapSys18 else SystemBus.flatMem.readSysReg reg .EL0 m }
    let cpuEl0 : SystemCpuState :=
      { pc := 0x3100#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let cpuEl1t : SystemCpuState :=
      { regs := RegFile.empty.write 0#5 0x9000#64,
        pc := 0x3100#64, el := .EL1, spsel := false, spEl0 := 0x7000#64, vbarEl1 := 0x80000000#64 }
    let cpuEl1h : SystemCpuState :=
      { cpuEl1t with spsel := true }
    let (daifReadTrap, _) := execSystemInst SystemBus.flatMem (.mrs (.gpr 0#5) SysRegId.DAIF) cpuEl0 Mem.empty
    let (daifSetTrap, _) := execSystemInst SystemBus.flatMem (.msrImm .DAIFSet 0xf#4) cpuEl0 Mem.empty
    let (uctTrap, _) := execSystemInst trapCtrBus (.mrs (.gpr 0#5) SysRegId.CTR_EL0) cpuEl0 Mem.empty
    let (unallocUndef, _) := execSystemInst SystemBus.flatMem (.mrs (.gpr 0#5) SysRegId.CTR_EL0) cpuEl0 Mem.empty
    let (roWriteUndef, _) := execSystemInst SystemBus.flatMem (.msrReg SysRegId.CurrentEL (.gpr 0#5)) cpuEl1h Mem.empty
    let (spEl0ReadEl1t, _) := execSystemInst SystemBus.flatMem (.mrs (.gpr 0#5) SysRegId.SP_EL0) cpuEl1t Mem.empty
    let (spEl0WriteEl1t, _) := execSystemInst SystemBus.flatMem (.msrReg SysRegId.SP_EL0 (.gpr 0#5)) cpuEl1t Mem.empty
    let (spEl0ReadEl1h, _) := execSystemInst SystemBus.flatMem (.mrs (.gpr 0#5) SysRegId.SP_EL0) cpuEl1h Mem.empty
    daifReadTrap.esrEl1.extractLsb' 26 6 = 0x18#6 ∧
    daifSetTrap.esrEl1.extractLsb' 26 6 = 0x18#6 ∧
    uctTrap.esrEl1.extractLsb' 26 6 = 0x18#6 ∧
    unallocUndef.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    roWriteUndef.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    spEl0ReadEl1t.pc = 0x80000000#64 ∧
    spEl0ReadEl1t.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    spEl0WriteEl1t.pc = 0x80000000#64 ∧
    spEl0WriteEl1t.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    spEl0WriteEl1t.spEl0 = 0x7000#64 ∧
    spEl0ReadEl1h.pc = 0x3104#64 ∧
    spEl0ReadEl1h.readReg64 (.gpr 0#5) = 0x7000#64 := by
  decide +kernel

/-- `FMOV D0, #1.0` (`0x1e6e1000`) traps at `EL0t` with `EC = 0x07` (`ISS = 0x1e00000`) when
    `CPACR_EL1.FPEN = 0b01` (`0x00100000`), succeeds at `EL1h` under `FPEN = 0b01`, and succeeds at
    `EL0t` under `FPEN = 0b11` (`0x00300000`). -/
theorem cpacr_fpen_trap_conformance :
    let m := loadWordsRx Mem.empty 0x4000#64 [0x1e6e1000#32]
    let cpuEl0Trap : SystemCpuState :=
      { pc := 0x4000#64, el := .EL0, cpacrEl1 := 0x00100000#64, vbarEl1 := 0x80000000#64 }
    let cpuEl1Ok : SystemCpuState :=
      { pc := 0x4000#64, el := .EL1, spsel := true, cpacrEl1 := 0x00100000#64, vbarEl1 := 0x80000000#64 }
    let cpuEl0Ok : SystemCpuState :=
      { pc := 0x4000#64, el := .EL0, cpacrEl1 := 0x00300000#64, vbarEl1 := 0x80000000#64 }
    let stTrap := runSystemSteps SystemBus.flatMem 1 (cpuEl0Trap, m)
    let stEl1 := runSystemSteps SystemBus.flatMem 1 (cpuEl1Ok, m)
    let stEl0 := runSystemSteps SystemBus.flatMem 1 (cpuEl0Ok, m)
    stTrap.1.el = .EL1 ∧ stTrap.1.pc = 0x80000400#64 ∧
    stTrap.1.esrEl1.extractLsb' 26 6 = 0x07#6 ∧
    stTrap.1.esrEl1.truncate 25 = 0x1e00000#25 ∧
    stTrap.1.readVReg128 0#5 = 0#128 ∧
    stEl1.1.pc = 0x4004#64 ∧ stEl1.1.readVReg128 0#5 = 0x3ff0000000000000#128 ∧
    stEl0.1.pc = 0x4004#64 ∧ stEl0.1.readVReg128 0#5 = 0x3ff0000000000000#128 := by
  decide +kernel

/-- SVE `ADD Z0.S, Z1.S, Z2.S` checks `CPACR_EL1.ZEN` (`CheckSVEEnabled`) before `FPEN`:
    - `ZEN = 0b00`, `FPEN = 0b11` (`0x00300000`) at `EL0t` traps with `EC = 0x19`, `ISS = 0`;
    - `ZEN = 0b01`, `FPEN = 0b11` (`0x00310000`) traps at `EL0t` but executes at `EL1h`;
    - `ZEN = 0b11`, `FPEN = 0b00` (`0x00030000`) passes the SVE check and takes the `FPEN` trap
      (`EC = 0x07`);
    - `ZEN = 0b11`, `FPEN = 0b11` (`0x00330000`) executes at `EL0t` and advances `PC`. -/
theorem cpacr_zen_sve_trap_conformance :
    let inst : SystemInstr := .base (.sve (.intBinUnpred .S32 .add 1#5 2#5 0#5))
    let mk (el : ExceptionLevel) (cpacr : BitVec 64) : SystemCpuState :=
      { pc := 0x4000#64, el := el, spsel := el != .EL0, cpacrEl1 := cpacr,
        vbarEl1 := 0x80000000#64 }
    let rZen00 := execSystemInst SystemBus.flatMem inst (mk .EL0 0x00300000#64) Mem.empty
    let rZen01El0 := execSystemInst SystemBus.flatMem inst (mk .EL0 0x00310000#64) Mem.empty
    let rZen01El1 := execSystemInst SystemBus.flatMem inst (mk .EL1 0x00310000#64) Mem.empty
    let rFpen00 := execSystemInst SystemBus.flatMem inst (mk .EL0 0x00030000#64) Mem.empty
    let rOk := execSystemInst SystemBus.flatMem inst (mk .EL0 0x00330000#64) Mem.empty
    rZen00.1.el = .EL1 ∧ rZen00.1.pc = 0x80000400#64 ∧ rZen00.1.elrEl1 = 0x4000#64 ∧
    rZen00.1.esrEl1.extractLsb' 26 6 = ExceptionClass.sveTrap ∧
    rZen00.1.esrEl1.truncate 25 = 0#25 ∧
    rZen01El0.1.esrEl1.extractLsb' 26 6 = 0x19#6 ∧ rZen01El0.1.pc = 0x80000400#64 ∧
    rZen01El1.1.status = .Running ∧ rZen01El1.1.pc = 0x4004#64 ∧
    rFpen00.1.esrEl1.extractLsb' 26 6 = ExceptionClass.simdFpTrap ∧
    rOk.1.status = .Running ∧ rOk.1.el = .EL0 ∧ rOk.1.pc = 0x4004#64 := by
  decide +kernel

/-! ### 2E. `DABORT_LOWER_EL` (`EC = 0x24`, `FAR_EL1`) & `IABORT_LOWER_EL` (`EC = 0x20`, `FAR_EL1`) -/

/-- Faulting `LDR X1, [X2]` (`0xf9400041`) at `EL0t` enters `EL1h` at `VBAR_EL1 + 0x400` with
    `ESR_EL1.EC = 0x24` (`DABORT_LOWER_EL`), `FAR_EL1 = X2`, `ELR_EL1 = pc`, and `X1` untouched;
    faulting instruction fetch at unmapped `pc` enters `EL1h` with `ESR_EL1.EC = 0x20`
    (`IABORT_LOWER_EL`) and `FAR_EL1 = pc`. -/
theorem dabort_and_iabort_lower_el_conformance :
    let m := loadWordsRx Mem.empty 0x5000#64 [0xf9400041#32]
    let cpuLoadFault : SystemCpuState :=
      { regs := (RegFile.empty.write 1#5 0xabcd#64).write 2#5 0xdeadbeef0000#64,
        pc := 0x5000#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let cpuFetchFault : SystemCpuState :=
      { pc := 0xbad00000#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let stDAbort := runSystemSteps SystemBus.flatMem 1 (cpuLoadFault, m)
    let stIAbort := runSystemSteps SystemBus.flatMem 1 (cpuFetchFault, m)
    SystemStep SystemBus.flatMem (cpuLoadFault, m) stDAbort ∧
    SystemStep SystemBus.flatMem (cpuFetchFault, m) stIAbort ∧
    stDAbort.1.el = .EL1 ∧ stDAbort.1.spsel = true ∧ stDAbort.1.pc = 0x80000400#64 ∧
    stDAbort.1.elrEl1 = 0x5000#64 ∧
    stDAbort.1.esrEl1.extractLsb' 26 6 = 0x24#6 ∧
    stDAbort.1.farEl1 = 0xdeadbeef0000#64 ∧
    stDAbort.1.readReg64 (.gpr 1#5) = 0xabcd#64 ∧
    stIAbort.1.el = .EL1 ∧ stIAbort.1.pc = 0x80000400#64 ∧
    stIAbort.1.elrEl1 = 0xbad00000#64 ∧
    stIAbort.1.esrEl1.extractLsb' 26 6 = 0x20#6 ∧
    stIAbort.1.farEl1 = 0xbad00000#64 := by
  refine ⟨(systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          (systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          by decide +kernel⟩

/-! ### 2F. `TLBI VMALLE1IS` Bus Maintenance Emission -/

structure MaintTestHw where
  mem      : Mem Unit
  maintLog : List SysMaintOp := []

def maintTestBus : SystemBus MaintTestHw where
  fetch pc el hw := SystemBus.flatMem.fetch pc el hw.mem
  load addr sz el hw :=
    match SystemBus.flatMem.load addr sz el hw.mem with
    | .ok (v, m') => .ok (v, { hw with mem := m' })
    | .fault f => .fault f
  store addr sz val el hw :=
    match SystemBus.flatMem.store addr sz val el hw.mem with
    | .ok m' => .ok { hw with mem := m' }
    | .fault f => .fault f
  sysMaint op el hw :=
    -- Model `SCTLR_EL1.UCI = 0` configurable `EC = 0x18` trap on `DC CIVAC` (`op1=3, crn=7, crm=14, op2=1`) at `EL0`.
    if el == .EL0 && op.kind == .dc && op.crm == 14#4 && op.op2 == 1#3 then
      .trapSys18
    else
      .ok { hw with maintLog := hw.maintLog ++ [op] }

/-- `TLBI VMALLE1IS` (`0xd508831f`) at `EL1h` emits `{ kind := .tlbi, op1 := 0, crn := 8, crm := 3,
    op2 := 0, arg := 0 }` on `SystemBus.sysMaint` and advances `PC`; at `EL0t` `TLBI VMALLE1IS`
    raises `UNDEFINED` (`EC = 0x00`) without emitting on the bus, while `DC CIVAC, X5` (`0xd50b7e25`)
    trapped by bus policy (`SCTLR_EL1.UCI = 0`) raises `EC = 0x18`. -/
theorem tlbi_vmalle1is_bus_emission_and_el0_traps :
    let m0 := loadWordsRx Mem.empty 0x6000#64 [0xd508831f#32]
    let m  := loadWordsRx m0 0x6100#64 [0xd50b7e25#32]
    let hw0 : MaintTestHw := { mem := m, maintLog := [] }
    let cpuEl1 : SystemCpuState :=
      { pc := 0x6000#64, el := .EL1, spsel := true, vbarEl1 := 0x80000000#64 }
    let cpuEl0Tlbi : SystemCpuState :=
      { pc := 0x6000#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let cpuEl0DcTrap : SystemCpuState :=
      { pc := 0x6100#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let stEl1 := runSystemSteps maintTestBus 1 (cpuEl1, hw0)
    let stEl0Tlbi := runSystemSteps maintTestBus 1 (cpuEl0Tlbi, hw0)
    let stEl0Dc := runSystemSteps maintTestBus 1 (cpuEl0DcTrap, hw0)
    SystemStep maintTestBus (cpuEl1, hw0) stEl1 ∧
    SystemStep maintTestBus (cpuEl0Tlbi, hw0) stEl0Tlbi ∧
    SystemStep maintTestBus (cpuEl0DcTrap, hw0) stEl0Dc ∧
    stEl1.1.pc = 0x6004#64 ∧
    stEl1.2.maintLog =
      [{ kind := .tlbi, op1 := 0#3, crn := 8#4, crm := 3#4, op2 := 0#3, arg := 0#64 }] ∧
    stEl0Tlbi.1.el = .EL1 ∧ stEl0Tlbi.1.pc = 0x80000400#64 ∧
    stEl0Tlbi.1.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    stEl0Tlbi.2.maintLog = [] ∧
    stEl0Dc.1.el = .EL1 ∧ stEl0Dc.1.pc = 0x80000400#64 ∧
    stEl0Dc.1.esrEl1.extractLsb' 26 6 = 0x18#6 ∧
    stEl0Dc.2.maintLog = [] := by
  refine ⟨(systemStep_iff_stepSystem? maintTestBus _ _).mpr rfl,
          (systemStep_iff_stepSystem? maintTestBus _ _).mpr rfl,
          (systemStep_iff_stepSystem? maintTestBus _ _).mpr rfl,
          by decide +kernel⟩

/-- Unallocated `SYS #0, C7, C3, #0, XZR` (`0xd508731f`, `SysMaintKind.other`) at `EL1h` raises
    `UNDEFINED` (`EC = 0x00`) on both `SystemBus.flatMem` and the default `sysMaint` rather than
    executing as a `NOP`, while allocated `TLBI VMALLE1IS` (`0xd508831f`) on `flatMem` advances `PC`. -/
theorem unallocated_sys_undef_on_flatMem_and_default_bus :
    let m := loadWordsRx (loadWordsRx Mem.empty 0x6000#64 [0xd508731f#32]) 0x6100#64 [0xd508831f#32]
    let defaultBus : SystemBus (Mem Unit) :=
      { fetch := SystemBus.flatMem.fetch, load := SystemBus.flatMem.load,
        store := SystemBus.flatMem.store }
    let cpu : SystemCpuState :=
      { pc := 0x6000#64, el := .EL1, spsel := true, vbarEl1 := 0x80000000#64 }
    let stFlat := runSystemSteps SystemBus.flatMem 1 (cpu, m)
    let stDefault := runSystemSteps defaultBus 1 (cpu, m)
    let stTlbi := runSystemSteps SystemBus.flatMem 1 ({ cpu with pc := 0x6100#64 }, m)
    SystemISA.decode 0xd508731f#32 = some (.sys .other 0#3 7#4 3#4 0#3 .xzr) ∧
    stFlat.1.pc = 0x80000200#64 ∧ stFlat.1.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    stDefault.1.pc = 0x80000200#64 ∧ stDefault.1.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    stTlbi.1.pc = 0x6104#64 ∧ stTlbi.1.el = .EL1 := by
  decide +kernel

/-! ### 2G. `DC ZVA` `SystemBus.sysMaint` Routing (`DZE`, `DZP`, Granule, & `DABORT`) & `FPCR != 0` -/

/-- Fill `[base, base + len)` in `Mem Unit` with byte `fill` and `Perm.rw`. -/
def fillRangeRw (m : Mem Unit) (base : BitVec 64) (len : Nat) (fill : BitVec 8) : Mem Unit :=
  ⟨fun a =>
    let off := a - base
    if off.toNat < len then some (some (Perm.rw, ()), fill) else m.cells a⟩

structure DcZvaPolicyHw where
  mem : Mem Unit
  dze : Bool := true
  dzp : Bool := false

/-- Custom bus modeling `SCTLR_EL1.DZE` (`EL0` `EC = 0x18` trap), `DCZID_EL0.DZP` (`EC = 0x00`
    `UNDEFINED`), and a non-default 32-byte `DC ZVA` cache-line granule (`BS = 3`). -/
def dcZva32Bus : SystemBus DcZvaPolicyHw where
  fetch pc el hw := SystemBus.flatMem.fetch pc el hw.mem
  load addr sz el hw :=
    match SystemBus.flatMem.load addr sz el hw.mem with
    | .ok (v, m') => .ok (v, { hw with mem := m' })
    | .fault f => .fault f
  store addr sz val el hw :=
    match SystemBus.flatMem.store addr sz val el hw.mem with
    | .ok m' => .ok { hw with mem := m' }
    | .fault f => .fault f
  readSysReg reg _el hw :=
    if reg == SysRegId.DCZID_EL0 then
      .ok ((if hw.dzp then 0x10#64 else 0#64) ||| 3#64, hw)
    else
      .undef
  sysMaint op el hw :=
    if op.isDcZva then
      if el == .EL0 && !hw.dze then
        .trapSys18
      else if hw.dzp then
        .undef
      else
        let ea := op.arg &&& ~~~31#64
        match SystemBus.memZeroWords64 ea op.arg 4 hw.mem with
        | .ok m' => .ok { hw with mem := m' }
        | .fault info => .dabort info
    else
      .ok hw

/-- `DC ZVA, X0` (`0xd50b7420`) routes through `SystemBus.sysMaint`:
    - at `EL0t` with `DZE = 0`, traps to `EL1h` with `EC = 0x18` and exact `ISS`, leaving memory intact;
    - at `EL1h` with `DCZID_EL0.DZP = 1`, raises `UNDEFINED` (`EC = 0x00`), leaving memory intact;
    - at `EL1h` with `BS = 3` (32-byte granule) and `X0 = 0x2008`, zeroes `[0x2000, 0x2020)` while
      preserving `[0x2020, 0x2040)` (verifying the bus controls the granule size). -/
theorem dc_zva_sysmaint_dze_dzp_and_granule :
    let mCode := loadWordsRx Mem.empty 0x7000#64 [0xd50b7420#32]
    let mData := fillRangeRw mCode 0x2000#64 64 0xaa#8
    let cpuEl0 : SystemCpuState :=
      { regs := RegFile.empty.write 0#5 0x2008#64,
        pc := 0x7000#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let cpuEl1 : SystemCpuState :=
      { regs := RegFile.empty.write 0#5 0x2008#64,
        pc := 0x7000#64, el := .EL1, spsel := true, vbarEl1 := 0x80000000#64 }
    let stDzeTrap := runSystemSteps dcZva32Bus 1 (cpuEl0, { mem := mData, dze := false, dzp := false })
    let stDzpUndef := runSystemSteps dcZva32Bus 1 (cpuEl1, { mem := mData, dze := true, dzp := true })
    let stGran32 := runSystemSteps dcZva32Bus 1 (cpuEl1, { mem := mData, dze := true, dzp := false })
    SystemStep dcZva32Bus (cpuEl0, { mem := mData, dze := false, dzp := false }) stDzeTrap ∧
    SystemStep dcZva32Bus (cpuEl1, { mem := mData, dze := true, dzp := true }) stDzpUndef ∧
    SystemStep dcZva32Bus (cpuEl1, { mem := mData, dze := true, dzp := false }) stGran32 ∧
    -- `DZE = 0` traps with `EC = 0x18` and `ISS(op0=1, op1=3, CRn=7, CRm=4, op2=1, Rt=0, dir=0)`
    stDzeTrap.1.el = .EL1 ∧ stDzeTrap.1.pc = 0x80000400#64 ∧
    stDzeTrap.1.esrEl1.extractLsb' 26 6 = 0x18#6 ∧
    stDzeTrap.1.esrEl1.truncate 25 = sysAccessTrapIss 0b01#2 0b011#3 0b0111#4 0b0100#4 0b001#3 (.gpr 0#5) false ∧
    stDzeTrap.2.mem.read8 0x2000#64 = 0xaa#8 ∧
    -- `DZP = 1` raises `UNDEFINED` (`EC = 0x00`) at `EL1h`
    stDzpUndef.1.el = .EL1 ∧ stDzpUndef.1.pc = 0x80000200#64 ∧
    stDzpUndef.1.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    stDzpUndef.2.mem.read8 0x2000#64 = 0xaa#8 ∧
    -- 32-byte granule zeroes `[0x2000, 0x2020)` and leaves `[0x2020, 0x2040)` untouched
    stGran32.1.pc = 0x7004#64 ∧
    stGran32.2.mem.read8 0x2000#64 = 0#8 ∧
    stGran32.2.mem.read8 0x201f#64 = 0#8 ∧
    stGran32.2.mem.read8 0x2020#64 = 0xaa#8 ∧
    stGran32.2.mem.read8 0x203f#64 = 0xaa#8 := by
  refine ⟨(systemStep_iff_stepSystem? dcZva32Bus _ _).mpr rfl,
          (systemStep_iff_stepSystem? dcZva32Bus _ _).mpr rfl,
          (systemStep_iff_stepSystem? dcZva32Bus _ _).mpr rfl,
          by decide +kernel⟩

/-- On `SystemBus.flatMem`, `DC ZVA, X0` zeroes the 64-byte aligned block (matching `DCZID_EL0 = 4`)
    without disturbing adjacent bytes, and raises `DABORT_LOWER_EL` (`EC = 0x24`, `FAR_EL1 = X0`)
    on unwritable memory without partial writes. -/
theorem dc_zva_flatMem_64b_and_dabort :
    let mCode := loadWordsRx Mem.empty 0x7100#64 [0xd50b7420#32]
    let mData := fillRangeRw mCode 0x2000#64 65 0x55#8
    let mPartial := fillRangeRw mCode 0x3000#64 16 0x77#8
    let cpuOk : SystemCpuState :=
      { regs := RegFile.empty.write 0#5 0x2018#64,
        pc := 0x7100#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let cpuFault : SystemCpuState :=
      { regs := RegFile.empty.write 0#5 0x3018#64,
        pc := 0x7100#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 }
    let stOk := runSystemSteps SystemBus.flatMem 1 (cpuOk, mData)
    let stFault := runSystemSteps SystemBus.flatMem 1 (cpuFault, mPartial)
    SystemStep SystemBus.flatMem (cpuOk, mData) stOk ∧
    SystemStep SystemBus.flatMem (cpuFault, mPartial) stFault ∧
    stOk.1.pc = 0x7104#64 ∧
    stOk.2.read8 0x2000#64 = 0#8 ∧
    stOk.2.read8 0x203f#64 = 0#8 ∧
    stOk.2.read8 0x2040#64 = 0x55#8 ∧
    stFault.1.el = .EL1 ∧ stFault.1.pc = 0x80000400#64 ∧
    stFault.1.esrEl1.extractLsb' 26 6 = 0x24#6 ∧
    stFault.1.farEl1 = 0x3018#64 ∧
    stFault.2.read8 0x3000#64 = 0x77#8 := by
  refine ⟨(systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          (systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          by decide +kernel⟩

/-! ### 2H. `EL3` Fail-Closed Handling & `activeSP` Non-Aliasing -/

/-- `EL3` execution is unmodeled (no banked `SP_EL3`/`ELR_EL3`/`SPSR_EL3`/`VBAR_EL3`):
    - `activeSP` at `EL3h` never aliases `spEl2`, and `writeActiveSP` never mutates `spEl2`;
    - `stepSystem?`, `SystemStep`, and direct `execSystemInst` at `EL3h`/`EL3t` immediately fail
      closed into `ExecStatus.Exception` without fetching or clobbering `spEl2`. -/
theorem el3_fail_closed_and_activeSP_no_spEl2_alias :
    let m := loadWordsRx Mem.empty 0x8000#64 [0xd503201f#32]
    let cpuEl3h : SystemCpuState :=
      { pc := 0x8000#64, el := .EL3, spsel := true,
        spEl0 := 0x11110000#64, spEl2 := 0xdead0000#64 }
    let cpuEl3t : SystemCpuState :=
      { pc := 0x8000#64, el := .EL3, spsel := false,
        spEl0 := 0x11110000#64, spEl2 := 0xdead0000#64 }
    let st3h := runSystemSteps SystemBus.flatMem 1 (cpuEl3h, m)
    let st3t := runSystemSteps SystemBus.flatMem 1 (cpuEl3t, m)
    let stDirect := execSystemInst SystemBus.flatMem
      (.base (.addSubImm .W64 .ADD .sp .sp 16#12 false)) cpuEl3h m
    SystemStep SystemBus.flatMem (cpuEl3h, m) st3h ∧
    SystemStep SystemBus.flatMem (cpuEl3t, m) st3t ∧
    cpuEl3h.activeSP = 0#64 ∧
    (cpuEl3h.writeActiveSP 0xbeef0000#64).spEl2 = 0xdead0000#64 ∧
    st3h.1.status = .Exception "EL3 execution not modeled in SystemISA" ∧
    st3h.1.pc = 0x8000#64 ∧ st3h.1.spEl2 = 0xdead0000#64 ∧
    st3t.1.status = .Exception "EL3 execution not modeled in SystemISA" ∧
    st3t.1.pc = 0x8000#64 ∧ st3t.1.spEl2 = 0xdead0000#64 ∧
    stDirect.1.status = .Exception "EL3 execution not modeled in SystemISA" ∧
    stDirect.1.spEl2 = 0xdead0000#64 := by
  refine ⟨(systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          (systemStep_iff_stepSystem? SystemBus.flatMem _ _).mpr rfl,
          by decide +kernel⟩

/-! ### 2I. `execBaseInst` Fail-Closed System & SVE-Memory Guard -/

/-- Direct `.base` invocation of system-decoded `Arm64.Instr` variants (`.sysReg`, `.msrDitImm`,
    `.system`, `.udf`, `.barrier`, `.nop`, `.hint`) and SVE memory ops fails closed in
    `ExecStatus.Exception` rather than bypassing `execSystemInst` / `SystemBus`, while
    `.base (.dcZva _)` routes through `bus.sysMaint` (defaulting to `UNDEFINED` unless implemented). -/
theorem execBaseInst_system_and_sveMem_fail_closed :
    let m := fillRangeRw Mem.empty 0x2000#64 64 0x99#8
    let defaultBus : SystemBus (Mem Unit) :=
      { fetch := SystemBus.flatMem.fetch, load := SystemBus.flatMem.load,
        store := SystemBus.flatMem.store }
    let cpu : SystemCpuState :=
      { regs := RegFile.empty.write 0#5 0x2000#64,
        pc := 0x9000#64, el := .EL1, spsel := true, cpacrEl1 := 0x00300000#64,
        vbarEl1 := 0x80000000#64 }
    let rDcZvaDefault := execBaseInst defaultBus (.dcZva (.gpr 0#5)) cpu m
    let rSysReg := execBaseInst SystemBus.flatMem (.sysReg true 0x5807#15 (.gpr 1#5)) cpu m
    let rSvc := execBaseInst SystemBus.flatMem (.system false 0#16) cpu m
    let rUdf := execBaseInst SystemBus.flatMem (.udf 0#16) cpu m
    let rSveLdr := execBaseInst SystemBus.flatMem (.sve (.ldrZ 0#5 0#5 0#9)) cpu m
    rDcZvaDefault.1.el = .EL1 ∧ rDcZvaDefault.1.pc = 0x80000200#64 ∧
    rDcZvaDefault.1.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    rDcZvaDefault.2.read8 0x2000#64 = 0x99#8 ∧
    rSysReg.1.status = .Exception "system instruction must execute via SystemInstr, not .base" ∧
    rSvc.1.status = .Exception "system instruction must execute via SystemInstr, not .base" ∧
    rUdf.1.status = .Exception "system instruction must execute via SystemInstr, not .base" ∧
    rSveLdr.1.status = .Exception "SVE memory operation not modeled in SystemISA" := by
  decide +kernel

/-- Bus fixture testing `DC ZVA` (`op1=3, crn=7, crm=4, op2=1`) gating through `sysMaint`:
    `dzeEnabled = false` models `SCTLR_EL1.DZE = 0` (`EL0` `.trapSys18`), and `dzpDisabled = true`
    models `DCZID_EL0.DZP = 1` (`.undef`). -/
def dcZvaPolicyBus (dzeEnabled : Bool) (dzpDisabled : Bool) : SystemBus MaintTestHw where
  fetch := maintTestBus.fetch
  load := maintTestBus.load
  store := maintTestBus.store
  sysMaint op el hw :=
    if op.isDcZva then
      if dzpDisabled then .undef
      else if el == .EL0 && !dzeEnabled then .trapSys18
      else
        let ea := op.arg &&& ~~~63#64
        match SystemBus.memZeroWords64 ea op.arg 8 hw.mem with
        | .ok m' => .ok { mem := m', maintLog := hw.maintLog ++ [op] }
        | .fault info => .dabort info
    else
      maintTestBus.sysMaint op el hw

/-- `DC ZVA, X0` (`0xd50b7420`) consults `bus.sysMaint` before zeroing memory:
    1. When `SCTLR_EL1.DZE = 0` (`dzeEnabled = false`) at `EL0t`, traps to `EL1h` with `EC = 0x18`
       without zeroing `[0x7000, 0x7040)` or logging maintenance;
    2. When `DCZID_EL0.DZP = 1` (`dzpDisabled = true`), traps with `EC = 0x00` (`UNDEFINED`)
       without zeroing `[0x7000, 0x7040)`;
    3. When allowed (`dzeEnabled = true, dzpDisabled = false`), records the `SysMaintOp` in
       `maintLog` and zeroes the 64-byte aligned block `[0x7000, 0x7040)` while leaving `0x7040`
       untouched (both via decoded `.sys` and via `.base (.dcZva _)`). -/
theorem dc_zva_sysMaint_traps_and_zeroing :
    let mCode := loadWordsRx Mem.empty 0x6200#64 [0xd50b7420#32]
    let m := fillRangeRw mCode 0x7000#64 72 0xa5#8
    let hw0 : MaintTestHw := { mem := m, maintLog := [] }
    let cpu0 : SystemCpuState :=
      ({ pc := 0x6200#64, el := .EL0, spsel := false, vbarEl1 := 0x80000000#64 } : SystemCpuState).writeReg64
        (.gpr 0#5) 0x7018#64
    let stDzeTrap := runSystemSteps (dcZvaPolicyBus false false) 1 (cpu0, hw0)
    let stDzpUndef := runSystemSteps (dcZvaPolicyBus true true) 1 (cpu0, hw0)
    let stOk := runSystemSteps (dcZvaPolicyBus true false) 1 (cpu0, hw0)
    let stBaseTrap := execSystemInst (dcZvaPolicyBus false false) (.base (.dcZva (.gpr 0#5))) cpu0 hw0
    SystemStep (dcZvaPolicyBus false false) (cpu0, hw0) stDzeTrap ∧
    SystemStep (dcZvaPolicyBus true true) (cpu0, hw0) stDzpUndef ∧
    SystemStep (dcZvaPolicyBus true false) (cpu0, hw0) stOk ∧
    stDzeTrap.1.el = .EL1 ∧ stDzeTrap.1.esrEl1.extractLsb' 26 6 = 0x18#6 ∧
    stDzeTrap.2.maintLog = [] ∧ stDzeTrap.2.mem.read64 0x7000#64 = 0xa5a5a5a5a5a5a5a5#64 ∧
    stDzpUndef.1.el = .EL1 ∧ stDzpUndef.1.esrEl1.extractLsb' 26 6 = 0x00#6 ∧
    stDzpUndef.2.maintLog = [] ∧ stDzpUndef.2.mem.read64 0x7000#64 = 0xa5a5a5a5a5a5a5a5#64 ∧
    stOk.1.pc = 0x6204#64 ∧
    stOk.2.maintLog =
      [{ kind := .dc, op1 := 3#3, crn := 7#4, crm := 4#4, op2 := 1#3, arg := 0x7018#64 }] ∧
    stOk.2.mem.read64 0x7000#64 = 0#64 ∧
    stOk.2.mem.read64 0x7038#64 = 0#64 ∧
    stOk.2.mem.read64 0x7040#64 = 0xa5a5a5a5a5a5a5a5#64 ∧
    stBaseTrap.1.el = .EL1 ∧ stBaseTrap.1.esrEl1.extractLsb' 26 6 = 0x18#6 := by
  refine ⟨(systemStep_iff_stepSystem? (dcZvaPolicyBus false false) _ _).mpr rfl,
          (systemStep_iff_stepSystem? (dcZvaPolicyBus true true) _ _).mpr rfl,
          (systemStep_iff_stepSystem? (dcZvaPolicyBus true false) _ _).mpr rfl,
          by decide +kernel⟩

/-- `.simdScalar` and `.sve` floating-point instructions fail closed (`.Exception`) when
    `cpu.fpcr != 0#32` and succeed when `cpu.fpcr = 0#32`, whereas non-FP `.simdScalar` integer
    ops and sign-bit / immediate / integer `.sve` ops continue to execute when `cpu.fpcr != 0#32`. -/
theorem fpcr_nonzero_fails_closed_on_simdScalar_and_sve_fp :
    let cpuFp0 : SystemCpuState :=
      { pc := 0x1000#64, el := .EL0, cpacrEl1 := 0x330000#64, fpcr := 0#32 }
    let cpuFpNz : SystemCpuState :=
      { pc := 0x1000#64, el := .EL0, cpacrEl1 := 0x330000#64, fpcr := 0x00800000#32 }
    let fpInsts : List Arm64.Instr :=
      [ .simdScalar (.shiftImm false 0b0100#4 0#3 0b11100#5 1#5 0#5)
      , .simdScalar (.shiftImm false 0b0100#4 0#3 0b11111#5 1#5 0#5)
      , .simdScalar (.threeSame false 0#2 2#5 0b11011#5 1#5 0#5)
      , .simdScalar (.threeSame true 0#2 2#5 0b11101#5 1#5 0#5)
      , .simdScalar (.twoRegMisc true 1#2 0b10110#5 1#5 0#5)
      , .simdScalar (.twoRegMisc false 0#2 0b11010#5 1#5 0#5)
      , .simdScalar (.twoRegMisc false 2#2 0b11111#5 1#5 0#5)
      , .simdScalar (.pairwise 0#2 0b01100#5 1#5 0#5)
      , .sve (.fpBinUnpred .S32 .fadd 1#5 2#5 0#5)
      , .sve (.fpBinPred .S32 .fmul 0#3 1#5 0#5)
      , .sve (.fpBinImmPred .S32 .fadd 0#3 0#5 false)
      , .sve (.fpUnaryPred .S32 .fsqrt 0#3 1#5 0#5)
      , .sve (.fpUnaryPred .S32 (.fcvt .S32 .D64) 0#3 1#5 0#5)
      , .sve (.fpMlaPred .S32 .fmla 0#3 1#5 2#5 0#5)
      , .sve (.fpMlaIdx .S32 .fmul 1#5 2#5 0#5 0)
      , .sve (.fpCmpVec .S32 .eq 0#3 1#5 2#5 0#4)
      , .sve (.fpCmpZero .S32 .gt 0#3 1#5 0#4)
      , .sve (.fpReduce .S32 .faddv 0#3 1#5 0#5) ]
    let nonFpInsts : List Arm64.Instr :=
      [ .simdScalar (.threeSame false 3#2 2#5 0b10000#5 1#5 0#5)
      , .simdScalar (.threeDiff 1#2 2#5 13#4 1#5 0#5)
      , .sve (.fpUnaryPred .S32 .fabs 0#3 1#5 0#5)
      , .sve (.fpUnaryPred .S32 .fneg 0#3 1#5 0#5)
      , .sve (.fpDupImm .S32 0#5 0#8)
      , .sve (.intBinUnpred .S32 .add 1#5 2#5 0#5) ]
    (fpInsts.all fun i =>
      (execSystemInst SystemBus.flatMem (.base i) cpuFpNz Mem.empty).1.status != .Running &&
      (execSystemInst SystemBus.flatMem (.base i) cpuFp0 Mem.empty).1.status == .Running) = true ∧
    (nonFpInsts.all fun i =>
      (execSystemInst SystemBus.flatMem (.base i) cpuFpNz Mem.empty).1.status == .Running) = true := by
  decide +kernel

-- Negative `#guard_msgs` regression check: `.simdScalar` FP conversion with non-zero `FPCR`
-- must fail closed rather than silently running with `FPCR = 0`.
/-- error: Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
example :
    let cpuFpNz : SystemCpuState :=
      { pc := 0x1000#64, el := .EL0, cpacrEl1 := 0x330000#64, fpcr := 0x00800000#32 }
    let inst := Arm64.Instr.simdScalar (.shiftImm false 0b0100#4 0#3 0b11100#5 1#5 0#5)
    (execSystemInst SystemBus.flatMem (.base inst) cpuFpNz Mem.empty).1.status = .Running := by
  decide

/-! ## 3. `EL0t` Flat-Memory Embedding Theorems Relating `SystemStep` to `Arm64.Step` -/

/-- Round-trip identity: projecting `SystemCpuState.ofUserCpuState u vbar excl` back to user space
    with `u.mem` yields `u`. -/
theorem toUserCpuState_ofUserCpuState (u : CpuState Unit Unit)
    (vbar : BitVec 64) (excl : Bool) :
    (SystemCpuState.ofUserCpuState u vbar excl).toUserCpuState u.mem = u := by
  cases u
  rfl

/-- Applying pure register updates `applyPureCpuState` to an `EL0` state preserves `EL0t` and
    projects under `toUserCpuState m` to `{ s' with mem := m }`. -/
theorem applyPureCpuState_toUserCpuState_el0 (cpu : SystemCpuState)
    (s' : CpuState Unit Unit) (m : Mem Unit) (hel : cpu.el = .EL0) :
    (cpu.applyPureCpuState s').toUserCpuState m = { s' with mem := m } ∧
    (cpu.applyPureCpuState s').el = .EL0 ∧
    (cpu.applyPureCpuState s').spsel = cpu.spsel := by
  cases cpu
  simp at hel
  subst hel
  exact ⟨rfl, rfl, rfl⟩

/-- 4-byte alignment equivalence between `pc.toNat % 4 = 0` (`CpuProgram.fetchMem`) and
    `((pc &&& 3#64) != 0#64) = false` (`SystemStep`). -/
theorem pc_mod4_iff_and3 (pc : BitVec 64) (h : ¬ (pc.toNat % 4 ≠ 0)) :
    ((pc &&& 3#64) != 0#64) = false := by
  have hmod : pc.toNat % 4 = 0 := Classical.not_not.mp h
  have hand : pc &&& 3#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change pc.toNat &&& 3 = 0
    rw [Nat.and_two_pow_sub_one_eq_mod pc.toNat 2]
    exact hmod
  simp [hand]

/-- Any non-system 32-bit word (`(w &&& 0xfe000000#32) != 0xd4000000#32 ∧ w != 0xd69f03e0#32`)
    decoded by `Arm64.decode` to a non-`UDF` instruction decodes in `SystemISA.decode` to
    `some (.base inst)`. -/
theorem decodeSystem_eq_base_of_nonSysWord (w : BitVec 32) (inst : Arm64.Instr)
    (h_dec : Arm64.decode w = some inst)
    (h_not_udf : ∀ imm, inst ≠ .udf imm)
    (h_not_eret : w ≠ 0xd69f03e0#32)
    (h_not_d4_d5 : (w &&& 0xfe000000#32) ≠ 0xd4000000#32) :
    SystemISA.decode w = some (.base inst) := by
  have hne : ∀ (mask val : BitVec 32),
      (mask &&& 0xfe000000#32) = 0xfe000000#32 →
      (val &&& 0xfe000000#32) = 0xd4000000#32 →
      ((w &&& mask) == val) = false := by
    intro mask val hmask hval
    apply beq_eq_false_iff_ne.mpr
    intro heq
    apply h_not_d4_d5
    calc
      w &&& 0xfe000000#32 = w &&& (mask &&& 0xfe000000#32) := by rw [hmask]
      _ = (w &&& mask) &&& 0xfe000000#32 := by rw [BitVec.and_assoc]
      _ = val &&& 0xfe000000#32 := by rw [heq]
      _ = 0xd4000000#32 := hval
  unfold SystemISA.decode
  have h1 : (w == 0xd69f03e0#32) = false := beq_eq_false_iff_ne.mpr h_not_eret
  have h2 : ((w &&& 0xffe0001f#32) == 0xd4000001#32) = false := hne _ _ rfl rfl
  have h3 : ((w &&& 0xffe0001f#32) == 0xd4000002#32) = false := hne _ _ rfl rfl
  have h4 : ((w &&& 0xffe0001f#32) == 0xd4000003#32) = false := hne _ _ rfl rfl
  have h5 : ((w &&& 0xffe0001f#32) == 0xd4200000#32) = false := hne _ _ rfl rfl
  have h6 : ((w &&& 0xfff00000#32) == 0xd5300000#32) = false := hne _ _ rfl rfl
  have h7 : ((w &&& 0xfff00000#32) == 0xd5100000#32) = false := hne _ _ rfl rfl
  have h8 : ((w &&& 0xfff8f01f#32) == 0xd500401f#32) = false := hne _ _ rfl rfl
  have h9 : ((w &&& 0xfff80000#32) == 0xd5080000#32) = false := hne _ _ rfl rfl
  have h10 : ((w &&& 0xfffff01f#32) == 0xd503201f#32) = false := hne _ _ rfl rfl
  have h11 : ((w &&& 0xfffff01f#32) == 0xd503301f#32) = false := hne _ _ rfl rfl
  cases inst with
  | udf imm => exact False.elim (h_not_udf imm rfl)
  | _ =>
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Bool.false_eq_true, ↓reduceIte, h_dec]

/-- Predicate identifying GP ALU, shift, bitfield, branch, CRC32, and prefetch instructions that
    operate purely on core registers without touching memory. -/
def isPureGpBranchInstr : Arm64.Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect ..
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .crc32 ..
  | .prfm .. | .prfmLit .. => true
  | _ => false

/-- Memory-irrelevance of `Arm64.execInstPure` across all pure GP ALU / branch instructions. -/
theorem execInstPure_gp_mem_irrel (inst : Arm64.Instr) (s : CpuState Unit Unit) (m1 : Mem Unit)
    (hpure : isPureGpBranchInstr inst = true) :
    execInstPure inst { s with mem := m1 } = (execInstPure inst s).setMem m1 ∧
    (execInstPure inst s).mem = s.mem := by
  rcases s with ⟨regs, vregs, sp, pc, pstate, mem, tpidr, fpsr, dit, excl, sve, st, os⟩
  cases inst <;> try cases hpure
  all_goals
    dsimp only [execInstPure, execAddSubImm, execAddSubExt, execAddSubShift,
      execAddSubCarry, execLogicalImm, execLogicalShift, execMoveWide, execBitfield,
      execCondSelect, execCondCompare, execDataProc1, execDataProc2, execDataProc3]
    try simp only [CpuState.readReg, CpuState.readReg64, CpuState.readReg32]
  all_goals (try (split <;> try simp only [↓reduceIte, *]))
  all_goals (try (split <;> try simp only [↓reduceIte, *]))
  all_goals (try (split <;> try simp only [↓reduceIte, *]))
  all_goals (try (split <;> try simp only [↓reduceIte, *]))
  all_goals
    first
    | exact ⟨rfl, rfl⟩
    | (rw [apply_ite (fun x : CpuState Unit Unit => x.setMem m1),
           apply_ite (@CpuState.mem Unit Unit)]
       exact ⟨rfl, ite_self _⟩)

/-- **`EL0t` Flat-Memory Embedding Theorem (GP ALU/Branch + `LDR`/`STR`):**
    Any `Arm64.Step` executing a pure GP ALU/branch instruction (`isPureGpBranchInstr`) or a
    non-faulting `LDR`/`STR` (`u'.status = .Running`) lifts directly to a `SystemStep` over
    `SystemBus.flatMem` from `(SystemCpuState.ofUserCpuState u vbar, u.mem)` whose `EL0t`
    projection `(cpu'.toUserCpuState mem')` equals `u'`. -/
theorem el0t_flatMem_embedding_of_arm64_step
    (prog : CpuProgram Unit Unit) (u u' : CpuState Unit Unit) (vbar : BitVec 64)
    (inst : Arm64.Instr)
    (h_step : Arm64.Step prog u u')
    (h_fetch : prog.fetchMem u.mem u.pc = some inst)
    (h_run_post : u'.status = .Running)
    (h_non_sys : (u.mem.read32 u.pc &&& 0xfe000000#32) ≠ 0xd4000000#32 ∧
                 u.mem.read32 u.pc ≠ 0xd69f03e0#32)
    (h_supported : isPureGpBranchInstr inst = true ∨
                   (∃ w sz signed rt addr, inst = .ldr w sz signed rt addr) ∨
                   (∃ sz rt addr, inst = .str sz rt addr)) :
    ∃ cpu' mem',
      SystemStep SystemBus.flatMem
        (SystemCpuState.ofUserCpuState u vbar, u.mem) (cpu', mem') ∧
      cpu'.toUserCpuState mem' = u' ∧
      cpu'.el = .EL0 ∧
      cpu'.spsel = false := by
  cases h_step with
  | halt_unmapped _ hf =>
    rw [h_fetch] at hf
    cases hf
  | exec_svc _ hf _ =>
    rw [h_fetch] at hf
    injection hf with hi
    subst hi
    rcases h_supported with hp | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩
    · cases hp
    · cases h
    · cases h
  | exec h_run hf _ =>
    rw [h_fetch] at hf
    injection hf with hi
    subst hi
    unfold CpuProgram.fetchMem at h_fetch
    split at h_fetch
    · cases h_fetch
    rename_i h_align_mod
    split at h_fetch
    · cases h_fetch
    rename_i h_not_noexec
    have h_exec : u.mem.canExec u.pc 4 = true := by
      cases hx : u.mem.canExec u.pc 4
      · simp [hx] at h_not_noexec
      · rfl
    have h_al : ((u.pc &&& 3#64) != 0#64) = false := pc_mod4_iff_and3 u.pc h_align_mod
    have h_bus_fetch :
        SystemBus.flatMem.fetch (SystemCpuState.ofUserCpuState u vbar).pc
          (SystemCpuState.ofUserCpuState u vbar).el u.mem = .ok (u.mem.read32 u.pc) := by
      simp [SystemBus.flatMem, SystemCpuState.ofUserCpuState, h_exec]
    have h_not_udf : ∀ imm, inst ≠ .udf imm := by
      intro imm himm
      subst himm
      simp [execInstPure, CpuState.setStatus] at h_run_post
    have h_sys_dec : SystemISA.decode (u.mem.read32 u.pc) = some (.base inst) :=
      decodeSystem_eq_base_of_nonSysWord _ _ h_fetch h_not_udf h_non_sys.2 h_non_sys.1
    have h_step_base :
        SystemStep SystemBus.flatMem (SystemCpuState.ofUserCpuState u vbar, u.mem)
          (execSystemInst SystemBus.flatMem (.base inst)
            (SystemCpuState.ofUserCpuState u vbar) u.mem) :=
      SystemStep.exec h_run (by simp [SystemCpuState.ofUserCpuState]) rfl rfl h_al h_bus_fetch h_sys_dec
    rcases h_supported with hpure | ⟨w, sz, signed, rt, addr, rfl⟩ | ⟨sz, rt, addr, rfl⟩
    · have h_exec_eq :
          execSystemInst SystemBus.flatMem (.base inst)
            (SystemCpuState.ofUserCpuState u vbar) u.mem =
            ((SystemCpuState.ofUserCpuState u vbar).applyPureCpuState
              (execInstPure inst (SystemCpuState.ofUserCpuState u vbar).toPureCpuState), u.mem) := by
        cases inst <;> try cases hpure
        all_goals rfl
      refine ⟨_, u.mem, h_exec_eq ▸ h_step_base, ?_⟩
      have h_pure_eq :
          (SystemCpuState.ofUserCpuState u vbar).toPureCpuState = { u with mem := Mem.empty } := by
        cases u; rfl
      have ⟨h_irrel, h_mem_eq⟩ := execInstPure_gp_mem_irrel inst u Mem.empty hpure
      rw [h_pure_eq, h_irrel]
      have ⟨hproj, hel, hspsel⟩ :=
        applyPureCpuState_toUserCpuState_el0 (SystemCpuState.ofUserCpuState u vbar)
          ((execInstPure inst u).setMem Mem.empty) u.mem rfl
      have h_restore : ({ (execInstPure inst u).setMem Mem.empty with mem := u.mem } : CpuState Unit Unit) =
          execInstPure inst u := by
        cases h_res : execInstPure inst u
        rw [h_res] at h_mem_eq
        subst h_mem_eq
        rfl
      exact ⟨hproj.trans h_restore, hel, hspsel⟩
    · -- `LDR`
      simp only [execInstPure, execLdr] at h_run_post ⊢
      have h_sp_ok : checkAddrSPAligned u addr = true := by
        cases hsp : checkAddrSPAligned u addr
        · simp [hsp, CpuState.setStatus] at h_run_post
        · rfl
      have h_can_read : u.mem.canRead (evalAddrMode u addr).1 sz.bytes = true := by
        cases hcr : u.mem.canRead (evalAddrMode u addr).1 sz.bytes
        · simp [h_sp_ok, hcr, CpuState.setStatus] at h_run_post
        · rfl
      have h_addr_eq :
          sysEvalAddrMode (SystemCpuState.ofUserCpuState u vbar) addr = evalAddrMode u addr := by
        unfold sysEvalAddrMode
        cases addr <;> cases u <;> rfl
      have h_sp_sys : sysCheckAddrSPAligned (SystemCpuState.ofUserCpuState u vbar) addr = true := by
        cases addr <;> cases u <;> exact h_sp_ok
      have h_ext : extendLoadedWord sz signed (u.mem.readSized sz false (evalAddrMode u addr).1) =
          u.mem.readSized sz signed (evalAddrMode u addr).1 := by
        cases sz <;> cases signed <;> simp [extendLoadedWord, AsmCore.Mem.readSized]
      refine ⟨_, _, h_step_base, ?_⟩
      dsimp only [execSystemInst, isSimdFpInstr, execBaseInst, isFpRoundingInstr, execSysLdr]
      rw [h_sp_sys, h_addr_eq]
      dsimp only [SystemBus.flatMem]
      simp only [h_can_read, h_sp_ok, h_ext, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases (evalAddrMode u addr).2 with
      | none =>
        cases u; cases w <;> cases rt <;> exact ⟨rfl, rfl, rfl⟩
      | some bw =>
        rcases bw with ⟨base, newBase⟩
        cases u; cases base <;> cases w <;> cases rt <;> exact ⟨rfl, rfl, rfl⟩
    · -- `STR`
      simp only [execInstPure, execStr] at h_run_post ⊢
      have h_sp_ok : checkAddrSPAligned u addr = true := by
        cases hsp : checkAddrSPAligned u addr
        · simp [hsp, CpuState.setStatus] at h_run_post
        · rfl
      have h_can_write : u.mem.canWrite (evalAddrMode u addr).1 sz.bytes = true := by
        cases hcw : u.mem.canWrite (evalAddrMode u addr).1 sz.bytes
        · simp [h_sp_ok, hcw, CpuState.setStatus] at h_run_post
        · rfl
      have h_addr_eq :
          sysEvalAddrMode (SystemCpuState.ofUserCpuState u vbar) addr = evalAddrMode u addr := by
        unfold sysEvalAddrMode
        cases addr <;> cases u <;> rfl
      have h_sp_sys : sysCheckAddrSPAligned (SystemCpuState.ofUserCpuState u vbar) addr = true := by
        cases addr <;> cases u <;> exact h_sp_ok
      have h_rt_eq : (SystemCpuState.ofUserCpuState u vbar).readReg64 rt = u.readReg64 rt := by
        cases u; cases rt <;> rfl
      refine ⟨_, _, h_step_base, ?_⟩
      dsimp only [execSystemInst, isSimdFpInstr, execBaseInst, isFpRoundingInstr, execSysStr]
      rw [h_sp_sys, h_addr_eq, h_rt_eq]
      dsimp only [SystemBus.flatMem]
      simp only [h_can_write, h_sp_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases (evalAddrMode u addr).2 with
      | none =>
        cases u; exact ⟨rfl, rfl, rfl⟩
      | some bw =>
        rcases bw with ⟨base, newBase⟩
        cases u; cases base <;> exact ⟨rfl, rfl, rfl⟩

/-- **`EL0t` Supervisor-Call Bridge Theorem:** whenever `CpuProgram.fetchMem` fetches `SVC #0`
    (`Step.exec_svc` guard) from a running user-space state `u`, `SystemStep SystemBus.flatMem`
    deterministically enters `EL1h` at `(vbar &&& ~~~0x7ff#64) + 0x400#64` with `ESR_EL1.EC = 0x15`
    and `ELR_EL1 = u.pc + 4#64`. -/
theorem el0t_flatMem_svc0_enters_el1h
    (prog : CpuProgram Unit Unit) (u : CpuState Unit Unit) (vbar : BitVec 64)
    (h_run : u.status = .Running)
    (h_fetch : prog.fetchMem u.mem u.pc = some (.system false 0#16))
    (h_word : u.mem.read32 u.pc = 0xd4000001#32) :
    ∃ cpu',
      SystemStep SystemBus.flatMem
        (SystemCpuState.ofUserCpuState u vbar, u.mem) (cpu', u.mem) ∧
      cpu'.el = .EL1 ∧
      cpu'.spsel = true ∧
      cpu'.pc = (vbar &&& ~~~0x7ff#64) + 0x400#64 ∧
      cpu'.elrEl1 = u.pc + 4#64 ∧
      cpu'.esrEl1 = packESR ExceptionClass.svc64 0#25 ∧
      cpu'.daif = DaifFlags.allMasked := by
  unfold CpuProgram.fetchMem at h_fetch
  split at h_fetch
  · cases h_fetch
  rename_i h_align_mod
  split at h_fetch
  · cases h_fetch
  rename_i h_not_noexec
  have h_exec : u.mem.canExec u.pc 4 = true := by
    cases hx : u.mem.canExec u.pc 4
    · simp [hx] at h_not_noexec
    · rfl
  have h_al : ((u.pc &&& 3#64) != 0#64) = false := pc_mod4_iff_and3 u.pc h_align_mod
  have h_bus_fetch :
      SystemBus.flatMem.fetch (SystemCpuState.ofUserCpuState u vbar).pc
        (SystemCpuState.ofUserCpuState u vbar).el u.mem = .ok 0xd4000001#32 := by
    simp [SystemBus.flatMem, SystemCpuState.ofUserCpuState, h_exec, h_word]
  have h_dec : SystemISA.decode 0xd4000001#32 = some (.svc 0#16) := by decide +kernel
  exact ⟨_, SystemStep.exec h_run (by simp [SystemCpuState.ofUserCpuState]) rfl rfl h_al h_bus_fetch h_dec, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
info: 'Arm64.Testing.SystemISATest.el0t_flatMem_embedding_of_arm64_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms el0t_flatMem_embedding_of_arm64_step

end Arm64.Testing.SystemISATest
