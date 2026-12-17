/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Syntax
public import Arm64.Trusted.Linux.State
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Arm64.V4.Arm64Loc
public import ProofLib.Arm64.V4.Arm64RawSimd
public import Arm64.Trusted.ISA.Eval
public import Arm64.Trusted.Linux.Effects

/-!
# AArch64 Pure-Only Raw Island Table & `IsaIslandSpec` (`ProofLib.Arm64.V4.Arm64Raw`)

- **Layer / Role**: `ProofLib` untrusted V4 AArch64 backend (`0 TCB`).
- **Purpose**: Instantiates `ProofLib.V4.IsaIslandSpec` for pure, control-flow-free,
  memory-free AArch64 instructions outside the core V4 leaf dialect:
  - `.ditSafe` crypto and integer instructions (`AESE`, `AESD`, `AESMC`, `AESIMC`, `PMULL` 64-bit,
    `SHA256H`, `CNT Vd.16B, Vn.16B`, `SMULH`, `UMULH`);
  - `.varTime` scalar double-precision floating-point operations (`FDIV Dd, Dn, Dm`,
    `FSQRT Dd, Dn`), fail-closed under traced constant-time mode;
  - `.leakInputs` saturating integer SIMD (`SQADD Vd.16B, Vn.16B, Vm.16B`), which is outside
    Armv8.4-A `FEAT_DIT` (`isDitCovered = false`) and emits `.nonDit` even with `PSTATE.DIT = 1`.
-/

open _root_.Arm64
open ProofLib.V4

namespace ProofLib.Arm64.V4

/-! ## 1. Per-Call Configuration (`Arm64CallCfg`) -/

/-- Per-call runtime configuration carried through V4 AArch64 WP and island proofs. -/
public structure Arm64CallCfg where
  /-- Thread-local storage base address (`TPIDR_EL0`). -/
  tlsBase : BitVec 64 := 0#64
  /-- Whether hardware Data Independent Timing (`PSTATE.DIT = 1`) is active for the call. -/
  ditEnabled : Bool := true
  deriving Repr, Inhabited

@[expose] public section
deriving instance DecidableEq for Arm64CallCfg
end

/-! ## 2. Canonical `Arm64RawId` Table (`0..11`) -/

/-- Canonical identifiers for classified AArch64 pure-only raw islands.
    IDs `0..10` mirror `tools/vdec/vdec-arm64/src/raw_islands.rs`; ID `11` (`simdSqadd16B`)
    exercises the `.leakInputs` non-DIT timing class. -/
public inductive Arm64RawId where
  /-- `AESE Vd.16B, Vn.16B` (`RawId = 0`, `.ditSafe`). -/
  | aese
  /-- `AESD Vd.16B, Vn.16B` (`RawId = 1`, `.ditSafe`). -/
  | aesd
  /-- `AESMC Vd.16B, Vn.16B` (`RawId = 2`, `.ditSafe`). -/
  | aesmc
  /-- `AESIMC Vd.16B, Vn.16B` (`RawId = 3`, `.ditSafe`). -/
  | aesimc
  /-- `PMULL Vd.1Q, Vn.1D, Vm.1D` (`RawId = 4`, `.ditSafe`). -/
  | pmull64
  /-- `SHA256H Qd, Qn, Vm.4S` (`RawId = 5`, `.ditSafe`). -/
  | sha256h
  /-- `CNT Vd.16B, Vn.16B` (`RawId = 6`, `.ditSafe`). -/
  | simdCnt16B
  /-- `FDIV Dd, Dn, Dm` (`RawId = 7`, `.varTime`). -/
  | fdivF64
  /-- `FSQRT Dd, Dn` (`RawId = 8`, `.varTime`). -/
  | fsqrtF64
  /-- `SMULH Xd, Xn, Xm` (`RawId = 9`, `.ditSafe`). -/
  | smulh
  /-- `UMULH Xd, Xn, Xm` (`RawId = 10`, `.ditSafe`). -/
  | umulh
  /-- `SQADD Vd.16B, Vn.16B, Vm.16B` (`RawId = 11`, `.leakInputs`, non-DIT). -/
  | simdSqadd16B
  deriving Repr, Inhabited

@[expose] public section
deriving instance DecidableEq, BEq for Arm64RawId
end

namespace Arm64RawId

/-- Encode an `Arm64RawId` as its canonical numeric `RawId`. -/
@[expose] public def toRawId : Arm64RawId → RawId
  | .aese         => 0
  | .aesd         => 1
  | .aesmc        => 2
  | .aesimc       => 3
  | .pmull64      => 4
  | .sha256h      => 5
  | .simdCnt16B   => 6
  | .fdivF64      => 7
  | .fsqrtF64     => 8
  | .smulh        => 9
  | .umulh        => 10
  | .simdSqadd16B => 11

/-- Decode a numeric `RawId` back into an `Arm64RawId`, if registered. -/
@[expose] public def ofRawId? : RawId → Option Arm64RawId
  | 0  => some .aese
  | 1  => some .aesd
  | 2  => some .aesmc
  | 3  => some .aesimc
  | 4  => some .pmull64
  | 5  => some .sha256h
  | 6  => some .simdCnt16B
  | 7  => some .fdivF64
  | 8  => some .fsqrtF64
  | 9  => some .smulh
  | 10 => some .umulh
  | 11 => some .simdSqadd16B
  | _  => none

@[simp] public theorem ofRawId?_toRawId (id : Arm64RawId) :
    ofRawId? id.toRawId = some id := by
  cases id <;> rfl

public theorem toRawId_ofRawId? {r : RawId} {id : Arm64RawId}
    (h : ofRawId? r = some id) : id.toRawId = r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [ofRawId?, Option.some.injEq] at h
      subst h; rfl
  | n + 12 =>
      simp [ofRawId?] at h

public theorem ofRawId?_of_ge_0x100 {r : RawId} (h : 0x100 ≤ r) :
    ofRawId? r = none := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => exact absurd h (by decide)
  | _ + 12 => rfl

end Arm64RawId

/-! ## 3. Metadata Table & Instruction Classifier -/

/-- Static metadata table mapping each registered AArch64 `RawId` to
    `(RawEffect, RawTiming, retTys)`: legacy IDs `0..11` first, then parameterized SIMD/`FMOV`
    IDs `≥ 0x100` from `arm64RawSimdTable`. -/
@[expose] public def arm64RawTable (r : RawId) : Option (RawEffect × RawTiming × List Ty) :=
  match Arm64RawId.ofRawId? r with
  | some .aese         => some (.pureDet, .ditSafe,    [.v128])
  | some .aesd         => some (.pureDet, .ditSafe,    [.v128])
  | some .aesmc        => some (.pureDet, .ditSafe,    [.v128])
  | some .aesimc       => some (.pureDet, .ditSafe,    [.v128])
  | some .pmull64      => some (.pureDet, .ditSafe,    [.v128])
  | some .sha256h      => some (.pureDet, .ditSafe,    [.v128])
  | some .simdCnt16B   => some (.pureDet, .ditSafe,    [.v128])
  | some .fdivF64      => some (.pureDet, .varTime,    [.v128])
  | some .fsqrtF64     => some (.pureDet, .varTime,    [.v128])
  | some .smulh        => some (.pureDet, .ditSafe,    [.int .w64])
  | some .umulh        => some (.pureDet, .ditSafe,    [.int .w64])
  | some .simdSqadd16B => some (.pureDet, .leakInputs, [.v128])
  | none               => arm64RawSimdTable r

public theorem arm64RawTable_of_ge_0x100 {r : RawId} (h : 0x100 ≤ r) :
    arm64RawTable r = arm64RawSimdTable r := by
  simp [arm64RawTable, Arm64RawId.ofRawId?_of_ge_0x100 h]

/-- Legacy classifier for the 12 canonical `Arm64RawId` islands (`0..11`). -/
@[expose] public def arm64RawClassifyLegacy :
    Instr → Option (RawId × List Arm64Loc × List Arm64Loc)
  | .aes .AESE rd rn =>
      some (Arm64RawId.aese.toRawId, [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .aes .AESD rd rn =>
      some (Arm64RawId.aesd.toRawId, [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .aes .AESMC rd rn =>
      some (Arm64RawId.aesmc.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .aes .AESIMC rd rn =>
      some (Arm64RawId.aesimc.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
  | .simdPmull q is64 rm rn rd =>
      if !q && is64 then
        some (Arm64RawId.pmull64.toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else none
  | .cryptoSha3Reg opcode rm rn rd =>
      if opcode == 4#3 then
        some (Arm64RawId.sha256h.toRawId,
          [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else none
  | .simdTwoRegMisc q u size opcode rn rd =>
      if q && !u && size == 0b00#2 && opcode == 0b00101#5 then
        some (Arm64RawId.simdCnt16B.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else none
  | .fpDataProc2 ftype rm opcode rn rd =>
      if ftype == 0b01#2 && opcode == 0b0001#4 then
        some (Arm64RawId.fdivF64.toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm], [Arm64Loc.ofVReg rd])
      else none
  | .fpDataProc1 ftype opcode rn rd =>
      if ftype == 0b01#2 && opcode == 0b000011#6 then
        some (Arm64RawId.fsqrtF64.toRawId, [Arm64Loc.ofVReg rn], [Arm64Loc.ofVReg rd])
      else none
  | .dataProc3 .W64 .SMULH (.gpr rd) (.gpr rn) (.gpr rm) _ =>
      if hRd : rd.toNat < 31 then
        if hRn : rn.toNat < 31 then
          if hRm : rm.toNat < 31 then
            some (Arm64RawId.smulh.toRawId,
              [.x ⟨rn.toNat, hRn⟩, .x ⟨rm.toNat, hRm⟩],
              [.x ⟨rd.toNat, hRd⟩])
          else none
        else none
      else none
  | .dataProc3 .W64 .UMULH (.gpr rd) (.gpr rn) (.gpr rm) _ =>
      if hRd : rd.toNat < 31 then
        if hRn : rn.toNat < 31 then
          if hRm : rm.toNat < 31 then
            some (Arm64RawId.umulh.toRawId,
              [.x ⟨rn.toNat, hRn⟩, .x ⟨rm.toNat, hRm⟩],
              [.x ⟨rd.toNat, hRd⟩])
          else none
        else none
      else none
  | .simdThreeSame q u size rm opcode rn rd =>
      if q && !u && size == 0b00#2 && opcode == 0b00001#5 then
        some (Arm64RawId.simdSqadd16B.toRawId,
          [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd], [Arm64Loc.ofVReg rd])
      else none
  | _ => none

/-- Classify an AArch64 `Instr` as a pure-only `Arm64Raw` island with explicit
    `(rawId, inLocs, outLocs)`: tries legacy `Arm64RawId` (`0..11`) first, then delegates
    to `arm64RawSimdClassify` (`RawId ≥ 0x100`). -/
@[expose] public def arm64RawClassify (insn : Instr) :
    Option (RawId × List Arm64Loc × List Arm64Loc) :=
  match arm64RawClassifyLegacy insn with
  | some res => some res
  | none => arm64RawSimdClassify insn

public theorem arm64RawClassify_cases {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc}
    (h : arm64RawClassify insn = some (r, inLocs, outLocs)) :
    arm64RawClassifyLegacy insn = some (r, inLocs, outLocs) ∨
    (arm64RawClassifyLegacy insn = none ∧ arm64RawSimdClassify insn = some (r, inLocs, outLocs)) := by
  unfold arm64RawClassify at h
  cases hLeg : arm64RawClassifyLegacy insn with
  | some res =>
      rw [hLeg] at h
      cases h
      exact Or.inl rfl
  | none =>
      rw [hLeg] at h
      exact Or.inr ⟨rfl, h⟩

/-! ## 4. Pure Island Semantics (`arm64RawRel`) & Architectural Step (`arm64RawStep`) -/

/-- Pure input-output relation defining each classified AArch64 island directly in terms of the
    trusted `Arm64.Trusted.ISA.Eval` evaluators. -/
public def arm64RawRel (_cfg : Arm64CallCfg) (r : RawId) (ins outs : List Val) : Prop :=
  match Arm64RawId.ofRawId? r with
  | some .aese =>
      ∃ vd vn : BitVec 128,
        ins = [.v128 vd, .v128 vn] ∧ outs = [.v128 (evalAesOp .AESE vd vn)]
  | some .aesd =>
      ∃ vd vn : BitVec 128,
        ins = [.v128 vd, .v128 vn] ∧ outs = [.v128 (evalAesOp .AESD vd vn)]
  | some .aesmc =>
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧ outs = [.v128 (evalAesOp .AESMC 0#128 vn)]
  | some .aesimc =>
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧ outs = [.v128 (evalAesOp .AESIMC 0#128 vn)]
  | some .pmull64 =>
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧ outs = [.v128 (evalPmull false true vn vm)]
  | some .sha256h =>
      ∃ vd vn vm : BitVec 128,
        ins = [.v128 vd, .v128 vn, .v128 vm] ∧ outs = [.v128 (sha256Hash vd vn vm true)]
  | some .simdCnt16B =>
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 8 vn (fun a =>
          BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i))))]
  | some .fdivF64 =>
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0001#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
  | some .fsqrtF64 =>
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op64 0b000011#6 (vn.truncate 64)).zeroExtend 128)]
  | some .smulh =>
      ∃ vn vm : BitVec 64,
        ins = [.int .w64 vn, .int .w64 vm] ∧
        outs = [.int .w64 (((vn.signExtend 128 * vm.signExtend 128) >>> 64).truncate 64)]
  | some .umulh =>
      ∃ vn vm : BitVec 64,
        ins = [.int .w64 vn, .int .w64 vm] ∧
        outs = [.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64)]
  | some .simdSqadd16B =>
      ∃ vn vm vd : BitVec 128,
        ins = [.v128 vn, .v128 vm, .v128 vd] ∧
        outs = [.v128 (zipSimdLanes true 8 vn vm (fun a b =>
          aslSat 8 (simdLaneSInt 8 a + simdLaneSInt 8 b) false))]
  | none => arm64RawSimdRel r ins outs

public theorem arm64RawRel_of_ge_0x100 (cfg : Arm64CallCfg) {r : RawId}
    (h : 0x100 ≤ r) (ins outs : List Val) :
    arm64RawRel cfg r ins outs ↔ arm64RawSimdRel r ins outs := by
  simp [arm64RawRel, Arm64RawId.ofRawId?_of_ge_0x100 h]

public theorem arm64RawRel_aese (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0 ins outs ↔
      ∃ vd vn : BitVec 128,
        ins = [.v128 vd, .v128 vn] ∧ outs = [.v128 (evalAesOp .AESE vd vn)] := Iff.rfl

public theorem arm64RawRel_aesd (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 1 ins outs ↔
      ∃ vd vn : BitVec 128,
        ins = [.v128 vd, .v128 vn] ∧ outs = [.v128 (evalAesOp .AESD vd vn)] := Iff.rfl

public theorem arm64RawRel_aesmc (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 2 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧ outs = [.v128 (evalAesOp .AESMC 0#128 vn)] := Iff.rfl

public theorem arm64RawRel_aesimc (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 3 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧ outs = [.v128 (evalAesOp .AESIMC 0#128 vn)] := Iff.rfl

public theorem arm64RawRel_pmull64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 4 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧ outs = [.v128 (evalPmull false true vn vm)] := Iff.rfl

public theorem arm64RawRel_sha256h (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 5 ins outs ↔
      ∃ vd vn vm : BitVec 128,
        ins = [.v128 vd, .v128 vn, .v128 vm] ∧ outs = [.v128 (sha256Hash vd vn vm true)] := Iff.rfl

public theorem arm64RawRel_simdCnt16B (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 6 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 8 vn (fun a =>
          BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i))))] := Iff.rfl

public theorem arm64RawRel_fdivF64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 7 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0001#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] := Iff.rfl

public theorem arm64RawRel_fsqrtF64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 8 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op64 0b000011#6 (vn.truncate 64)).zeroExtend 128)] := Iff.rfl

public theorem arm64RawRel_smulh (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 9 ins outs ↔
      ∃ vn vm : BitVec 64,
        ins = [.int .w64 vn, .int .w64 vm] ∧
        outs = [.int .w64 (((vn.signExtend 128 * vm.signExtend 128) >>> 64).truncate 64)] := Iff.rfl

public theorem arm64RawRel_umulh (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 10 ins outs ↔
      ∃ vn vm : BitVec 64,
        ins = [.int .w64 vn, .int .w64 vm] ∧
        outs = [.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64)] := Iff.rfl

public theorem arm64RawRel_simdSqadd16B (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 11 ins outs ↔
      ∃ vn vm vd : BitVec 128,
        ins = [.v128 vn, .v128 vm, .v128 vd] ∧
        outs = [.v128 (zipSimdLanes true 8 vn vm (fun a b =>
          aslSat 8 (simdLaneSInt 8 a + simdLaneSInt 8 b) false))] := Iff.rfl

public theorem arm64RawRel_fmovS32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x116 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 32).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_fmovSFromS_iff ins outs)

public theorem arm64RawRel_fmovD64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x117 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 64).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_fmovDFromD_iff ins outs)

public theorem arm64RawRel_preserveLow64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x118 ins outs ↔
      ∃ vIn vOut : BitVec 128,
        ins = [.v128 vIn] ∧ outs = [.v128 vOut] ∧ vOut.truncate 64 = vIn.truncate 64 :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_preserveLow64_iff ins outs)

public theorem arm64RawRel_fmulF32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x120 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op32 0b0000#4 (vn.truncate 32) (vm.truncate 32)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmulF32_iff ins outs)

public theorem arm64RawRel_fmulF64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x121 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0000#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmulF64_iff ins outs)

public theorem arm64RawRel_fnegF32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x122 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op32 0b000010#6 (vn.truncate 32)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fnegF32_iff ins outs)

public theorem arm64RawRel_fnegF64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x119 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op64 0b000010#6 (vn.truncate 64)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fnegF64_iff ins outs)

public theorem arm64RawRel_fmovF32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x11a ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 32).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmovF32_iff ins outs)

public theorem arm64RawRel_fmovF64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x11b ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.truncate 64).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmovF64_iff ins outs)

public theorem arm64RawRel_ucvtfF32U32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x11c ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp32_32 true (xn.truncate 32)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_ucvtfF32U32_iff ins outs)

public theorem arm64RawRel_ucvtfF32U64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x11d ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp32_64 true xn).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_ucvtfF32U64_iff ins outs)

public theorem arm64RawRel_ucvtfF64U32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x11e ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_32 true (xn.truncate 32)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_ucvtfF64U32_iff ins outs)

public theorem arm64RawRel_ucvtfF64U64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x11f ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_64 true xn).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_ucvtfF64U64_iff ins outs)

public theorem arm64RawRel_faddF64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x123 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0010#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_faddF64_iff ins outs)

public theorem arm64RawRel_fsubF64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x124 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((evalFp2Op64 0b0011#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fsubF64_iff ins outs)

public theorem arm64RawRel_scvtfF64S32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x125 ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_32 false (xn.truncate 32)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_scvtfF64S32_iff ins outs)

public theorem arm64RawRel_scvtfF64S64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x126 ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp64_64 false xn).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_scvtfF64S64_iff ins outs)

public theorem arm64RawRel_fcvtIntF64 (cfg : Arm64CallCfg) (sf unsigned : Bool) (rmode : BitVec 2)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fcvtIntF64 sf unsigned rmode).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.int .w64
          (if sf then evalFpToInt64_64 unsigned rmode (vn.truncate 64)
           else (evalFpToInt32_64 unsigned rmode (vn.truncate 64)).zeroExtend 64)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_fcvtIntF64_iff sf unsigned rmode ins outs)

public theorem arm64RawRel_frintF64 (cfg : Arm64CallCfg) (opc3 : BitVec 3)
    (hv : frintF64Valid opc3 = true) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.frintF64 opc3).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op64 (0b001000#6 ||| opc3.zeroExtend 6) (vn.truncate 64)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_frintF64_iff opc3 hv ins outs)

public theorem arm64RawRel_fcmpF64_reg (cfg : Arm64CallCfg) (signalNaN : Bool)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fcmpF64 false signalNaN).toRawId ins outs ↔
      ∃ vn vm : BitVec 128,
        let ps := evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_fcmpF64_reg_iff signalNaN ins outs)

public theorem arm64RawRel_fcmpF64_zero (cfg : Arm64CallCfg) (signalNaN : Bool)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fcmpF64 true signalNaN).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        let ps := evalFpCmp64 signalNaN (vn.truncate 64) 0#64
        ins = [.v128 vn] ∧
        outs = [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_fcmpF64_zero_iff signalNaN ins outs)

public theorem arm64RawRel_fpFixedToF64 (cfg : Arm64CallCfg) (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fpFixedToF64 sf unsigned scale).toRawId ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128
          ((if sf then evalFixedToFp64_64 unsigned (64 - scale.toNat) xn
            else evalFixedToFp64_32 unsigned (64 - scale.toNat) (xn.truncate 32)).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_fpFixedToF64_iff sf unsigned scale hv ins outs)

public theorem arm64RawRel_fcvtzFixedF64 (cfg : Arm64CallCfg) (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fcvtzFixedF64 sf unsigned scale).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.int .w64
          (if sf then evalFpToIntRound64_64 unsigned .RTZ (64 - scale.toNat) (vn.truncate 64)
           else (evalFpToIntRound32_64 unsigned .RTZ (64 - scale.toNat) (vn.truncate 64)).zeroExtend 64)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_fcvtzFixedF64_iff sf unsigned scale hv ins outs)

public theorem arm64RawRel_fmovZero (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.fmovZero.toRawId ins outs ↔
      ins = [] ∧ outs = [.v128 0#128] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨rfl, rfl⟩; rfl

public theorem arm64RawRel_fmovVD1Zero (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.fmovVD1Zero.toRawId ins outs ↔
      ∃ vd : BitVec 128,
        ins = [.v128 vd] ∧
        outs = [.v128 (0#64 ++ vd.truncate 64)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vd, rfl, rfl⟩; rfl

public theorem arm64RawRel_fabdF32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.fabdF32.toRawId ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((fpAbs32 (fpSub32 (vn.truncate 32) (vm.truncate 32))).zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, _, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

public theorem arm64RawRel_fabdF64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.fabdF64.toRawId ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 ((fpAbs64 (fpSub64 (vn.truncate 64) (vm.truncate 64))).zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, _, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

public theorem arm64RawRel_simdIntToFpScalar (cfg : Arm64CallCfg) (unsigned is64 : Bool)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.simdIntToFpScalar unsigned is64).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128
          (if is64 then (evalIntToFp64_64 unsigned (vn.truncate 64)).zeroExtend 128
           else (evalIntToFp32_32 unsigned (vn.truncate 32)).zeroExtend 128)] := by
  have hne : (SimdRawKey.simdIntToFpScalar unsigned is64).toRawId ≠ 0x118 := by
    cases unsigned <;> cases is64 <;> decide
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_simdFpToIntScalar (cfg : Arm64CallCfg) (unsigned is64 : Bool)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.simdFpToIntScalar unsigned is64).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128
          (if is64 then (evalFpToInt64_64 unsigned 0b11#2 (vn.truncate 64)).zeroExtend 128
           else (evalFpToInt32_32 unsigned 0b11#2 (vn.truncate 32)).zeroExtend 128)] := by
  have hne : (SimdRawKey.simdFpToIntScalar unsigned is64).toRawId ≠ 0x118 := by
    cases unsigned <;> cases is64 <;> decide
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fabsF32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.fabsF32.toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op32 0b000001#6 (vn.truncate 32)).zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fabsF64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.fabsF64.toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op64 0b000001#6 (vn.truncate 64)).zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fsqrtF32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.fsqrtF32.toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op32 0b000011#6 (vn.truncate 32)).zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fcvt32To64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.fcvt32To64.toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFpCvt32To64 (vn.truncate 32)).zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fcvt64To32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.fcvt64To32.toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFpCvt64To32 (vn.truncate 64)).zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_scvtfF32S32 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.scvtfF32S32.toRawId ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp32_32 false (xn.truncate 32)).zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

public theorem arm64RawRel_scvtfF32S64 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.scvtfF32S64.toRawId ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 ((evalIntToFp32_64 false xn).zeroExtend 128)] := by
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ (by decide)]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fp2Op (cfg : Arm64CallCfg) (isF64 : Bool) (opcode : BitVec 4)
    (hv : fp2OpValid opcode = true) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fp2Op isF64 opcode).toRawId ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128
          (if isF64 then (evalFp2Op64 opcode (vn.truncate 64) (vm.truncate 64)).zeroExtend 128
           else (evalFp2Op32 opcode (vn.truncate 32) (vm.truncate 32)).zeroExtend 128)] := by
  have hne : (SimdRawKey.fp2Op isF64 opcode).toRawId ≠ 0x118 := by
    dsimp only [RawId]; cases isF64 <;> simp [SimdRawKey.toRawId, boolToNat] <;> omega
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte]
  constructor
  · intro h; split at h
    · cases isF64 <;> exact ⟨_, _, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, vm, rfl, rfl⟩; cases isF64 <;> rfl

public theorem arm64RawRel_fp3Op (cfg : Arm64CallCfg) (isF64 o1 o0 : Bool) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fp3Op isF64 o1 o0).toRawId ins outs ↔
      ∃ vn vm va : BitVec 128,
        ins = [.v128 vn, .v128 vm, .v128 va] ∧
        outs = [.v128
          (if isF64 then (evalFp3Op64 o1 o0 (vn.truncate 64) (vm.truncate 64) (va.truncate 64)).zeroExtend 128
           else (evalFp3Op32 o1 o0 (vn.truncate 32) (vm.truncate 32) (va.truncate 32)).zeroExtend 128)] := by
  have hne : (SimdRawKey.fp3Op isF64 o1 o0).toRawId ≠ 0x118 := by
    cases isF64 <;> cases o1 <;> cases o0 <;> decide
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · cases isF64 <;> exact ⟨_, _, _, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, vm, va, rfl, rfl⟩; cases isF64 <;> rfl

public theorem arm64RawRel_fmovImm (cfg : Arm64CallCfg) (isF64 : Bool) (imm8 : BitVec 8)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fmovImm isF64 imm8).toRawId ins outs ↔
      ins = [] ∧
      outs = [.v128
        (if isF64 then (vfpExpandImm64 imm8).zeroExtend 128
         else (vfpExpandImm32 imm8).zeroExtend 128)] := by
  have hne : (SimdRawKey.fmovImm isF64 imm8).toRawId ≠ 0x118 := by
    dsimp only [RawId]; cases isF64 <;> simp [SimdRawKey.toRawId, boolToNat] <;> omega
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; cases ins with
    | nil => cases isF64 <;> exact ⟨rfl, (Option.some.inj h).symm⟩
    | cons _ _ => cases h
  · rintro ⟨rfl, rfl⟩; cases isF64 <;> rfl

/-- Input-output relation for scalar floating-point to integer round-to-nearest-ties-away
    (`FCVTAS` when `unsigned = false`, `FCVTAU` when `unsigned = true`; `.RNA` rounding mode;
    `fcvtas` / `fcvtau` raw IDs `0x188..0x18f` across `f32`/`f64` and `W`/`X` destinations). -/
public theorem arm64RawRel_fcvta (cfg : Arm64CallCfg) (isF64 sf unsigned : Bool)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fcvta isF64 sf unsigned).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.int .w64
          (if isF64 then
             if sf then evalFpToIntRound64_64 unsigned .RNA 0 (vn.truncate 64)
             else (evalFpToIntRound32_64 unsigned .RNA 0 (vn.truncate 64)).zeroExtend 64
           else
             if sf then evalFpToIntRound64_32 unsigned .RNA 0 (vn.truncate 32)
             else (evalFpToIntRound32_32 unsigned .RNA 0 (vn.truncate 32)).zeroExtend 64)] := by
  have hne : (SimdRawKey.fcvta isF64 sf unsigned).toRawId ≠ 0x118 := by
    cases isF64 <;> cases sf <;> cases unsigned <;> decide
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fcvtIntF32 (cfg : Arm64CallCfg) (sf unsigned : Bool) (rmode : BitVec 2)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fcvtIntF32 sf unsigned rmode).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.int .w64
          (if sf then evalFpToInt64_32 unsigned rmode (vn.truncate 32)
           else (evalFpToInt32_32 unsigned rmode (vn.truncate 32)).zeroExtend 64)] := by
  have hne : (SimdRawKey.fcvtIntF32 sf unsigned rmode).toRawId ≠ 0x118 := by
    dsimp only [RawId]; cases sf <;> cases unsigned <;> simp [SimdRawKey.toRawId, boolToNat] <;> omega
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_frintF32 (cfg : Arm64CallCfg) (opc3 : BitVec 3)
    (hv : frintF64Valid opc3 = true) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.frintF32 opc3).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((evalFp1Op32 (0b001000#6 ||| opc3.zeroExtend 6) (vn.truncate 32)).zeroExtend 128)] := by
  have hne : (SimdRawKey.frintF32 opc3).toRawId ≠ 0x118 := by
    dsimp only [RawId]; simp [SimdRawKey.toRawId]; omega
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fcmpF32_reg (cfg : Arm64CallCfg) (signalNaN : Bool)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fcmpF32 false signalNaN).toRawId ins outs ↔
      ∃ vn vm : BitVec 128,
        let ps := evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] := by
  have hne : (SimdRawKey.fcmpF32 false signalNaN).toRawId ≠ 0x118 := by
    cases signalNaN <;> decide
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h; split at h
    · exact ⟨_, _, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, vm, rfl, rfl⟩; rfl

public theorem arm64RawRel_fcmpF32_zero (cfg : Arm64CallCfg) (signalNaN : Bool)
    (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fcmpF32 true signalNaN).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        let ps := evalFpCmp32 signalNaN (vn.truncate 32) 0#32
        ins = [.v128 vn] ∧
        outs = [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] := by
  have hne : (SimdRawKey.fcmpF32 true signalNaN).toRawId ≠ 0x118 := by
    cases signalNaN <;> decide
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, ↓reduceIte]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fccmp (cfg : Arm64CallCfg) (isF64 : Bool) (cond : BitVec 4)
    (signalNaN : Bool) (nzcv : BitVec 4) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fccmp isF64 cond signalNaN nzcv).toRawId ins outs ↔
      ∃ (vn vm : BitVec 128) (fn fz fc fv : Bool),
        let curPs : PState := { n := fn, z := fz, c := fc, v := fv }
        let ps :=
          if ConditionHolds (CondCode.ofBits cond) curPs then
            if isF64 then evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
            else evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
          else PState.ofBits4 nzcv
        ins = [.v128 vn, .v128 vm, .bool fn, .bool fz, .bool fc, .bool fv] ∧
        outs = [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] := by
  have hne : (SimdRawKey.fccmp isF64 cond signalNaN nzcv).toRawId ≠ 0x118 := by
    dsimp only [RawId]; cases isF64 <;> cases signalNaN <;> simp [SimdRawKey.toRawId, boolToNat] <;> omega
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  constructor
  · intro h
    cases ins with
    | nil => cases h
    | cons a r1 =>
      cases a with
      | v128 vn =>
        cases r1 with
        | nil => cases h
        | cons b r2 =>
          cases b with
          | v128 vm =>
            cases r2 with
            | nil => cases h
            | cons c r3 =>
              cases c with
              | bool fn =>
                cases r3 with
                | nil => cases h
                | cons d r4 =>
                  cases d with
                  | bool fz =>
                    cases r4 with
                    | nil => cases h
                    | cons e r5 =>
                      cases e with
                      | bool fc =>
                        cases r5 with
                        | nil => cases h
                        | cons f r6 =>
                          cases f with
                          | bool fv =>
                            cases r6 with
                            | nil => exact ⟨vn, vm, fn, fz, fc, fv, rfl, (Option.some.inj h).symm⟩
                            | cons _ _ => cases h
                          | _ => cases h
                      | _ => cases h
                  | _ => cases h
              | _ => cases h
          | _ => cases h
      | _ => cases h
  · rintro ⟨vn, vm, fn, fz, fc, fv, rfl, rfl⟩; rfl

public theorem arm64RawRel_fpFixedToF32 (cfg : Arm64CallCfg) (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fpFixedToF32 sf unsigned scale).toRawId ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128
          ((if sf then evalFixedToFp32_64 unsigned (64 - scale.toNat) xn
            else evalFixedToFp32_32 unsigned (64 - scale.toNat) (xn.truncate 32)).zeroExtend 128)] := by
  have hne : (SimdRawKey.fpFixedToF32 sf unsigned scale).toRawId ≠ 0x118 := by
    dsimp only [RawId]; cases sf <;> cases unsigned <;> simp [SimdRawKey.toRawId, boolToNat] <;> omega
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨xn, rfl, rfl⟩; rfl

public theorem arm64RawRel_fcvtzFixedF32 (cfg : Arm64CallCfg) (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.fcvtzFixedF32 sf unsigned scale).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.int .w64
          (if sf then evalFpToIntRound64_32 unsigned .RTZ (64 - scale.toNat) (vn.truncate 32)
           else (evalFpToIntRound32_32 unsigned .RTZ (64 - scale.toNat) (vn.truncate 32)).zeroExtend 64)] := by
  have hne : (SimdRawKey.fcvtzFixedF32 sf unsigned scale).toRawId ≠ 0x118 := by
    dsimp only [RawId]; cases sf <;> cases unsigned <;> simp [SimdRawKey.toRawId, boolToNat] <;> omega
  rw [arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdRel_iff_eval _ _ _ hne]
  simp only [arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId, hv, ↓reduceIte]
  constructor
  · intro h; split at h
    · exact ⟨_, rfl, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨vn, rfl, rfl⟩; rfl

/-- Unfold `arm64RawRel` on any deterministic SIMD/FP island (`RawId ≥ 0x100`, `r ≠ 0x118`) to
    `arm64RawSimdEval`. -/
public theorem arm64RawRel_simd_iff_eval (cfg : Arm64CallCfg) {r : RawId}
    (h : 0x100 ≤ r) (hne : r ≠ 0x118) (ins outs : List Val) :
    arm64RawRel cfg r ins outs ↔ arm64RawSimdEval r ins = some outs :=
  (arm64RawRel_of_ge_0x100 cfg h ins outs).trans (arm64RawSimdRel_iff_eval r ins outs hne)

/-- Uniquely determine `arm64RawRel` outputs from an `arm64RawSimdEval` witness (`r ≥ 0x100`). -/
public theorem arm64RawRel_simd_eq_of_eval (cfg : Arm64CallCfg) {r : RawId}
    (h : 0x100 ≤ r) {ins outs outs' : List Val}
    (hRel : arm64RawRel cfg r ins outs') (hEv : arm64RawSimdEval r ins = some outs) :
    outs' = outs :=
  arm64RawSimdRel_eq_of_eval ((arm64RawRel_of_ge_0x100 cfg h ins outs').mp hRel) hEv

public theorem arm64RawRel_scalarToV128 (cfg : Arm64CallCfg) (w : W) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.scalarToV128 w).toRawId ins outs ↔
      ∃ v : BitVec w.bits, ins = [.int w v] ∧ outs = [.v128 (v.zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_scalarToV128_iff w ins outs)

public theorem arm64RawRel_v128ToScalar (cfg : Arm64CallCfg) (w : W) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.v128ToScalar w).toRawId ins outs ↔
      ∃ v : BitVec 128, ins = [.v128 v] ∧ outs = [.int w (v.truncate w.bits)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_v128ToScalar_iff w ins outs)

public theorem arm64RawRel_fmovWFromS (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x110 ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧ outs = [.int .w64 ((vn.truncate 32).zeroExtend 64)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmovWFromS_iff ins outs)

public theorem arm64RawRel_fmovXFromD (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x111 ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧ outs = [.int .w64 (vn.truncate 64)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmovXFromD_iff ins outs)

public theorem arm64RawRel_fmovXFromVD1 (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x112 ins outs ↔
      ∃ vn : BitVec 128, ins = [.v128 vn] ∧ outs = [.int .w64 (vn.extractLsb' 64 64)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmovXFromVD1_iff ins outs)

public theorem arm64RawRel_fmovSFromW (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x113 ins outs ↔
      ∃ xn : BitVec 64, ins = [.int .w64 xn] ∧ outs = [.v128 ((xn.truncate 32).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmovSFromW_iff ins outs)

public theorem arm64RawRel_fmovDFromX (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x114 ins outs ↔
      ∃ xn : BitVec 64, ins = [.int .w64 xn] ∧ outs = [.v128 (xn.zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmovDFromX_iff ins outs)

public theorem arm64RawRel_fmovVD1FromX (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x115 ins outs ↔
      ∃ (vd : BitVec 128) (xn : BitVec 64),
        ins = [.v128 vd, .int .w64 xn] ∧ outs = [.v128 (xn ++ vd.truncate 64)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans (arm64RawSimdRel_fmovVD1FromX_iff ins outs)

public theorem arm64RawRel_threeSame (cfg : Arm64CallCfg)
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.threeSame q u size opcode).toRawId ins outs ↔
      simdThreeSameValid q u size opcode = true ∧
      if simdThreeSameReadsRd u size opcode then
        ∃ vd vn vm res : BitVec 128,
          ins = [.v128 vd, .v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode vd vn vm = some res ∧
          outs = [.v128 res]
      else if opcode == 0b00101#5 then
        ∃ vn vm vd res : BitVec 128,
          ins = [.v128 vn, .v128 vm, .v128 vd] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res]
      else
        ∃ vn vm res : BitVec 128,
          ins = [.v128 vn, .v128 vm] ∧
          evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res ∧
          outs = [.v128 res] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_threeSame_general_iff q u size opcode ins outs)

public theorem arm64RawRel_twoRegMisc (cfg : Arm64CallCfg)
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.twoRegMisc q u size opcode).toRawId ins outs ↔
      simdTwoRegMiscValid q u size opcode = true ∧
      if simdTwoRegMiscReadsRd q opcode then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdTwoRegMiscVal q u size opcode 0#128 vn = some res ∧
          outs = [.v128 res] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_twoRegMisc_general_iff q u size opcode ins outs)

public theorem arm64RawRel_acrossLanes (cfg : Arm64CallCfg)
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.acrossLanes q u size opcode).toRawId ins outs ↔
      simdAcrossLanesValid q u size opcode = true ∧
      ∃ vn res : BitVec 128,
        ins = [.v128 vn] ∧
        evalSimdAcrossLanesVal q u size opcode vn = some res ∧
        outs = [.v128 res] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_acrossLanes_general_iff q u size opcode ins outs)

public theorem arm64RawRel_permute (cfg : Arm64CallCfg)
    (q : Bool) (size : BitVec 2) (opcode : BitVec 3) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.permute q size opcode).toRawId ins outs ↔
      simdPermuteValid q size opcode = true ∧
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (AtomSep.evalSimdPermuteVal q size opcode vn vm)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_permute_general_iff q size opcode ins outs)

public theorem arm64RawRel_ext (cfg : Arm64CallCfg)
    (q : Bool) (imm4 : BitVec 4) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.ext q imm4).toRawId ins outs ↔
      simdExtValid q imm4 = true ∧
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (evalSimdExtVal q imm4 vn vm)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_ext_general_iff q imm4 ins outs)

public theorem arm64RawRel_addpScalar (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg SimdRawKey.addpScalar.toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_addpScalar_general_iff ins outs)

public theorem arm64RawRel_tbl (cfg : Arm64CallCfg)
    (q : Bool) (len : BitVec 2) (isTbx : Bool) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.tbl q len isTbx).toRawId ins outs ↔
      if isTbx then
        ∃ (vd : BitVec 128) (rest : List Val),
          ins = .v128 vd :: rest ∧ evalSimdTblArgs q len true vd rest = some outs
      else
        evalSimdTblArgs q len false 0#128 ins = some outs :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_tbl_iff q len isTbx ins outs)

public theorem arm64RawRel_insDup (cfg : Arm64CallCfg)
    (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.insDup q op imm5 imm4).toRawId ins outs ↔
      let esize := simdInsDupEsize imm5
      let dstIdx := simdInsDupDstIdx imm5
      let mask : BitVec 128 := (1#128 <<< esize) - 1#128
      match simdInsDupKind? q op imm5 imm4 with
      | some .dupGpr =>
          ∃ xn : BitVec 64,
            ins = [.int .w64 xn] ∧
            outs = [.v128 (mapSimdLanes q esize 0#128 (fun _ => (xn.zeroExtend 128) &&& mask))]
      | some .dupElem =>
          ∃ vn : BitVec 128,
            ins = [.v128 vn] ∧
            outs = [.v128 (mapSimdLanes q esize 0#128 (fun _ => getSimdLane vn esize dstIdx))]
      | some .insGpr =>
          ∃ (vd : BitVec 128) (xn : BitVec 64),
            ins = [.v128 vd, .int .w64 xn] ∧
            outs = [.v128 ((vd &&& ~~~(mask <<< (dstIdx * esize))) |||
              (((xn.zeroExtend 128) &&& mask) <<< (dstIdx * esize)))]
      | some .umov =>
          ∃ vn : BitVec 128,
            ins = [.v128 vn] ∧
            let elem := (getSimdLane vn esize dstIdx).truncate 64
            outs = [.int .w64 (if q then elem else (elem.truncate 32).zeroExtend 64)]
      | some .smov =>
          ∃ vn : BitVec 128,
            ins = [.v128 vn] ∧
            let elem := (getSimdLane vn esize dstIdx).truncate 64
            let signExt :=
              if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
            outs = [.int .w64 (if q then signExt else (signExt.truncate 32).zeroExtend 64)]
      | some .insElem =>
          ∃ vd vn : BitVec 128,
            ins = [.v128 vd, .v128 vn] ∧
            let srcIdx : Nat :=
              if esize == 8 then imm4.toNat
              else if esize == 16 then imm4.toNat >>> 1
              else if esize == 32 then imm4.toNat >>> 2
              else imm4.toNat >>> 3
            outs = [.v128 ((vd &&& ~~~(mask <<< (dstIdx * esize))) |||
              (getSimdLane vn esize srcIdx <<< (dstIdx * esize)))]
      | none => False :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_insDup_iff q op imm5 imm4 ins outs)

public theorem arm64RawRel_immShift (cfg : Arm64CallCfg)
    (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.immShift q op immh immb opc).toRawId ins outs ↔
      simdImmShiftValid q op immh opc = true ∧
      if simdImmShiftReadsRd q op opc then
        ∃ vd vn res : BitVec 128,
          ins = [.v128 vd, .v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc vd vn = some res ∧
          outs = [.v128 res]
      else
        ∃ vn res : BitVec 128,
          ins = [.v128 vn] ∧
          evalSimdImmShiftVal q op immh immb opc 0#128 vn = some res ∧
          outs = [.v128 res] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_immShift_general_iff q op immh immb opc ins outs)

public theorem arm64RawRel_modImmRmw (cfg : Arm64CallCfg)
    (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.modImmRmw q op cmode imm8).toRawId ins outs ↔
      simdModImmRmwValid cmode = true ∧
      ∃ vd : BitVec 128,
        ins = [.v128 vd] ∧
        outs = [.v128 (evalSimdModImmRmwVal q op cmode imm8 vd)] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_modImmRmw_iff q op cmode imm8 ins outs)

public theorem arm64RawRel_orr8b (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x243 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (((vn ||| vm).truncate 64).zeroExtend 128)] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_orr8B_iff ins outs)

public theorem arm64RawRel_cmeq8b (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x291 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes false 8 vn vm (fun a b =>
          if a == b then 0xff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmeq8B_iff ins outs)

public theorem arm64RawRel_cmltZero8b (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x40a ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes false 8 vn (fun a =>
          if a.getLsbD 7 then 0xff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmltZero8B_iff ins outs)

/-- Input-output relation for `CMGE Vd.8B, Vn.8B, #0` (`0x488`, `opc = 0b01000`). -/
public theorem arm64RawRel_cmgeZero8b (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x488 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes false 8 vn (fun a =>
          if !a.getLsbD 7 then 0xff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmgeZero8B_iff ins outs)

/-- Parameterized input-output relation for `CMGE Vd.<T>, Vn.<T>, #0`
    (`simdTwoRegMisc`, `u = true`, `opc = 0b01000`) across all valid arrangements
    (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
public theorem arm64RawRel_cmgeZero (cfg : Arm64CallCfg) (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.twoRegMisc q true size 0b01000#5).toRawId ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          mapSimdLanes q esize vn (fun a => if !a.getLsbD (esize - 1) then laneMask else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_cmgeZero_iff q size hValid ins outs)

/-- Input-output relation for `CMGE Vd.16B, Vn.16B, #0` (`0x588`, `opc = 0b01000`). -/
public theorem arm64RawRel_cmgeZero16b (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x588 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 8 vn (fun a =>
          if !a.getLsbD 7 then 0xff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmgeZero16B_iff ins outs)

/-- Input-output relation for `CMGE Vd.4S, Vn.4S, #0` (`0x5c8`, `opc = 0b01000`). -/
public theorem arm64RawRel_cmgeZero4s (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x5c8 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 32 vn (fun a =>
          if !a.getLsbD 31 then 0xffffffff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmgeZero4S_iff ins outs)

/-- Input-output relation for `CMGE Vd.2D, Vn.2D, #0` (`0x5e8`, `opc = 0b01000`). -/
public theorem arm64RawRel_cmgeZero2d (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x5e8 ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 (mapSimdLanes true 64 vn (fun a =>
          if !a.getLsbD 63 then 0xffffffffffffffff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmgeZero2D_iff ins outs)

/-- Parameterized input-output relation for 3-register signed `CMGE Vd.<T>, Vn.<T>, Vm.<T>`
    (`simdThreeSame`, `u = false`, `opc = 0b00111`) across all valid arrangements
    (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
public theorem arm64RawRel_cmge (cfg : Arm64CallCfg) (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) (ins outs : List Val) :
    arm64RawRel cfg (SimdRawKey.threeSame q false size 0b00111#5).toRawId ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (let esize := 8 <<< size.toNat
          let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
          let signBit : BitVec 128 := 1#128 <<< (esize - 1)
          zipSimdLanes q esize vn vm (fun a b =>
            if BitVec.ule (b ^^^ signBit) (a ^^^ signBit) then laneMask else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (SimdRawKey.toRawId_ge_0x100 _) ins outs).trans
    (arm64RawSimdRel_cmge_iff q size hValid ins outs)

/-- Input-output relation for 3-register signed `CMGE Vd.8B, Vn.8B, Vm.8B` (`0x207`). -/
public theorem arm64RawRel_cmge8b (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x207 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes false 8 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmge8B_iff ins outs)

/-- Input-output relation for 3-register signed `CMGE Vd.16B, Vn.16B, Vm.16B` (`0x307`). -/
public theorem arm64RawRel_cmge16b (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x307 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes true 8 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmge16B_iff ins outs)

/-- Input-output relation for 3-register signed `CMGE Vd.4S, Vn.4S, Vm.4S` (`0x347`). -/
public theorem arm64RawRel_cmge4s (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x347 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes true 32 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x80000000#128) (a ^^^ 0x80000000#128) then 0xffffffff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmge4S_iff ins outs)

/-- Input-output relation for 3-register signed `CMGE Vd.2D, Vn.2D, Vm.2D` (`0x367`). -/
public theorem arm64RawRel_cmge2d (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x367 ins outs ↔
      ∃ vn vm : BitVec 128,
        ins = [.v128 vn, .v128 vm] ∧
        outs = [.v128 (zipSimdLanes true 64 vn vm (fun a b =>
          if BitVec.ule (b ^^^ 0x8000000000000000#128) (a ^^^ 0x8000000000000000#128)
          then 0xffffffffffffffff#128 else 0#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_cmge2D_iff ins outs)

public theorem arm64RawRel_umaxv8b (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x68a ins outs ↔
      ∃ vn : BitVec 128,
        ins = [.v128 vn] ∧
        outs = [.v128 ((List.range 8).foldl (fun cur i =>
          let lane := (vn >>> (i * 8)) &&& 0xff#128
          if BitVec.ult cur lane then lane else cur) 0#128)] := by
  have hForIn : ∀ (f : Nat → BitVec 128) (xs : List Nat) (init : BitVec 128),
      Id.run (forIn xs init fun i s =>
        if BitVec.ult s (f i) then pure (ForInStep.yield (f i)) else pure (ForInStep.yield s)) =
      xs.foldl (fun cur i => if BitVec.ult cur (f i) then f i else cur) init := by
    intro f xs
    induction xs with
    | nil => intro init; rfl
    | cons x rest ih =>
        intro init
        cases h : BitVec.ult init (f x) <;> simp [h, ih]
  have hEq : ∀ vn : BitVec 128,
      (Id.run do
        let mut cur : BitVec 128 := 0#128
        for i in [0:8] do
          let lane := (vn >>> (i * 8)) &&& 0xff#128
          if BitVec.ult cur lane then
            cur := lane
        return cur) =
      (List.range 8).foldl (fun cur i =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then lane else cur) 0#128 := by
    intro vn
    have hR : List.range' 0 8 = List.range 8 := rfl
    have hE :
        (Id.run do
          let mut cur : BitVec 128 := 0#128
          for i in [0:8] do
            let lane := (vn >>> (i * 8)) &&& 0xff#128
            if BitVec.ult cur lane then
              cur := lane
          return cur) =
        Id.run (forIn (List.range' 0 8) 0#128 fun i s =>
          if BitVec.ult s ((vn >>> (i * 8)) &&& 0xff#128) then
            pure (ForInStep.yield ((vn >>> (i * 8)) &&& 0xff#128))
          else pure (ForInStep.yield s)) := by
      simp [Id.run]
    rw [hE, hR]
    exact hForIn (fun i => (vn >>> (i * 8)) &&& 0xff#128) (List.range 8) 0#128
  rw [arm64RawRel_of_ge_0x100 cfg (by decide) ins outs]
  change arm64RawSimdRel (SimdRawKey.acrossLanes false true 0#2 0b01010#5).toRawId ins outs ↔ _
  rw [arm64RawSimdRel_umaxv8B_iff ins outs]
  simp only [hEq]

public theorem arm64RawRel_dupGpr8b (cfg : Arm64CallCfg) (ins outs : List Val) :
    arm64RawRel cfg 0x1011 ins outs ↔
      ∃ xn : BitVec 64,
        ins = [.int .w64 xn] ∧
        outs = [.v128 (mapSimdLanes false 8 0#128 (fun _ => xn.zeroExtend 128 &&& 0xff#128))] :=
  (arm64RawRel_of_ge_0x100 cfg (by decide) ins outs).trans
    (arm64RawSimdRel_dup8BGpr_iff ins outs)

/-- Single-instruction architectural step for a pure AArch64 island in a DIT-enabled context:
    executes `execInstPure insn s`, projects back the control/sticky status fields (`pc`, `fpsr`)
    excluded from `Arm64Loc` (analogous to x86 `mxcsr` in `IsaIslandSpec`), and records
    `.pc s.pc :: instEffects s s_exec insn`.

    For all `.ditSafe` islands (`AESE`/`AESD`/`AESMC`/`AESIMC`/`PMULL64`/`SHA256H`/`CNT`/
    `SMULH`/`UMULH`), `(execInstPure insn s).fpsr = s.fpsr` holds identically
    (`arm64RawStep_ditSafe_preserves_fpsr`). For saturating/FP islands (`SQADD`, `FDIV`, `FSQRT`),
    downstream `L0 -> L1` lowering existentially abstracts sticky `fpsr` bits inside `regsOwn`. -/
public def arm64RawStep (cfg : Arm64CallCfg) (insn : Instr)
    (s s' : State) (effs : List (AsmCore.Effect RegWidth)) : Prop :=
  let s_exec := execInstPure insn s
  s.status = .Running ∧
  s.dit = true ∧
  cfg.ditEnabled = true ∧
  s' = { s_exec with pc := s.pc, fpsr := s.fpsr } ∧
  effs = .pc s.pc :: instEffects s s_exec insn

/-! ## 5. Soundness Proofs & `IsaIslandSpec` Instance -/

private theorem bitvec5_ne_31_of_lt {x : BitVec 5} (h : x.toNat < 31) :
    (x == 31#5) = false := by
  cases hEq : (x == 31#5)
  · rfl
  · exfalso
    have hx : x = 31#5 := eq_of_beq hEq
    subst hx
    simp at h

private theorem readLoc_ofVReg (s : State) (v : VReg) :
    Arm64Loc.readLoc s (Arm64Loc.ofVReg v) = .v128 (s.readVReg128 v) := by
  simp [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128]

private theorem writeLocs_singleton_ofVReg (s : State) (v : VReg) (val : BitVec 128) :
    Arm64Loc.writeLocs s [(Arm64Loc.ofVReg v, .v128 val)] = s.writeVReg128 v val := by
  simp [Arm64Loc.writeLocs, Arm64Loc.writeLoc, Arm64Loc.ofVReg, CpuState.writeVReg128]

private theorem readLoc_gpr_lt (s : State) (r : BitVec 5) (hr : r.toNat < 31) :
    Arm64Loc.readLoc s (.x ⟨r.toNat, hr⟩) = .int .w64 (s.readReg64 (.gpr r)) := by
  simp [Arm64Loc.readLoc, CpuState.readReg64, bitvec5_ne_31_of_lt hr]

private theorem writeLocs_singleton_gpr_lt (s : State) (r : BitVec 5) (hr : r.toNat < 31)
    (val : BitVec 64) :
    Arm64Loc.writeLocs s [(.x ⟨r.toNat, hr⟩, .int .w64 val)] = s.writeReg64 (.gpr r) val := by
  simp [Arm64Loc.writeLocs, Arm64Loc.writeLoc, CpuState.writeReg64, bitvec5_ne_31_of_lt hr]

private theorem evalAesOp_aesmc_ignore_vd (vd vn : BitVec 128) :
    evalAesOp .AESMC vd vn = evalAesOp .AESMC 0#128 vn := rfl

private theorem evalAesOp_aesimc_ignore_vd (vd vn : BitVec 128) :
    evalAesOp .AESIMC vd vn = evalAesOp .AESIMC 0#128 vn := rfl

private theorem evalCryptoSha3Reg_sha256h (vd vn vm : BitVec 128) :
    evalCryptoSha3Reg 4#3 vd vn vm = .ok (sha256Hash vd vn vm true) := rfl

private theorem evalSimdThreeSameExt_sqadd16B (vd vn vm : BitVec 128) :
    evalSimdThreeSameExt true false 0b00#2 0b00001#5 vd vn vm =
      .ok (zipSimdLanes true 8 vn vm (fun a b =>
        aslSat 8 (simdLaneSInt 8 a + simdLaneSInt 8 b) false)) := by
  rfl

/-- Every output tuple satisfying `arm64RawRel` matches the declared return arity in
    `arm64RawTable`. -/
public theorem arm64RawRel_len (cfg : Arm64CallCfg) (r : RawId) (ins outs : List Val)
    (h : arm64RawRel cfg r ins outs) :
    outs.length = (rawRetTys arm64RawTable r).length := by
  unfold arm64RawRel at h
  unfold rawRetTys arm64RawTable
  cases hId : Arm64RawId.ofRawId? r with
  | none =>
      rw [hId] at h
      exact arm64RawSimdRel_len h
  | some id =>
      rw [hId] at h
      cases id <;> rcases h with ⟨_, h⟩
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, hOut⟩; simp [hOut]
      · rcases h with ⟨_, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, _, hOut⟩; simp [hOut]

/-- Every output tuple satisfying `arm64RawRel` matches the declared return types in
    `arm64RawTable`. -/
public theorem arm64RawRel_tys (cfg : Arm64CallCfg) (r : RawId) (ins outs : List Val)
    (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hTbl : arm64RawTable r = some (eff, timing, retTys))
    (h : arm64RawRel cfg r ins outs) :
    outs.map Val.ty = retTys := by
  unfold arm64RawRel at h
  unfold arm64RawTable at hTbl
  cases hId : Arm64RawId.ofRawId? r with
  | none =>
      rw [hId] at h hTbl
      exact arm64RawSimdRel_tys hTbl h
  | some id =>
      rw [hId] at h hTbl
      cases id <;> simp only [Option.some.injEq, Prod.mk.injEq] at hTbl <;>
        rcases hTbl with ⟨_, _, rfl⟩ <;> rcases h with ⟨_, h⟩
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, hOut⟩; simp [hOut]
      · rcases h with ⟨_, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, hOut⟩; simp [hOut]
      · rcases h with ⟨_, _, _, hOut⟩; simp [hOut]

/-- Every classified island accesses only eligible architectural locations (never `sp`). -/
public theorem arm64RawClassify_eligible (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc)
    (h : arm64RawClassify insn = some (r, inLocs, outLocs)) :
    Arm64Loc.eligibleIslandLocs inLocs = true ∧ Arm64Loc.eligibleIslandLocs outLocs = true := by
  rcases arm64RawClassify_cases h with h | ⟨_, hSimd⟩
  · cases insn with
    | aes op rd rn =>
        cases op <;> simp [arm64RawClassifyLegacy] at h <;>
          rcases h with ⟨_, rfl, rfl⟩ <;>
          simp [Arm64Loc.eligibleIslandLocs, Arm64Loc.isEligibleIslandLoc, Arm64Loc.ofVReg]
    | simdPmull q is64 rm rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨_, rfl, rfl⟩
          simp [Arm64Loc.eligibleIslandLocs, Arm64Loc.isEligibleIslandLoc, Arm64Loc.ofVReg]
        · cases h
    | cryptoSha3Reg opcode rm rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨_, rfl, rfl⟩
          simp [Arm64Loc.eligibleIslandLocs, Arm64Loc.isEligibleIslandLoc, Arm64Loc.ofVReg]
        · cases h
    | simdTwoRegMisc q u size opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨_, rfl, rfl⟩
          simp [Arm64Loc.eligibleIslandLocs, Arm64Loc.isEligibleIslandLoc, Arm64Loc.ofVReg]
        · cases h
    | fpDataProc2 ftype rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨_, rfl, rfl⟩
          simp [Arm64Loc.eligibleIslandLocs, Arm64Loc.isEligibleIslandLoc, Arm64Loc.ofVReg]
        · cases h
    | fpDataProc1 ftype opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨_, rfl, rfl⟩
          simp [Arm64Loc.eligibleIslandLocs, Arm64Loc.isEligibleIslandLoc, Arm64Loc.ofVReg]
        · cases h
    | dataProc3 w op rd rn rm ra =>
        cases w <;> cases op <;> cases rd <;> cases rn <;> cases rm <;>
          simp only [arm64RawClassifyLegacy] at h <;> try cases h
        · split at h
          · split at h
            · split at h
              · rcases Option.some.inj h with ⟨_, rfl, rfl⟩
                simp [Arm64Loc.eligibleIslandLocs, Arm64Loc.isEligibleIslandLoc]
              · cases h
            · cases h
          · cases h
        · split at h
          · split at h
            · split at h
              · rcases Option.some.inj h with ⟨_, rfl, rfl⟩
                simp [Arm64Loc.eligibleIslandLocs, Arm64Loc.isEligibleIslandLoc]
              · cases h
            · cases h
          · cases h
    | simdThreeSame q u size rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨_, rfl, rfl⟩
          simp [Arm64Loc.eligibleIslandLocs, Arm64Loc.isEligibleIslandLoc, Arm64Loc.ofVReg]
        · cases h
    | _ =>
        simp [arm64RawClassifyLegacy] at h
  · exact arm64RawSimd_eligible insn r inLocs outLocs hSimd

/-- Every classified island is registered in `arm64RawTable` with matching output location types. -/
public theorem arm64RawClassify_table_full (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc)
    (h : arm64RawClassify insn = some (r, inLocs, outLocs)) :
    ∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys) ∧
      outLocs.map Arm64Loc.ty = retTys := by
  rcases arm64RawClassify_cases h with h | ⟨_, hSimd⟩
  · cases insn with
    | aes op rd rn =>
        cases op <;> simp [arm64RawClassifyLegacy] at h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;>
          exact ⟨_, _, _, by rfl, rfl⟩
    | simdPmull q is64 rm rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
          exact ⟨_, _, _, by rfl, rfl⟩
        · cases h
    | cryptoSha3Reg opcode rm rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
          exact ⟨_, _, _, by rfl, rfl⟩
        · cases h
    | simdTwoRegMisc q u size opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
          exact ⟨_, _, _, by rfl, rfl⟩
        · cases h
    | fpDataProc2 ftype rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
          exact ⟨_, _, _, by rfl, rfl⟩
        · cases h
    | fpDataProc1 ftype opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
          exact ⟨_, _, _, by rfl, rfl⟩
        · cases h
    | dataProc3 w op rd rn rm ra =>
        cases w <;> cases op <;> cases rd <;> cases rn <;> cases rm <;>
          simp only [arm64RawClassifyLegacy] at h <;> try cases h
        · split at h
          · split at h
            · split at h
              · rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
                exact ⟨_, _, _, by rfl, rfl⟩
              · cases h
            · cases h
          · cases h
        · split at h
          · split at h
            · split at h
              · rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
                exact ⟨_, _, _, by rfl, rfl⟩
              · cases h
            · cases h
          · cases h
    | simdThreeSame q u size rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at h
        split at h
        · rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
          exact ⟨_, _, _, by rfl, rfl⟩
        · cases h
    | _ =>
        simp [arm64RawClassifyLegacy] at h
  · have hGe := arm64RawSimdClassify_disjoint_legacy hSimd
    rcases arm64RawSimd_table_ok insn r inLocs outLocs hSimd with ⟨eff, timing, retTys, hTbl, hTys⟩
    exact ⟨eff, timing, retTys, by rw [arm64RawTable_of_ge_0x100 hGe]; exact hTbl, hTys⟩

/-- Every classified island is registered in `arm64RawTable` with matching output arity. -/
public theorem arm64RawClassify_table (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc)
    (h : arm64RawClassify insn = some (r, inLocs, outLocs)) :
    ∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys) ∧
      outLocs.length = retTys.length := by
  rcases arm64RawClassify_table_full insn r inLocs outLocs h with ⟨eff, timing, retTys, hTbl, hTys⟩
  exact ⟨eff, timing, retTys, hTbl, by simpa using congrArg List.length hTys⟩

/-- Output locations of any classified island match the return types declared in `arm64RawTable`. -/
public theorem arm64RawClassify_outTys (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc) (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawTable r = some (eff, timing, retTys)) :
    outLocs.map Arm64Loc.ty = retTys := by
  rcases arm64RawClassify_table_full insn r inLocs outLocs hCls with
    ⟨eff', timing', retTys', hTbl', hTys⟩
  rw [hTbl] at hTbl'
  cases hTbl'
  exact hTys

private theorem arm64RawClassifyLegacy_sound (cfg : Arm64CallCfg) (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc) (s s' : State) (effs : List (AsmCore.Effect RegWidth))
    (hCls : arm64RawClassifyLegacy insn = some (r, inLocs, outLocs))
    (hStep : arm64RawStep cfg insn s s' effs) :
    ∃ outs,
      arm64RawRel cfg r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      s' = Arm64Loc.writeLocs s (outLocs.zip outs) ∧
      (rawTiming? arm64RawTable r = some .ditSafe →
        ∀ e ∈ effs, match e with | .pc _ => True | _ => False) := by
  rcases hStep with ⟨_, hDit, _, hs', hEffs⟩
  cases insn with
  | aes op rd rn =>
      cases op
      · -- AESE
        simp [arm64RawClassifyLegacy] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        refine ⟨[.v128 (evalAesOp .AESE (s.readVReg128 rd) (s.readVReg128 rn))], ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rd, s.readVReg128 rn, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp [execInstPure, CpuState.advancePC, CpuState.writeVReg128]
        · intro _ e he
          rw [hEffs] at he
          simp [instEffects, instEffectsBase, isDitCovered, hDit] at he
          subst he; trivial
      · -- AESD
        simp [arm64RawClassifyLegacy] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        refine ⟨[.v128 (evalAesOp .AESD (s.readVReg128 rd) (s.readVReg128 rn))], ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rd, s.readVReg128 rn, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp [execInstPure, CpuState.advancePC, CpuState.writeVReg128]
        · intro _ e he
          rw [hEffs] at he
          simp [instEffects, instEffectsBase, isDitCovered, hDit] at he
          subst he; trivial
      · -- AESMC
        simp [arm64RawClassifyLegacy] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        refine ⟨[.v128 (evalAesOp .AESMC 0#128 (s.readVReg128 rn))], ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rn, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp [execInstPure, CpuState.advancePC, CpuState.writeVReg128, evalAesOp_aesmc_ignore_vd]
        · intro _ e he
          rw [hEffs] at he
          simp [instEffects, instEffectsBase, isDitCovered, hDit] at he
          subst he; trivial
      · -- AESIMC
        simp [arm64RawClassifyLegacy] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        refine ⟨[.v128 (evalAesOp .AESIMC 0#128 (s.readVReg128 rn))], ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rn, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp [execInstPure, CpuState.advancePC, CpuState.writeVReg128, evalAesOp_aesimc_ignore_vd]
        · intro _ e he
          rw [hEffs] at he
          simp [instEffects, instEffectsBase, isDitCovered, hDit] at he
          subst he; trivial
  | simdPmull q is64 rm rn rd =>
      simp only [arm64RawClassifyLegacy] at hCls
      split at hCls
      · rename_i hCond
        have ⟨hq, his64⟩ : q = false ∧ is64 = true := by
          cases q <;> cases is64 <;> simp_all
        subst hq; subst his64
        rcases Option.some.inj hCls with ⟨rfl, rfl, rfl⟩
        refine ⟨[.v128 (evalPmull false true (s.readVReg128 rn) (s.readVReg128 rm))], ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rn, s.readVReg128 rm, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp [execInstPure, CpuState.advancePC, CpuState.writeVReg128]
        · intro _ e he
          rw [hEffs] at he
          simp [instEffects, instEffectsBase, isDitCovered, hDit] at he
          subst he; trivial
      · cases hCls
  | cryptoSha3Reg opcode rm rn rd =>
      simp only [arm64RawClassifyLegacy] at hCls
      split at hCls
      · rename_i hCond
        have hOpc : opcode = 4#3 := eq_of_beq hCond
        subst hOpc
        rcases Option.some.inj hCls with ⟨rfl, rfl, rfl⟩
        refine ⟨[.v128 (sha256Hash (s.readVReg128 rd) (s.readVReg128 rn) (s.readVReg128 rm) true)],
          ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rd, s.readVReg128 rn, s.readVReg128 rm, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp only [execInstPure]
          rw [evalCryptoSha3Reg_sha256h]
          simp [applySimdResult, CpuState.advancePC, CpuState.writeVReg128]
        · intro _ e he
          rw [hEffs] at he
          simp [instEffects, instEffectsBase, isDitCovered, hDit] at he
          subst he; trivial
      · cases hCls
  | simdTwoRegMisc q u size opcode rn rd =>
      simp only [arm64RawClassifyLegacy] at hCls
      split at hCls
      · rename_i hCond
        have ⟨hq, hu, hSz, hOpc⟩ : q = true ∧ u = false ∧ size = 0b00#2 ∧ opcode = 0b00101#5 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
          exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
        subst hq; subst hu; subst hSz; subst hOpc
        rcases Option.some.inj hCls with ⟨rfl, rfl, rfl⟩
        let res := mapSimdLanes true 8 (s.readVReg128 rn) (fun a =>
          BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i)))
        refine ⟨[.v128 res], ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rn, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp [execInstPure, CpuState.advancePC, CpuState.writeVReg128, res]
        · intro _ e he
          rw [hEffs] at he
          have hne : (OpTiming.ditSafe == OpTiming.varTime) = false := rfl
          have heq : (OpTiming.ditSafe == OpTiming.ditSafe) = true := rfl
          simp [instEffects, instEffectsBase, isDitCovered, simdTwoRegMiscOpTiming, hDit, hne, heq] at he
          subst he; trivial
      · cases hCls
  | fpDataProc2 ftype rm opcode rn rd =>
      simp only [arm64RawClassifyLegacy] at hCls
      split at hCls
      · rename_i hCond
        have ⟨hFt, hOpc⟩ : ftype = 0b01#2 ∧ opcode = 0b0001#4 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          exact hCond
        subst hFt; subst hOpc
        rcases Option.some.inj hCls with ⟨rfl, rfl, rfl⟩
        let res := (evalFp2Op64 0b0001#4
          ((s.readVReg128 rn).truncate 64) ((s.readVReg128 rm).truncate 64)).zeroExtend 128
        refine ⟨[.v128 res], ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rn, s.readVReg128 rm, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg64,
            CpuState.writeVReg128, CpuState.readVReg64, res]
        · intro hTiming
          simp [rawTiming?, arm64RawTable, Arm64RawId.toRawId, Arm64RawId.ofRawId?] at hTiming
      · cases hCls
  | fpDataProc1 ftype opcode rn rd =>
      simp only [arm64RawClassifyLegacy] at hCls
      split at hCls
      · rename_i hCond
        have ⟨hFt, hOpc⟩ : ftype = 0b01#2 ∧ opcode = 0b000011#6 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          exact hCond
        subst hFt; subst hOpc
        rcases Option.some.inj hCls with ⟨rfl, rfl, rfl⟩
        let res := (evalFp1Op64 0b000011#6 ((s.readVReg128 rn).truncate 64)).zeroExtend 128
        refine ⟨[.v128 res], ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rn, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp [execInstPure, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg64,
            CpuState.writeVReg128, CpuState.readVReg64, res]
        · intro hTiming
          simp [rawTiming?, arm64RawTable, Arm64RawId.toRawId, Arm64RawId.ofRawId?] at hTiming
      · cases hCls
  | dataProc3 w op rd rn rm ra =>
      cases w <;> cases op <;> cases rd <;> cases rn <;> cases rm <;>
        simp only [arm64RawClassifyLegacy] at hCls <;> try cases hCls
      · -- SMULH
        rename_i rdIdx rnIdx rmIdx
        split at hCls
        · rename_i hRd
          split at hCls
          · rename_i hRn
            split at hCls
            · rename_i hRm
              rcases Option.some.inj hCls with ⟨rfl, rfl, rfl⟩
              let res := (((s.readReg64 (.gpr rnIdx)).signExtend 128 *
                (s.readReg64 (.gpr rmIdx)).signExtend 128) >>> 64).truncate 64
              refine ⟨[.int .w64 res], ?_, ?_, ?_⟩
              · refine ⟨s.readReg64 (.gpr rnIdx), s.readReg64 (.gpr rmIdx), ?_, rfl⟩
                simp [readLoc_gpr_lt]
              · rw [hs', List.zip_cons_cons, List.zip_nil_left,
                  writeLocs_singleton_gpr_lt _ _ hRd]
                simp [execInstPure, execDataProc3, CpuState.advancePC, CpuState.writeReg,
                  CpuState.writeReg64, res]
              · intro _ e he
                rw [hEffs] at he
                simp [instEffects, instEffectsBase, isDitCovered, hDit] at he
                subst he; trivial
            · cases hCls
          · cases hCls
        · cases hCls
      · -- UMULH
        rename_i rdIdx rnIdx rmIdx
        split at hCls
        · rename_i hRd
          split at hCls
          · rename_i hRn
            split at hCls
            · rename_i hRm
              rcases Option.some.inj hCls with ⟨rfl, rfl, rfl⟩
              let res := (((s.readReg64 (.gpr rnIdx)).zeroExtend 128 *
                (s.readReg64 (.gpr rmIdx)).zeroExtend 128) >>> 64).truncate 64
              refine ⟨[.int .w64 res], ?_, ?_, ?_⟩
              · refine ⟨s.readReg64 (.gpr rnIdx), s.readReg64 (.gpr rmIdx), ?_, rfl⟩
                simp [readLoc_gpr_lt]
              · rw [hs', List.zip_cons_cons, List.zip_nil_left,
                  writeLocs_singleton_gpr_lt _ _ hRd]
                simp [execInstPure, execDataProc3, CpuState.advancePC, CpuState.writeReg,
                  CpuState.writeReg64, res]
              · intro _ e he
                rw [hEffs] at he
                simp [instEffects, instEffectsBase, isDitCovered, hDit] at he
                subst he; trivial
            · cases hCls
          · cases hCls
        · cases hCls
  | simdThreeSame q u size rm opcode rn rd =>
      simp only [arm64RawClassifyLegacy] at hCls
      split at hCls
      · rename_i hCond
        have ⟨hq, hu, hSz, hOpc⟩ : q = true ∧ u = false ∧ size = 0b00#2 ∧ opcode = 0b00001#5 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
          exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
        subst hq; subst hu; subst hSz; subst hOpc
        rcases Option.some.inj hCls with ⟨rfl, rfl, rfl⟩
        let res := zipSimdLanes true 8 (s.readVReg128 rn) (s.readVReg128 rm) (fun a b =>
          aslSat 8 (simdLaneSInt 8 a + simdLaneSInt 8 b) false)
        refine ⟨[.v128 res], ?_, ?_, ?_⟩
        · refine ⟨s.readVReg128 rn, s.readVReg128 rm, s.readVReg128 rd, ?_, rfl⟩
          simp [readLoc_ofVReg]
        · rw [hs', List.zip_cons_cons, List.zip_nil_left, writeLocs_singleton_ofVReg]
          simp only [execInstPure]
          rw [evalSimdThreeSameExt_sqadd16B]
          cases evalSimdThreeSameExtSatFlags true false 0b00#2 0b00001#5
            (s.readVReg128 rn) (s.readVReg128 rm) <;>
            simp [applySimdSatResult, CpuState.advancePC, CpuState.orFpsr,
              CpuState.writeVReg128, res]
        · intro hTiming
          simp [rawTiming?, arm64RawTable, Arm64RawId.toRawId, Arm64RawId.ofRawId?] at hTiming
      · cases hCls
  | _ =>
      simp [arm64RawClassifyLegacy] at hCls

/-- Soundness of `arm64RawClassify` against single-step `arm64RawStep`, including `FEAT_DIT`
    effect discipline for all `.ditSafe` islands. -/
public theorem arm64RawClassify_sound (cfg : Arm64CallCfg) (insn : Instr) (r : RawId)
    (inLocs outLocs : List Arm64Loc) (s s' : State) (effs : List (AsmCore.Effect RegWidth))
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hStep : arm64RawStep cfg insn s s' effs) :
    ∃ outs,
      arm64RawRel cfg r (inLocs.map (Arm64Loc.readLoc s)) outs ∧
      s' = Arm64Loc.writeLocs s (outLocs.zip outs) ∧
      (rawTiming? arm64RawTable r = some .ditSafe →
        ∀ e ∈ effs, match e with | .pc _ => True | _ => False) := by
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · exact arm64RawClassifyLegacy_sound cfg insn r inLocs outLocs s s' effs hLeg hStep
  · rcases hStep with ⟨hRun, hDit, _, hs', hEffs⟩
    have hGe := arm64RawSimdClassify_disjoint_legacy hSimd
    rcases arm64RawSimd_table_ok insn r inLocs outLocs hSimd with ⟨eff, timing, retTys, hTblSimd, _⟩
    rcases arm64RawSimd_step_sound s hRun hSimd hTblSimd with
      ⟨outs, hRelSimd, hsEq, _, _, _, _, _⟩
    refine ⟨outs, (arm64RawRel_of_ge_0x100 cfg hGe _ _).mpr hRelSimd, hs'.trans hsEq, ?_⟩
    intro hTiming e he
    have hTblFull : arm64RawTable r = some (eff, timing, retTys) := by
      rw [arm64RawTable_of_ge_0x100 hGe]; exact hTblSimd
    have hTimEq : timing = .ditSafe := by
      simp [rawTiming?, hTblFull] at hTiming
      exact hTiming
    subst hTimEq
    have hEffNil := (arm64RawSimd_ditSafe_ctTrace? s hDit hSimd hTblSimd).1
    rw [hEffs, hEffNil] at he
    simp at he
    subst he; trivial

/-- Certified `IsaIslandSpec` instance for pure-only AArch64 islands. -/
public def arm64IslandSpec :
    IsaIslandSpec Instr State Arm64CallCfg Arm64Loc RegWidth where
  table := arm64RawTable
  classify := arm64RawClassify
  rawRel := arm64RawRel
  rawRel_len := arm64RawRel_len
  eligibleLocs := Arm64Loc.eligibleIslandLocs
  readLoc := Arm64Loc.readLoc
  writeLocs := Arm64Loc.writeLocs
  step := arm64RawStep
  classify_eligible := arm64RawClassify_eligible
  classify_table := arm64RawClassify_table
  classify_sound := by
    intro cfg insn r inLocs outLocs s s' effs hCls hStep
    rcases arm64RawClassify_sound cfg insn r inLocs outLocs s s' effs hCls hStep with
      ⟨outs, hRel, hs', hDit⟩
    refine ⟨outs, hRel, hs', fun hT e he => ?_⟩
    have h := hDit hT e he
    cases e <;> exact h

@[simp] public theorem arm64IslandSpec_table : arm64IslandSpec.table = arm64RawTable := by rfl
@[simp] public theorem arm64IslandSpec_classify : arm64IslandSpec.classify = arm64RawClassify := by rfl
@[simp] public theorem arm64IslandSpec_rawRel : arm64IslandSpec.rawRel = arm64RawRel := by rfl
@[simp] public theorem arm64IslandSpec_eligibleLocs :
    arm64IslandSpec.eligibleLocs = Arm64Loc.eligibleIslandLocs := by rfl
@[simp] public theorem arm64IslandSpec_readLoc : arm64IslandSpec.readLoc = Arm64Loc.readLoc := by rfl
@[simp] public theorem arm64IslandSpec_writeLocs :
    arm64IslandSpec.writeLocs = Arm64Loc.writeLocs := by rfl
@[simp] public theorem arm64IslandSpec_step : arm64IslandSpec.step = arm64RawStep := by rfl

/-! ## 6. `FEAT_DIT` Soundness & Timing-Class Corollaries -/

/-- Concrete `FEAT_DIT` soundness corollary: any `.ditSafe` classified AArch64 island step emits
    a constant-time-safe effect trace (`ctTrace? effs = some effs`). -/
public theorem arm64IslandSpec_ditSafe_ctTrace?
    {cfg : Arm64CallCfg} {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}
    {s s' : State} {effs : List (AsmCore.Effect RegWidth)}
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hStep : arm64RawStep cfg insn s s' effs)
    (hDit : rawTiming? arm64RawTable r = some .ditSafe) :
    AsmCore.ctTrace? effs = some effs := by
  exact arm64IslandSpec.ditSafe_ctTrace? hCls hStep hDit

/-- Every running DIT-enabled state admits a concrete `arm64RawStep` for any instruction. -/
public theorem arm64RawStep_exists (cfg : Arm64CallCfg) (insn : Instr) (s : State)
    (hRun : s.status = .Running) (hDit : s.dit = true) (hCfg : cfg.ditEnabled = true) :
    ∃ s' effs, arm64RawStep cfg insn s s' effs :=
  ⟨{ execInstPure insn s with pc := s.pc, fpsr := s.fpsr },
   .pc s.pc :: instEffects s (execInstPure insn s) insn,
   hRun, hDit, hCfg, rfl, rfl⟩

/-- Timing classifications for all `.ditSafe` islands (crypto, integer SIMD `CNT`, `SMULH`/`UMULH`). -/
public theorem rawTiming?_aese : rawTiming? arm64RawTable Arm64RawId.aese.toRawId = some .ditSafe := rfl
public theorem rawTiming?_aesd : rawTiming? arm64RawTable Arm64RawId.aesd.toRawId = some .ditSafe := rfl
public theorem rawTiming?_aesmc : rawTiming? arm64RawTable Arm64RawId.aesmc.toRawId = some .ditSafe := rfl
public theorem rawTiming?_aesimc : rawTiming? arm64RawTable Arm64RawId.aesimc.toRawId = some .ditSafe := rfl
public theorem rawTiming?_pmull64 : rawTiming? arm64RawTable Arm64RawId.pmull64.toRawId = some .ditSafe := rfl
public theorem rawTiming?_sha256h : rawTiming? arm64RawTable Arm64RawId.sha256h.toRawId = some .ditSafe := rfl
public theorem rawTiming?_simdCnt16B : rawTiming? arm64RawTable Arm64RawId.simdCnt16B.toRawId = some .ditSafe := rfl
public theorem rawTiming?_smulh : rawTiming? arm64RawTable Arm64RawId.smulh.toRawId = some .ditSafe := rfl
public theorem rawTiming?_umulh : rawTiming? arm64RawTable Arm64RawId.umulh.toRawId = some .ditSafe := rfl

/-- Timing classification for `.leakInputs` (non-DIT saturating SIMD `SQADD.16B`). -/
public theorem rawTiming?_simdSqadd16B :
    rawTiming? arm64RawTable Arm64RawId.simdSqadd16B.toRawId = some .leakInputs := rfl

/-- Timing classifications for `.varTime` (floating-point `FDIV`/`FSQRT`/`FMUL`/`FNEG`/`FMOV`/`UCVTF`). -/
public theorem rawTiming?_fdivF64 :
    rawTiming? arm64RawTable Arm64RawId.fdivF64.toRawId = some .varTime := rfl
public theorem rawTiming?_fsqrtF64 :
    rawTiming? arm64RawTable Arm64RawId.fsqrtF64.toRawId = some .varTime := rfl
public theorem rawTiming?_fmulF32 :
    rawTiming? arm64RawTable SimdRawKey.fmulF32.toRawId = some .varTime := rfl
public theorem rawTiming?_fmulF64 :
    rawTiming? arm64RawTable SimdRawKey.fmulF64.toRawId = some .varTime := rfl
public theorem rawTiming?_fnegF32 :
    rawTiming? arm64RawTable SimdRawKey.fnegF32.toRawId = some .varTime := rfl
public theorem rawTiming?_fnegF64 :
    rawTiming? arm64RawTable SimdRawKey.fnegF64.toRawId = some .varTime := rfl
public theorem rawTiming?_fmovF32 :
    rawTiming? arm64RawTable SimdRawKey.fmovF32.toRawId = some .varTime := rfl
public theorem rawTiming?_fmovF64 :
    rawTiming? arm64RawTable SimdRawKey.fmovF64.toRawId = some .varTime := rfl
public theorem rawTiming?_ucvtfF32U32 :
    rawTiming? arm64RawTable SimdRawKey.ucvtfF32U32.toRawId = some .varTime := rfl
public theorem rawTiming?_ucvtfF32U64 :
    rawTiming? arm64RawTable SimdRawKey.ucvtfF32U64.toRawId = some .varTime := rfl
public theorem rawTiming?_ucvtfF64U32 :
    rawTiming? arm64RawTable SimdRawKey.ucvtfF64U32.toRawId = some .varTime := rfl
public theorem rawTiming?_ucvtfF64U64 :
    rawTiming? arm64RawTable SimdRawKey.ucvtfF64U64.toRawId = some .varTime := rfl
public theorem rawTiming?_faddF64 :
    rawTiming? arm64RawTable SimdRawKey.faddF64.toRawId = some .varTime := rfl
public theorem rawTiming?_fsubF64 :
    rawTiming? arm64RawTable SimdRawKey.fsubF64.toRawId = some .varTime := rfl
public theorem rawTiming?_scvtfF64S32 :
    rawTiming? arm64RawTable SimdRawKey.scvtfF64S32.toRawId = some .varTime := rfl
public theorem rawTiming?_scvtfF64S64 :
    rawTiming? arm64RawTable SimdRawKey.scvtfF64S64.toRawId = some .varTime := rfl
public theorem rawTiming?_fcvtIntF64 (sf unsigned : Bool) (rmode : BitVec 2) :
    rawTiming? arm64RawTable (SimdRawKey.fcvtIntF64 sf unsigned rmode).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_frintF64 (opc3 : BitVec 3) (hv : frintF64Valid opc3 = true) :
    rawTiming? arm64RawTable (SimdRawKey.frintF64 opc3).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv]
public theorem rawTiming?_fcmpF64 (withZero signalNaN : Bool) :
    rawTiming? arm64RawTable (SimdRawKey.fcmpF64 withZero signalNaN).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_fpFixedToF64 (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) :
    rawTiming? arm64RawTable (SimdRawKey.fpFixedToF64 sf unsigned scale).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv]
public theorem rawTiming?_fcvtzFixedF64 (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) :
    rawTiming? arm64RawTable (SimdRawKey.fcvtzFixedF64 sf unsigned scale).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv]
public theorem rawTiming?_fmovZero :
    rawTiming? arm64RawTable SimdRawKey.fmovZero.toRawId = some .varTime := rfl
public theorem rawTiming?_fmovVD1Zero :
    rawTiming? arm64RawTable SimdRawKey.fmovVD1Zero.toRawId = some .varTime := rfl
public theorem rawTiming?_fabdF32 :
    rawTiming? arm64RawTable SimdRawKey.fabdF32.toRawId = some .varTime := rfl
public theorem rawTiming?_fabdF64 :
    rawTiming? arm64RawTable SimdRawKey.fabdF64.toRawId = some .varTime := rfl
public theorem rawTiming?_simdIntToFpScalar (unsigned is64 : Bool) :
    rawTiming? arm64RawTable (SimdRawKey.simdIntToFpScalar unsigned is64).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_simdFpToIntScalar (unsigned is64 : Bool) :
    rawTiming? arm64RawTable (SimdRawKey.simdFpToIntScalar unsigned is64).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_fabsF32 :
    rawTiming? arm64RawTable SimdRawKey.fabsF32.toRawId = some .varTime := rfl
public theorem rawTiming?_fabsF64 :
    rawTiming? arm64RawTable SimdRawKey.fabsF64.toRawId = some .varTime := rfl
public theorem rawTiming?_fsqrtF32 :
    rawTiming? arm64RawTable SimdRawKey.fsqrtF32.toRawId = some .varTime := rfl
public theorem rawTiming?_fcvt32To64 :
    rawTiming? arm64RawTable SimdRawKey.fcvt32To64.toRawId = some .varTime := rfl
public theorem rawTiming?_fcvt64To32 :
    rawTiming? arm64RawTable SimdRawKey.fcvt64To32.toRawId = some .varTime := rfl
public theorem rawTiming?_scvtfF32S32 :
    rawTiming? arm64RawTable SimdRawKey.scvtfF32S32.toRawId = some .varTime := rfl
public theorem rawTiming?_scvtfF32S64 :
    rawTiming? arm64RawTable SimdRawKey.scvtfF32S64.toRawId = some .varTime := rfl
public theorem rawTiming?_fp2Op (isF64 : Bool) (opcode : BitVec 4) (hv : fp2OpValid opcode = true) :
    rawTiming? arm64RawTable (SimdRawKey.fp2Op isF64 opcode).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv]
public theorem rawTiming?_fp3Op (isF64 o1 o0 : Bool) :
    rawTiming? arm64RawTable (SimdRawKey.fp3Op isF64 o1 o0).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_fmovImm (isF64 : Bool) (imm8 : BitVec 8) :
    rawTiming? arm64RawTable (SimdRawKey.fmovImm isF64 imm8).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_fcvta (isF64 sf unsigned : Bool) :
    rawTiming? arm64RawTable (SimdRawKey.fcvta isF64 sf unsigned).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_fcvtIntF32 (sf unsigned : Bool) (rmode : BitVec 2) :
    rawTiming? arm64RawTable (SimdRawKey.fcvtIntF32 sf unsigned rmode).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_frintF32 (opc3 : BitVec 3) (hv : frintF64Valid opc3 = true) :
    rawTiming? arm64RawTable (SimdRawKey.frintF32 opc3).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv]
public theorem rawTiming?_fcmpF32 (withZero signalNaN : Bool) :
    rawTiming? arm64RawTable (SimdRawKey.fcmpF32 withZero signalNaN).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_fccmp (isF64 : Bool) (cond : BitVec 4) (signalNaN : Bool) (nzcv : BitVec 4) :
    rawTiming? arm64RawTable (SimdRawKey.fccmp isF64 cond signalNaN nzcv).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
public theorem rawTiming?_fpFixedToF32 (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) :
    rawTiming? arm64RawTable (SimdRawKey.fpFixedToF32 sf unsigned scale).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv]
public theorem rawTiming?_fcvtzFixedF32 (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) :
    rawTiming? arm64RawTable (SimdRawKey.fcvtzFixedF32 sf unsigned scale).toRawId = some .varTime := by
  simp [rawTiming?, arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _),
    arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv]

/-- Concrete effect witness for `.leakInputs`: `SQADD Vd.16B, Vn.16B, Vm.16B` is outside
    `FEAT_DIT` (`isDitCovered = false`) and emits `.nonDit` even when `PSTATE.DIT = 1`. -/
public theorem arm64RawStep_simdSqadd16B_nonDit
    {cfg : Arm64CallCfg} {rm rn rd : VReg} {s s' : State} {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg (.simdThreeSame true false 0b00#2 rm 0b00001#5 rn rd) s s' effs) :
    ∃ vals, AsmCore.Effect.nonDit vals ∈ effs := by
  rcases hStep with ⟨_, _, _, _, hEffs⟩
  rw [hEffs]
  refine ⟨vregWords s rn ++ vregWords s rm ++ vregWords s rd, ?_⟩
  simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, vregWords,
    show (simdThreeSameOpTiming true false 0#2 1#5 == OpTiming.ditSafe) = false from rfl,
    show (simdThreeSameOpTiming true false 0#2 1#5 == OpTiming.varTime) = false from rfl]

/-- Concrete effect witness for `.varTime`: `FDIV Dd, Dn, Dm` emits `.varTime`. -/
public theorem arm64RawStep_fdivF64_varTime
    {cfg : Arm64CallCfg} {rm rn rd : VReg} {s s' : State} {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg (.fpDataProc2 0b01#2 rm 0b0001#4 rn rd) s s' effs) :
    AsmCore.Effect.varTime ∈ effs := by
  rcases hStep with ⟨_, _, _, _, hEffs⟩
  rw [hEffs]
  simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals]

/-- Concrete effect witness for `.varTime`: `FSQRT Dd, Dn` emits `.varTime`. -/
public theorem arm64RawStep_fsqrtF64_varTime
    {cfg : Arm64CallCfg} {rn rd : VReg} {s s' : State} {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg (.fpDataProc1 0b01#2 0b000011#6 rn rd) s s' effs) :
    AsmCore.Effect.varTime ∈ effs := by
  rcases hStep with ⟨_, _, _, _, hEffs⟩
  rw [hEffs]
  simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals]

/-- Architectural `fpsr` value produced by `execInstPure insn s` (without resetting sticky flags). -/
public def arm64ExecFpsr (insn : Instr) (s : State) : BitVec 32 :=
  (execInstPure insn s).fpsr

private theorem arm64RawStep_ditSafe_preserves_fpsr_legacy
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} (s : State)
    (hCls : arm64RawClassifyLegacy insn = some (r, inLocs, outLocs))
    (hDit : rawTiming? arm64RawTable r = some .ditSafe) :
    arm64ExecFpsr insn s = s.fpsr := by
  unfold arm64ExecFpsr
  cases insn with
  | aes op rd rn =>
      cases op <;> rfl
  | simdPmull q is64 rm rn rd =>
      cases q <;> cases is64 <;> simp [arm64RawClassifyLegacy] at hCls
      rfl
  | cryptoSha3Reg opcode rm rn rd =>
      by_cases hop : opcode == 4#3
      · have hop' : opcode = 4#3 := eq_of_beq hop
        subst hop'
        rfl
      · simp [arm64RawClassifyLegacy, hop] at hCls
  | simdTwoRegMisc q u size opcode rn rd =>
      by_cases hcond : q && !u && size == 0b00#2 && opcode == 0b00101#5
      · have hq : q = true := by
          cases q <;> simp at hcond; rfl
        have hu : u = false := by
          cases u <;> simp [hq] at hcond; rfl
        have hsz : size = 0b00#2 := by
          simp [hq, hu] at hcond
          exact hcond.1
        have hop : opcode = 0b00101#5 := by
          simp [hq, hu, hsz] at hcond
          exact hcond
        subst hq; subst hu; subst hsz; subst hop
        rfl
      · simp [arm64RawClassifyLegacy, hcond] at hCls
  | fpDataProc2 ftype rm opcode rn rd =>
      by_cases hcond : ftype == 0b01#2 && opcode == 0b0001#4
      · simp [arm64RawClassifyLegacy, hcond] at hCls
        rcases hCls with ⟨rfl, _, _⟩
        simp [rawTiming?_fdivF64] at hDit
      · simp [arm64RawClassifyLegacy, hcond] at hCls
  | fpDataProc1 ftype opcode rn rd =>
      by_cases hcond : ftype == 0b01#2 && opcode == 0b000011#6
      · simp [arm64RawClassifyLegacy, hcond] at hCls
        rcases hCls with ⟨rfl, _, _⟩
        simp [rawTiming?_fsqrtF64] at hDit
      · simp [arm64RawClassifyLegacy, hcond] at hCls
  | dataProc3 w op rd rn rm ra =>
      cases w <;> cases op <;> cases rd <;> cases rn <;> cases rm <;>
        simp [arm64RawClassifyLegacy] at hCls <;> rfl
  | simdThreeSame q u size rm opcode rn rd =>
      by_cases hcond : q && !u && size == 0b00#2 && opcode == 0b00001#5
      · simp [arm64RawClassifyLegacy, hcond] at hCls
        rcases hCls with ⟨rfl, _, _⟩
        simp [rawTiming?_simdSqadd16B] at hDit
      · simp [arm64RawClassifyLegacy, hcond] at hCls
  | _ =>
      simp [arm64RawClassifyLegacy] at hCls

/-- True when a `.ditSafe` `Arm64Raw` island leaves `s.fpsr` unchanged under `execInstPure`
    (true for all legacy `.ditSafe` islands `< 0x100` and all non-saturating `Arm64RawSimd`
    `.ditSafe` islands; false only for `SQDMULH`/`SQRDMULH`, `opcode = 22`). -/
@[expose] public def arm64RawPreservesFpsr (r : RawId) : Bool :=
  if r < 0x100 then true else arm64RawSimdPreservesFpsr r

/-- Every non-saturating `.ditSafe` classified AArch64 island leaves `s.fpsr` unchanged under
    `execInstPure` (so the `fpsr` projection in `arm64RawStep` is a no-op). -/
public theorem arm64RawStep_ditSafe_preserves_fpsr
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} (s : State)
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hDit : rawTiming? arm64RawTable r = some .ditSafe)
    (hFpsr : arm64RawPreservesFpsr r = true := by decide) :
    arm64ExecFpsr insn s = s.fpsr := by
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · exact arm64RawStep_ditSafe_preserves_fpsr_legacy s hLeg hDit
  · have hGe := arm64RawSimdClassify_disjoint_legacy hSimd
    rcases arm64RawSimd_table_ok insn r inLocs outLocs hSimd with ⟨eff, timing, retTys, hTblSimd, _⟩
    have hTblFull : arm64RawTable r = some (eff, timing, retTys) := by
      rw [arm64RawTable_of_ge_0x100 hGe]; exact hTblSimd
    have hTimEq : timing = .ditSafe := by
      simp [rawTiming?, hTblFull] at hDit
      exact hDit
    subst hTimEq
    have hFpsrSimd : arm64RawSimdPreservesFpsr r = true := by
      simpa [arm64RawPreservesFpsr, Nat.not_lt.mpr hGe] using hFpsr
    exact arm64RawSimd_ditSafe_preserves_fpsr s hSimd hTblSimd hFpsrSimd

/-- `arm64RawRel` is independent of the caller configuration `cfg`. -/
public theorem arm64RawRel_cfg_irrel (cfg1 cfg2 : Arm64CallCfg) (r : RawId) (ins outs : List Val) :
    arm64RawRel cfg1 r ins outs → arm64RawRel cfg2 r ins outs :=
  id

/-- Direct constructor for `arm64RawStep` from `execInstPure` under `s.status = .Running`,
    `s.dit = true`, and `cfg.ditEnabled = true`. -/
public theorem arm64RawStep_mk (cfg : Arm64CallCfg) (insn : Instr) (s : State)
    (hRun : s.status = .Running) (hDit : s.dit = true) (hCfg : cfg.ditEnabled = true) :
    arm64RawStep cfg insn s
      { execInstPure insn s with pc := s.pc, fpsr := s.fpsr }
      (.pc s.pc :: instEffects s (execInstPure insn s) insn) :=
  ⟨hRun, hDit, hCfg, rfl, rfl⟩

/-! ## 7. `IslandMachineBridge` & `Arm64.ExecAtEff` Bridge Lemmas -/

private inductive ClassifiedArm64Raw :
    Instr → RawId → List Arm64Loc → List Arm64Loc → Prop where
  | aese (rd rn : VReg) :
      ClassifiedArm64Raw (.aes .AESE rd rn) Arm64RawId.aese.toRawId
        [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn] [Arm64Loc.ofVReg rd]
  | aesd (rd rn : VReg) :
      ClassifiedArm64Raw (.aes .AESD rd rn) Arm64RawId.aesd.toRawId
        [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn] [Arm64Loc.ofVReg rd]
  | aesmc (rd rn : VReg) :
      ClassifiedArm64Raw (.aes .AESMC rd rn) Arm64RawId.aesmc.toRawId
        [Arm64Loc.ofVReg rn] [Arm64Loc.ofVReg rd]
  | aesimc (rd rn : VReg) :
      ClassifiedArm64Raw (.aes .AESIMC rd rn) Arm64RawId.aesimc.toRawId
        [Arm64Loc.ofVReg rn] [Arm64Loc.ofVReg rd]
  | pmull64 (rm rn rd : VReg) :
      ClassifiedArm64Raw (.simdPmull false true rm rn rd) Arm64RawId.pmull64.toRawId
        [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm] [Arm64Loc.ofVReg rd]
  | sha256h (rm rn rd : VReg) :
      ClassifiedArm64Raw (.cryptoSha3Reg 4#3 rm rn rd) Arm64RawId.sha256h.toRawId
        [Arm64Loc.ofVReg rd, Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm] [Arm64Loc.ofVReg rd]
  | simdCnt16B (rn rd : VReg) :
      ClassifiedArm64Raw (.simdTwoRegMisc true false 0b00#2 0b00101#5 rn rd)
        Arm64RawId.simdCnt16B.toRawId [Arm64Loc.ofVReg rn] [Arm64Loc.ofVReg rd]
  | fdivF64 (rm rn rd : VReg) :
      ClassifiedArm64Raw (.fpDataProc2 0b01#2 rm 0b0001#4 rn rd) Arm64RawId.fdivF64.toRawId
        [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm] [Arm64Loc.ofVReg rd]
  | fsqrtF64 (rn rd : VReg) :
      ClassifiedArm64Raw (.fpDataProc1 0b01#2 0b000011#6 rn rd) Arm64RawId.fsqrtF64.toRawId
        [Arm64Loc.ofVReg rn] [Arm64Loc.ofVReg rd]
  | smulh (rd rn rm : BitVec 5) (ra : Reg)
      (hRd : rd.toNat < 31) (hRn : rn.toNat < 31) (hRm : rm.toNat < 31) :
      ClassifiedArm64Raw (.dataProc3 .W64 .SMULH (.gpr rd) (.gpr rn) (.gpr rm) ra)
        Arm64RawId.smulh.toRawId
        [.x ⟨rn.toNat, hRn⟩, .x ⟨rm.toNat, hRm⟩] [.x ⟨rd.toNat, hRd⟩]
  | umulh (rd rn rm : BitVec 5) (ra : Reg)
      (hRd : rd.toNat < 31) (hRn : rn.toNat < 31) (hRm : rm.toNat < 31) :
      ClassifiedArm64Raw (.dataProc3 .W64 .UMULH (.gpr rd) (.gpr rn) (.gpr rm) ra)
        Arm64RawId.umulh.toRawId
        [.x ⟨rn.toNat, hRn⟩, .x ⟨rm.toNat, hRm⟩] [.x ⟨rd.toNat, hRd⟩]
  | simdSqadd16B (rm rn rd : VReg) :
      ClassifiedArm64Raw (.simdThreeSame true false 0b00#2 rm 0b00001#5 rn rd)
        Arm64RawId.simdSqadd16B.toRawId
        [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd] [Arm64Loc.ofVReg rd]

private theorem classifiedArm64Raw_of_classify {insn : Instr} {r : RawId}
    {inLocs outLocs : List Arm64Loc}
    (h : arm64RawClassifyLegacy insn = some (r, inLocs, outLocs)) :
    ClassifiedArm64Raw insn r inLocs outLocs := by
  cases insn with
  | aes op rd rn =>
      cases op <;> simp only [arm64RawClassifyLegacy, Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl, rfl⟩
      · exact .aese rd rn
      · exact .aesd rd rn
      · exact .aesmc rd rn
      · exact .aesimc rd rn
  | simdPmull q is64 rm rn rd =>
      simp only [arm64RawClassifyLegacy] at h
      split at h
      · rename_i hCond
        have ⟨hq, his64⟩ : q = false ∧ is64 = true := by
          cases q <;> cases is64 <;> simp_all
        subst hq; subst his64
        rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
        exact .pmull64 rm rn rd
      · cases h
  | cryptoSha3Reg opcode rm rn rd =>
      simp only [arm64RawClassifyLegacy] at h
      split at h
      · rename_i hCond
        have hOpc : opcode = 4#3 := eq_of_beq hCond
        subst hOpc
        rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
        exact .sha256h rm rn rd
      · cases h
  | simdTwoRegMisc q u size opcode rn rd =>
      simp only [arm64RawClassifyLegacy] at h
      split at h
      · rename_i hCond
        have ⟨hq, hu, hSz, hOpc⟩ : q = true ∧ u = false ∧ size = 0b00#2 ∧ opcode = 0b00101#5 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
          exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
        subst hq; subst hu; subst hSz; subst hOpc
        rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
        exact .simdCnt16B rn rd
      · cases h
  | fpDataProc2 ftype rm opcode rn rd =>
      simp only [arm64RawClassifyLegacy] at h
      split at h
      · rename_i hCond
        have ⟨hFt, hOpc⟩ : ftype = 0b01#2 ∧ opcode = 0b0001#4 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          exact hCond
        subst hFt; subst hOpc
        rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
        exact .fdivF64 rm rn rd
      · cases h
  | fpDataProc1 ftype opcode rn rd =>
      simp only [arm64RawClassifyLegacy] at h
      split at h
      · rename_i hCond
        have ⟨hFt, hOpc⟩ : ftype = 0b01#2 ∧ opcode = 0b000011#6 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          exact hCond
        subst hFt; subst hOpc
        rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
        exact .fsqrtF64 rn rd
      · cases h
  | dataProc3 w op rd rn rm ra =>
      cases w <;> cases op <;> cases rd <;> cases rn <;> cases rm <;>
        simp only [arm64RawClassifyLegacy] at h <;> try cases h
      · rename_i rdIdx rnIdx rmIdx
        split at h
        · rename_i hRd
          split at h
          · rename_i hRn
            split at h
            · rename_i hRm
              rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
              exact .smulh rdIdx rnIdx rmIdx ra hRd hRn hRm
            · cases h
          · cases h
        · cases h
      · rename_i rdIdx rnIdx rmIdx
        split at h
        · rename_i hRd
          split at h
          · rename_i hRn
            split at h
            · rename_i hRm
              rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
              exact .umulh rdIdx rnIdx rmIdx ra hRd hRn hRm
            · cases h
          · cases h
        · cases h
  | simdThreeSame q u size rm opcode rn rd =>
      simp only [arm64RawClassifyLegacy] at h
      split at h
      · rename_i hCond
        have ⟨hq, hu, hSz, hOpc⟩ : q = true ∧ u = false ∧ size = 0b00#2 ∧ opcode = 0b00001#5 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
          exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
        subst hq; subst hu; subst hSz; subst hOpc
        rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
        exact .simdSqadd16B rm rn rd
      · cases h
  | _ =>
      simp [arm64RawClassifyLegacy] at h

/-- Every `.ditSafe` classified AArch64 island emits strictly `[.pc s.pc]` under `arm64RawStep`. -/
public theorem arm64RawStep_ditSafe_effs
    {cfg : Arm64CallCfg} {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}
    {s s' : State} {effs : List (AsmCore.Effect RegWidth)}
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hTiming : rawTiming? arm64RawTable r = some .ditSafe)
    (hStep : arm64RawStep cfg insn s s' effs) :
    effs = [.pc s.pc] := by
  rcases hStep with ⟨_, hDit, _, _, hEffs⟩
  rw [hEffs]
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · cases classifiedArm64Raw_of_classify hLeg <;>
      simp [rawTiming?, arm64RawTable, Arm64RawId.toRawId, Arm64RawId.ofRawId?] at hTiming
    all_goals
      simp [instEffects, instEffectsBase, isDitCovered, simdTwoRegMiscOpTiming, hDit,
        show (OpTiming.ditSafe == OpTiming.varTime) = false from rfl,
        show (OpTiming.ditSafe == OpTiming.ditSafe) = true from rfl]
  · have hGe := arm64RawSimdClassify_disjoint_legacy hSimd
    rcases arm64RawSimd_table_ok insn r inLocs outLocs hSimd with ⟨eff, timing, retTys, hTblSimd, _⟩
    have hTblFull : arm64RawTable r = some (eff, timing, retTys) := by
      rw [arm64RawTable_of_ge_0x100 hGe]; exact hTblSimd
    have hTimEq : timing = .ditSafe := by
      simp [rawTiming?, hTblFull] at hTiming
      exact hTiming
    subst hTimEq
    rw [(arm64RawSimd_ditSafe_ctTrace? s hDit hSimd hTblSimd).1]

/-- Every `.leakInputs` classified AArch64 island emits `.pc s.pc` followed by `.nonDit` over
    the flattened 64-bit words of its classified input locations under `arm64RawStep`. -/
public theorem arm64RawStep_leakInputs_effs
    {cfg : Arm64CallCfg} {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}
    {s s' : State} {effs : List (AsmCore.Effect RegWidth)}
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hTiming : rawTiming? arm64RawTable r = some .leakInputs)
    (hStep : arm64RawStep cfg insn s s' effs) :
    effs = [.pc s.pc, .nonDit ((inLocs.map (Arm64Loc.readLoc s)).flatMap fun
      | .int _ v => [v.zeroExtend 64]
      | .v128 v => [v.truncate 64, (v >>> 64).truncate 64]
      | .bool b => [if b then 1#64 else 0#64])] := by
  rcases hStep with ⟨_, _, _, _, hEffs⟩
  rw [hEffs]
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · cases classifiedArm64Raw_of_classify hLeg <;>
      simp [rawTiming?, arm64RawTable, Arm64RawId.toRawId, Arm64RawId.ofRawId?] at hTiming
    simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, vregWords,
      readLoc_ofVReg, CpuState.readVReg128,
      show (simdThreeSameOpTiming true false 0#2 1#5 == OpTiming.ditSafe) = false from rfl,
      show (simdThreeSameOpTiming true false 0#2 1#5 == OpTiming.varTime) = false from rfl]
  · have hGe := arm64RawSimdClassify_disjoint_legacy hSimd
    rcases arm64RawSimd_table_ok insn r inLocs outLocs hSimd with ⟨eff, timing, retTys, hTblSimd, _⟩
    have hTblFull : arm64RawTable r = some (eff, timing, retTys) := by
      rw [arm64RawTable_of_ge_0x100 hGe]; exact hTblSimd
    have hTimEq : timing = .leakInputs := by
      simp [rawTiming?, hTblFull] at hTiming
      exact hTiming
    subst hTimEq
    rw [arm64RawSimd_leakInputs_effs s hSimd hTblSimd]
    rfl

/-- Every classified AArch64 island advances `pc` by `4`, keeps status `.Running`, and preserves
    memory, TLS, OS state, exclusive-failure schedule, and `PSTATE.DIT` under `execInstPure`. -/
public theorem arm64RawClassify_execInstPure_env
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} (s : State)
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hRun : s.status = .Running) :
    let s' := execInstPure insn s
    s'.status = .Running ∧
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.tpidrEl0 = s.tpidrEl0 ∧
    s'.brkStart = s.brkStart ∧
    s'.brk = s.brk ∧
    s'.physMemAvail = s.physMemAvail ∧
    s'.fs = s.fs ∧
    s'.trace = s.trace ∧
    s'.sigActions = s.sigActions ∧
    s'.sigAltStack = s.sigAltStack ∧
    s'.sigMask = s.sigMask ∧
    s'.sigPending = s.sigPending ∧
    s'.exclFails = s.exclFails ∧
    s'.dit = s.dit := by
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · cases classifiedArm64Raw_of_classify hLeg with
    | sha256h rm rn rd =>
        simp only [execInstPure]
        rw [evalCryptoSha3Reg_sha256h]
        simp [applySimdResult, CpuState.advancePC, CpuState.writeVReg128,
          CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs, CpuState.trace,
          CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending, hRun]
    | simdSqadd16B rm rn rd =>
        simp only [execInstPure]
        rw [evalSimdThreeSameExt_sqadd16B]
        cases evalSimdThreeSameExtSatFlags true false 0b00#2 0b00001#5
            (s.readVReg128 rn) (s.readVReg128 rm) <;>
          simp [applySimdSatResult, CpuState.advancePC, CpuState.orFpsr, CpuState.writeVReg128,
            CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs, CpuState.trace,
            CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending, hRun]
    | aese rd rn | aesd rd rn | aesmc rd rn | aesimc rd rn | pmull64 rm rn rd
    | simdCnt16B rn rd | fdivF64 rm rn rd | fsqrtF64 rn rd
    | smulh rd rn rm ra hRd hRn hRm | umulh rd rn rm ra hRd hRn hRm =>
        simp [execInstPure, execDataProc3, CpuState.advancePC, CpuState.orFpsr,
          CpuState.writeVReg128, CpuState.writeVReg64, CpuState.writeReg, CpuState.writeReg64,
          CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs, CpuState.trace,
          CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask, CpuState.sigPending, hRun]
  · exact arm64RawSimd_execInstPure_env s hSimd hRun

/-- Register-bank determinism for classified AArch64 islands: `execInstPure` depends only on
    `AtomSep.MachineRegs.ofState`. -/
public theorem arm64RawClassify_machineRegs_eq
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} {s₁ s₂ : State}
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hRun₁ : s₁.status = .Running) (hRun₂ : s₂.status = .Running)
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂) :
    AtomSep.MachineRegs.ofState (execInstPure insn s₁) =
      AtomSep.MachineRegs.ofState (execInstPure insn s₂) := by
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · have hV128 : ∀ v : VReg, s₁.readVReg128 v = s₂.readVReg128 v := fun v => by
      rw [← AtomSep.MachineRegs.readVReg128_ofState, ← AtomSep.MachineRegs.readVReg128_ofState, hRegs]
    have hV64 : ∀ v : VReg, s₁.readVReg64 v = s₂.readVReg64 v := fun v => by
      rw [← AtomSep.MachineRegs.readVReg64_ofState, ← AtomSep.MachineRegs.readVReg64_ofState, hRegs]
    have hR64 : ∀ reg : Reg, s₁.readReg64 reg = s₂.readReg64 reg := fun reg => by
      rw [← AtomSep.MachineRegs.readReg64_ofState, ← AtomSep.MachineRegs.readReg64_ofState, hRegs]
    cases classifiedArm64Raw_of_classify hLeg with
    | sha256h rm rn rd =>
        simp only [execInstPure]
        rw [evalCryptoSha3Reg_sha256h, evalCryptoSha3Reg_sha256h]
        simp [applySimdResult, hV128, hRegs]
    | simdSqadd16B rm rn rd =>
        simp only [execInstPure]
        rw [evalSimdThreeSameExt_sqadd16B, evalSimdThreeSameExt_sqadd16B, hV128 rn, hV128 rm]
        cases evalSimdThreeSameExtSatFlags true false 0b00#2 0b00001#5
            (s₂.readVReg128 rn) (s₂.readVReg128 rm) <;>
          simp [applySimdSatResult, hRegs]
    | aese rd rn | aesd rd rn | aesmc rd rn | aesimc rd rn | pmull64 rm rn rd
    | simdCnt16B rn rd | fdivF64 rm rn rd | fsqrtF64 rn rd
    | smulh rd rn rm ra hRd hRn hRm | umulh rd rn rm ra hRd hRn hRm =>
        simp [execInstPure, execDataProc3, hV128, hV64, hR64, hRegs]
  · exact arm64RawSimd_machineRegs_eq hSimd hRun₁ hRun₂ hRegs

private theorem vregs_read_eq_of_readLoc_eq {s₁ s₂ : State}
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) (v : VReg) :
    s₁.vregs.read v = s₂.vregs.read v := by
  have h := hLoc (Arm64Loc.ofVReg v)
  rw [readLoc_ofVReg, readLoc_ofVReg] at h
  exact Val.v128.inj h

private theorem vregWords_eq_of_readLoc_eq {s₁ s₂ : State}
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) (v : VReg) :
    vregWords s₁ v = vregWords s₂ v := by
  simp [vregWords, vregs_read_eq_of_readLoc_eq hLoc v]

private theorem readReg64_eq_of_readLoc_eq {s₁ s₂ : State}
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) (reg : Reg) :
    s₁.readReg64 reg = s₂.readReg64 reg := by
  cases reg with
  | xzr => rfl
  | sp =>
      have h := hLoc .sp
      simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h
      exact h
  | gpr idx =>
      by_cases hlt : idx.toNat < 31
      · have h := hLoc (.x ⟨idx.toNat, hlt⟩)
        rw [readLoc_gpr_lt s₁ idx hlt, readLoc_gpr_lt s₂ idx hlt] at h
        simpa using h
      · have h31 : idx = 31#5 := by
          apply BitVec.eq_of_toNat_eq
          have := idx.isLt
          simp only [BitVec.toNat_ofNat]
          omega
        subst h31
        rfl

/-- Architectural effect-trace determinism for classified AArch64 islands: `instEffects` depends
    only on `PSTATE.DIT` and the tracked `Arm64Loc` values. -/
public theorem arm64RawClassify_instEffects_eq
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc} {s₁ s₂ : State}
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (_hRun₁ : s₁.status = .Running) (_hRun₂ : s₂.status = .Running)
    (hDit : s₁.dit = s₂.dit)
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) :
    instEffects s₁ (execInstPure insn s₁) insn =
      instEffects s₂ (execInstPure insn s₂) insn := by
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · cases classifiedArm64Raw_of_classify hLeg with
    | smulh rd rn rm ra hRd hRn hRm | umulh rd rn rm ra hRd hRn hRm =>
        simp only [instEffects, instEffectsBase, isDitCovered, nonDitDataVals,
          hDit, readReg64_eq_of_readLoc_eq hLoc]
        rfl
    | aese rd rn | aesd rd rn | aesmc rd rn | aesimc rd rn | pmull64 rm rn rd
    | sha256h rm rn rd | simdCnt16B rn rd | fdivF64 rm rn rd | fsqrtF64 rn rd
    | simdSqadd16B rm rn rd =>
        simp only [instEffects, instEffectsBase, isDitCovered, simdTwoRegMiscOpTiming,
          simdThreeSameOpTiming, nonDitDataVals, hDit, vregWords_eq_of_readLoc_eq hLoc]
        rfl
  · exact arm64RawSimd_instEffects_eq hSimd _hRun₁ _hRun₂ hDit hLoc

/-- Public unfolding equivalence for `arm64RawStep` across `module` boundaries. -/
public theorem arm64RawStep_iff (cfg : Arm64CallCfg) (insn : Instr)
    (s s' : State) (effs : List (AsmCore.Effect RegWidth)) :
    arm64RawStep cfg insn s s' effs ↔
      s.status = .Running ∧
      s.dit = true ∧
      cfg.ditEnabled = true ∧
      s' = { execInstPure insn s with pc := s.pc, fpsr := s.fpsr } ∧
      effs = .pc s.pc :: instEffects s (execInstPure insn s) insn :=
  Iff.rfl

private theorem machineRegs_writeGpr_setFpsr (rb : AtomSep.MachineRegs)
    (f : BitVec 32) (idx : BitVec 5) (val : BitVec 64) :
    ({ rb with fpsr := f } : AtomSep.MachineRegs).writeGpr idx val =
      { rb.writeGpr idx val with fpsr := f } := by
  unfold AtomSep.MachineRegs.writeGpr
  split <;> rfl

/-- Sticky `FPSR` independence for classified AArch64 islands: changing `s.fpsr` prior to
    `execInstPure` leaves all non-`fpsr` fields of `AtomSep.MachineRegs.ofState` identical. -/
public theorem arm64RawClassify_execInstPure_setFpsr
    {insn : Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}
    (s : State) (fpsr : BitVec 32)
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs)) :
    AtomSep.MachineRegs.ofState (execInstPure insn { s with fpsr := fpsr }) =
      { AtomSep.MachineRegs.ofState (execInstPure insn s) with
        fpsr := (execInstPure insn { s with fpsr := fpsr }).fpsr } := by
  rcases arm64RawClassify_cases hCls with hLeg | ⟨_, hSimd⟩
  · have hOf : AtomSep.MachineRegs.ofState { s with fpsr := fpsr } =
        { AtomSep.MachineRegs.ofState s with fpsr := fpsr } := rfl
    have hV128 : ∀ v : VReg, ({ s with fpsr := fpsr } : State).readVReg128 v = s.readVReg128 v :=
      fun _ => rfl
    have hV64 : ∀ v : VReg, ({ s with fpsr := fpsr } : State).readVReg64 v = s.readVReg64 v :=
      fun _ => rfl
    have hR64 : ∀ reg : Reg, ({ s with fpsr := fpsr } : State).readReg64 reg = s.readReg64 reg :=
      fun _ => rfl
    cases classifiedArm64Raw_of_classify hLeg with
    | sha256h rm rn rd =>
        simp only [execInstPure, hV128]
        rw [evalCryptoSha3Reg_sha256h]
        simp only [applySimdResult, AtomSep.MachineRegs.ofState_advancePC,
          AtomSep.MachineRegs.ofState_writeVReg128, hOf, AtomSep.MachineRegs.writeVReg128]
        rfl
    | simdSqadd16B rm rn rd =>
        simp only [execInstPure, hV128]
        rw [evalSimdThreeSameExt_sqadd16B]
        cases evalSimdThreeSameExtSatFlags true false 0b00#2 0b00001#5
            (s.readVReg128 rn) (s.readVReg128 rm) <;>
          (simp only [applySimdSatResult]; rfl)
    | smulh rd rn rm ra hRd hRn hRm | umulh rd rn rm ra hRd hRn hRm =>
        simp only [execInstPure, execDataProc3, hR64,
          AtomSep.MachineRegs.ofState_advancePC, AtomSep.MachineRegs.ofState_writeReg,
          AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64, hOf,
          machineRegs_writeGpr_setFpsr]
        rfl
    | aese rd rn | aesd rd rn | aesmc rd rn | aesimc rd rn | pmull64 rm rn rd
    | simdCnt16B rn rd | fdivF64 rm rn rd | fsqrtF64 rn rd =>
        simp [execInstPure, hV128, hV64, hOf, AtomSep.MachineRegs.orFpsr,
          AtomSep.MachineRegs.writeVReg128, AtomSep.MachineRegs.writeVReg64]
        all_goals rfl
  · exact arm64RawSimd_execInstPure_setFpsr s fpsr hSimd

end ProofLib.Arm64.V4
