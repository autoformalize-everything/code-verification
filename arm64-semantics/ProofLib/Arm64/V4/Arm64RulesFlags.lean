/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64L0Machine

import ProofLib.Core.V4.Core.Eval
import ProofLib.BV.FlagsCore
import ProofLib.Effects.Theory
import ProofLib.IPM.Dsl

/-!
# AArch64 `L0 → L1` Flag-Setting, Carry, & Conditional-Select Rules (`ProofLib.Arm64.V4.Arm64RulesFlags`)

Decidable Cert 1 checker (`checkArm64FlagsInsn`) and soundness theorem
(`checkArm64FlagsInsn_sound`) for AArch64 exploded-flag and branchless conditional instructions
(`Role::Proof`, 0 TCB):
- `ADDS` / `CMN` and `SUBS` / `CMP` (immediate, shifted register, extended register)
- `ANDS` / `BICS` / `TST` (immediate and shifted register)
- `ADC` / `ADCS` and `SBC` / `SBCS` (with AArch64 inverted-borrow `boolNot` carry-polarity bridge)
- `CCMP` / `CCMN` (register and immediate, branchless via `arm64CondOps` + `CorePureOp.select`)
- `CSEL` / `CSINC` / `CSINV` / `CSNEG` (branchless via `arm64CondOps` + `CorePureOp.select`)
- `FCSEL` (`S32`/`D64` erased-mode branchless select via `arm64CondOps` + `select .v128` + scalar bitcast or `insertLane128 64 64`)
-/

namespace ProofLib.Arm64.V4

local instance (priority := high) : DecidableEq Arm64Loc := arm64LocDecEq

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1

public section

/-- Symbolic reference to an SSA value within a pure-op sequence emitted for one instruction:
    either an existing variable in the pre-sequence environment (`base`) or the `k`-th pushed op
    result (`step`, 0-indexed). -/
inductive FlagHandle where
  | base (v : VarId)
  | step (k : Nat)
  deriving Repr

@[expose] section
deriving instance DecidableEq for FlagHandle
end

/-- Convert a `FlagHandle` into a De Bruijn `VarId` at push depth `depth`. -/
@[expose] def FlagHandle.toVar (depth : Nat) : FlagHandle → VarId
  | .base v => v + depth
  | .step k => depth - 1 - k

/-- Accumulator for a non-division pure L1 op sequence (stored in reverse execution order). -/
structure FlagEmit where
  opsRev : List Op := []
  depth : Nat := 0
  deriving Repr

/-- Append one `Op.pure` op to `e`, returning the updated accumulator and handle to its result. -/
@[expose] def FlagEmit.push (e : FlagEmit) (pop : CorePureOp) (args : List FlagHandle) :
    FlagEmit × FlagHandle :=
  let op := Op.pure pop (args.map (·.toVar e.depth))
  ({ opsRev := op :: e.opsRev, depth := e.depth + 1 }, .step e.depth)

/-- True when `r` is the architectural zero register (`XZR` or `.gpr 31#5`). -/
@[expose] def isArm64ZeroReg : Reg → Bool
  | .xzr => true
  | .gpr idx => idx == 31#5
  | .sp => false

/-- Emit ops reading architectural register `r` at integer width `w` (`W64` reuses `LocMap`;
    narrower widths truncate from 64 bits; zero register emits constant `0`). -/
@[expose] def emitReadReg (e : FlagEmit) (m : LocMap Arm64Loc) (r : Reg) (w : W) :
    Option (FlagEmit × FlagHandle) :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  match arm64RegOrSpLoc? r with
  | none =>
      some (e.push (.const w (BitVec.ofNat w.bits 0)) [])
  | some loc =>
      match LocMap.lookup m loc with
      | none => none
      | some v =>
          if arm64WEq w .w64 then some (e, .base v)
          else some (e.push (.trunc .w64 w) [.base v])

/-- Map AArch64 `ShiftType` to V4 `BinOp`. -/
@[expose] def shiftTypeToBinOp : ShiftType → BinOp
  | .LSL => .shl
  | .LSR => .lshr
  | .ASR => .ashr
  | .ROR => .ror

/-- Emit ops shifting `val` at width `w` by `shift` and `amount` (no-op when `amount = 0`). -/
@[expose] def emitShift (e : FlagEmit) (w : W) (val : FlagHandle)
    (shift : ShiftType) (amount : Nat) : FlagEmit × FlagHandle :=
  if amount == 0 then (e, val)
  else
    let p1 := e.push (.const w (BitVec.ofNat w.bits amount)) []
    p1.1.push (.bin (shiftTypeToBinOp shift) w) [val, p1.2]

/-- Source integer width extracted by AArch64 `ExtendType`. -/
@[expose] def extendSrcW (ext : ExtendType) (dstW : W) : W :=
  match ext with
  | .UXTB | .SXTB => .w8 | .UXTH | .SXTH => .w16 | .UXTW | .SXTW => .w32 | .UXTX | .SXTX => dstW

/-- Whether an AArch64 `ExtendType` sign-extends (as opposed to zero-extending). -/
@[expose] def extendSigned : ExtendType → Bool
  | .UXTB | .UXTH | .UXTW | .UXTX => false
  | .SXTB | .SXTH | .SXTW | .SXTX => true

/-- Emit ops reading and sign- or zero-extending register `rm` to width `dstW`. -/
@[expose] def emitExtend (e : FlagEmit) (m : LocMap Arm64Loc) (rm : Reg)
    (ext : ExtendType) (dstW : W) : Option (FlagEmit × FlagHandle) :=
  let srcW := extendSrcW ext dstW
  match emitReadReg e m rm srcW with
  | none => none
  | some (e1, raw) =>
      if arm64WEq srcW dstW then some (e1, raw)
      else if extendSigned ext then some (e1.push (.sext srcW dstW) [raw])
      else some (e1.push (.zext srcW dstW) [raw])

/-- Emit optional 32-to-64 zero-extension and return the GPR location update for destination `rd`.
    Returns `none` if `rd = .sp` (flag-setting, carry, and csel instructions cannot target `SP`). -/
@[expose] def emitWriteGpr (e : FlagEmit) (rd : Reg) (w : W) (val : FlagHandle) :
    Option (FlagEmit × List (Arm64Loc × FlagHandle)) :=
  match arm64GprLoc? rd with
  | some dst =>
      if arm64WEq w .w64 then some (e, [(dst, val)])
      else
        let p1 := e.push (.zext w .w64) [val]
        some (p1.1, [(dst, p1.2)])
  | none =>
      if isArm64ZeroReg rd then some (e, []) else none

/-- Emit `N` (`slt res 0`) and `Z` (`eq res 0`) flag computations at width `w`. -/
@[expose] def emitNZFlags (e : FlagEmit) (w : W) (res : FlagHandle) :
    FlagEmit × FlagHandle × FlagHandle :=
  let p1 := e.push (.const w (BitVec.ofNat w.bits 0)) []
  let p2 := p1.1.push (.cmp .slt w) [res, p1.2]
  let p3 := p2.1.push (.cmp .eq w) [res, p1.2]
  (p3.1, p2.2, p3.2)

/-- Emit `ADDS`/`CMN` (`isSub = false`) or `SUBS`/`CMP` (`isSub = true`) result, GPR write, and
    all four exploded flags `(flagN, flagZ, flagC, flagV)`. -/
@[expose] def emitAddSubFlags (e : FlagEmit) (w : W) (isSub : Bool) (rd : Reg)
    (lhs rhs : FlagHandle) : Option (FlagEmit × List (Arm64Loc × FlagHandle)) :=
  let p1 := e.push (.bin (if isSub then .sub else .add) w) [lhs, rhs]
  match emitWriteGpr p1.1 rd w p1.2 with
  | none => none
  | some (e2, gprUpd) =>
      let nz := emitNZFlags e2 w p1.2
      if isSub then
        let pC := nz.1.push (.cmp .uge w) [lhs, rhs]
        let pV := pC.1.push (.ovf .subS w) [lhs, rhs]
        some (pV.1, gprUpd ++ [(.flagN, nz.2.1), (.flagZ, nz.2.2), (.flagC, pC.2), (.flagV, pV.2)])
      else
        let pC := nz.1.push (.ovf .addU w) [lhs, rhs]
        let pV := pC.1.push (.ovf .addS w) [lhs, rhs]
        some (pV.1, gprUpd ++ [(.flagN, nz.2.1), (.flagZ, nz.2.2), (.flagC, pC.2), (.flagV, pV.2)])

/-- Emit `ANDS`/`TST` (`invertRhs = false`) or `BICS` (`invertRhs = true`) result, GPR write, and
    exploded flags `(N, Z, false, false)`. -/
@[expose] def emitLogicalFlags (e : FlagEmit) (w : W) (invertRhs : Bool) (rd : Reg)
    (lhs rhs : FlagHandle) : Option (FlagEmit × List (Arm64Loc × FlagHandle)) :=
  let p1 := if invertRhs then e.push (.un .not w) [rhs] else (e, rhs)
  let p2 := p1.1.push (.bin .and w) [lhs, p1.2]
  match emitWriteGpr p2.1 rd w p2.2 with
  | none => none
  | some (e3, gprUpd) =>
      let nz := emitNZFlags e3 w p2.2
      let pF := nz.1.push (.constBool false) []
      some (pF.1, gprUpd ++ [(.flagN, nz.2.1), (.flagZ, nz.2.2), (.flagC, pF.2), (.flagV, pF.2)])

/-- Emit `ADC`/`ADCS`/`SBC`/`SBCS` with AArch64 inverted-borrow `boolNot` bridge on `SBC`/`SBCS`. -/
@[expose] def emitAddSubCarry (e : FlagEmit) (w : W) (op : AddSubOp) (rd : Reg)
    (lhs rhs cIn : FlagHandle) : Option (FlagEmit × List (Arm64Loc × FlagHandle)) :=
  let isSub := match op with | .SUB | .SUBS => true | .ADD | .ADDS => false
  if !isSub then
    let p1 := e.push (.adc w) [lhs, rhs, cIn]
    match emitWriteGpr p1.1 rd w p1.2 with
    | none => none
    | some (e2, gprUpd) =>
        if op.setsFlags then
          let pC := e2.push (.adcCarry w) [lhs, rhs, cIn]
          let pV := pC.1.push (.adcOvf w) [lhs, rhs, cIn]
          let nz := emitNZFlags pV.1 w p1.2
          some (nz.1, gprUpd ++ [(.flagN, nz.2.1), (.flagZ, nz.2.2), (.flagC, pC.2), (.flagV, pV.2)])
        else some (e2, gprUpd)
  else
    let pB := e.push .boolNot [cIn]
    let pS := pB.1.push (.sbb w) [lhs, rhs, pB.2]
    match emitWriteGpr pS.1 rd w pS.2 with
    | none => none
    | some (e3, gprUpd) =>
        if op.setsFlags then
          let pBo := e3.push (.sbbBorrow w) [lhs, rhs, pB.2]
          let pCo := pBo.1.push .boolNot [pBo.2]
          let pVo := pCo.1.push (.sbbOvf w) [lhs, rhs, pB.2]
          let nz := emitNZFlags pVo.1 w pS.2
          some (nz.1, gprUpd ++ [(.flagN, nz.2.1), (.flagZ, nz.2.2), (.flagC, pCo.2), (.flagV, pVo.2)])
        else some (e3, gprUpd)

/-- Emit branchless `CCMP`/`CCMN` (`ccmp32`/`ccmp64`/`ccmn32`/`ccmn64`) flag selection from
    `condH`, comparison operands `(lhs, rhs)`, and 4-bit immediate fallback `nzcv`. -/
@[expose] def emitCondCompareFlags (e : FlagEmit) (w : W) (isSub : Bool)
    (condH lhs rhs : FlagHandle) (nzcv : BitVec 4) :
    FlagEmit × List (Arm64Loc × FlagHandle) :=
  let p1 := e.push (.bin (if isSub then .sub else .add) w) [lhs, rhs]
  let nz := emitNZFlags p1.1 w p1.2
  let p3 :=
    if isSub then
      let p3a := nz.1.push (.cmp .uge w) [lhs, rhs]
      let p3b := p3a.1.push (.ovf .subS w) [lhs, rhs]
      (p3b.1, p3a.2, p3b.2)
    else
      let p3a := nz.1.push (.ovf .addU w) [lhs, rhs]
      let p3b := p3a.1.push (.ovf .addS w) [lhs, rhs]
      (p3b.1, p3a.2, p3b.2)
  let p4 := p3.1.push (.constBool (nzcv.getLsbD 3)) []
  let p5 := p4.1.push (.constBool (nzcv.getLsbD 2)) []
  let p6 := p5.1.push (.constBool (nzcv.getLsbD 1)) []
  let p7 := p6.1.push (.constBool (nzcv.getLsbD 0)) []
  let p8 := p7.1.push (.select .bool) [condH, nz.2.1, p4.2]
  let p9 := p8.1.push (.select .bool) [condH, nz.2.2, p5.2]
  let p10 := p9.1.push (.select .bool) [condH, p3.2.1, p6.2]
  let p11 := p10.1.push (.select .bool) [condH, p3.2.2, p7.2]
  (p11.1, [(.flagN, p8.2), (.flagZ, p9.2), (.flagC, p10.2), (.flagV, p11.2)])

/-- Emit branchless `CSEL`/`CSINC`/`CSINV`/`CSNEG` false-arm calculation, `select`, and GPR write. -/
@[expose] def emitCondSelect (e : FlagEmit) (w : W) (op : CondSelectOp) (rd : Reg)
    (condH tVal mVal : FlagHandle) : Option (FlagEmit × List (Arm64Loc × FlagHandle)) :=
  let p1 := match op with
    | .CSEL => (e, mVal)
    | .CSINC =>
        let p1a := e.push (.const w (BitVec.ofNat w.bits 1)) []
        p1a.1.push (.bin .add w) [mVal, p1a.2]
    | .CSINV => e.push (.un .not w) [mVal]
    | .CSNEG => e.push (.un .neg w) [mVal]
  let p2 := p1.1.push (.select (.int w)) [condH, tVal, p1.2]
  emitWriteGpr p2.1 rd w p2.2

/-- Emit branchless `FCSEL Dd, Dn, Dm, cond` (`ftype = 0b01#2`): selects between `Vn` and `Vm`
    at `.v128` and zeros bits `[64, 128)` via `insertLane128 64 64` with `const128 0#128`,
    matching `writeVReg64 rd`. -/
@[expose] def emitFpCondSelect64 (e : FlagEmit) (rd : VReg)
    (condH tVal mVal : FlagHandle) : FlagEmit × List (Arm64Loc × FlagHandle) :=
  let pSel := e.push (.select .v128) [condH, tVal, mVal]
  let pZero := pSel.1.push (.const128 0#128) []
  let pRes := pZero.1.push (.insertLane128 64 64) [pSel.2, pZero.2]
  (pRes.1, [(Arm64Loc.ofVReg rd, pRes.2)])

/-- Kernel-reducible predicate testing `lm = LeakModel.erased`. -/
@[expose] def isErasedLeakModel : LeakModel → Bool
  | .erased => true
  | .traced => false

/-- Apply symbolic location updates after pushing `depth` pure ops onto `m`. -/
@[expose] def applyFlagLocUpdates (m : LocMap Arm64Loc) (depth : Nat)
    (updates : List (Arm64Loc × FlagHandle)) : LocMap Arm64Loc :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  updates.foldl (fun acc p => LocMap.set acc p.1 (p.2.toVar depth)) (LocMap.shift m depth)

/-- Finalize a flag/select rule: verify `ops` matches `prefixOps ++ e.opsRev.reverse`, check
    callee-saved and return-address disjointness for all written locations, and update `st.locMap`. -/
@[expose] def finishFlagRule (cc : CallConv Arm64Loc) (st : Arm64StepState) (ops : List Op)
    (prefixOps : List Op) (mBase : LocMap Arm64Loc) (e : FlagEmit)
    (updates : List (Arm64Loc × FlagHandle)) : Option Arm64StepState :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  let writtenLocs := updates.map Prod.fst
  if arm64OpsEq ops (prefixOps ++ e.opsRev.reverse) &&
      PreservedMap.disjointInReg st.savedMap writtenLocs &&
      retAddrDisjoint (some .x30) cc st.retState writtenLocs then
    some { st with locMap := applyFlagLocUpdates mBase e.depth updates }
  else
    none

/-- Scalar bitcast raw-ID pair `(v128ToScalar, scalarToV128)` for `FCSEL` (`S32` / `D64`). -/
@[expose] def fcselBitcastIds? (ftype : BitVec 2) : Option (RawId × RawId) :=
  if ftype == 0b00#2 then some (0x106, 0x102)
  else if ftype == 0b01#2 then some (0x107, 0x103)
  else none

/-- Decidable `L0 → L1` Cert 1 checker for AArch64 flag-setting, carry, and branchless conditional
    instructions (`ADDS`/`CMN`, `SUBS`/`CMP`, `ANDS`/`BICS`/`TST`, `ADC`/`ADCS`/`SBC`/`SBCS`,
    `CCMP`/`CCMN` (`ccmp32`/`ccmp64`/`ccmn32`/`ccmn64`),
    `CSEL`/`CSINC`/`CSINV`/`CSNEG` (`csel32`/`csel64`/`csinc32`/`csinc64`/`csinv32`/`csinv64`/`csneg32`/`csneg64`),
    and erased-mode `FCSEL`) across `.W32`/`.W64` and `LeakModel`. -/
@[expose] def checkArm64FlagsInsn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match insn with
  | .addSubImm w op rd rn imm12 shift12 =>
      if !op.setsFlags then none
      else
        let w' := arm64RegWidthToW w
        match emitReadReg {} st.locMap rn w' with
        | none => none
        | some (e1, lhs) =>
            let imm64 : BitVec 64 :=
              if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
            let p2 := e1.push (.const w' (imm64.truncate w'.bits)) []
            match emitAddSubFlags p2.1 w' (op == .SUBS) rd lhs p2.2 with
            | none => none
            | some (e3, updates) => finishFlagRule cc st ops [] st.locMap e3 updates
  | .addSubShift w op rd rn rm shift amount =>
      if !op.setsFlags then none
      else
        let w' := arm64RegWidthToW w
        match emitReadReg {} st.locMap rn w' with
        | none => none
        | some (e1, lhs) =>
            match emitReadReg e1 st.locMap rm w' with
            | none => none
            | some (e2, rhsRaw) =>
                let p3 := emitShift e2 w' rhsRaw shift amount
                match emitAddSubFlags p3.1 w' (op == .SUBS) rd lhs p3.2 with
                | none => none
                | some (e4, updates) => finishFlagRule cc st ops [] st.locMap e4 updates
  | .addSubExt w op rd rn rm ext amount =>
      if !op.setsFlags then none
      else
        let w' := arm64RegWidthToW w
        if !(decide (amount < w'.bits)) then none
        else
          match emitReadReg {} st.locMap rn w' with
          | none => none
          | some (e1, lhs) =>
              match emitExtend e1 st.locMap rm ext w' with
              | none => none
              | some (e2, rhsExt) =>
                  let p3 := emitShift e2 w' rhsExt .LSL amount
                  match emitAddSubFlags p3.1 w' (op == .SUBS) rd lhs p3.2 with
                  | none => none
                  | some (e4, updates) => finishFlagRule cc st ops [] st.locMap e4 updates
  | .logicalImm w op rd rn mask =>
      match op with
      | .ANDS | .BICS =>
          let w' := arm64RegWidthToW w
          match emitReadReg {} st.locMap rn w' with
          | none => none
          | some (e1, lhs) =>
              let p2 := e1.push (.const w' (mask.truncate w'.bits)) []
              match emitLogicalFlags p2.1 w' (op == .BICS) rd lhs p2.2 with
              | none => none
              | some (e3, updates) => finishFlagRule cc st ops [] st.locMap e3 updates
      | _ => none
  | .logicalShift w op rd rn rm shift amount =>
      match op with
      | .ANDS | .BICS =>
          let w' := arm64RegWidthToW w
          match emitReadReg {} st.locMap rn w' with
          | none => none
          | some (e1, lhs) =>
              match emitReadReg e1 st.locMap rm w' with
              | none => none
              | some (e2, rhsRaw) =>
                  let p3 := emitShift e2 w' rhsRaw shift amount
                  match emitLogicalFlags p3.1 w' (op == .BICS) rd lhs p3.2 with
                  | none => none
                  | some (e4, updates) => finishFlagRule cc st ops [] st.locMap e4 updates
      | _ => none
  | .addSubCarry w op rd rn rm =>
      let w' := arm64RegWidthToW w
      match emitReadReg {} st.locMap rn w' with
      | none => none
      | some (e1, lhs) =>
          match emitReadReg e1 st.locMap rm w' with
          | none => none
          | some (e2, rhs) =>
              match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .flagC with
              | none => none
              | some cVar =>
                  match emitAddSubCarry e2 w' op rd lhs rhs (.base cVar) with
                  | none => none
                  | some (e3, updates) => finishFlagRule cc st ops [] st.locMap e3 updates
  | .condCompareReg w isSub rn rm nzcv cond =>
      let w' := arm64RegWidthToW w
      match arm64CondOps cond st.locMap with
      | none => none
      | some (cOps, condVar) =>
          let m1 := LocMap.shift st.locMap cOps.length
          match emitReadReg {} m1 rn w' with
          | none => none
          | some (e1, lhs) =>
              match emitReadReg e1 m1 rm w' with
              | none => none
              | some (e2, rhs) =>
                  let p3 := emitCondCompareFlags e2 w' isSub (.base condVar) lhs rhs nzcv
                  finishFlagRule cc st ops cOps m1 p3.1 p3.2
  | .condCompareImm w isSub rn imm5 nzcv cond =>
      let w' := arm64RegWidthToW w
      match arm64CondOps cond st.locMap with
      | none => none
      | some (cOps, condVar) =>
          let m1 := LocMap.shift st.locMap cOps.length
          match emitReadReg {} m1 rn w' with
          | none => none
          | some (e1, lhs) =>
              let p2 := e1.push (.const w' (imm5.zeroExtend w'.bits)) []
              let p3 := emitCondCompareFlags p2.1 w' isSub (.base condVar) lhs p2.2 nzcv
              finishFlagRule cc st ops cOps m1 p3.1 p3.2
  | .condSelect w op rd rn rm cond =>
      let w' := arm64RegWidthToW w
      match arm64CondOps cond st.locMap with
      | none => none
      | some (cOps, condVar) =>
          let m1 := LocMap.shift st.locMap cOps.length
          match emitReadReg {} m1 rn w' with
          | none => none
          | some (e1, tVal) =>
              match emitReadReg e1 m1 rm w' with
              | none => none
              | some (e2, mVal) =>
                  match emitCondSelect e2 w' op rd (.base condVar) tVal mVal with
                  | none => none
                  | some (e3, updates) => finishFlagRule cc st ops cOps m1 e3 updates
  | .fpCondSelect ftype rm cond rn rd =>
      match lm with
      | .traced => none
      | .erased =>
          match fcselBitcastIds? ftype with
          | none => none
          | some (toScalarId, fromScalarId) =>
              match arm64CondOps (CondCode.ofBits cond) st.locMap with
              | none => none
              | some (cOps, condVar) =>
                  let m1 := LocMap.shift st.locMap cOps.length
                  match @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rn),
                        @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rm) with
                  | some rnVar, some rmVar =>
                      let dst := Arm64Loc.ofVReg rd
                      let expOps : List Op :=
                        cOps ++
                          [ Op.pure (.select .v128) [condVar, rnVar, rmVar]
                          , Op.isaRaw toScalarId [0]
                          , Op.isaRaw fromScalarId [0]
                          ]
                      if arm64OpsEq ops expOps &&
                          !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst &&
                          @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] then
                        some { st with
                          locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m1 3) dst 0 }
                      else if ftype == 0b01#2 then
                        let p1 := emitFpCondSelect64 {} rd (.base condVar) (.base rnVar) (.base rmVar)
                        finishFlagRule cc st ops cOps m1 p1.1 p1.2
                      else none
                  | _, _ => none
  | _ => none

end -- public section

/-! ## Private Bitvector & Flag Equivalence Lemmas -/

private theorem bv_slt_zero_eq_msb {n : Nat} (x : BitVec n) :
    x.slt (BitVec.ofNat n 0) = x.msb := by
  simp only [BitVec.slt, BitVec.toInt_zero, BitVec.msb_eq_toInt]

private theorem addWithCarry_fst_eq {n : Nat} (x y : BitVec n) (c : Bool) :
    (AtomSep.AddWithCarry x y c).1 = x + y + BitVec.ofNat n (if c then 1 else 0) := by
  simp only [AtomSep.AddWithCarry]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  · rw [Nat.zero_mod, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ (n + 1)),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ (n + 1)),
      Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ (n + 1)),
      Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ (n + 1)),
      Nat.add_comm y.toNat x.toNat, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  · have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (n + 1)),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ (n + 1)),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ (n + 1)),
      Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ (n + 1)),
      Nat.mod_eq_of_lt (by omega : 1 + (y.toNat + x.toNat) < 2 ^ (n + 1)),
      show 1 + (y.toNat + x.toNat) = x.toNat + y.toNat + 1 by omega]
    rw [Nat.add_mod (x.toNat + y.toNat) 1]

private theorem addWithCarry_c_eq_evalAdcCarry (w : W) (x y : BitVec w.bits) (c : Bool) :
    (AtomSep.AddWithCarry x y c).2.c = evalAdcCarry w x y c := by
  have hx := x.isLt
  have hy := y.isLt
  have hpow : 2 ^ (w.bits + 1) = 2 * 2 ^ w.bits := by rw [Nat.pow_succ]; omega
  simp only [AtomSep.AddWithCarry, evalAdcCarry, BitVec.msb_eq_decide,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, Nat.add_sub_cancel]
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true, BitVec.toNat_ofNat]
  · rw [Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ (w.bits + 1)),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ (w.bits + 1)),
      Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ (w.bits + 1)),
      Nat.zero_mod, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ (w.bits + 1))]
    apply decide_eq_decide.mpr; omega
  · have hpos : 0 < 2 ^ w.bits := Nat.two_pow_pos w.bits
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (w.bits + 1)),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ (w.bits + 1)),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ (w.bits + 1)),
      Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ (w.bits + 1)),
      Nat.mod_eq_of_lt (by omega : 1 + (y.toNat + x.toNat) < 2 ^ (w.bits + 1))]
    apply decide_eq_decide.mpr; omega

private theorem bv_toInt_not_eq {n : Nat} (hn : 0 < n) (y : BitVec n) :
    (~~~y).toInt = -y.toInt - 1 := by
  rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, BitVec.toNat_not, BitVec.msb_not]
  have hy := y.isLt
  have h1 : 1 ≤ 2 ^ n := Nat.two_pow_pos n
  have hcast : ((2 ^ n - 1 - y.toNat : Nat) : Int) = (2 ^ n : Nat) - 1 - (y.toNat : Int) := by
    omega
  cases y.msb <;> simp [hn, hcast] <;> omega

private theorem toNat_signExtend_succ {n : Nat} (_hn : 0 < n) (x : BitVec n) :
    (x.signExtend (n + 1)).toNat = if 2 ^ (n - 1) ≤ x.toNat then x.toNat + 2 ^ n else x.toNat := by
  have hx := x.isLt
  have h1 : (x.signExtend (n + 1)).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have h2 := BitVec.toInt_eq_msb_cond (x.signExtend (n + 1))
  have h3 := BitVec.toInt_eq_msb_cond x
  have hmsb1 : (x.signExtend (n + 1)).msb = x.msb := by
    rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, h1]
  have hmsbX : x.msb = decide (2 ^ (n - 1) ≤ x.toNat) := BitVec.msb_eq_decide x
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  by_cases h : 2 ^ (n - 1) ≤ x.toNat
  · have hmx : x.msb = true := by rw [hmsbX, decide_eq_true h]
    have hm : (x.signExtend (n + 1)).msb = true := by rw [hmsb1, hmx]
    rw [hm] at h2; rw [hmx] at h3
    simp only [↓reduceIte, h] at h2 h3 ⊢; omega
  · have hmx : x.msb = false := by rw [hmsbX, decide_eq_false h]
    have hm : (x.signExtend (n + 1)).msb = false := by rw [hmsb1, hmx]
    rw [hm] at h2; rw [hmx] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, h] at h2 h3 ⊢; omega

private theorem bne_decide_eq_decide {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : ((P ∧ ¬Q) ∨ (¬P ∧ Q)) ↔ R) : (decide P != decide Q) = decide R := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq] at h ⊢ <;> exact h

private theorem addWithCarry_v_eq_evalAdcOvf (w : W) (x y : BitVec w.bits) (c : Bool) :
    (AtomSep.AddWithCarry x y c).2.v = evalAdcOvf w x y c := by
  by_cases hxm : 2 ^ (w.bits - 1) ≤ x.toNat <;> by_cases hym : 2 ^ (w.bits - 1) ≤ y.toNat <;>
    cases w <;> cases c <;> (
      have hx := x.isLt; have hy := y.isLt
      have hxi := BitVec.toInt_eq_msb_cond x; have hyi := BitVec.toInt_eq_msb_cond y
      rw [BitVec.msb_eq_decide] at hxi hyi
      have hsx := toNat_signExtend_succ (by decide : 0 < _) x
      have hsy := toNat_signExtend_succ (by decide : 0 < _) y
      dsimp only [W.bits] at hx hy hxm hym
      simp only [AtomSep.AddWithCarry, evalAdcOvf, W.bits, BitVec.msb_eq_decide,
        BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
        hsx, hsy, hxi, hyi, hxm, hym, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true] at ⊢
      clear hsx hsy hxi hyi
      apply bne_decide_eq_decide; omega)

private theorem addWithCarry_not_c_eq_not_evalSbbBorrow (w : W) (x y : BitVec w.bits) (c : Bool) :
    (AtomSep.AddWithCarry x (~~~y) c).2.c = !(evalSbbBorrow w x y (!c)) := by
  rw [addWithCarry_c_eq_evalAdcCarry]
  simp only [evalAdcCarry, evalSbbBorrow, BitVec.toNat_not]
  have hx := x.isLt; have hy := y.isLt
  cases c
  · by_cases h : x.toNat < y.toNat + 1 <;> simp [h] <;> omega
  · by_cases h : x.toNat < y.toNat <;> simp [h] <;> omega

private theorem addWithCarry_not_v_eq_evalSbbOvf (w : W) (x y : BitVec w.bits) (c : Bool) :
    (AtomSep.AddWithCarry x (~~~y) c).2.v = evalSbbOvf w x y (!c) := by
  rw [addWithCarry_v_eq_evalAdcOvf]
  simp only [evalAdcOvf, evalSbbOvf, bv_toInt_not_eq w.bits_pos]
  cases c <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;>
    apply decide_eq_decide.mpr <;> omega

private theorem evalAdcCarry_false_eq_addU (w : W) (x y : BitVec w.bits) :
    evalAdcCarry w x y false = evalOvfPred .addU w x y := by
  simp [evalAdcCarry, evalOvfPred]

private theorem evalAdcOvf_false_eq_addS (w : W) (x y : BitVec w.bits) :
    evalAdcOvf w x y false = evalOvfPred .addS w x y := by
  simp [evalAdcOvf, evalOvfPred]

private theorem not_evalSbbBorrow_false_eq_uge (w : W) (x y : BitVec w.bits) :
    (!(evalSbbBorrow w x y false)) = evalCmpPred .uge w x y := by
  simp only [evalSbbBorrow, evalCmpPred, BitVec.ule]
  by_cases h : x.toNat < y.toNat <;> simp [h] <;> omega

private theorem evalSbbOvf_false_eq_subS (w : W) (x y : BitVec w.bits) :
    evalSbbOvf w x y false = evalOvfPred .subS w x y := by
  simp [evalSbbOvf, evalOvfPred]

private theorem setWidth32_add_one (x : BitVec 32) :
    (x.setWidth 64 + 1#64).setWidth 32 = x + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem evalCorePureOp_ovf (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (p : OvfPred) (w : W) (x y : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.ovf p w) [.int w x, .int w y] = .bool (evalOvfPred p w x y) := by
  simp [evalCorePureOp, Val.asInt]

private theorem evalCorePureOp_cmp (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (p : CmpPred) (w : W) (x y : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.cmp p w) [.int w x, .int w y] = .bool (evalCmpPred p w x y) := by
  simp [evalCorePureOp, Val.asInt]

private theorem evalCorePureOp_adcCarry (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (x y : BitVec w.bits) (c : Bool) :
    evalCorePureOp symAddr ab tls (.adcCarry w) [.int w x, .int w y, .bool c] = .bool (evalAdcCarry w x y c) := by
  simp [evalCorePureOp, Val.asInt, Val.asBool]

private theorem evalCorePureOp_adcOvf (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (x y : BitVec w.bits) (c : Bool) :
    evalCorePureOp symAddr ab tls (.adcOvf w) [.int w x, .int w y, .bool c] = .bool (evalAdcOvf w x y c) := by
  simp [evalCorePureOp, Val.asInt, Val.asBool]

private theorem evalCorePureOp_sbbBorrow (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (x y : BitVec w.bits) (b : Bool) :
    evalCorePureOp symAddr ab tls (.sbbBorrow w) [.int w x, .int w y, .bool b] = .bool (evalSbbBorrow w x y b) := by
  simp [evalCorePureOp, Val.asInt, Val.asBool]

private theorem evalCorePureOp_sbbOvf (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (x y : BitVec w.bits) (b : Bool) :
    evalCorePureOp symAddr ab tls (.sbbOvf w) [.int w x, .int w y, .bool b] = .bool (evalSbbOvf w x y b) := by
  simp [evalCorePureOp, Val.asInt, Val.asBool]

private theorem evalCorePureOp_boolNot (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (b : Bool) :
    evalCorePureOp symAddr ab tls .boolNot [.bool b] = .bool (!b) := by
  simp [evalCorePureOp, Val.asBool]

/-! ## Private `FlagEmit` Evaluation & `wpOps` Infrastructure -/

private inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : All2 R [] []
  | cons {a b xs ys} : R a b → All2 R xs ys → All2 R (a :: xs) (b :: ys)

private theorem All2.append {α β : Type} {R : α → β → Prop} {xs1 xs2 ys1 ys2}
    (h1 : All2 R xs1 ys1) (h2 : All2 R xs2 ys2) : All2 R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

private theorem All2.imp {α β : Type} {R S : α → β → Prop} {xs ys}
    (h : All2 R xs ys) (f : ∀ a b, R a b → S a b) : All2 S xs ys := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (f _ _ ha) ih

private def allNonDivRev : List Op → Bool
  | [] => true
  | .pure pop _ :: rest => !pop.isDiv && allNonDivRev rest
  | _ :: _ => false

private def evalPureRev (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (opsRev : List Op) (env0 : List Val) : List Val :=
  match opsRev with
  | [] => env0
  | .pure pop args :: rest =>
      let env1 := evalPureRev symAddr ab tls rest env0
      evalCorePureOp symAddr ab tls pop (envGetList env1 args) :: env1
  | _ :: rest => evalPureRev symAddr ab tls rest env0

private theorem evalPureRev_eq_append (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (opsRev : List Op) (env0 : List Val)
    (hnd : allNonDivRev opsRev = true) :
    ∃ pushed : List Val, pushed.length = opsRev.length ∧
      evalPureRev symAddr ab tls opsRev env0 = pushed ++ env0 := by
  induction opsRev with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons op rest ih =>
      cases op with
      | pure pop args =>
          simp only [allNonDivRev, Bool.and_eq_true, Bool.not_eq_true'] at hnd
          obtain ⟨p, hlen, heq⟩ := ih hnd.2
          exact ⟨evalCorePureOp symAddr ab tls pop (envGetList (p ++ env0) args) :: p,
            by simp [hlen], by simp [evalPureRev, heq]⟩
      | _ => simp [allNonDivRev] at hnd

private theorem wpOps_reverse_eq (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (opsRev : List Op) (env0 : List Val) (k : List Val → AtomSep.SepProp)
    (hnd : allNonDivRev opsRev = true) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit opsRev.reverse env0 k =
      k (evalPureRev (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) opsRev env0) := by
  induction opsRev generalizing k with
  | nil => rfl
  | cons op rest ih =>
      cases op with
      | pure pop args =>
          simp only [allNonDivRev, Bool.and_eq_true, Bool.not_eq_true'] at hnd
          rw [List.reverse_cons]
          have hApp := wpOps_append arm64V4Arch lm envCtx cfg ab onExit rest.reverse [Op.pure pop args] env0 k
          rw [hApp, ih _ hnd.2]
          simp only [wpOps, wpOp_pure_nonDiv_eq arm64V4Arch lm envCtx cfg ab onExit pop args _ k hnd.1, evalPureRev]
      | _ => simp [allNonDivRev] at hnd

private def FlagHandle.valid (depth : Nat) : FlagHandle → Prop
  | .base _ => True
  | .step k => k < depth

private def EmitOk (e : FlagEmit) : Prop :=
  e.depth = e.opsRev.length ∧ allNonDivRev e.opsRev = true

private theorem emitOk_empty : EmitOk ({} : FlagEmit) := ⟨rfl, rfl⟩

private def HVal (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (env0 : List Val) (e : FlagEmit) (h : FlagHandle) (v : Val) : Prop :=
  h.valid e.depth ∧
  envGet (evalPureRev symAddr ab tls e.opsRev env0) (h.toVar e.depth) = v

private theorem emit_push_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e : FlagEmit) (pop : CorePureOp)
    (args : List FlagHandle) (argVals : List Val)
    (hok : EmitOk e) (hnd : pop.isDiv = false)
    (hargs : All2 (HVal symAddr ab tls env0 e) args argVals) :
    let res := e.push pop args
    EmitOk res.1 ∧
    (∀ h v, HVal symAddr ab tls env0 e h v → HVal symAddr ab tls env0 res.1 h v) ∧
    HVal symAddr ab tls env0 res.1 res.2 (evalCorePureOp symAddr ab tls pop argVals) := by
  dsimp only [FlagEmit.push]
  have hArgEq : envGetList (evalPureRev symAddr ab tls e.opsRev env0) (args.map (·.toVar e.depth)) =
      argVals := by
    induction hargs with
    | nil => rfl
    | cons ha _ ih =>
        simp only [List.map_cons, envGetList] at ih ⊢
        rw [ha.2, ih]
  refine ⟨⟨by simp [hok.1], by simp [allNonDivRev, hnd, hok.2]⟩, ?_, ?_⟩
  · intro h v hv
    cases h with
    | base idx =>
        refine ⟨trivial, ?_⟩
        simp only [FlagHandle.toVar, evalPureRev]
        have : idx + (e.depth + 1) = (idx + e.depth) + 1 := Nat.add_assoc idx e.depth 1
        rw [this]; exact hv.2
    | step k =>
        have hk : k < e.depth := hv.1
        refine ⟨by dsimp [FlagHandle.valid]; omega, ?_⟩
        simp only [FlagHandle.toVar, evalPureRev]
        have : e.depth + 1 - 1 - k = (e.depth - 1 - k) + 1 := by omega
        rw [this]; exact hv.2
  · refine ⟨by dsimp [FlagHandle.valid]; omega, ?_⟩
    simp only [FlagHandle.toVar, evalPureRev, Nat.add_sub_cancel, Nat.sub_self, envGet]
    change (evalCorePureOp symAddr ab tls pop
      (envGetList (evalPureRev symAddr ab tls e.opsRev env0) (args.map (·.toVar e.depth))) ::
      evalPureRev symAddr ab tls e.opsRev env0).getD 0 _ = _
    rw [hArgEq]; rfl

private theorem hval_base_of_envMatches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (s : _root_.Arm64.State)
    (m : LocMap Arm64Loc) (e : FlagEmit) (l : Arm64Loc) (v : VarId)
    (hok : EmitOk e) (hMatch : LocMap.EnvMatches Arm64Loc.readLoc m env0 s)
    (hlookup : LocMap.lookup m l = some v) :
    HVal symAddr ab tls env0 e (.base v) (Arm64Loc.readLoc s l) := by
  obtain ⟨pushed, hlen, heq⟩ := evalPureRev_eq_append symAddr ab tls e.opsRev env0 hok.2
  refine ⟨trivial, ?_⟩
  rw [heq, FlagHandle.toVar, hok.1, ← hlen]
  have hget : envGet (pushed ++ env0) (v + pushed.length) = envGet env0 v := by
    simp only [envGet, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  rw [hget]
  exact (hMatch l v hlookup).symm

private theorem envMatches_applyFlagLocUpdates (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (env0 : List Val) (s : _root_.Arm64.State)
    (m : LocMap Arm64Loc) (e : FlagEmit)
    (updates : List (Arm64Loc × FlagHandle)) (vals : List Val)
    (hok : EmitOk e) (hMatch : LocMap.EnvMatches Arm64Loc.readLoc m env0 s)
    (hVals : All2 (fun p v => HVal symAddr ab tls env0 e p.2 v ∧ v.ty = p.1.ty) updates vals) :
    LocMap.EnvMatches Arm64Loc.readLoc (applyFlagLocUpdates m e.depth updates)
      (evalPureRev symAddr ab tls e.opsRev env0)
      (Arm64Loc.writeLocs s ((updates.map Prod.fst).zip vals)) := by
  obtain ⟨pushed, hlen, heq⟩ := evalPureRev_eq_append symAddr ab tls e.opsRev env0 hok.2
  have hBase : LocMap.EnvMatches Arm64Loc.readLoc (LocMap.shift m e.depth)
      (evalPureRev symAddr ab tls e.opsRev env0) s := by
    rw [heq, hok.1, ← hlen]; exact LocMap.envMatches_shift hMatch
  unfold applyFlagLocUpdates
  generalize LocMap.shift m e.depth = mAcc at hBase ⊢
  clear hMatch pushed hlen heq hok
  induction hVals generalizing mAcc s with
  | nil => exact hBase
  | @cons p v _ _ hv _ ih =>
      simp only [List.foldl_cons, List.map_cons, List.zip_cons_cons, Arm64Loc.writeLocs_cons]
      apply ih
      intro l w hlook
      by_cases hEq : l = p.1
      · subst hEq
        rw [LocMap.lookup_set_self] at hlook; cases hlook
        rw [Arm64Loc.readLoc_writeLoc_same s p.1 v hv.2]; exact hv.1.2.symm
      · rw [LocMap.lookup_set_ne _ _ hEq] at hlook
        rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hEq) v]; exact hBase l w hlook

/-! ## Private Architectural `writeReg` / `setPState` ↔ `Arm64Loc.writeLocs` Bridges -/

private theorem readReg64_of_arm64RegOrSpLoc?_some (s : _root_.Arm64.State) {r : Reg}
    {loc : Arm64Loc} (h : arm64RegOrSpLoc? r = some loc) :
    Arm64Loc.readLoc s loc = .int .w64 (s.readReg64 r) := by
  cases r with
  | gpr idx =>
      simp only [arm64RegOrSpLoc?] at h
      split at h
      · rename_i hlt; cases h
        have hne : idx ≠ 31#5 := by intro heq; subst heq; simp at hlt
        simp [Arm64Loc.readLoc, CpuState.readReg64, BitVec.ofNat_toNat, hne]
      · cases h
  | sp => cases h; rfl
  | xzr => cases h

private theorem readReg64_of_arm64RegOrSpLoc?_none (s : _root_.Arm64.State) {r : Reg}
    (h : arm64RegOrSpLoc? r = none) :
    s.readReg64 r = 0#64 := by
  cases r with
  | gpr idx =>
      simp only [arm64RegOrSpLoc?] at h
      split at h
      · cases h
      · rename_i hge
        have h31 : idx = 31#5 := by
          apply BitVec.eq_of_toNat_eq; have := idx.isLt
          have h31n : (31#5 : BitVec 5).toNat = 31 := rfl
          omega
        simp [CpuState.readReg64, h31]
  | sp => cases h
  | xzr => rfl

private theorem arm64ApplyRegs_ofState_writeLocs (s : _root_.Arm64.State)
    (updates : List (Arm64Loc × Val))
    (hNoV : ∀ p ∈ updates, ∀ n, p.1 ≠ .v n) :
    arm64ApplyRegs (AtomSep.MachineRegs.ofState (Arm64Loc.writeLocs s updates)) s =
      Arm64Loc.writeLocs s updates := by
  have hRegs31 : ∀ (st : _root_.Arm64.State) (us : List (Arm64Loc × Val)),
      (Arm64Loc.writeLocs st us).regs.regs 31#5 = st.regs.regs 31#5 := by
    intro st us
    induction us generalizing st with
    | nil => rfl
    | cons p rest ih =>
        rw [Arm64Loc.writeLocs_cons, ih]
        cases p.1 with
        | x n =>
            have hne : (31#5 : BitVec 5) ≠ BitVec.ofNat 5 n.val := by
              intro heq
              have := congrArg BitVec.toNat heq
              simp [Nat.mod_eq_of_lt (by omega : n.val < 32)] at this; omega
            simp [Arm64Loc.writeLoc, RegFile.write, hne]
        | sp | v _ | flagN | flagZ | flagC | flagV => rfl
  have hexcl : ∀ (st : _root_.Arm64.State) (us : List (Arm64Loc × Val)),
      (Arm64Loc.writeLocs st us).exclFails = st.exclFails := by
    intro st us; induction us generalizing st with
    | nil => rfl
    | cons p rest ih => rw [Arm64Loc.writeLocs_cons, ih]; cases p.1 <;> rfl
  have hsveAll : ∀ (st : _root_.Arm64.State) (us : List (Arm64Loc × Val)),
      (∀ p ∈ us, ∀ n, p.1 ≠ .v n) →
      (Arm64Loc.writeLocs st us).sve = st.sve := by
    intro st us hnv; induction us generalizing st with
    | nil => rfl
    | cons p rest ih =>
        rw [Arm64Loc.writeLocs_cons, ih _ (fun q hq => hnv q (List.mem_cons_of_mem _ hq))]
        cases hp : p.1 with
        | v n => exact absurd hp (hnv p (List.mem_cons_self ..) n)
        | x _ | sp | flagN | flagZ | flagC | flagV => rfl
  have hosAll : ∀ (st : _root_.Arm64.State) (us : List (Arm64Loc × Val)),
      (Arm64Loc.writeLocs st us).os = st.os := by
    intro st us; induction us generalizing st with
    | nil => rfl
    | cons p rest ih => rw [Arm64Loc.writeLocs_cons, ih]; cases p.1 <;> rfl
  have h1 := AtomSep.MachineRegs.applyToState_ofState (Arm64Loc.writeLocs s updates)
  conv => rhs; rw [← h1]
  dsimp only [arm64ApplyRegs, AtomSep.MachineRegs.applyToState]
  have hpc := Arm64Loc.writeLocs_preserves_pc s updates
  have hdit := Arm64Loc.writeLocs_preserves_dit s updates
  have htls := Arm64Loc.writeLocs_preserves_tpidrEl0 s updates
  have hmem := Arm64Loc.writeLocs_preserves_mem s updates
  have hst := Arm64Loc.writeLocs_preserves_status s updates
  have hos := hosAll s updates
  have h31 := hRegs31 s updates
  have hex := hexcl s updates
  have hsve := hsveAll s updates hNoV
  rw [h31, hpc, hmem, htls, hdit, hex, hsve, hst, hos]

private theorem arm64ApplyRegs_writeReg64_pstate (s : _root_.Arm64.State)
    (rd : Reg) (val64 : BitVec 64) (optPs : Option PState)
    (gprLocs : List Arm64Loc) (gprVals : List Val)
    (hGpr : (∃ n : Fin 31, arm64GprLoc? rd = some (.x n) ∧ gprLocs = [.x n] ∧ gprVals = [.int .w64 val64]) ∨
            (isArm64ZeroReg rd = true ∧ gprLocs = [] ∧ gprVals = [])) :
    let psLocs := match optPs with | some _ => Arm64Loc.allFlags | none => []
    let psVals := match optPs with
      | some ps => [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]
      | none => []
    arm64ApplyRegs (AtomSep.applyOptPState ((AtomSep.MachineRegs.ofState s).writeReg64 rd val64) optPs) s =
      Arm64Loc.writeLocs s ((gprLocs ++ psLocs).zip (gprVals ++ psVals)) := by
  have hWrite : (AtomSep.MachineRegs.ofState s).writeReg64 rd val64 =
      AtomSep.MachineRegs.ofState (Arm64Loc.writeLocs s (gprLocs.zip gprVals)) := by
    rcases hGpr with ⟨n, hloc, rfl, rfl⟩ | ⟨hz, rfl, rfl⟩
    · cases rd with
      | gpr idx =>
          simp only [arm64GprLoc?] at hloc
          split at hloc
          · rename_i hlt; cases hloc
            have hne : idx ≠ 31#5 := by intro heq; subst heq; simp at hlt
            rw [← AtomSep.MachineRegs.ofState_writeReg64]
            congr 1
            simp [CpuState.writeReg64, Arm64Loc.writeLocs, Arm64Loc.writeLoc, hne, BitVec.ofNat_toNat]
          · cases hloc
      | sp | xzr => cases hloc
    · cases rd with
      | xzr => rfl
      | gpr idx =>
          simp only [isArm64ZeroReg, beq_iff_eq] at hz; subst hz
          rw [← AtomSep.MachineRegs.ofState_writeReg64]
          simp [CpuState.writeReg64, Arm64Loc.writeLocs]
      | sp => simp [isArm64ZeroReg] at hz
  cases optPs with
  | none =>
      simp only [AtomSep.applyOptPState, List.append_nil, hWrite]
      apply arm64ApplyRegs_ofState_writeLocs s _
      intro p hp n
      rcases hGpr with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp at hp
      rcases hp with rfl; intro h; cases h
  | some ps =>
      simp only [AtomSep.applyOptPState, hWrite]
      have hSetPs : ∀ st : _root_.Arm64.State,
          (AtomSep.MachineRegs.ofState st).setPState ps =
            AtomSep.MachineRegs.ofState
              (Arm64Loc.writeLocs st (Arm64Loc.allFlags.zip [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v])) := by
        intro st; rw [← AtomSep.MachineRegs.ofState_setPState]; cases ps; rfl
      rw [hSetPs]
      have hLen : gprLocs.length = gprVals.length := by
        rcases hGpr with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
      have hFold : Arm64Loc.writeLocs (Arm64Loc.writeLocs s (gprLocs.zip gprVals))
          (Arm64Loc.allFlags.zip [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]) =
          Arm64Loc.writeLocs s ((gprLocs ++ Arm64Loc.allFlags).zip
            (gprVals ++ [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v])) := by
        rw [List.zip_append hLen]; unfold Arm64Loc.writeLocs; rw [List.foldl_append]
      rw [hFold]
      apply arm64ApplyRegs_ofState_writeLocs s _
      intro p hp n
      rcases hGpr with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        simp [Arm64Loc.allFlags] at hp <;>
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h

private theorem ofState_writeVReg64_eq (s : _root_.Arm64.State) (rd : VReg) (val64 : BitVec 64) :
    (AtomSep.MachineRegs.ofState s).writeVReg64 rd val64 =
      AtomSep.MachineRegs.ofState
        (Arm64Loc.writeLocs s [(Arm64Loc.ofVReg rd, .v128 (val64.zeroExtend 128))]) := by
  have hBit : BitVec.ofNat 5 rd.toNat = rd := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [Arm64Loc.writeLocs_cons, Arm64Loc.writeLocs_nil, Arm64Loc.writeLoc,
    Arm64Loc.ofVReg, hBit, Val.as128, AtomSep.MachineRegs.ofState_writeVReg128]
  rfl

/-! ## Master Pure-Update `Arm64InsnSimOk` Bridge -/

private theorem arm64InsnSimOk_of_pure_step
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st : Arm64StepState)
    (ops : List Op) (locMap' : LocMap Arm64Loc)
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ s : _root_.Arm64.State, (execInstPure insn s).dit = s.dit)
    (hStep : ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
        (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
        (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
        LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s →
        ∃ (rb' : AtomSep.MachineRegs) (writtenLocs : List Arm64Loc) (writtenVals : List Val),
          AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') ∧
          arm64ApplyRegs rb' s = Arm64Loc.writeLocs s (writtenLocs.zip writtenVals) ∧
          (∀ l ∈ writtenLocs, l ≠ .sp) ∧
          PreservedMap.disjointInReg st.savedMap writtenLocs = true ∧
          retAddrDisjoint (some .x30) cc st.retState writtenLocs = true ∧
          (wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
            ∃ₛ env' : List Val,
              ⌜LocMap.EnvMatches Arm64Loc.readLoc locMap' env' (arm64ApplyRegs rb' s)⌝ ∗ k env')) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st { st with locMap := locMap' } ops := by
  intro envCtx cfg fs onExit env tr s k
  let M := arm64L0MachineOpt useTpidr
  let fs' : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  have hStateOwn : M.stateOwn = arm64StateOwnOpt useTpidr := rfl
  dsimp only [l1Ctx, L1StepRel]
  change ((AtomSep.pers ctx ∗ M.ditCtx lm) ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
    (⌜LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s ∧
      s.sp = fs'.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      M.stateOwn s ∗ M.leakRes lm tr ∗
      PreservedMap.interp M fs' st.savedMap s ∗
      retAddrRes M cc fs' st.retState s) ∗
    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢ _
  rw [hStateOwn]
  ipm enter as [[_, Hdit], Hmode, Hdec, [pure hRel, Hstate, Hleak, Hsaved, Hret], Hops]
  rcases hRel with ⟨Hmatch, Hsp, Htls⟩
  obtain ⟨rb', writtenLocs, writtenVals, heval, hApply, hNoSp, hDisjSaved, hDisjRet, hWpOps⟩ :=
    hStep envCtx cfg fs.ab onExit env s k Hmatch
  ipm have exists env', [pure Hmatch', Hk] consuming [Hops] by hWpOps
  have hStepWp := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (tr := tr) heval hpure hdit
  have hSp' : (arm64ApplyRegs rb' s).sp = fs'.currentSp := by
    rw [hApply]
    have hPresSp : ∀ (st0 : _root_.Arm64.State) (ls : List Arm64Loc) (vs : List Val),
        (∀ l ∈ ls, l ≠ .sp) → (Arm64Loc.writeLocs st0 (ls.zip vs)).sp = st0.sp := by
      intro st0 ls vs hns
      induction ls generalizing st0 vs with
      | nil => rfl
      | cons l rest ih =>
          cases vs with
          | nil => rfl
          | cons v vs' =>
              rw [List.zip_cons_cons, Arm64Loc.writeLocs_cons]
              rw [ih _ _ (fun x hx => hns x (List.mem_cons_of_mem _ hx))]
              cases l with
              | sp => exact absurd rfl (hns .sp (List.mem_cons_self ..))
              | x _ | v _ | flagN | flagZ | flagC | flagV => rfl
    rw [hPresSp s writtenLocs writtenVals hNoSp]; exact Hsp
  have hTls' : (arm64ApplyRegs rb' s).tpidrEl0 = cfg.tlsBase := by
    rw [arm64ApplyRegs_tpidr]; exact Htls
  have hSavedEq : PreservedMap.interp M fs' st.savedMap (arm64ApplyRegs rb' s) =
      PreservedMap.interp M fs' st.savedMap s := by
    rw [hApply]
    exact PreservedMap.interp_writeLocs_eq M fs' st.savedMap s
      writtenLocs writtenVals hDisjSaved
  have hRetEq : retAddrRes M cc fs' st.retState (arm64ApplyRegs rb' s) =
      retAddrRes M cc fs' st.retState s := by
    rw [hApply]
    exact retAddrRes_writeLocs_eq M cc fs' st.retState s
      writtenLocs writtenVals hDisjRet
  have hWpFrame := M.wpAtEffAt_frame
    (PreservedMap.interp M fs' st.savedMap s ∗
      retAddrRes M cc fs' st.retState s ∗ k env') hStepWp
  have hWpPost : M.wpAtEffAt onExit pc (pc + 4#64)
      ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗ M.leakRes lm (tr ++ [.pc pc])) ∗
        (PreservedMap.interp M fs' st.savedMap s ∗
          retAddrRes M cc fs' st.retState s ∗ k env')) ⊢
      M.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env'' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel M lm cfg cc fs' locMap' st.savedMap st.retState env'' tr' s' ∗
          k env'') := by
    apply M.wpAtEffAt_conseq AtomSep.Entails.rfl AtomSep.Entails.rfl
    ipm enter as [[Hs', Hl'], [Hsv, Hrt, Hk']]
    ipm goal exists arm64ApplyRegs rb' s, env', tr ++ [.pc pc]
    rw [← hSavedEq, ← hRetEq]
    ipm goal split right [Hk']
    · dsimp only [L1StepRel, arm64V4Arch]
      rw [hStateOwn]
      ipm goal split
      · ipm goal pure
        exact ⟨Hmatch', hSp', hTls'⟩
      · ipm frame!
    · ipm frame!
  have hWpAll :
      arm64ModeCtx lm ∗ M.ditCtx lm ∗ arm64DecodedAt pc insn ∗
        arm64StateOwnOpt useTpidr s ∗ M.leakRes lm tr ∗
        PreservedMap.interp M fs' st.savedMap s ∗
        retAddrRes M cc fs' st.retState s ∗
        k env' ⊢
      M.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env'' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel M lm cfg cc fs' locMap' st.savedMap st.retState env'' tr' s' ∗
          k env'') := by
    have hPerm :
        arm64ModeCtx lm ∗ M.ditCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ M.leakRes lm tr ∗
          PreservedMap.interp M fs' st.savedMap s ∗
          retAddrRes M cc fs' st.retState s ∗
          k env' ⊢
        (arm64ModeCtx lm ∗ M.ditCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ M.leakRes lm tr) ∗
        (PreservedMap.interp M fs' st.savedMap s ∗
          retAddrRes M cc fs' st.retState s ∗
          k env') := by sep_perm
    exact AtomSep.Entails.trans hPerm (AtomSep.Entails.trans hWpFrame hWpPost)
  ipm have Hwp consuming [Hmode, Hdit, Hdec, Hstate, Hleak, Hsaved, Hret, Hk] by hWpAll
  ipm frame!

private theorem arm64InsnSimOk_of_pure_erased_step
    (useTpidr : Bool) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st : Arm64StepState)
    (ops : List Op) (locMap' : LocMap Arm64Loc)
    (hzero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hdit : ∀ s : _root_.Arm64.State, (execInstPure insn s).dit = s.dit)
    (hStep : ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
        (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
        (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
        LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s →
        ∃ (rb' : AtomSep.MachineRegs) (writtenLocs : List Arm64Loc) (writtenVals : List Val),
          AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') ∧
          rb' = AtomSep.MachineRegs.ofState (Arm64Loc.writeLocs s (writtenLocs.zip writtenVals)) ∧
          (∀ l ∈ writtenLocs, l ≠ .sp) ∧
          PreservedMap.disjointInReg st.savedMap writtenLocs = true ∧
          retAddrDisjoint (some .x30) cc st.retState writtenLocs = true ∧
          (wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k ⊢
            ∃ₛ env' : List Val,
              ⌜LocMap.EnvMatches Arm64Loc.readLoc locMap' env'
                (Arm64Loc.writeLocs s (writtenLocs.zip writtenVals))⌝ ∗ k env')) :
    Arm64InsnSimOkOpt useTpidr .erased ctx cc pc (pc + 4#64) insn st { st with locMap := locMap' } ops := by
  intro envCtx cfg fs onExit env tr s k
  let M := arm64L0MachineOpt useTpidr
  let fs' : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  have hStateOwn : M.stateOwn = arm64StateOwnOpt useTpidr := rfl
  dsimp only [l1Ctx, L1StepRel]
  change ((AtomSep.pers ctx ∗ M.ditCtx .erased) ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
    (⌜LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s ∧
      s.sp = fs'.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
      M.stateOwn s ∗ M.leakRes .erased tr ∗
      PreservedMap.interp M fs' st.savedMap s ∗
      retAddrRes M cc fs' st.retState s) ∗
    wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops env k) ⊢ _
  rw [hStateOwn]
  ipm enter as [[_, Hdit], Hmode, Hdec, [pure hRel, Hstate, Hleak, Hsaved, Hret], Hops]
  rcases hRel with ⟨Hmatch, Hsp, Htls⟩
  obtain ⟨rb', writtenLocs, writtenVals, heval, hOfState, hNoSp, hDisjSaved, hDisjRet, hWpOps⟩ :=
    hStep envCtx cfg fs.ab onExit env s k Hmatch
  let sW := Arm64Loc.writeLocs s (writtenLocs.zip writtenVals)
  ipm have exists env', [pure Hmatch', Hk] consuming [Hops] by hWpOps
  have hStepWp := arm64_step_pure_erased_wp_opt useTpidr (onExit := onExit) (tr := tr) heval hzero hdit
  have hStateOwnEq : arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) = arm64StateOwnOpt useTpidr sW := by
    dsimp only [arm64StateOwnOpt]
    rw [arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hOfState]
    simp [sW, Arm64Loc.writeLocs_preserves_tpidrEl0]
  have hSp' : sW.sp = fs'.currentSp := by
    dsimp only [sW]
    have hPresSp : ∀ (st0 : _root_.Arm64.State) (ls : List Arm64Loc) (vs : List Val),
        (∀ l ∈ ls, l ≠ .sp) → (Arm64Loc.writeLocs st0 (ls.zip vs)).sp = st0.sp := by
      intro st0 ls vs hns
      induction ls generalizing st0 vs with
      | nil => rfl
      | cons l rest ih =>
          cases vs with
          | nil => rfl
          | cons v vs' =>
              rw [List.zip_cons_cons, Arm64Loc.writeLocs_cons]
              rw [ih _ _ (fun x hx => hns x (List.mem_cons_of_mem _ hx))]
              cases l with
              | sp => exact absurd rfl (hns .sp (List.mem_cons_self ..))
              | x _ | v _ | flagN | flagZ | flagC | flagV => rfl
    rw [hPresSp s writtenLocs writtenVals hNoSp]; exact Hsp
  have hTls' : sW.tpidrEl0 = cfg.tlsBase := by
    dsimp only [sW]
    rw [Arm64Loc.writeLocs_preserves_tpidrEl0]; exact Htls
  have hSavedEq : PreservedMap.interp M fs' st.savedMap sW =
      PreservedMap.interp M fs' st.savedMap s := by
    exact PreservedMap.interp_writeLocs_eq M fs' st.savedMap s
      writtenLocs writtenVals hDisjSaved
  have hRetEq : retAddrRes M cc fs' st.retState sW =
      retAddrRes M cc fs' st.retState s := by
    exact retAddrRes_writeLocs_eq M cc fs' st.retState s
      writtenLocs writtenVals hDisjRet
  have hWpFrame := M.wpAtEffAt_frame
    (PreservedMap.interp M fs' st.savedMap s ∗
      retAddrRes M cc fs' st.retState s ∗ k env') hStepWp
  have hWpPost : M.wpAtEffAt onExit pc (pc + 4#64)
      ((arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗ M.leakRes .erased (tr ++ [.pc pc])) ∗
        (PreservedMap.interp M fs' st.savedMap s ∗
          retAddrRes M cc fs' st.retState s ∗ k env')) ⊢
      M.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env'' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel M .erased cfg cc fs' locMap' st.savedMap st.retState env'' tr' s' ∗
          k env'') := by
    apply M.wpAtEffAt_conseq AtomSep.Entails.rfl AtomSep.Entails.rfl
    rw [hStateOwnEq]
    ipm enter as [[Hs', Hl'], [Hsv, Hrt, Hk']]
    ipm goal exists sW, env', tr ++ [.pc pc]
    rw [← hSavedEq, ← hRetEq]
    ipm goal split right [Hk']
    · dsimp only [L1StepRel, arm64V4Arch]
      rw [hStateOwn]
      ipm goal split
      · ipm goal pure
        exact ⟨Hmatch', hSp', hTls'⟩
      · ipm frame!
    · ipm frame!
  have hWpAll :
      arm64ModeCtx .erased ∗ M.ditCtx .erased ∗ arm64DecodedAt pc insn ∗
        arm64StateOwnOpt useTpidr s ∗ M.leakRes .erased tr ∗
        PreservedMap.interp M fs' st.savedMap s ∗
        retAddrRes M cc fs' st.retState s ∗
        k env' ⊢
      M.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env'' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel M .erased cfg cc fs' locMap' st.savedMap st.retState env'' tr' s' ∗
          k env'') := by
    have hPerm :
        arm64ModeCtx .erased ∗ M.ditCtx .erased ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ M.leakRes .erased tr ∗
          PreservedMap.interp M fs' st.savedMap s ∗
          retAddrRes M cc fs' st.retState s ∗
          k env' ⊢
        (arm64ModeCtx .erased ∗ M.ditCtx .erased ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ M.leakRes .erased tr) ∗
        (PreservedMap.interp M fs' st.savedMap s ∗
          retAddrRes M cc fs' st.retState s ∗
          k env') := by sep_perm
    exact AtomSep.Entails.trans hPerm (AtomSep.Entails.trans hWpFrame hWpPost)
  ipm have Hwp consuming [Hmode, Hdit, Hdec, Hstate, Hleak, Hsaved, Hret, Hk] by hWpAll
  ipm frame!

private theorem wpOps_pureRev_entails
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (e : FlagEmit) (m locMap' : LocMap Arm64Loc) (env : List Val) (s s' : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp) (updates : List (Arm64Loc × FlagHandle)) (vals : List Val)
    (hok : EmitOk e) (hMatch : LocMap.EnvMatches Arm64Loc.readLoc m env s)
    (hLocMap : locMap' = applyFlagLocUpdates m e.depth updates)
    (hApply : s' = Arm64Loc.writeLocs s ((updates.map Prod.fst).zip vals))
    (hF2 : All2 (fun p v => HVal (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) env e p.2 v ∧ v.ty = p.1.ty) updates vals) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ([] ++ e.opsRev.reverse) env k ⊢
      ∃ₛ env' : List Val, ⌜LocMap.EnvMatches Arm64Loc.readLoc locMap' env' s'⌝ ∗ k env' := by
  simp only [List.nil_append, wpOps_reverse_eq lm envCtx cfg ab onExit e.opsRev env k hok.2]
  have hEm := envMatches_applyFlagLocUpdates (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
    env s m e updates vals hok hMatch hF2
  rw [← hLocMap, ← hApply] at hEm
  ipm enter as Hk
  ipm goal exists evalPureRev (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) e.opsRev env
  ipm goal split
  · ipm goal pure; exact hEm
  · ipm frame!

/-! ## Private Composable Emitter Soundness Lemmas -/

private def regValAtW (s : _root_.Arm64.State) (r : Reg) (w : W) : BitVec w.bits :=
  (s.readReg64 r).truncate w.bits

private theorem emitReadReg_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (s : _root_.Arm64.State)
    (m : LocMap Arm64Loc) (e e' : FlagEmit) (r : Reg) (w : W) (h : FlagHandle)
    (hok : EmitOk e) (hMatch : LocMap.EnvMatches Arm64Loc.readLoc m env0 s)
    (hemit : emitReadReg e m r w = some (e', h)) :
    EmitOk e' ∧
    (∀ h0 v0, HVal symAddr ab tls env0 e h0 v0 → HVal symAddr ab tls env0 e' h0 v0) ∧
    HVal symAddr ab tls env0 e' h (.int w (regValAtW s r w)) := by
  unfold emitReadReg at hemit
  cases hloc : arm64RegOrSpLoc? r with
  | none =>
      simp only [hloc] at hemit; cases hemit
      have hzero := readReg64_of_arm64RegOrSpLoc?_none s hloc
      have hp := emit_push_spec symAddr ab tls env0 e (.const w (BitVec.ofNat w.bits 0)) [] [] hok rfl .nil
      dsimp only [FlagEmit.push] at hp
      refine ⟨hp.1, hp.2.1, ?_⟩
      simpa [regValAtW, hzero, evalCorePureOp] using hp.2.2
  | some loc =>
      simp only [hloc] at hemit
      cases hlk : LocMap.lookup m loc with
      | none => simp only [hlk] at hemit; cases hemit
      | some v =>
          simp only [hlk] at hemit
          have hBase := hval_base_of_envMatches symAddr ab tls env0 s m e loc v hok hMatch hlk
          rw [readReg64_of_arm64RegOrSpLoc?_some s hloc] at hBase
          by_cases hw : w = .w64
          · subst hw
            simp only [arm64WEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hemit
            rcases hemit with ⟨rfl, rfl⟩
            exact ⟨hok, fun _ _ hv => hv, by simpa [regValAtW] using hBase⟩
          · have hbeq : arm64WEq w .w64 = false := by cases w <;> simp [arm64WEq] at hw ⊢
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hemit
            have hp := emit_push_spec symAddr ab tls env0 e (.trunc .w64 w) [.base v]
              [.int .w64 (s.readReg64 r)] hok rfl (.cons hBase .nil)
            rw [hemit] at hp
            exact ⟨hp.1, hp.2.1, by simpa [evalCorePureOp, Val.asInt, regValAtW] using hp.2.2⟩

private theorem bv_rotateRight_zero {n : Nat} (x : BitVec n) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem emitShift_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e : FlagEmit) (w : W) (val : FlagHandle)
    (x : BitVec w.bits) (shift : ShiftType) (amount : Nat)
    (hok : EmitOk e) (hval : HVal symAddr ab tls env0 e val (.int w x)) :
    let res := emitShift e w val shift amount
    EmitOk res.1 ∧
    (∀ h0 v0, HVal symAddr ab tls env0 e h0 v0 → HVal symAddr ab tls env0 res.1 h0 v0) ∧
    HVal symAddr ab tls env0 res.1 res.2
      (.int w (evalBinOp (shiftTypeToBinOp shift) w x (BitVec.ofNat w.bits amount))) := by
  dsimp only [emitShift]
  by_cases hamt : amount = 0
  · subst hamt
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨hok, fun _ _ hv => hv, ?_⟩
    cases shift <;> simpa [shiftTypeToBinOp, evalBinOp, bv_rotateRight_zero] using hval
  · have hbeq : (amount == 0) = false := beq_false_of_ne hamt
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hp1 := emit_push_spec symAddr ab tls env0 e (.const w (BitVec.ofNat w.bits amount))
      [] [] hok rfl .nil
    have hnd : (CorePureOp.bin (shiftTypeToBinOp shift) w).isDiv = false := by cases shift <;> rfl
    let p1 := e.push (.const w (BitVec.ofNat w.bits amount)) []
    have hp2 := emit_push_spec symAddr ab tls env0 p1.1 (.bin (shiftTypeToBinOp shift) w)
      [val, p1.2] [.int w x, .int w (BitVec.ofNat w.bits amount)]
      hp1.1 hnd (.cons (hp1.2.1 _ _ hval) (.cons hp1.2.2 .nil))
    exact ⟨hp2.1, fun h0 v0 hv => hp2.2.1 _ _ (hp1.2.1 _ _ hv),
      by simpa [evalCorePureOp, Val.asInt] using hp2.2.2⟩

private theorem shiftVal_trunc_eq_evalBinOp (w : RegWidth) (x64 : BitVec 64)
    (shift : ShiftType) (amount : Nat) :
    let w' := arm64RegWidthToW w
    (shiftVal w x64 shift amount).truncate w'.bits =
      evalBinOp (shiftTypeToBinOp shift) w' (x64.truncate w'.bits) (BitVec.ofNat w'.bits amount) := by
  cases w with
  | W32 =>
      have hmod : (BitVec.ofNat 32 amount).toNat % 32 = amount % 32 := by
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_mod_of_dvd amount ⟨2 ^ 27, by decide⟩
      cases shift <;>
        (dsimp only [arm64RegWidthToW, shiftVal, shift32, shiftTypeToBinOp, evalBinOp, W.bits]
         rw [hmod]
         try simp [BitVec.truncate_eq_setWidth, 
           BitVec.setWidth_setWidth_of_le])
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
      by_cases h : amount % 32 + i < 32 <;> simp [h] <;> omega
  | W64 =>
      have hmod : (BitVec.ofNat 64 amount).toNat % 64 = amount % 64 := by
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_mod_of_dvd amount ⟨2 ^ 58, by decide⟩
      cases shift <;>
        (dsimp only [arm64RegWidthToW, shiftVal, shift64, shiftTypeToBinOp, evalBinOp, W.bits]
         rw [hmod]
         simp [BitVec.truncate_eq_setWidth])

private def zeroExtW64 (w : RegWidth) (v : BitVec (arm64RegWidthToW w).bits) : BitVec 64 :=
  match w, v with
  | .W32, v => v.zeroExtend 64
  | .W64, v => v

private theorem setWidth_signExtend_32_64 {n : Nat} (x : BitVec n) :
    (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, hi64, decide_true, Bool.true_and]

private theorem addPState_n {w : W} (x y : BitVec w.bits) :
    (AtomSep.addPState x y).n = (x + y).msb := by
  have h := addWithCarry_fst_eq x y false
  simp only [AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true, ↓reduceIte,
    BitVec.add_zero] at h ⊢
  exact congrArg BitVec.msb h

private theorem addPState_z {w : W} (x y : BitVec w.bits) :
    (AtomSep.addPState x y).z = (x + y == BitVec.ofNat w.bits 0) := by
  have h := addWithCarry_fst_eq x y false
  simp only [AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true, ↓reduceIte,
    BitVec.add_zero] at h ⊢
  exact congrArg (· == BitVec.ofNat w.bits 0) h

private theorem addPState_c {w : W} (x y : BitVec w.bits) :
    (AtomSep.addPState x y).c = evalOvfPred .addU w x y := by
  dsimp only [AtomSep.addPState]
  rw [addWithCarry_c_eq_evalAdcCarry w x y false, evalAdcCarry_false_eq_addU]

private theorem addPState_v {w : W} (x y : BitVec w.bits) :
    (AtomSep.addPState x y).v = evalOvfPred .addS w x y := by
  dsimp only [AtomSep.addPState]
  rw [addWithCarry_v_eq_evalAdcOvf w x y false, evalAdcOvf_false_eq_addS]

private theorem subPState_n {w : W} (x y : BitVec w.bits) :
    (AtomSep.subPState x y).n = (x - y).msb := by
  have h := AtomSep.AddWithCarry_sub_fst x y
  simp only [AtomSep.subPState, AtomSep.AddWithCarry] at h ⊢
  exact congrArg BitVec.msb h

private theorem subPState_z {w : W} (x y : BitVec w.bits) :
    (AtomSep.subPState x y).z = (x - y == BitVec.ofNat w.bits 0) := by
  have h := AtomSep.AddWithCarry_sub_fst x y
  simp only [AtomSep.subPState, AtomSep.AddWithCarry] at h ⊢
  exact congrArg (· == BitVec.ofNat w.bits 0) h

private theorem subPState_c {w : W} (x y : BitVec w.bits) :
    (AtomSep.subPState x y).c = evalCmpPred .uge w x y := by
  dsimp only [AtomSep.subPState]
  rw [addWithCarry_not_c_eq_not_evalSbbBorrow w x y true, Bool.not_true, not_evalSbbBorrow_false_eq_uge]

private theorem subPState_v {w : W} (x y : BitVec w.bits) :
    (AtomSep.subPState x y).v = evalOvfPred .subS w x y := by
  dsimp only [AtomSep.subPState]
  rw [addWithCarry_not_v_eq_evalSbbOvf w x y true, Bool.not_true, evalSbbOvf_false_eq_subS]

private theorem emitExtend_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (s : _root_.Arm64.State)
    (m : LocMap Arm64Loc) (e e' : FlagEmit) (rm : Reg) (ext : ExtendType)
    (w : RegWidth) (h : FlagHandle)
    (hok : EmitOk e) (hMatch : LocMap.EnvMatches Arm64Loc.readLoc m env0 s)
    (hemit : emitExtend e m rm ext (arm64RegWidthToW w) = some (e', h)) :
    let w' := arm64RegWidthToW w
    EmitOk e' ∧
    (∀ h0 v0, HVal symAddr ab tls env0 e h0 v0 → HVal symAddr ab tls env0 e' h0 v0) ∧
    HVal symAddr ab tls env0 e' h (.int w' ((extendVal w (s.readReg64 rm) ext 0).truncate w'.bits)) := by
  dsimp only [emitExtend] at hemit
  let dstW := arm64RegWidthToW w
  let srcW := extendSrcW ext dstW
  cases hread : emitReadReg e m rm srcW with
  | none =>
      dsimp only [srcW, dstW] at hread; rw [hread] at hemit; cases hemit
  | some p1 =>
      rcases p1 with ⟨e1, raw⟩
      have hread' := hread; dsimp only [srcW, dstW] at hread'; rw [hread'] at hemit; dsimp only at hemit
      have hr := emitReadReg_spec symAddr ab tls env0 s m e e1 rm srcW raw hok hMatch hread
      by_cases heqW : arm64WEq srcW dstW = true
      · have heqW' := heqW; dsimp only [srcW, dstW] at heqW'
        simp only [heqW', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hemit
        rcases hemit with ⟨rfl, rfl⟩
        refine ⟨hr.1, hr.2.1, ?_⟩
        have hEq : (extendVal w (s.readReg64 rm) ext 0).truncate dstW.bits = regValAtW s rm dstW := by
          cases w <;> cases ext <;>
            simp [srcW, dstW, extendSrcW, arm64RegWidthToW, arm64WEq, extendVal, regValAtW, W.bits,
              BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le,
              setWidth_signExtend_32_64] at heqW ⊢
        have hValEq : Val.int dstW (regValAtW s rm dstW) = Val.int srcW (regValAtW s rm srcW) := by
          cases w <;> cases ext <;> simp [srcW, dstW, extendSrcW, arm64RegWidthToW, arm64WEq] at heqW ⊢
        rw [hEq, hValEq]; exact hr.2.2
      · have heqW' : arm64WEq srcW dstW = false := Bool.eq_false_iff.mpr heqW
        have heqW'' := heqW'; dsimp only [srcW, dstW] at heqW''
        simp only [heqW'', Bool.false_eq_true, ↓reduceIte] at hemit
        by_cases hs : extendSigned ext = true
        · simp only [hs, ↓reduceIte, Option.some.injEq] at hemit
          have hp := emit_push_spec symAddr ab tls env0 e1 (.sext srcW dstW) [raw]
            [.int srcW (regValAtW s rm srcW)] hr.1 rfl (.cons hr.2.2 .nil)
          have hemit' : e1.push (.sext srcW dstW) [raw] = (e', h) := hemit
          rw [hemit'] at hp
          refine ⟨hp.1, fun h0 v0 hv => hp.2.1 _ _ (hr.2.1 _ _ hv), ?_⟩
          have hEq : evalCorePureOp symAddr ab tls (.sext srcW dstW) [.int srcW (regValAtW s rm srcW)] =
              .int dstW ((extendVal w (s.readReg64 rm) ext 0).truncate dstW.bits) := by
            cases w <;> cases ext <;>
              simp [srcW, dstW, extendSrcW, extendSigned, arm64RegWidthToW, arm64WEq, evalCorePureOp, Val.asInt, regValAtW, extendVal, W.bits,
                BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le,
                setWidth_signExtend_32_64] at hs heqW' ⊢
          rw [← hEq]; exact hp.2.2
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hemit
          have hp := emit_push_spec symAddr ab tls env0 e1 (.zext srcW dstW) [raw]
            [.int srcW (regValAtW s rm srcW)] hr.1 rfl (.cons hr.2.2 .nil)
          have hemit' : e1.push (.zext srcW dstW) [raw] = (e', h) := hemit
          rw [hemit'] at hp
          refine ⟨hp.1, fun h0 v0 hv => hp.2.1 _ _ (hr.2.1 _ _ hv), ?_⟩
          have hEq : evalCorePureOp symAddr ab tls (.zext srcW dstW) [.int srcW (regValAtW s rm srcW)] =
              .int dstW ((extendVal w (s.readReg64 rm) ext 0).truncate dstW.bits) := by
            cases w <;> cases ext <;>
              simp [srcW, dstW, extendSrcW, extendSigned, arm64RegWidthToW, arm64WEq, evalCorePureOp, Val.asInt, regValAtW, extendVal, W.bits,
                BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le] at hs heqW' ⊢
          rw [← hEq]; exact hp.2.2

private theorem extendVal_shl_trunc_eq (w : RegWidth) (v : BitVec 64)
    (ext : ExtendType) (amount : Nat) (hlt : amount < (arm64RegWidthToW w).bits) :
    let w' := arm64RegWidthToW w
    (extendVal w v ext amount).truncate w'.bits =
      evalBinOp .shl w' ((extendVal w v ext 0).truncate w'.bits) (BitVec.ofNat w'.bits amount) := by
  cases w with
  | W32 =>
      dsimp only [arm64RegWidthToW, W.bits] at hlt ⊢
      have hmod : (BitVec.ofNat 32 amount).toNat % 32 = amount := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : amount < 2 ^ 32), Nat.mod_eq_of_lt hlt]
      dsimp only [extendVal, evalBinOp, W.bits]
      rw [hmod]
      simp only [BitVec.shiftLeft_zero, BitVec.truncate_eq_setWidth]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
  | W64 =>
      dsimp only [arm64RegWidthToW, W.bits] at hlt ⊢
      have hmod : (BitVec.ofNat 64 amount).toNat % 64 = amount := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : amount < 2 ^ 64), Nat.mod_eq_of_lt hlt]
      dsimp only [extendVal, evalBinOp, W.bits]
      rw [hmod]
      simp only [BitVec.shiftLeft_zero, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]

private theorem emitWriteGpr_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e e' : FlagEmit) (rd : Reg) (w : RegWidth)
    (valH : FlagHandle) (resW : BitVec (arm64RegWidthToW w).bits)
    (upds : List (Arm64Loc × FlagHandle))
    (hok : EmitOk e) (hval : HVal symAddr ab tls env0 e valH (.int (arm64RegWidthToW w) resW))
    (hemit : emitWriteGpr e rd (arm64RegWidthToW w) valH = some (e', upds)) :
    let val64 : BitVec 64 := zeroExtW64 w resW
    EmitOk e' ∧
    (∀ h0 v0, HVal symAddr ab tls env0 e h0 v0 → HVal symAddr ab tls env0 e' h0 v0) ∧
    ∃ gprVals : List Val,
      ((∃ n, arm64GprLoc? rd = some (.x n) ∧ upds.map Prod.fst = [.x n] ∧ gprVals = [.int .w64 val64]) ∨
       (isArm64ZeroReg rd = true ∧ upds.map Prod.fst = [] ∧ gprVals = [])) ∧
      All2 (fun p v => HVal symAddr ab tls env0 e' p.2 v ∧ v.ty = p.1.ty) upds gprVals := by
  dsimp only [emitWriteGpr] at hemit
  cases hloc : arm64GprLoc? rd with
  | none =>
      simp only [hloc] at hemit
      by_cases hz : isArm64ZeroReg rd = true
      · simp only [hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hemit
        rcases hemit with ⟨rfl, rfl⟩
        exact ⟨hok, fun _ _ hv => hv, [], Or.inr ⟨hz, rfl, rfl⟩, .nil⟩
      · simp [hz] at hemit
  | some dst =>
      simp only [hloc] at hemit
      have hdstX : ∃ n, dst = .x n := by
        cases rd with
        | gpr idx =>
            simp only [arm64GprLoc?] at hloc
            split at hloc
            · cases hloc; exact ⟨_, rfl⟩
            · cases hloc
        | sp | xzr => cases hloc
      obtain ⟨n, rfl⟩ := hdstX
      cases w with
      | W64 =>
          simp only [arm64RegWidthToW, arm64WEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hemit
          rcases hemit with ⟨rfl, rfl⟩
          exact ⟨hok, fun _ _ hv => hv, [.int .w64 resW], Or.inl ⟨n, rfl, rfl, rfl⟩, .cons ⟨hval, rfl⟩ .nil⟩
      | W32 =>
          simp only [arm64RegWidthToW, arm64WEq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hemit
          rcases hemit with ⟨rfl, rfl⟩
          have hp := emit_push_spec symAddr ab tls env0 e (.zext .w32 .w64) [valH]
            [.int .w32 resW] hok rfl (.cons hval .nil)
          refine ⟨hp.1, hp.2.1, [.int .w64 (resW.zeroExtend 64)], Or.inl ⟨n, rfl, rfl, rfl⟩, .cons ⟨?_, rfl⟩ .nil⟩
          have hVal := hp.2.2; dsimp only [evalCorePureOp, Val.asInt, W.bits] at hVal; exact hVal

private theorem emitNZFlags_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e : FlagEmit) (w : W)
    (resH : FlagHandle) (resV : BitVec w.bits)
    (hok : EmitOk e) (hres : HVal symAddr ab tls env0 e resH (.int w resV)) :
    let (e', nH, zH) := emitNZFlags e w resH
    EmitOk e' ∧
    (∀ h0 v0, HVal symAddr ab tls env0 e h0 v0 → HVal symAddr ab tls env0 e' h0 v0) ∧
    HVal symAddr ab tls env0 e' nH (.bool resV.msb) ∧
    HVal symAddr ab tls env0 e' zH (.bool (resV == BitVec.ofNat w.bits 0)) := by
  dsimp only [emitNZFlags]
  have hp1 := emit_push_spec symAddr ab tls env0 e (.const w (BitVec.ofNat w.bits 0)) [] [] hok rfl .nil
  let p1 := e.push (.const w (BitVec.ofNat w.bits 0)) []
  have hp2 := emit_push_spec symAddr ab tls env0 p1.1 (.cmp .slt w) [resH, p1.2]
    [.int w resV, .int w (BitVec.ofNat w.bits 0)] hp1.1 rfl
    (.cons (hp1.2.1 _ _ hres) (.cons hp1.2.2 .nil))
  let p2 := p1.1.push (.cmp .slt w) [resH, p1.2]
  have hp3 := emit_push_spec symAddr ab tls env0 p2.1 (.cmp .eq w) [resH, p1.2]
    [.int w resV, .int w (BitVec.ofNat w.bits 0)] hp2.1 rfl
    (.cons (hp2.2.1 _ _ (hp1.2.1 _ _ hres)) (.cons (hp2.2.1 _ _ hp1.2.2) .nil))
  refine ⟨hp3.1, fun h0 v0 hv => hp3.2.1 _ _ (hp2.2.1 _ _ (hp1.2.1 _ _ hv)), ?_, ?_⟩
  · simpa [evalCorePureOp, Val.asInt, evalCmpPred, bv_slt_zero_eq_msb] using hp3.2.1 _ _ hp2.2.2
  · simpa [evalCorePureOp, Val.asInt, evalCmpPred] using hp3.2.2

private theorem emitAddSubFlags_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e e' : FlagEmit) (w : RegWidth) (isSub : Bool) (rd : Reg)
    (lhsH rhsH : FlagHandle) (lhsV rhsV : BitVec (arm64RegWidthToW w).bits)
    (upds : List (Arm64Loc × FlagHandle))
    (hok : EmitOk e)
    (hlhs : HVal symAddr ab tls env0 e lhsH (.int (arm64RegWidthToW w) lhsV))
    (hrhs : HVal symAddr ab tls env0 e rhsH (.int (arm64RegWidthToW w) rhsV))
    (hemit : emitAddSubFlags e (arm64RegWidthToW w) isSub rd lhsH rhsH = some (e', upds)) :
    let resW := if isSub then lhsV - rhsV else lhsV + rhsV
    let val64 : BitVec 64 := zeroExtW64 w resW
    let ps : PState := if isSub then AtomSep.subPState lhsV rhsV else AtomSep.addPState lhsV rhsV
    EmitOk e' ∧
    ∃ gprLocs gprVals,
      upds.map Prod.fst = gprLocs ++ Arm64Loc.allFlags ∧
      ((∃ n, arm64GprLoc? rd = some (.x n) ∧ gprLocs = [.x n] ∧ gprVals = [.int .w64 val64]) ∨
       (isArm64ZeroReg rd = true ∧ gprLocs = [] ∧ gprVals = [])) ∧
      All2 (fun p v => HVal symAddr ab tls env0 e' p.2 v ∧ v.ty = p.1.ty)
        upds (gprVals ++ [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]) := by
  dsimp only [emitAddSubFlags] at hemit
  let w' := arm64RegWidthToW w
  have hndBop : (CorePureOp.bin (if isSub then .sub else .add) w').isDiv = false := by cases isSub <;> rfl
  have hp1 := emit_push_spec symAddr ab tls env0 e (.bin (if isSub then .sub else .add) w') [lhsH, rhsH]
    [.int w' lhsV, .int w' rhsV] hok hndBop (.cons hlhs (.cons hrhs .nil))
  let p1 := e.push (.bin (if isSub then .sub else .add) w') [lhsH, rhsH]
  have hResVal : HVal symAddr ab tls env0 p1.1 p1.2 (.int w' (if isSub then lhsV - rhsV else lhsV + rhsV)) := by
    cases isSub <;> simpa [p1, evalCorePureOp, evalBinOp, Val.asInt] using hp1.2.2
  cases hwg : emitWriteGpr p1.1 rd w' p1.2 with
  | none =>
      dsimp only [p1, w'] at hwg; rw [hwg] at hemit; cases hemit
  | some p2 =>
      rcases p2 with ⟨e2, gprUpd⟩
      have hwg' := hwg; dsimp only [p1, w'] at hwg'; rw [hwg'] at hemit; dsimp only at hemit
      obtain ⟨hok2, hmono2, gprVals, hGprShape, hGprF2⟩ :=
        emitWriteGpr_spec symAddr ab tls env0 p1.1 e2 rd w p1.2 _ gprUpd hp1.1 hResVal hwg
      have hnz := emitNZFlags_spec symAddr ab tls env0 e2 w' p1.2 _ hok2 (hmono2 _ _ hResVal)
      let nz := emitNZFlags e2 w' p1.2
      have hLhs3 := hnz.2.1 _ _ (hmono2 _ _ (hp1.2.1 _ _ hlhs))
      have hRhs3 := hnz.2.1 _ _ (hmono2 _ _ (hp1.2.1 _ _ hrhs))
      cases isSub with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hemit hnz ⊢
          rcases hemit with ⟨rfl, rfl⟩
          have hpC := emit_push_spec symAddr ab tls env0 nz.1 (.ovf .addU w') [lhsH, rhsH]
            [.int w' lhsV, .int w' rhsV] hnz.1 rfl (.cons hLhs3 (.cons hRhs3 .nil))
          let pC := nz.1.push (.ovf .addU w') [lhsH, rhsH]
          have hpV := emit_push_spec symAddr ab tls env0 pC.1 (.ovf .addS w') [lhsH, rhsH]
            [.int w' lhsV, .int w' rhsV] hpC.1 rfl (.cons (hpC.2.1 _ _ hLhs3) (.cons (hpC.2.1 _ _ hRhs3) .nil))
          refine ⟨hpV.1, gprUpd.map Prod.fst, gprVals, by simp [Arm64Loc.allFlags], hGprShape, ?_⟩
          apply All2.append (hGprF2.imp fun _ _ h => ⟨hpV.2.1 _ _ (hpC.2.1 _ _ (hnz.2.1 _ _ h.1)), h.2⟩)
          have hN : (AtomSep.addPState lhsV rhsV).n = (lhsV + rhsV).msb := addPState_n lhsV rhsV
          have hZ : (AtomSep.addPState lhsV rhsV).z = (lhsV + rhsV == BitVec.ofNat w'.bits 0) := addPState_z lhsV rhsV
          have hC : (AtomSep.addPState lhsV rhsV).c = evalOvfPred .addU w' lhsV rhsV := addPState_c lhsV rhsV
          have hV : (AtomSep.addPState lhsV rhsV).v = evalOvfPred .addS w' lhsV rhsV := addPState_v lhsV rhsV
          exact .cons ⟨by rw [hN]; exact hpV.2.1 _ _ (hpC.2.1 _ _ hnz.2.2.1), rfl⟩
            (.cons ⟨by rw [hZ]; exact hpV.2.1 _ _ (hpC.2.1 _ _ hnz.2.2.2), rfl⟩
            (.cons ⟨by rw [hC, ← evalCorePureOp_ovf symAddr ab tls]; exact hpV.2.1 _ _ hpC.2.2, rfl⟩
            (.cons ⟨by rw [hV, ← evalCorePureOp_ovf symAddr ab tls]; exact hpV.2.2, rfl⟩ .nil)))
      | true =>
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hemit hnz ⊢
          rcases hemit with ⟨rfl, rfl⟩
          have hpC := emit_push_spec symAddr ab tls env0 nz.1 (.cmp .uge w') [lhsH, rhsH]
            [.int w' lhsV, .int w' rhsV] hnz.1 rfl (.cons hLhs3 (.cons hRhs3 .nil))
          let pC := nz.1.push (.cmp .uge w') [lhsH, rhsH]
          have hpV := emit_push_spec symAddr ab tls env0 pC.1 (.ovf .subS w') [lhsH, rhsH]
            [.int w' lhsV, .int w' rhsV] hpC.1 rfl (.cons (hpC.2.1 _ _ hLhs3) (.cons (hpC.2.1 _ _ hRhs3) .nil))
          refine ⟨hpV.1, gprUpd.map Prod.fst, gprVals, by simp [Arm64Loc.allFlags], hGprShape, ?_⟩
          apply All2.append (hGprF2.imp fun _ _ h => ⟨hpV.2.1 _ _ (hpC.2.1 _ _ (hnz.2.1 _ _ h.1)), h.2⟩)
          have hN : (AtomSep.subPState lhsV rhsV).n = (lhsV - rhsV).msb := subPState_n lhsV rhsV
          have hZ : (AtomSep.subPState lhsV rhsV).z = (lhsV - rhsV == BitVec.ofNat w'.bits 0) := subPState_z lhsV rhsV
          have hC : (AtomSep.subPState lhsV rhsV).c = evalCmpPred .uge w' lhsV rhsV := subPState_c lhsV rhsV
          have hV : (AtomSep.subPState lhsV rhsV).v = evalOvfPred .subS w' lhsV rhsV := subPState_v lhsV rhsV
          exact .cons ⟨by rw [hN]; exact hpV.2.1 _ _ (hpC.2.1 _ _ hnz.2.2.1), rfl⟩
            (.cons ⟨by rw [hZ]; exact hpV.2.1 _ _ (hpC.2.1 _ _ hnz.2.2.2), rfl⟩
            (.cons ⟨by rw [hC, ← evalCorePureOp_cmp symAddr ab tls]; exact hpV.2.1 _ _ hpC.2.2, rfl⟩
            (.cons ⟨by rw [hV, ← evalCorePureOp_ovf symAddr ab tls]; exact hpV.2.2, rfl⟩ .nil)))

private theorem emitLogicalFlags_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e e' : FlagEmit) (w : RegWidth) (invertRhs : Bool) (rd : Reg)
    (lhsH rhsH : FlagHandle) (lhsV rhsV : BitVec (arm64RegWidthToW w).bits)
    (upds : List (Arm64Loc × FlagHandle))
    (hok : EmitOk e)
    (hlhs : HVal symAddr ab tls env0 e lhsH (.int (arm64RegWidthToW w) lhsV))
    (hrhs : HVal symAddr ab tls env0 e rhsH (.int (arm64RegWidthToW w) rhsV))
    (hemit : emitLogicalFlags e (arm64RegWidthToW w) invertRhs rd lhsH rhsH = some (e', upds)) :
    let resW := lhsV &&& (if invertRhs then ~~~rhsV else rhsV)
    let val64 : BitVec 64 := zeroExtW64 w resW
    let ps : PState := AtomSep.logicalPState resW
    EmitOk e' ∧
    ∃ gprLocs gprVals,
      upds.map Prod.fst = gprLocs ++ Arm64Loc.allFlags ∧
      ((∃ n, arm64GprLoc? rd = some (.x n) ∧ gprLocs = [.x n] ∧ gprVals = [.int .w64 val64]) ∨
       (isArm64ZeroReg rd = true ∧ gprLocs = [] ∧ gprVals = [])) ∧
      All2 (fun p v => HVal symAddr ab tls env0 e' p.2 v ∧ v.ty = p.1.ty)
        upds (gprVals ++ [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]) := by
  dsimp only [emitLogicalFlags] at hemit
  let w' := arm64RegWidthToW w
  have hInv : let p1 := if invertRhs then e.push (.un .not w') [rhsH] else (e, rhsH)
      EmitOk p1.1 ∧
      (∀ h0 v0, HVal symAddr ab tls env0 e h0 v0 → HVal symAddr ab tls env0 p1.1 h0 v0) ∧
      HVal symAddr ab tls env0 p1.1 p1.2 (.int w' (if invertRhs then ~~~rhsV else rhsV)) := by
    cases invertRhs with
    | false => exact ⟨hok, fun _ _ hv => hv, hrhs⟩
    | true =>
        have hp := emit_push_spec symAddr ab tls env0 e (.un .not w') [rhsH] [.int w' rhsV] hok rfl (.cons hrhs .nil)
        exact ⟨hp.1, hp.2.1, by simpa [evalCorePureOp, evalUnOp, Val.asInt] using hp.2.2⟩
  let p1 := if invertRhs then e.push (.un .not w') [rhsH] else (e, rhsH)
  have hp2 := emit_push_spec symAddr ab tls env0 p1.1 (.bin .and w') [lhsH, p1.2]
    [.int w' lhsV, .int w' (if invertRhs then ~~~rhsV else rhsV)] hInv.1 rfl
    (.cons (hInv.2.1 _ _ hlhs) (.cons hInv.2.2 .nil))
  let p2 := p1.1.push (.bin .and w') [lhsH, p1.2]
  have hResVal : HVal symAddr ab tls env0 p2.1 p2.2 (.int w' (lhsV &&& (if invertRhs then ~~~rhsV else rhsV))) := by
    simpa [evalCorePureOp, evalBinOp, Val.asInt] using hp2.2.2
  cases hwg : emitWriteGpr p2.1 rd w' p2.2 with
  | none =>
      dsimp only [p2, p1, w'] at hwg; rw [hwg] at hemit; cases hemit
  | some p3 =>
      rcases p3 with ⟨e3, gprUpd⟩
      have hwg' := hwg; dsimp only [p2, p1, w'] at hwg'; rw [hwg'] at hemit; dsimp only at hemit
      obtain ⟨hok3, hmono3, gprVals, hGprShape, hGprF2⟩ :=
        emitWriteGpr_spec symAddr ab tls env0 p2.1 e3 rd w p2.2 _ gprUpd hp2.1 hResVal hwg
      have hnz := emitNZFlags_spec symAddr ab tls env0 e3 w' p2.2 _ hok3 (hmono3 _ _ hResVal)
      let nz := emitNZFlags e3 w' p2.2
      simp only [Option.some.injEq, Prod.mk.injEq] at hemit; rcases hemit with ⟨rfl, rfl⟩
      have hpF := emit_push_spec symAddr ab tls env0 nz.1 (.constBool false) [] [] hnz.1 rfl .nil
      refine ⟨hpF.1, gprUpd.map Prod.fst, gprVals, by simp [Arm64Loc.allFlags], hGprShape, ?_⟩
      apply All2.append (hGprF2.imp fun _ _ h => ⟨hpF.2.1 _ _ (hnz.2.1 _ _ h.1), h.2⟩)
      exact .cons ⟨hpF.2.1 _ _ hnz.2.2.1, rfl⟩ (.cons ⟨hpF.2.1 _ _ hnz.2.2.2, rfl⟩
        (.cons ⟨by simpa [evalCorePureOp] using hpF.2.2, rfl⟩
        (.cons ⟨by simpa [evalCorePureOp] using hpF.2.2, rfl⟩ .nil)))

private theorem emitAddSubCarry_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e e' : FlagEmit) (w : RegWidth) (op : AddSubOp) (rd : Reg)
    (lhsH rhsH cInH : FlagHandle) (lhsV rhsV : BitVec (arm64RegWidthToW w).bits) (cIn : Bool)
    (upds : List (Arm64Loc × FlagHandle))
    (hok : EmitOk e)
    (hlhs : HVal symAddr ab tls env0 e lhsH (.int (arm64RegWidthToW w) lhsV))
    (hrhs : HVal symAddr ab tls env0 e rhsH (.int (arm64RegWidthToW w) rhsV))
    (hcIn : HVal symAddr ab tls env0 e cInH (.bool cIn))
    (hemit : emitAddSubCarry e (arm64RegWidthToW w) op rd lhsH rhsH cInH = some (e', upds)) :
    let isSub := match op with | .SUB | .SUBS => true | .ADD | .ADDS => false
    let awc := AtomSep.AddWithCarry lhsV (if isSub then ~~~rhsV else rhsV) cIn
    let val64 : BitVec 64 := zeroExtW64 w awc.1
    let psLocs := if op.setsFlags then Arm64Loc.allFlags else []
    let psVals : List Val :=
      if op.setsFlags then [.bool awc.2.n, .bool awc.2.z, .bool awc.2.c, .bool awc.2.v] else []
    EmitOk e' ∧
    ∃ gprLocs gprVals,
      upds.map Prod.fst = gprLocs ++ psLocs ∧
      ((∃ n, arm64GprLoc? rd = some (.x n) ∧ gprLocs = [.x n] ∧ gprVals = [.int .w64 val64]) ∨
       (isArm64ZeroReg rd = true ∧ gprLocs = [] ∧ gprVals = [])) ∧
      All2 (fun p v => HVal symAddr ab tls env0 e' p.2 v ∧ v.ty = p.1.ty) upds (gprVals ++ psVals) := by
  dsimp only [emitAddSubCarry] at hemit
  let w' := arm64RegWidthToW w
  cases op with
  | ADD =>
      simp only [AddSubOp.setsFlags, Bool.not_false, ↓reduceIte] at hemit ⊢
      have hp1 := emit_push_spec symAddr ab tls env0 e (.adc w') [lhsH, rhsH, cInH]
        [.int w' lhsV, .int w' rhsV, .bool cIn] hok rfl (.cons hlhs (.cons hrhs (.cons hcIn .nil)))
      let p1 := e.push (.adc w') [lhsH, rhsH, cInH]
      have hRes : HVal symAddr ab tls env0 p1.1 p1.2 (.int w' (AtomSep.AddWithCarry lhsV rhsV cIn).1) := by
        rw [addWithCarry_fst_eq]; simpa [p1, evalCorePureOp, evalAdc, Val.asInt, Val.asBool] using hp1.2.2
      cases hwg : emitWriteGpr p1.1 rd w' p1.2 with
      | none => dsimp only [p1, w'] at hwg; rw [hwg] at hemit; cases hemit
      | some p2 =>
          rcases p2 with ⟨e2, gprUpd⟩
          have hwg' := hwg; dsimp only [p1, w'] at hwg'; rw [hwg'] at hemit
          cases hemit
          obtain ⟨hok2, _, gprVals, hGprShape, hGprF2⟩ :=
            emitWriteGpr_spec symAddr ab tls env0 p1.1 e' rd w p1.2 _ upds hp1.1 hRes hwg
          exact ⟨hok2, upds.map Prod.fst, gprVals, by simp, hGprShape, by simpa using hGprF2⟩
  | ADDS =>
      simp only [AddSubOp.setsFlags, Bool.not_false, ↓reduceIte] at hemit ⊢
      have hp1 := emit_push_spec symAddr ab tls env0 e (.adc w') [lhsH, rhsH, cInH]
        [.int w' lhsV, .int w' rhsV, .bool cIn] hok rfl (.cons hlhs (.cons hrhs (.cons hcIn .nil)))
      let p1 := e.push (.adc w') [lhsH, rhsH, cInH]
      have hRes : HVal symAddr ab tls env0 p1.1 p1.2 (.int w' (AtomSep.AddWithCarry lhsV rhsV cIn).1) := by
        rw [addWithCarry_fst_eq]; simpa [p1, evalCorePureOp, evalAdc, Val.asInt, Val.asBool] using hp1.2.2
      cases hwg : emitWriteGpr p1.1 rd w' p1.2 with
      | none =>
          dsimp only [p1, w'] at hwg; rw [hwg] at hemit; cases hemit
      | some p2 =>
          rcases p2 with ⟨e2, gprUpd⟩
          have hwg' := hwg; dsimp only [p1, w'] at hwg'; rw [hwg'] at hemit; dsimp only at hemit
          obtain ⟨hok2, hmono2, gprVals, hGprShape, hGprF2⟩ :=
            emitWriteGpr_spec symAddr ab tls env0 p1.1 e2 rd w p1.2 _ gprUpd hp1.1 hRes hwg
          have hL2 := hmono2 _ _ (hp1.2.1 _ _ hlhs); have hR2 := hmono2 _ _ (hp1.2.1 _ _ hrhs)
          have hC2 := hmono2 _ _ (hp1.2.1 _ _ hcIn)
          have hpC := emit_push_spec symAddr ab tls env0 e2 (.adcCarry w') [lhsH, rhsH, cInH]
            [.int w' lhsV, .int w' rhsV, .bool cIn] hok2 rfl (.cons hL2 (.cons hR2 (.cons hC2 .nil)))
          let pC := e2.push (.adcCarry w') [lhsH, rhsH, cInH]
          have hpV := emit_push_spec symAddr ab tls env0 pC.1 (.adcOvf w') [lhsH, rhsH, cInH]
            [.int w' lhsV, .int w' rhsV, .bool cIn] hpC.1 rfl
            (.cons (hpC.2.1 _ _ hL2) (.cons (hpC.2.1 _ _ hR2) (.cons (hpC.2.1 _ _ hC2) .nil)))
          let pV := pC.1.push (.adcOvf w') [lhsH, rhsH, cInH]
          have hnz := emitNZFlags_spec symAddr ab tls env0 pV.1 w' p1.2 _ hpV.1
            (hpV.2.1 _ _ (hpC.2.1 _ _ (hmono2 _ _ hRes)))
          simp only [Option.some.injEq, Prod.mk.injEq] at hemit; rcases hemit with ⟨rfl, rfl⟩
          refine ⟨hnz.1, gprUpd.map Prod.fst, gprVals, by simp [Arm64Loc.allFlags], hGprShape, ?_⟩
          apply All2.append (hGprF2.imp fun _ _ h => ⟨hnz.2.1 _ _ (hpV.2.1 _ _ (hpC.2.1 _ _ h.1)), h.2⟩)
          exact .cons ⟨hnz.2.2.1, rfl⟩ (.cons ⟨hnz.2.2.2, rfl⟩
            (.cons ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; rw [addWithCarry_c_eq_evalAdcCarry w' lhsV rhsV cIn, ← evalCorePureOp_adcCarry symAddr ab tls]; exact hnz.2.1 _ _ (hpV.2.1 _ _ hpC.2.2), rfl⟩
            (.cons ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; rw [addWithCarry_v_eq_evalAdcOvf w' lhsV rhsV cIn, ← evalCorePureOp_adcOvf symAddr ab tls]; exact hnz.2.1 _ _ hpV.2.2, rfl⟩ .nil)))
  | SUB =>
      simp only [AddSubOp.setsFlags, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hemit ⊢
      have hpB := emit_push_spec symAddr ab tls env0 e .boolNot [cInH] [.bool cIn] hok rfl (.cons hcIn .nil)
      let pB := e.push .boolNot [cInH]
      have hBIn : HVal symAddr ab tls env0 pB.1 pB.2 (.bool (!cIn)) := by simpa [pB, evalCorePureOp, Val.asBool] using hpB.2.2
      have hpS := emit_push_spec symAddr ab tls env0 pB.1 (.sbb w') [lhsH, rhsH, pB.2]
        [.int w' lhsV, .int w' rhsV, .bool (!cIn)] hpB.1 rfl
        (.cons (hpB.2.1 _ _ hlhs) (.cons (hpB.2.1 _ _ hrhs) (.cons hBIn .nil)))
      let pS := pB.1.push (.sbb w') [lhsH, rhsH, pB.2]
      have hRes : HVal symAddr ab tls env0 pS.1 pS.2 (.int w' (AtomSep.AddWithCarry lhsV (~~~rhsV) cIn).1) := by
        rw [addWithCarry_fst_eq, ← evalSbb_not_carry]; simpa [pS, pB, evalCorePureOp, Val.asInt, Val.asBool] using hpS.2.2
      cases hwg : emitWriteGpr pS.1 rd w' pS.2 with
      | none => dsimp only [pS, pB, w'] at hwg; rw [hwg] at hemit; cases hemit
      | some p3 =>
          rcases p3 with ⟨e3, gprUpd⟩
          have hwg' := hwg; dsimp only [pS, pB, w'] at hwg'; rw [hwg'] at hemit
          cases hemit
          obtain ⟨hok2, _, gprVals, hGprShape, hGprF2⟩ :=
            emitWriteGpr_spec symAddr ab tls env0 pS.1 e' rd w pS.2 _ upds hpS.1 hRes hwg
          exact ⟨hok2, upds.map Prod.fst, gprVals, by simp, hGprShape, by simpa using hGprF2⟩
  | SUBS =>
      simp only [AddSubOp.setsFlags, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hemit ⊢
      have hpB := emit_push_spec symAddr ab tls env0 e .boolNot [cInH] [.bool cIn] hok rfl (.cons hcIn .nil)
      let pB := e.push .boolNot [cInH]
      have hBIn : HVal symAddr ab tls env0 pB.1 pB.2 (.bool (!cIn)) := by simpa [pB, evalCorePureOp, Val.asBool] using hpB.2.2
      have hpS := emit_push_spec symAddr ab tls env0 pB.1 (.sbb w') [lhsH, rhsH, pB.2]
        [.int w' lhsV, .int w' rhsV, .bool (!cIn)] hpB.1 rfl
        (.cons (hpB.2.1 _ _ hlhs) (.cons (hpB.2.1 _ _ hrhs) (.cons hBIn .nil)))
      let pS := pB.1.push (.sbb w') [lhsH, rhsH, pB.2]
      have hRes : HVal symAddr ab tls env0 pS.1 pS.2 (.int w' (AtomSep.AddWithCarry lhsV (~~~rhsV) cIn).1) := by
        rw [addWithCarry_fst_eq, ← evalSbb_not_carry]; simpa [pS, pB, evalCorePureOp, Val.asInt, Val.asBool] using hpS.2.2
      cases hwg : emitWriteGpr pS.1 rd w' pS.2 with
      | none =>
          dsimp only [pS, pB, w'] at hwg; rw [hwg] at hemit; cases hemit
      | some p3 =>
          rcases p3 with ⟨e3, gprUpd⟩
          have hwg' := hwg; dsimp only [pS, pB, w'] at hwg'; rw [hwg'] at hemit; dsimp only at hemit
          obtain ⟨hok3, hmono3, gprVals, hGprShape, hGprF2⟩ :=
            emitWriteGpr_spec symAddr ab tls env0 pS.1 e3 rd w pS.2 _ gprUpd hpS.1 hRes hwg
          have hL3 := hmono3 _ _ (hpS.2.1 _ _ (hpB.2.1 _ _ hlhs))
          have hR3 := hmono3 _ _ (hpS.2.1 _ _ (hpB.2.1 _ _ hrhs))
          have hB3 := hmono3 _ _ (hpS.2.1 _ _ hBIn)
          have hpBo := emit_push_spec symAddr ab tls env0 e3 (.sbbBorrow w') [lhsH, rhsH, pB.2]
            [.int w' lhsV, .int w' rhsV, .bool (!cIn)] hok3 rfl (.cons hL3 (.cons hR3 (.cons hB3 .nil)))
          let pBo := e3.push (.sbbBorrow w') [lhsH, rhsH, pB.2]
          have hpCo := emit_push_spec symAddr ab tls env0 pBo.1 .boolNot [pBo.2]
            [.bool (evalSbbBorrow w' lhsV rhsV (!cIn))] hpBo.1 rfl
            (.cons (by rw [← evalCorePureOp_sbbBorrow symAddr ab tls]; exact hpBo.2.2) .nil)
          let pCo := pBo.1.push .boolNot [pBo.2]
          have hpVo := emit_push_spec symAddr ab tls env0 pCo.1 (.sbbOvf w') [lhsH, rhsH, pB.2]
            [.int w' lhsV, .int w' rhsV, .bool (!cIn)] hpCo.1 rfl
            (.cons (hpCo.2.1 _ _ (hpBo.2.1 _ _ hL3))
              (.cons (hpCo.2.1 _ _ (hpBo.2.1 _ _ hR3)) (.cons (hpCo.2.1 _ _ (hpBo.2.1 _ _ hB3)) .nil)))
          let pVo := pCo.1.push (.sbbOvf w') [lhsH, rhsH, pB.2]
          have hnz := emitNZFlags_spec symAddr ab tls env0 pVo.1 w' pS.2 _ hpVo.1
            (hpVo.2.1 _ _ (hpCo.2.1 _ _ (hpBo.2.1 _ _ (hmono3 _ _ hRes))))
          simp only [Option.some.injEq, Prod.mk.injEq] at hemit; rcases hemit with ⟨rfl, rfl⟩
          refine ⟨hnz.1, gprUpd.map Prod.fst, gprVals, by simp [Arm64Loc.allFlags], hGprShape, ?_⟩
          apply All2.append (hGprF2.imp fun _ _ h => ⟨hnz.2.1 _ _ (hpVo.2.1 _ _ (hpCo.2.1 _ _ (hpBo.2.1 _ _ h.1))), h.2⟩)
          exact .cons ⟨hnz.2.2.1, rfl⟩ (.cons ⟨hnz.2.2.2, rfl⟩
            (.cons ⟨by dsimp only; rw [addWithCarry_not_c_eq_not_evalSbbBorrow w' lhsV rhsV cIn, ← evalCorePureOp_boolNot symAddr ab tls]; exact hnz.2.1 _ _ (hpVo.2.1 _ _ hpCo.2.2), rfl⟩
            (.cons ⟨by dsimp only; rw [addWithCarry_not_v_eq_evalSbbOvf w' lhsV rhsV cIn, ← evalCorePureOp_sbbOvf symAddr ab tls]; exact hnz.2.1 _ _ hpVo.2.2, rfl⟩ .nil)))

private theorem emitCondCompareFlags_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e : FlagEmit) (w : RegWidth) (isSub : Bool)
    (condH lhsH rhsH : FlagHandle) (holds : Bool)
    (lhsV rhsV : BitVec (arm64RegWidthToW w).bits) (nzcv : BitVec 4)
    (hok : EmitOk e)
    (hcond : HVal symAddr ab tls env0 e condH (.bool holds))
    (hlhs : HVal symAddr ab tls env0 e lhsH (.int (arm64RegWidthToW w) lhsV))
    (hrhs : HVal symAddr ab tls env0 e rhsH (.int (arm64RegWidthToW w) rhsV)) :
    let (e', upds) := emitCondCompareFlags e (arm64RegWidthToW w) isSub condH lhsH rhsH nzcv
    let ps1 := if isSub then AtomSep.subPState lhsV rhsV else AtomSep.addPState lhsV rhsV
    let ps := if holds then ps1 else PState.ofBits4 nzcv
    EmitOk e' ∧
    upds.map Prod.fst = Arm64Loc.allFlags ∧
    All2 (fun p v => HVal symAddr ab tls env0 e' p.2 v ∧ v.ty = p.1.ty)
      upds [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] := by
  dsimp only [emitCondCompareFlags]
  let w' := arm64RegWidthToW w
  have hndBop : (CorePureOp.bin (if isSub then .sub else .add) w').isDiv = false := by cases isSub <;> rfl
  have hp1 := emit_push_spec symAddr ab tls env0 e (.bin (if isSub then .sub else .add) w') [lhsH, rhsH]
    [.int w' lhsV, .int w' rhsV] hok hndBop (.cons hlhs (.cons hrhs .nil))
  let p1 := e.push (.bin (if isSub then .sub else .add) w') [lhsH, rhsH]
  have hResVal : HVal symAddr ab tls env0 p1.1 p1.2 (.int w' (if isSub then lhsV - rhsV else lhsV + rhsV)) := by
    cases isSub <;> simpa [p1, evalCorePureOp, evalBinOp, Val.asInt] using hp1.2.2
  have hnz := emitNZFlags_spec symAddr ab tls env0 p1.1 w' p1.2 _ hp1.1 hResVal
  let nz := emitNZFlags p1.1 w' p1.2
  let ps1 := if isSub then AtomSep.subPState lhsV rhsV else AtomSep.addPState lhsV rhsV
  have hLhs2 := hnz.2.1 _ _ (hp1.2.1 _ _ hlhs)
  have hRhs2 := hnz.2.1 _ _ (hp1.2.1 _ _ hrhs)
  have hCond2 := hnz.2.1 _ _ (hp1.2.1 _ _ hcond)
  have hCV : let p3 := if isSub then
        let p3a := nz.1.push (.cmp .uge w') [lhsH, rhsH]
        let p3b := p3a.1.push (.ovf .subS w') [lhsH, rhsH]
        (p3b.1, p3a.2, p3b.2)
      else
        let p3a := nz.1.push (.ovf .addU w') [lhsH, rhsH]
        let p3b := p3a.1.push (.ovf .addS w') [lhsH, rhsH]
        (p3b.1, p3a.2, p3b.2)
      EmitOk p3.1 ∧
      (∀ h0 v0, HVal symAddr ab tls env0 nz.1 h0 v0 → HVal symAddr ab tls env0 p3.1 h0 v0) ∧
      HVal symAddr ab tls env0 p3.1 p3.2.1 (.bool ps1.c) ∧
      HVal symAddr ab tls env0 p3.1 p3.2.2 (.bool ps1.v) := by
    cases isSub with
    | false =>
        have hpC := emit_push_spec symAddr ab tls env0 nz.1 (.ovf .addU w') [lhsH, rhsH]
          [.int w' lhsV, .int w' rhsV] hnz.1 rfl (.cons hLhs2 (.cons hRhs2 .nil))
        let pC := nz.1.push (.ovf .addU w') [lhsH, rhsH]
        have hpV := emit_push_spec symAddr ab tls env0 pC.1 (.ovf .addS w') [lhsH, rhsH]
          [.int w' lhsV, .int w' rhsV] hpC.1 rfl (.cons (hpC.2.1 _ _ hLhs2) (.cons (hpC.2.1 _ _ hRhs2) .nil))
        exact ⟨hpV.1, fun _ _ hv => hpV.2.1 _ _ (hpC.2.1 _ _ hv),
          by rw [show ps1.c = evalOvfPred .addU w' lhsV rhsV from addPState_c lhsV rhsV,
                 ← evalCorePureOp_ovf symAddr ab tls]
             exact hpV.2.1 _ _ hpC.2.2,
          by rw [show ps1.v = evalOvfPred .addS w' lhsV rhsV from addPState_v lhsV rhsV,
                 ← evalCorePureOp_ovf symAddr ab tls]
             exact hpV.2.2⟩
    | true =>
        have hpC := emit_push_spec symAddr ab tls env0 nz.1 (.cmp .uge w') [lhsH, rhsH]
          [.int w' lhsV, .int w' rhsV] hnz.1 rfl (.cons hLhs2 (.cons hRhs2 .nil))
        let pC := nz.1.push (.cmp .uge w') [lhsH, rhsH]
        have hpV := emit_push_spec symAddr ab tls env0 pC.1 (.ovf .subS w') [lhsH, rhsH]
          [.int w' lhsV, .int w' rhsV] hpC.1 rfl (.cons (hpC.2.1 _ _ hLhs2) (.cons (hpC.2.1 _ _ hRhs2) .nil))
        exact ⟨hpV.1, fun _ _ hv => hpV.2.1 _ _ (hpC.2.1 _ _ hv),
          by rw [show ps1.c = evalCmpPred .uge w' lhsV rhsV from subPState_c lhsV rhsV,
                 ← evalCorePureOp_cmp symAddr ab tls]
             exact hpV.2.1 _ _ hpC.2.2,
          by rw [show ps1.v = evalOvfPred .subS w' lhsV rhsV from subPState_v lhsV rhsV,
                 ← evalCorePureOp_ovf symAddr ab tls]
             exact hpV.2.2⟩
  let p3 := if isSub then
      let p3a := nz.1.push (.cmp .uge w') [lhsH, rhsH]
      let p3b := p3a.1.push (.ovf .subS w') [lhsH, rhsH]
      (p3b.1, p3a.2, p3b.2)
    else
      let p3a := nz.1.push (.ovf .addU w') [lhsH, rhsH]
      let p3b := p3a.1.push (.ovf .addS w') [lhsH, rhsH]
      (p3b.1, p3a.2, p3b.2)
  have hN1 : HVal symAddr ab tls env0 p3.1 nz.2.1 (.bool ps1.n) := by
    rw [show ps1.n = (if isSub then lhsV - rhsV else lhsV + rhsV).msb by
      cases isSub
      · exact addPState_n lhsV rhsV
      · exact subPState_n lhsV rhsV]
    exact hCV.2.1 _ _ hnz.2.2.1
  have hZ1 : HVal symAddr ab tls env0 p3.1 nz.2.2 (.bool ps1.z) := by
    rw [show ps1.z = ((if isSub then lhsV - rhsV else lhsV + rhsV) == BitVec.ofNat w'.bits 0) by
      cases isSub
      · exact addPState_z lhsV rhsV
      · exact subPState_z lhsV rhsV]
    exact hCV.2.1 _ _ hnz.2.2.2
  have hCond3 := hCV.2.1 _ _ hCond2
  have hpN0 := emit_push_spec symAddr ab tls env0 p3.1 (.constBool (nzcv.getLsbD 3)) [] [] hCV.1 rfl .nil
  let p4 := p3.1.push (.constBool (nzcv.getLsbD 3)) []
  have hpZ0 := emit_push_spec symAddr ab tls env0 p4.1 (.constBool (nzcv.getLsbD 2)) [] [] hpN0.1 rfl .nil
  let p5 := p4.1.push (.constBool (nzcv.getLsbD 2)) []
  have hpC0 := emit_push_spec symAddr ab tls env0 p5.1 (.constBool (nzcv.getLsbD 1)) [] [] hpZ0.1 rfl .nil
  let p6 := p5.1.push (.constBool (nzcv.getLsbD 1)) []
  have hpV0 := emit_push_spec symAddr ab tls env0 p6.1 (.constBool (nzcv.getLsbD 0)) [] [] hpC0.1 rfl .nil
  let p7 := p6.1.push (.constBool (nzcv.getLsbD 0)) []
  have lift7 : ∀ h0 v0, HVal symAddr ab tls env0 p3.1 h0 v0 → HVal symAddr ab tls env0 p7.1 h0 v0 :=
    fun _ _ hv => hpV0.2.1 _ _ (hpC0.2.1 _ _ (hpZ0.2.1 _ _ (hpN0.2.1 _ _ hv)))
  have hpNS := emit_push_spec symAddr ab tls env0 p7.1 (.select .bool) [condH, nz.2.1, p4.2]
    [.bool holds, .bool ps1.n, .bool (nzcv.getLsbD 3)] hpV0.1 rfl
    (.cons (lift7 _ _ hCond3) (.cons (lift7 _ _ hN1) (.cons (hpV0.2.1 _ _ (hpC0.2.1 _ _ (hpZ0.2.1 _ _ hpN0.2.2))) .nil)))
  let p8 := p7.1.push (.select .bool) [condH, nz.2.1, p4.2]
  have hpZS := emit_push_spec symAddr ab tls env0 p8.1 (.select .bool) [condH, nz.2.2, p5.2]
    [.bool holds, .bool ps1.z, .bool (nzcv.getLsbD 2)] hpNS.1 rfl
    (.cons (hpNS.2.1 _ _ (lift7 _ _ hCond3)) (.cons (hpNS.2.1 _ _ (lift7 _ _ hZ1))
      (.cons (hpNS.2.1 _ _ (hpV0.2.1 _ _ (hpC0.2.1 _ _ hpZ0.2.2))) .nil)))
  let p9 := p8.1.push (.select .bool) [condH, nz.2.2, p5.2]
  have hpCS := emit_push_spec symAddr ab tls env0 p9.1 (.select .bool) [condH, p3.2.1, p6.2]
    [.bool holds, .bool ps1.c, .bool (nzcv.getLsbD 1)] hpZS.1 rfl
    (.cons (hpZS.2.1 _ _ (hpNS.2.1 _ _ (lift7 _ _ hCond3)))
      (.cons (hpZS.2.1 _ _ (hpNS.2.1 _ _ (lift7 _ _ hCV.2.2.1)))
        (.cons (hpZS.2.1 _ _ (hpNS.2.1 _ _ (hpV0.2.1 _ _ hpC0.2.2))) .nil)))
  let p10 := p9.1.push (.select .bool) [condH, p3.2.1, p6.2]
  have hpVS := emit_push_spec symAddr ab tls env0 p10.1 (.select .bool) [condH, p3.2.2, p7.2]
    [.bool holds, .bool ps1.v, .bool (nzcv.getLsbD 0)] hpCS.1 rfl
    (.cons (hpCS.2.1 _ _ (hpZS.2.1 _ _ (hpNS.2.1 _ _ (lift7 _ _ hCond3))))
      (.cons (hpCS.2.1 _ _ (hpZS.2.1 _ _ (hpNS.2.1 _ _ (lift7 _ _ hCV.2.2.2))))
        (.cons (hpCS.2.1 _ _ (hpZS.2.1 _ _ (hpNS.2.1 _ _ hpV0.2.2))) .nil)))
  have selBool : ∀ (a b : Bool),
      evalCorePureOp symAddr ab tls (.select .bool) [.bool holds, .bool a, .bool b] =
        .bool (if holds then a else b) := fun a b => by
    cases holds
    · exact evalCorePureOp_select_false symAddr ab tls .bool rfl
    · exact evalCorePureOp_select_true symAddr ab tls .bool rfl
  refine ⟨hpVS.1, rfl, ?_⟩
  exact .cons ⟨by have h := hpVS.2.1 _ _ (hpCS.2.1 _ _ (hpZS.2.1 _ _ hpNS.2.2)); rw [selBool] at h; cases holds <;> exact h, rfl⟩
    (.cons ⟨by have h := hpVS.2.1 _ _ (hpCS.2.1 _ _ hpZS.2.2); rw [selBool] at h; cases holds <;> exact h, rfl⟩
    (.cons ⟨by have h := hpVS.2.1 _ _ hpCS.2.2; rw [selBool] at h; cases holds <;> exact h, rfl⟩
    (.cons ⟨by have h := hpVS.2.2; rw [selBool] at h; cases holds <;> exact h, rfl⟩ .nil)))

private theorem emitCondSelect_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e e' : FlagEmit) (w : RegWidth) (op : CondSelectOp)
    (rd : Reg) (condH tValH mValH : FlagHandle) (holds : Bool)
    (tV mV : BitVec (arm64RegWidthToW w).bits) (upds : List (Arm64Loc × FlagHandle))
    (hok : EmitOk e)
    (hcond : HVal symAddr ab tls env0 e condH (.bool holds))
    (htVal : HVal symAddr ab tls env0 e tValH (.int (arm64RegWidthToW w) tV))
    (hmVal : HVal symAddr ab tls env0 e mValH (.int (arm64RegWidthToW w) mV))
    (hemit : emitCondSelect e (arm64RegWidthToW w) op rd condH tValH mValH = some (e', upds)) :
    let w' := arm64RegWidthToW w
    let fV : BitVec w'.bits := match op with
      | .CSEL => mV | .CSINC => mV + BitVec.ofNat w'.bits 1 | .CSINV => ~~~mV | .CSNEG => -mV
    let selW := if holds then tV else fV
    let val64 : BitVec 64 := zeroExtW64 w selW
    EmitOk e' ∧
    ∃ gprLocs gprVals,
      upds.map Prod.fst = gprLocs ∧
      ((∃ n, arm64GprLoc? rd = some (.x n) ∧ gprLocs = [.x n] ∧ gprVals = [.int .w64 val64]) ∨
       (isArm64ZeroReg rd = true ∧ gprLocs = [] ∧ gprVals = [])) ∧
      All2 (fun p v => HVal symAddr ab tls env0 e' p.2 v ∧ v.ty = p.1.ty) upds gprVals := by
  dsimp only [emitCondSelect] at hemit
  let w' := arm64RegWidthToW w
  let fV : BitVec w'.bits := match op with
    | .CSEL => mV | .CSINC => mV + BitVec.ofNat w'.bits 1 | .CSINV => ~~~mV | .CSNEG => -mV
  have hFalse : let p1 := match op with
        | .CSEL => (e, mValH)
        | .CSINC => let p1a := e.push (.const w' (BitVec.ofNat w'.bits 1)) []; p1a.1.push (.bin .add w') [mValH, p1a.2]
        | .CSINV => e.push (.un .not w') [mValH]
        | .CSNEG => e.push (.un .neg w') [mValH]
      EmitOk p1.1 ∧
      (∀ h0 v0, HVal symAddr ab tls env0 e h0 v0 → HVal symAddr ab tls env0 p1.1 h0 v0) ∧
      HVal symAddr ab tls env0 p1.1 p1.2 (.int w' fV) := by
    cases op with
    | CSEL => exact ⟨hok, fun _ _ hv => hv, hmVal⟩
    | CSINC =>
        have hp1 := emit_push_spec symAddr ab tls env0 e (.const w' (BitVec.ofNat w'.bits 1)) [] [] hok rfl .nil
        let p1a := e.push (.const w' (BitVec.ofNat w'.bits 1)) []
        have hp2 := emit_push_spec symAddr ab tls env0 p1a.1 (.bin .add w') [mValH, p1a.2]
          [.int w' mV, .int w' (BitVec.ofNat w'.bits 1)] hp1.1 rfl (.cons (hp1.2.1 _ _ hmVal) (.cons hp1.2.2 .nil))
        exact ⟨hp2.1, fun _ _ hv => hp2.2.1 _ _ (hp1.2.1 _ _ hv), by simpa [fV, evalCorePureOp, evalBinOp, Val.asInt] using hp2.2.2⟩
    | CSINV =>
        have hp := emit_push_spec symAddr ab tls env0 e (.un .not w') [mValH] [.int w' mV] hok rfl (.cons hmVal .nil)
        exact ⟨hp.1, hp.2.1, by simpa [fV, evalCorePureOp, evalUnOp, Val.asInt] using hp.2.2⟩
    | CSNEG =>
        have hp := emit_push_spec symAddr ab tls env0 e (.un .neg w') [mValH] [.int w' mV] hok rfl (.cons hmVal .nil)
        exact ⟨hp.1, hp.2.1, by simpa [fV, evalCorePureOp, evalUnOp, Val.asInt] using hp.2.2⟩
  let p1 := match op with
    | .CSEL => (e, mValH)
    | .CSINC => let p1a := e.push (.const w' (BitVec.ofNat w'.bits 1)) []; p1a.1.push (.bin .add w') [mValH, p1a.2]
    | .CSINV => e.push (.un .not w') [mValH]
    | .CSNEG => e.push (.un .neg w') [mValH]
  have hpSel := emit_push_spec symAddr ab tls env0 p1.1 (.select (.int w')) [condH, tValH, p1.2]
    [.bool holds, .int w' tV, .int w' fV] hFalse.1 rfl
    (.cons (hFalse.2.1 _ _ hcond) (.cons (hFalse.2.1 _ _ htVal) (.cons hFalse.2.2 .nil)))
  let p2 := p1.1.push (.select (.int w')) [condH, tValH, p1.2]
  have hSelVal : HVal symAddr ab tls env0 p2.1 p2.2 (.int w' (if holds then tV else fV)) := by
    rw [show (.int w' (if holds then tV else fV) : Val) =
      evalCorePureOp symAddr ab tls (.select (.int w')) [.bool holds, .int w' tV, .int w' fV] by
        cases holds
        · exact (evalCorePureOp_select_false symAddr ab tls (.int w') rfl).symm
        · exact (evalCorePureOp_select_true symAddr ab tls (.int w') rfl).symm]
    exact hpSel.2.2
  obtain ⟨hok3, _, gprVals, hGprShape, hGprF2⟩ :=
    emitWriteGpr_spec symAddr ab tls env0 p2.1 e' rd w p2.2 _ upds hpSel.1 hSelVal hemit
  exact ⟨hok3, upds.map Prod.fst, gprVals, rfl, hGprShape, hGprF2⟩

private theorem bvInsertBits_64_64_zero (x : BitVec 128) :
    bvInsertBits 64 64 x 0#128 = (x.truncate 64).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bvInsertBits_getLsbD 64 64 x 0#128 hi]
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  by_cases h64 : i < 64
  · simp [h64]
  · have hin : 64 ≤ i ∧ i < 64 + 64 := by omega
    simp [hin, h64]

private theorem emitFpCondSelect64_spec (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env0 : List Val) (e : FlagEmit) (rd : VReg)
    (condH tValH mValH : FlagHandle) (holds : Bool) (tV mV : BitVec 128)
    (hok : EmitOk e)
    (hcond : HVal symAddr ab tls env0 e condH (.bool holds))
    (htVal : HVal symAddr ab tls env0 e tValH (.v128 tV))
    (hmVal : HVal symAddr ab tls env0 e mValH (.v128 mV)) :
    let p := emitFpCondSelect64 e rd condH tValH mValH
    let sel64 : BitVec 64 := if holds then tV.truncate 64 else mV.truncate 64
    EmitOk p.1 ∧
    p.2.map Prod.fst = [Arm64Loc.ofVReg rd] ∧
    All2 (fun q v => HVal symAddr ab tls env0 p.1 q.2 v ∧ v.ty = q.1.ty) p.2
      [.v128 (sel64.zeroExtend 128)] := by
  dsimp only [emitFpCondSelect64]
  let pSel := e.push (.select .v128) [condH, tValH, mValH]
  have hpSel := emit_push_spec symAddr ab tls env0 e (.select .v128) [condH, tValH, mValH]
    [.bool holds, .v128 tV, .v128 mV] hok rfl (.cons hcond (.cons htVal (.cons hmVal .nil)))
  have hSelVal : HVal symAddr ab tls env0 pSel.1 pSel.2 (.v128 (if holds then tV else mV)) := by
    rw [show (.v128 (if holds then tV else mV) : Val) =
      evalCorePureOp symAddr ab tls (.select .v128) [.bool holds, .v128 tV, .v128 mV] by
        cases holds
        · exact (evalCorePureOp_select_false symAddr ab tls .v128 rfl).symm
        · exact (evalCorePureOp_select_true symAddr ab tls .v128 rfl).symm]
    exact hpSel.2.2
  let pZero := pSel.1.push (.const128 0#128) []
  have hpZero := emit_push_spec symAddr ab tls env0 pSel.1 (.const128 0#128) [] []
    hpSel.1 rfl .nil
  let pRes := pZero.1.push (.insertLane128 64 64) [pSel.2, pZero.2]
  have hpRes := emit_push_spec symAddr ab tls env0 pZero.1 (.insertLane128 64 64) [pSel.2, pZero.2]
    [.v128 (if holds then tV else mV), .v128 0#128] hpZero.1 rfl
    (.cons (hpZero.2.1 _ _ hSelVal) (.cons hpZero.2.2 .nil))
  have hResEq :
      evalCorePureOp symAddr ab tls (.insertLane128 64 64)
        [.v128 (if holds then tV else mV), .v128 0#128] =
      .v128 ((if holds then tV.truncate 64 else mV.truncate 64).zeroExtend 128) := by
    simp only [evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as128, bvInsertBits_64_64_zero]
    cases holds <;> rfl
  refine ⟨hpRes.1, rfl, .cons ⟨?_, by simp [Arm64Loc.ofVReg, Arm64Loc.ty]⟩ .nil⟩
  rw [← hResEq]
  exact hpRes.2.2

private theorem finishFlagRule_destruct {cc : CallConv Arm64Loc} {st st' : Arm64StepState}
    {ops prefixOps : List Op} {mBase : LocMap Arm64Loc} {e : FlagEmit}
    {updates : List (Arm64Loc × FlagHandle)}
    (h : finishFlagRule cc st ops prefixOps mBase e updates = some st') :
    ops = prefixOps ++ e.opsRev.reverse ∧
    PreservedMap.disjointInReg st.savedMap (updates.map Prod.fst) = true ∧
    retAddrDisjoint (some .x30) cc st.retState (updates.map Prod.fst) = true ∧
    st' = { st with locMap := applyFlagLocUpdates mBase e.depth updates } := by
  dsimp only [finishFlagRule] at h
  split at h
  · rename_i hcond; cases h
    simp only [Bool.and_eq_true, arm64OpsEq_iff] at hcond
    exact ⟨hcond.1.1, hcond.1.2, hcond.2, rfl⟩
  · cases h

private theorem noSp_of_gpr_flags {gprLocs psLocs : List Arm64Loc} {rd : Reg}
    {gprVals : List Val} {val64 : BitVec 64}
    (hGpr : (∃ n, arm64GprLoc? rd = some (.x n) ∧ gprLocs = [.x n] ∧ gprVals = [.int .w64 val64]) ∨
            (isArm64ZeroReg rd = true ∧ gprLocs = [] ∧ gprVals = []))
    (hPs : psLocs = Arm64Loc.allFlags ∨ psLocs = []) :
    ∀ l ∈ gprLocs ++ psLocs, l ≠ .sp := by
  intro l hl
  rw [List.mem_append] at hl
  rcases hl with hl | hl
  · rcases hGpr with ⟨n, _, rfl, _⟩ | ⟨_, rfl, _⟩
    · simp at hl; subst hl; intro h; cases h
    · simp at hl
  · rcases hPs with rfl | rfl
    · simp [Arm64Loc.allFlags] at hl; rcases hl with rfl | rfl | rfl | rfl <;> (intro h; cases h)
    · simp at hl

private theorem writeReg_eq_writeReg64_of_w (rb : AtomSep.MachineRegs) (w : RegWidth) (rd : Reg)
    (resW : BitVec (arm64RegWidthToW w).bits) :
    rb.writeReg w rd (zeroExtW64 w resW) = rb.writeReg64 rd (zeroExtW64 w resW) := by
  cases w with
  | W32 =>
      dsimp only [zeroExtW64, arm64RegWidthToW, W.bits, AtomSep.MachineRegs.writeReg] at resW ⊢
      simp [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le]
  | W64 => rfl

/-! ## Private Family Soundness Combinators -/

private theorem sound_addSubFlags_family
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (w : RegWidth) (op : AddSubOp) (rd rn : Reg)
    (yFn : _root_.Arm64.State → BitVec 64) (st st' : Arm64StepState) (ops : List Op)
    (eMid eEnd : FlagEmit) (lhsH rhsH : FlagHandle) (updates : List (Arm64Loc × FlagHandle))
    (hsf : op.setsFlags = true)
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ s : _root_.Arm64.State, (execInstPure insn s).dit = s.dit)
    (hEvalFn : ∀ s : _root_.Arm64.State,
        let awc := AtomSep.evalAddSubNoCarry w op (s.readReg w rn) (yFn s)
        AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) =
          some (pc + 4#64, AtomSep.applyOptPState ((AtomSep.MachineRegs.ofState s).writeReg w rd awc.1) awc.2))
    (hMid : ∀ symAddr ab tls env (s : _root_.Arm64.State),
        LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s →
        EmitOk eMid ∧
        HVal symAddr ab tls env eMid lhsH (.int (arm64RegWidthToW w) (regValAtW s rn (arm64RegWidthToW w))) ∧
        HVal symAddr ab tls env eMid rhsH (.int (arm64RegWidthToW w) ((yFn s).truncate (arm64RegWidthToW w).bits)))
    (has : emitAddSubFlags eMid (arm64RegWidthToW w) (op == .SUBS) rd lhsH rhsH = some (eEnd, updates))
    (hFin : finishFlagRule cc st ops [] st.locMap eEnd updates = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  obtain ⟨rfl, hDisjS, hDisjR, rfl⟩ := finishFlagRule_destruct hFin
  apply arm64InsnSimOk_of_pure_step lm ctx cc pc insn st _ _ hpure hdit
  intro envCtx cfg ab onExit env s k hMatch
  let symAddr := arm64V4Arch.symAddr envCtx; let tls := arm64V4Arch.tlsBase cfg
  obtain ⟨hokM, hLhs, hRhs⟩ := hMid symAddr ab tls env s hMatch
  obtain ⟨hokE, gprLocs, gprVals, hLocsEq, hGprShape, hF2⟩ :=
    emitAddSubFlags_spec symAddr ab tls env eMid eEnd w (op == .SUBS) rd lhsH rhsH _ _ updates hokM hLhs hRhs has
  let awc := AtomSep.evalAddSubNoCarry w op (s.readReg w rn) (yFn s)
  let rb' := AtomSep.applyOptPState ((AtomSep.MachineRegs.ofState s).writeReg w rd awc.1) awc.2
  let ps := if (op == .SUBS) then AtomSep.subPState (regValAtW s rn (arm64RegWidthToW w)) ((yFn s).truncate _)
            else AtomSep.addPState (regValAtW s rn (arm64RegWidthToW w)) ((yFn s).truncate _)
  have hAwcEq : rb' = AtomSep.applyOptPState
      ((AtomSep.MachineRegs.ofState s).writeReg64 rd
        (zeroExtW64 w (if (op == .SUBS) then regValAtW s rn (arm64RegWidthToW w) - (yFn s).truncate _
                       else regValAtW s rn (arm64RegWidthToW w) + (yFn s).truncate _))) (some ps) := by
    cases op <;> simp [AddSubOp.setsFlags] at hsf
    all_goals cases w <;>
      (simp [rb', awc, ps, zeroExtW64, W.bits, AtomSep.evalAddSubNoCarry, AtomSep.MachineRegs.writeReg,
        regValAtW, arm64RegWidthToW, CpuState.readReg, CpuState.readReg32,
        BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le,
        show (AddSubOp.SUBS == .SUBS) = true from rfl,
        show (AddSubOp.ADDS == .SUBS) = false from rfl] <;> rfl)
  have hApply : arm64ApplyRegs rb' s =
      Arm64Loc.writeLocs s ((updates.map Prod.fst).zip (gprVals ++ [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v])) := by
    rw [hAwcEq, hLocsEq]
    exact arm64ApplyRegs_writeReg64_pstate s rd _ (some ps) gprLocs gprVals hGprShape
  exact ⟨rb', updates.map Prod.fst, gprVals ++ [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v],
    hEvalFn s, hApply, by rw [hLocsEq]; exact noSp_of_gpr_flags hGprShape (Or.inl rfl), hDisjS, hDisjR,
    wpOps_pureRev_entails lm envCtx cfg ab onExit eEnd st.locMap _ env s _ k updates _ hokE hMatch rfl hApply hF2⟩

private theorem sound_logicalFlags_family
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (w : RegWidth) (op : LogicalOp) (rd rn : Reg)
    (yFn : _root_.Arm64.State → BitVec 64) (st st' : Arm64StepState) (ops : List Op)
    (eMid eEnd : FlagEmit) (lhsH rhsH : FlagHandle) (updates : List (Arm64Loc × FlagHandle))
    (hop : op = .ANDS ∨ op = .BICS)
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ s : _root_.Arm64.State, (execInstPure insn s).dit = s.dit)
    (hEvalFn : ∀ s : _root_.Arm64.State,
        let lg := AtomSep.evalLogicalPure w op (s.readReg w rn) (yFn s)
        AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) =
          some (pc + 4#64, AtomSep.applyOptPState ((AtomSep.MachineRegs.ofState s).writeReg w rd lg.1) lg.2))
    (hMid : ∀ symAddr ab tls env (s : _root_.Arm64.State),
        LocMap.EnvMatches Arm64Loc.readLoc st.locMap env s →
        EmitOk eMid ∧
        HVal symAddr ab tls env eMid lhsH (.int (arm64RegWidthToW w) (regValAtW s rn (arm64RegWidthToW w))) ∧
        HVal symAddr ab tls env eMid rhsH (.int (arm64RegWidthToW w) ((yFn s).truncate (arm64RegWidthToW w).bits)))
    (hlg : emitLogicalFlags eMid (arm64RegWidthToW w) (op == .BICS) rd lhsH rhsH = some (eEnd, updates))
    (hFin : finishFlagRule cc st ops [] st.locMap eEnd updates = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  obtain ⟨rfl, hDisjS, hDisjR, rfl⟩ := finishFlagRule_destruct hFin
  apply arm64InsnSimOk_of_pure_step lm ctx cc pc insn st _ _ hpure hdit
  intro envCtx cfg ab onExit env s k hMatch
  let symAddr := arm64V4Arch.symAddr envCtx; let tls := arm64V4Arch.tlsBase cfg
  obtain ⟨hokM, hLhs, hRhs⟩ := hMid symAddr ab tls env s hMatch
  obtain ⟨hokE, gprLocs, gprVals, hLocsEq, hGprShape, hF2⟩ :=
    emitLogicalFlags_spec symAddr ab tls env eMid eEnd w (op == .BICS) rd lhsH rhsH _ _ updates hokM hLhs hRhs hlg
  let lg := AtomSep.evalLogicalPure w op (s.readReg w rn) (yFn s)
  let rb' := AtomSep.applyOptPState ((AtomSep.MachineRegs.ofState s).writeReg w rd lg.1) lg.2
  let resW := regValAtW s rn (arm64RegWidthToW w) &&&
    (if (op == .BICS) then ~~~((yFn s).truncate _) else (yFn s).truncate _)
  let ps := AtomSep.logicalPState resW
  have hLgEq : rb' = AtomSep.applyOptPState
      ((AtomSep.MachineRegs.ofState s).writeReg64 rd (zeroExtW64 w resW)) (some ps) := by
    rcases hop with rfl | rfl <;> cases w <;>
      (simp [rb', lg, resW, ps, zeroExtW64, W.bits, AtomSep.evalLogicalPure, AtomSep.MachineRegs.writeReg,
        regValAtW, arm64RegWidthToW, CpuState.readReg, CpuState.readReg32,
        BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le,
        BitVec.setWidth_and, BitVec.setWidth_not,
        show (LogicalOp.BICS == .BICS) = true from rfl,
        show (LogicalOp.ANDS == .BICS) = false from rfl] <;> rfl)
  have hApply : arm64ApplyRegs rb' s =
      Arm64Loc.writeLocs s ((updates.map Prod.fst).zip (gprVals ++ [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v])) := by
    rw [hLgEq, hLocsEq]
    exact arm64ApplyRegs_writeReg64_pstate s rd _ (some ps) gprLocs gprVals hGprShape
  exact ⟨rb', updates.map Prod.fst, gprVals ++ [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v],
    hEvalFn s, hApply, by rw [hLocsEq]; exact noSp_of_gpr_flags hGprShape (Or.inl rfl), hDisjS, hDisjR,
    wpOps_pureRev_entails lm envCtx cfg ab onExit eEnd st.locMap _ env s _ k updates _ hokE hMatch rfl hApply hF2⟩

private theorem sound_condCompare_family
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (w : RegWidth) (isSub isImm : Bool)
    (rn : Reg) (rhs64 : BitVec 64) (rm : Reg) (nzcv : BitVec 4) (cond : CondCode)
    (st st' : Arm64StepState) (ops cOps : List Op) (condVar : VarId)
    (eMid : FlagEmit) (lhsH rhsH : FlagHandle)
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ s : _root_.Arm64.State, (execInstPure insn s).dit = s.dit)
    (hco : arm64CondOps cond st.locMap = some (cOps, condVar))
    (hEvalFn : ∀ s : _root_.Arm64.State,
        AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) =
          some (AtomSep.evalCondComparePure pc w isSub isImm rn rhs64 rm nzcv cond (AtomSep.MachineRegs.ofState s)))
    (hMid : ∀ symAddr ab tls env1 (s : _root_.Arm64.State),
        LocMap.EnvMatches Arm64Loc.readLoc (LocMap.shift st.locMap cOps.length) env1 s →
        envGet env1 condVar = .bool (ConditionHolds cond s.pstate) →
        EmitOk eMid ∧
        HVal symAddr ab tls env1 eMid (.base condVar) (.bool (ConditionHolds cond s.pstate)) ∧
        HVal symAddr ab tls env1 eMid lhsH (.int (arm64RegWidthToW w) (regValAtW s rn (arm64RegWidthToW w))) ∧
        HVal symAddr ab tls env1 eMid rhsH
          (.int (arm64RegWidthToW w) ((if isImm then rhs64 else s.readReg w rm).truncate (arm64RegWidthToW w).bits)))
    (hFin : let p3 := emitCondCompareFlags eMid (arm64RegWidthToW w) isSub (.base condVar) lhsH rhsH nzcv
            finishFlagRule cc st ops cOps (LocMap.shift st.locMap cOps.length) p3.1 p3.2 = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  let m1 := LocMap.shift st.locMap cOps.length
  let p3 := emitCondCompareFlags eMid (arm64RegWidthToW w) isSub (.base condVar) lhsH rhsH nzcv
  obtain ⟨rfl, hDisjS, hDisjR, rfl⟩ := finishFlagRule_destruct hFin
  apply arm64InsnSimOk_of_pure_step lm ctx cc pc insn st _ _ hpure hdit
  intro envCtx cfg ab onExit env s k hMatch
  let symAddr := arm64V4Arch.symAddr envCtx; let tls := arm64V4Arch.tlsBase cfg
  let yVal := if isImm then rhs64 else s.readReg w rm
  let rb' := (AtomSep.evalCondComparePure pc w isSub isImm rn rhs64 rm nzcv cond (AtomSep.MachineRegs.ofState s)).2
  have hEval : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') := by
    rw [hEvalFn s]
    dsimp only [rb']
    rw [AtomSep.evalCondComparePure_unpack]
  let ps1 := if isSub then AtomSep.subPState (regValAtW s rn (arm64RegWidthToW w)) (yVal.truncate _)
             else AtomSep.addPState (regValAtW s rn (arm64RegWidthToW w)) (yVal.truncate _)
  let ps := if ConditionHolds cond s.pstate then ps1 else PState.ofBits4 nzcv
  have hRbEq : rb' = (AtomSep.MachineRegs.ofState s).setPState ps := by
    have hu := AtomSep.evalCondComparePure_unpack pc w isSub isImm rn rhs64 rm nzcv cond (AtomSep.MachineRegs.ofState s)
    dsimp only [rb']; rw [hu]
    cases isImm <;> cases isSub <;> cases w <;>
      (simp [ps, ps1, yVal, W.bits, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState,
        AtomSep.MachineRegs.setPState, AtomSep.MachineRegs.readReg_ofState, regValAtW, arm64RegWidthToW,
        CpuState.readReg, CpuState.readReg32,
        BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le] <;> rfl)
  have hLocs : p3.2.map Prod.fst = Arm64Loc.allFlags := rfl
  have hApply : arm64ApplyRegs rb' s =
      Arm64Loc.writeLocs s ((p3.2.map Prod.fst).zip [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v]) := by
    rw [hRbEq, hLocs]
    exact arm64ApplyRegs_writeReg64_pstate s .xzr 0#64 (some ps) [] [] (Or.inr ⟨rfl, rfl, rfl⟩)
  refine ⟨rb', p3.2.map Prod.fst, [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v],
    hEval, hApply, by rw [hLocs]; exact noSp_of_gpr_flags (rd := .xzr) (val64 := 0#64) (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inl rfl),
    hDisjS, hDisjR, ?_⟩
  have hApp := wpOps_append arm64V4Arch lm envCtx cfg ab onExit cOps p3.1.opsRev.reverse env k
  rw [hApp]
  have hCondWp := arm64CondOps_wp lm envCtx cfg ab onExit cond st.locMap cOps condVar env s
    (fun env1 => wpOps arm64V4Arch lm envCtx cfg ab onExit p3.1.opsRev.reverse env1 k) hMatch hco
  ipm enter as Hops
  ipm have exists pushed, [pure hPushed, Hrest] consuming [Hops] by hCondWp
  rcases hPushed with ⟨hLen, hCondGet⟩
  have hMatch1 : LocMap.EnvMatches Arm64Loc.readLoc m1 (pushed ++ env) s := by
    dsimp only [m1]; rw [← hLen]; exact LocMap.envMatches_shift hMatch
  obtain ⟨hokM, hCondH, hLhsH, hRhsH⟩ := hMid symAddr ab tls (pushed ++ env) s hMatch1 hCondGet
  obtain ⟨hok3, _, hF2⟩ := emitCondCompareFlags_spec symAddr ab tls (pushed ++ env) eMid w isSub
    (.base condVar) lhsH rhsH (ConditionHolds cond s.pstate) (regValAtW s rn _) (yVal.truncate _) nzcv
    hokM hCondH hLhsH hRhsH
  have hTail := wpOps_pureRev_entails lm envCtx cfg ab onExit p3.1 m1
    (applyFlagLocUpdates m1 p3.1.depth p3.2) (pushed ++ env) s (arm64ApplyRegs rb' s) k p3.2
    [.bool ps.n, .bool ps.z, .bool ps.c, .bool ps.v] hok3 hMatch1 rfl hApply hF2
  ipm have Hout consuming [Hrest] by hTail
  ipm frame!

/-! ## Per-Instruction Soundness Helpers -/

private theorem checkArm64Flags_addSubImm_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.addSubImm w op rd rn imm12 shift12) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.addSubImm w op rd rn imm12 shift12) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    by_cases hsf : op.setsFlags = true
    ·
      simp only [hsf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
      cases hrn : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
      | none => simp only [hrn] at hChk; cases hChk
      | some p1 =>
          rcases p1 with ⟨e1, lhsH⟩; simp only [hrn] at hChk
          let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
          let p2 := e1.push (.const (arm64RegWidthToW w) (imm64.truncate (arm64RegWidthToW w).bits)) []
          cases has : emitAddSubFlags p2.1 (arm64RegWidthToW w) (op == .SUBS) rd lhsH p2.2 with
          | none => dsimp only [p2, imm64] at has; rw [has] at hChk; cases hChk
          | some p3 =>
              rcases p3 with ⟨e3, updates⟩
              have has' := has; dsimp only [p2, imm64] at has'; rw [has'] at hChk; dsimp only at hChk
              exact sound_addSubFlags_family lm ctx cc pc _ w op rd rn (fun _ => imm64) st st' ops
                p2.1 e3 lhsH p2.2 updates hsf rfl (by intro s; cases w <;> cases op <;> rfl)
                (fun s => by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, imm64]; rw [AtomSep.MachineRegs.readReg_ofState])
                (fun symAddr ab tls env s hM =>
                  let hr := emitReadReg_spec symAddr ab tls env s st.locMap {} e1 rn _ lhsH emitOk_empty hM hrn
                  let hp2 := emit_push_spec symAddr ab tls env e1
                    (.const (arm64RegWidthToW w) (imm64.truncate (arm64RegWidthToW w).bits)) [] [] hr.1 rfl .nil
                  ⟨hp2.1, hp2.2.1 _ _ hr.2.2, hp2.2.2⟩)
                has hChk
    · simp [hsf] at hChk

private theorem checkArm64Flags_addSubShift_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.addSubShift w op rd rn rm shift amount) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.addSubShift w op rd rn rm shift amount) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    by_cases hsf : op.setsFlags = true
    ·
      simp only [hsf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
      cases hrn : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
      | none => simp only [hrn] at hChk; cases hChk
      | some p1 =>
          rcases p1 with ⟨e1, lhsH⟩; simp only [hrn] at hChk
          cases hrm : emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
          | none => simp only [hrm] at hChk; cases hChk
          | some p2 =>
              rcases p2 with ⟨e2, rhsRawH⟩; simp only [hrm] at hChk
              let p3 := emitShift e2 (arm64RegWidthToW w) rhsRawH shift amount
              cases has : emitAddSubFlags p3.1 (arm64RegWidthToW w) (op == .SUBS) rd lhsH p3.2 with
              | none => dsimp only [p3] at has; rw [has] at hChk; cases hChk
              | some p4 =>
                  rcases p4 with ⟨e4, updates⟩
                  have has' := has; dsimp only [p3] at has'; rw [has'] at hChk; dsimp only at hChk
                  exact sound_addSubFlags_family lm ctx cc pc _ w op rd rn
                    (fun s => shiftVal w (s.readReg w rm) shift amount) st st' ops
                    p3.1 e4 lhsH p3.2 updates hsf rfl (by intro s; cases w <;> cases op <;> rfl)
                    (fun s => by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure]; simp only [AtomSep.MachineRegs.readReg_ofState])
                    (fun symAddr ab tls env s hM => by
                      have hr1 := emitReadReg_spec symAddr ab tls env s st.locMap {} e1 rn _ lhsH emitOk_empty hM hrn
                      have hr2 := emitReadReg_spec symAddr ab tls env s st.locMap e1 e2 rm _ rhsRawH hr1.1 hM hrm
                      have hs3 := emitShift_spec symAddr ab tls env e2 _ rhsRawH (regValAtW s rm _) shift amount hr2.1 hr2.2.2
                      refine ⟨hs3.1, hs3.2.1 _ _ (hr2.2.1 _ _ hr1.2.2), ?_⟩
                      rw [shiftVal_trunc_eq_evalBinOp]
                      have hEq : (s.readReg w rm).truncate (arm64RegWidthToW w).bits = regValAtW s rm (arm64RegWidthToW w) := by
                        cases w <;> simp [regValAtW, arm64RegWidthToW, CpuState.readReg, CpuState.readReg32]
                      rw [hEq]; exact hs3.2.2)
                    has hChk
    · simp [hsf] at hChk

private theorem checkArm64Flags_addSubExt_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg)
    (ext : ExtendType) (amount : Nat)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.addSubExt w op rd rn rm ext amount) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.addSubExt w op rd rn rm ext amount) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    by_cases hsf : op.setsFlags = true
    ·
      simp only [hsf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
      by_cases hlt : amount < (arm64RegWidthToW w).bits
      · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
        cases hrn : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
        | none => simp only [hrn] at hChk; cases hChk
        | some p1 =>
            rcases p1 with ⟨e1, lhsH⟩; simp only [hrn] at hChk
            cases hext : emitExtend e1 st.locMap rm ext (arm64RegWidthToW w) with
            | none => simp only [hext] at hChk; cases hChk
            | some p2 =>
                rcases p2 with ⟨e2, rhsExtH⟩; simp only [hext] at hChk
                let p3 := emitShift e2 (arm64RegWidthToW w) rhsExtH .LSL amount
                cases has : emitAddSubFlags p3.1 (arm64RegWidthToW w) (op == .SUBS) rd lhsH p3.2 with
                | none => dsimp only [p3] at has; rw [has] at hChk; cases hChk
                | some p4 =>
                    rcases p4 with ⟨e4, updates⟩
                    have has' := has; dsimp only [p3] at has'; rw [has'] at hChk; dsimp only at hChk
                    exact sound_addSubFlags_family lm ctx cc pc _ w op rd rn
                      (fun s => extendVal w (s.readReg64 rm) ext amount) st st' ops
                      p3.1 e4 lhsH p3.2 updates hsf rfl (by intro s; cases w <;> cases op <;> rfl)
                      (fun s => by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubExtPure]; simp only [AtomSep.MachineRegs.readReg_ofState, AtomSep.MachineRegs.readReg64_ofState])
                      (fun symAddr ab tls env s hM => by
                        have hr1 := emitReadReg_spec symAddr ab tls env s st.locMap {} e1 rn _ lhsH emitOk_empty hM hrn
                        have hr2 := emitExtend_spec symAddr ab tls env s st.locMap e1 e2 rm ext w rhsExtH hr1.1 hM hext
                        have hs3 := emitShift_spec symAddr ab tls env e2 _ rhsExtH _ .LSL amount hr2.1 hr2.2.2
                        refine ⟨hs3.1, hs3.2.1 _ _ (hr2.2.1 _ _ hr1.2.2), ?_⟩
                        rw [extendVal_shl_trunc_eq w (s.readReg64 rm) ext amount hlt]
                        exact hs3.2.2)
                      has hChk
      · simp [hlt] at hChk
    · simp [hsf] at hChk

private theorem checkArm64Flags_logicalImm_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.logicalImm w op rd rn mask) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.logicalImm w op rd rn mask) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    cases op with
    | ANDS | BICS =>
        cases hrn : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
        | none => simp only [hrn] at hChk; cases hChk
        | some p1 =>
            rcases p1 with ⟨e1, lhsH⟩; simp only [hrn] at hChk
            let p2 := e1.push (.const (arm64RegWidthToW w) (mask.truncate (arm64RegWidthToW w).bits)) []
            cases hlg : emitLogicalFlags p2.1 (arm64RegWidthToW w) _ rd lhsH p2.2 with
            | none => dsimp only [p2] at hlg; rw [hlg] at hChk; cases hChk
            | some p3 =>
                rcases p3 with ⟨e3, updates⟩
                have hlg' := hlg; dsimp only [p2] at hlg'; rw [hlg'] at hChk; dsimp only at hChk
                exact sound_logicalFlags_family lm ctx cc pc _ w _ rd rn (fun _ => mask) st st' ops
                  p2.1 e3 lhsH p2.2 updates (by first | exact Or.inl rfl | exact Or.inr rfl)
                  rfl (by intro s; cases w <;> rfl)
                  (fun s => by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalImmPure]; rw [AtomSep.MachineRegs.readReg_ofState])
                  (fun symAddr ab tls env s hM =>
                    let hr := emitReadReg_spec symAddr ab tls env s st.locMap {} e1 rn _ lhsH emitOk_empty hM hrn
                    let hp2 := emit_push_spec symAddr ab tls env e1
                      (.const (arm64RegWidthToW w) (mask.truncate (arm64RegWidthToW w).bits)) [] [] hr.1 rfl .nil
                    ⟨hp2.1, hp2.2.1 _ _ hr.2.2, hp2.2.2⟩)
                  hlg hChk
    | _ => cases hChk

private theorem checkArm64Flags_logicalShift_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.logicalShift w op rd rn rm shift amount) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.logicalShift w op rd rn rm shift amount) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    cases op with
      | ANDS | BICS =>
          cases hrn : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
          | none => simp only [hrn] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhsH⟩; simp only [hrn] at hChk
              cases hrm : emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
              | none => simp only [hrm] at hChk; cases hChk
              | some p2 =>
                  rcases p2 with ⟨e2, rhsRawH⟩; simp only [hrm] at hChk
                  let p3 := emitShift e2 (arm64RegWidthToW w) rhsRawH shift amount
                  cases hlg : emitLogicalFlags p3.1 (arm64RegWidthToW w) _ rd lhsH p3.2 with
                  | none => dsimp only [p3] at hlg; rw [hlg] at hChk; cases hChk
                  | some p4 =>
                      rcases p4 with ⟨e4, updates⟩
                      have hlg' := hlg; dsimp only [p3] at hlg'; rw [hlg'] at hChk; dsimp only at hChk
                      exact sound_logicalFlags_family lm ctx cc pc _ w _ rd rn
                        (fun s => shiftVal w (s.readReg w rm) shift amount) st st' ops
                        p3.1 e4 lhsH p3.2 updates (by first | exact Or.inl rfl | exact Or.inr rfl)
                        rfl (by intro s; cases w <;> rfl)
                        (fun s => by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure]; simp only [AtomSep.MachineRegs.readReg_ofState])
                        (fun symAddr ab tls env s hM => by
                          have hr1 := emitReadReg_spec symAddr ab tls env s st.locMap {} e1 rn _ lhsH emitOk_empty hM hrn
                          have hr2 := emitReadReg_spec symAddr ab tls env s st.locMap e1 e2 rm _ rhsRawH hr1.1 hM hrm
                          have hs3 := emitShift_spec symAddr ab tls env e2 _ rhsRawH (regValAtW s rm _) shift amount hr2.1 hr2.2.2
                          refine ⟨hs3.1, hs3.2.1 _ _ (hr2.2.1 _ _ hr1.2.2), ?_⟩
                          rw [shiftVal_trunc_eq_evalBinOp]
                          have hEq : (s.readReg w rm).truncate (arm64RegWidthToW w).bits = regValAtW s rm (arm64RegWidthToW w) := by
                            cases w <;> simp [regValAtW, arm64RegWidthToW, CpuState.readReg, CpuState.readReg32]
                          rw [hEq]; exact hs3.2.2)
                        hlg hChk
      | _ => cases hChk

private theorem checkArm64Flags_addSubCarry_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.addSubCarry w op rd rn rm) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.addSubCarry w op rd rn rm) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    cases hrn : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
      | none => simp only [hrn] at hChk; cases hChk
      | some p1 =>
          rcases p1 with ⟨e1, lhsH⟩; simp only [hrn] at hChk
          cases hrm : emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
          | none => simp only [hrm] at hChk; cases hChk
          | some p2 =>
              rcases p2 with ⟨e2, rhsH⟩; simp only [hrm] at hChk
              cases hfc : LocMap.lookup st.locMap .flagC with
              | none => simp only [hfc] at hChk; cases hChk
              | some cVar =>
                  simp only [hfc] at hChk
                  cases hac : emitAddSubCarry e2 (arm64RegWidthToW w) op rd lhsH rhsH (.base cVar) with
                  | none => simp only [hac] at hChk; cases hChk
                  | some p3 =>
                      rcases p3 with ⟨e3, updates⟩; simp only [hac] at hChk
                      obtain ⟨rfl, hDisjS, hDisjR, rfl⟩ := finishFlagRule_destruct hChk
                      apply arm64InsnSimOk_of_pure_step lm ctx cc pc _ st _ _ rfl (by intro s; cases w <;> cases op <;> rfl)
                      intro envCtx cfg ab onExit env s k hMatch
                      let symAddr := arm64V4Arch.symAddr envCtx; let tls := arm64V4Arch.tlsBase cfg
                      have hr1 := emitReadReg_spec symAddr ab tls env s st.locMap {} e1 rn _ lhsH emitOk_empty hMatch hrn
                      have hr2 := emitReadReg_spec symAddr ab tls env s st.locMap e1 e2 rm _ rhsH hr1.1 hMatch hrm
                      have hCBase : HVal symAddr ab tls env e2 (.base cVar) (.bool s.pstate.c) :=
                        hval_base_of_envMatches symAddr ab tls env s st.locMap e2 .flagC cVar hr2.1 hMatch hfc
                      obtain ⟨hok3, gprLocs, gprVals, hLocsEq, hGprShape, hF2⟩ :=
                        emitAddSubCarry_spec symAddr ab tls env e2 e3 w op rd lhsH rhsH (.base cVar)
                          (regValAtW s rn _) (regValAtW s rm _) s.pstate.c updates hr2.1
                          (hr2.2.1 _ _ hr1.2.2) hr2.2.2 hCBase hac
                      let awcEval := Arm64.evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)
                      let rb' := AtomSep.applyOptPState ((AtomSep.MachineRegs.ofState s).writeReg w rd awcEval.1) awcEval.2
                      let isSub := match op with | .SUB | .SUBS => true | .ADD | .ADDS => false
                      let awc := AtomSep.AddWithCarry (regValAtW s rn (arm64RegWidthToW w))
                        (if isSub then ~~~(regValAtW s rm (arm64RegWidthToW w)) else regValAtW s rm (arm64RegWidthToW w)) s.pstate.c
                      let optPs : Option PState := if op.setsFlags then some awc.2 else none
                      let psVals : List Val :=
                        if op.setsFlags then [.bool awc.2.n, .bool awc.2.z, .bool awc.2.c, .bool awc.2.v] else []
                      have hAwcEq : rb' = AtomSep.applyOptPState
                          ((AtomSep.MachineRegs.ofState s).writeReg64 rd (zeroExtW64 w awc.1)) optPs := by
                        cases op <;> cases w <;>
                          (simp [rb', awcEval, awc, optPs, isSub, zeroExtW64, W.bits, Arm64.evalAddSub, AddSubOp.setsFlags,
                            AtomSep.AddWithCarry32_eq, AtomSep.AddWithCarry64_eq,
                            AtomSep.MachineRegs.writeReg, regValAtW, arm64RegWidthToW,
                            CpuState.readReg, CpuState.readReg32,
                            BitVec.truncate_eq_setWidth] <;> rfl)
                      have hApply : arm64ApplyRegs rb' s =
                          Arm64Loc.writeLocs s ((updates.map Prod.fst).zip (gprVals ++ psVals)) := by
                        rw [hAwcEq, hLocsEq]
                        cases op <;> simp only [AddSubOp.setsFlags, ↓reduceIte, Bool.false_eq_true, optPs, psVals]
                        all_goals exact arm64ApplyRegs_writeReg64_pstate s rd _ _ gprLocs gprVals hGprShape
                      exact ⟨rb', updates.map Prod.fst, gprVals ++ psVals,
                        by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubCarryPure, rb', awcEval]
                           rw [AtomSep.MachineRegs.readReg_ofState, AtomSep.MachineRegs.readReg_ofState]
                           rfl,
                        hApply, by rw [hLocsEq]; exact noSp_of_gpr_flags hGprShape (by cases op <;> simp [AddSubOp.setsFlags]),
                        hDisjS, hDisjR,
                        wpOps_pureRev_entails lm envCtx cfg ab onExit e3 st.locMap _ env s _ k updates _ hok3 hMatch rfl hApply hF2⟩

private theorem checkArm64Flags_condCompareReg_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (isSub : Bool) (rn rm : Reg)
    (nzcv : BitVec 4) (cond : CondCode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.condCompareReg w isSub rn rm nzcv cond) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.condCompareReg w isSub rn rm nzcv cond) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    cases hco : arm64CondOps cond st.locMap with
      | none => simp only [hco] at hChk; cases hChk
      | some p0 =>
          rcases p0 with ⟨cOps, condVar⟩; simp only [hco] at hChk
          cases hrn : emitReadReg {} (LocMap.shift st.locMap cOps.length) rn (arm64RegWidthToW w) with
          | none => simp only [hrn] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhsH⟩; simp only [hrn] at hChk
              cases hrm : emitReadReg e1 (LocMap.shift st.locMap cOps.length) rm (arm64RegWidthToW w) with
              | none => simp only [hrm] at hChk; cases hChk
              | some p2 =>
                  rcases p2 with ⟨e2, rhsH⟩; simp only [hrm] at hChk
                  exact sound_condCompare_family lm ctx cc pc _ w isSub false rn 0#64 rm nzcv cond st st'
                    ops cOps condVar e2 lhsH rhsH rfl
                    (by intro s; dsimp only [execInstPure, execCondCompare]; split <;> first | (split <;> rfl) | rfl)
                    hco (fun s => rfl)
                    (fun symAddr ab tls env1 s hM1 hC => by
                      have hr1 := emitReadReg_spec symAddr ab tls env1 s _ {} e1 rn _ lhsH emitOk_empty hM1 hrn
                      have hr2 := emitReadReg_spec symAddr ab tls env1 s _ e1 e2 rm _ rhsH hr1.1 hM1 hrm
                      have h0 : HVal symAddr ab tls env1 {} (.base condVar) (.bool (ConditionHolds cond s.pstate)) :=
                        ⟨trivial, by simpa [FlagHandle.toVar, evalPureRev] using hC⟩
                      refine ⟨hr2.1, hr2.2.1 _ _ (hr1.2.1 _ _ h0), hr2.2.1 _ _ hr1.2.2, ?_⟩
                      have hEq : (s.readReg w rm).truncate (arm64RegWidthToW w).bits = regValAtW s rm (arm64RegWidthToW w) := by
                        cases w <;> simp [regValAtW, arm64RegWidthToW, CpuState.readReg, CpuState.readReg32]
                      simpa [hEq] using hr2.2.2)
                    hChk

private theorem checkArm64Flags_condCompareImm_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (isSub : Bool) (rn : Reg)
    (imm5 : BitVec 5) (nzcv : BitVec 4) (cond : CondCode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.condCompareImm w isSub rn imm5 nzcv cond) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.condCompareImm w isSub rn imm5 nzcv cond) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    cases hco : arm64CondOps cond st.locMap with
      | none => simp only [hco] at hChk; cases hChk
      | some p0 =>
          rcases p0 with ⟨cOps, condVar⟩; simp only [hco] at hChk
          cases hrn : emitReadReg {} (LocMap.shift st.locMap cOps.length) rn (arm64RegWidthToW w) with
          | none => simp only [hrn] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhsH⟩; simp only [hrn] at hChk
              let p2 := e1.push (.const (arm64RegWidthToW w) (imm5.zeroExtend (arm64RegWidthToW w).bits)) []
              exact sound_condCompare_family lm ctx cc pc _ w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond st st'
                ops cOps condVar p2.1 lhsH p2.2 rfl
                (by intro s; dsimp only [execInstPure, execCondCompare]; split <;> first | (split <;> rfl) | rfl)
                hco (fun s => rfl)
                (fun symAddr ab tls env1 s hM1 hC => by
                  have hr1 := emitReadReg_spec symAddr ab tls env1 s _ {} e1 rn _ lhsH emitOk_empty hM1 hrn
                  have hp2 := emit_push_spec symAddr ab tls env1 e1
                    (.const (arm64RegWidthToW w) (imm5.zeroExtend (arm64RegWidthToW w).bits)) [] [] hr1.1 rfl .nil
                  have h0 : HVal symAddr ab tls env1 {} (.base condVar) (.bool (ConditionHolds cond s.pstate)) :=
                    ⟨trivial, by simpa [FlagHandle.toVar, evalPureRev] using hC⟩
                  refine ⟨hp2.1, hp2.2.1 _ _ (hr1.2.1 _ _ h0), hp2.2.1 _ _ hr1.2.2, ?_⟩
                  have hEq : (imm5.zeroExtend 64).truncate (arm64RegWidthToW w).bits = imm5.zeroExtend (arm64RegWidthToW w).bits := by
                    cases w <;> simp [arm64RegWidthToW, BitVec.truncate_eq_setWidth]
                  simpa [hEq, evalCorePureOp] using hp2.2.2)
                hChk

private theorem checkArm64Flags_condSelect_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : CondSelectOp) (rd rn rm : Reg) (cond : CondCode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.condSelect w op rd rn rm cond) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.condSelect w op rd rn rm cond) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    cases hco : arm64CondOps cond st.locMap with
      | none => simp only [hco] at hChk; cases hChk
      | some p0 =>
          rcases p0 with ⟨cOps, condVar⟩; simp only [hco] at hChk
          let m1 := LocMap.shift st.locMap cOps.length
          cases hrn : emitReadReg {} m1 rn (arm64RegWidthToW w) with
          | none => dsimp only [m1] at hrn; rw [hrn] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, tValH⟩
              have hrn' := hrn; dsimp only [m1] at hrn'; rw [hrn'] at hChk; dsimp only at hChk
              cases hrm : emitReadReg e1 m1 rm (arm64RegWidthToW w) with
              | none => dsimp only [m1] at hrm; rw [hrm] at hChk; cases hChk
              | some p2 =>
                  rcases p2 with ⟨e2, mValH⟩
                  have hrm' := hrm; dsimp only [m1] at hrm'; rw [hrm'] at hChk; dsimp only at hChk
                  cases hcs : emitCondSelect e2 (arm64RegWidthToW w) op rd (.base condVar) tValH mValH with
                  | none => simp only [hcs] at hChk; cases hChk
                  | some p3 =>
                      rcases p3 with ⟨e3, updates⟩; simp only [hcs] at hChk
                      obtain ⟨rfl, hDisjS, hDisjR, rfl⟩ := finishFlagRule_destruct hChk
                      apply arm64InsnSimOk_of_pure_step lm ctx cc pc _ st _ _ rfl (by intro s; cases w <;> cases op <;> rfl)
                      intro envCtx cfg ab onExit env s k hMatch
                      let symAddr := arm64V4Arch.symAddr envCtx; let tls := arm64V4Arch.tlsBase cfg
                      let rb' := (AtomSep.evalCondSelectPure pc w op rd rn rm cond (AtomSep.MachineRegs.ofState s)).2
                      let tV := regValAtW s rn (arm64RegWidthToW w)
                      let mV := regValAtW s rm (arm64RegWidthToW w)
                      let fV : BitVec (arm64RegWidthToW w).bits := match op with
                        | .CSEL => mV | .CSINC => mV + BitVec.ofNat (arm64RegWidthToW w).bits 1
                        | .CSINV => ~~~mV | .CSNEG => -mV
                      let selW := if ConditionHolds cond s.pstate then tV else fV
                      let val64 : BitVec 64 := zeroExtW64 w selW
                      have hRbEq : rb' = (AtomSep.MachineRegs.ofState s).writeReg64 rd val64 := by
                        cases w <;> cases op <;> cases hc : ConditionHolds cond s.pstate <;>
                          (simp [rb', AtomSep.evalCondSelectPure, hc, val64, zeroExtW64, W.bits, selW, fV, tV, mV,
                            AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.readReg_ofState,
                            regValAtW, arm64RegWidthToW, CpuState.readReg, CpuState.readReg32,
                            BitVec.truncate_eq_setWidth, setWidth32_add_one,
                            BitVec.setWidth_not] <;> rfl)
                      have hGprShape0 : (∃ n, arm64GprLoc? rd = some (.x n) ∧ updates.map Prod.fst = [.x n]) ∨
                          (isArm64ZeroReg rd = true ∧ updates.map Prod.fst = []) := by
                        dsimp only [emitCondSelect, emitWriteGpr] at hcs
                        cases hloc : arm64GprLoc? rd with
                        | some dst =>
                            rw [hloc] at hcs
                            have hdstX : ∃ n, dst = .x n := by
                              cases rd with
                              | gpr idx =>
                                  simp only [arm64GprLoc?] at hloc
                                  split at hloc
                                  · cases hloc; exact ⟨_, rfl⟩
                                  · cases hloc
                              | sp | xzr => cases hloc
                            obtain ⟨n, rfl⟩ := hdstX
                            cases w <;> simp [arm64RegWidthToW] at hcs <;> (rcases hcs with ⟨_, rfl⟩; exact Or.inl ⟨n, rfl, rfl⟩)
                        | none =>
                            rw [hloc] at hcs
                            by_cases hz : isArm64ZeroReg rd = true
                            · simp [hz] at hcs; rcases hcs with ⟨_, rfl⟩; exact Or.inr ⟨hz, rfl⟩
                            · simp [hz] at hcs
                      let gprVals : List Val := if (arm64GprLoc? rd).isSome then [.int .w64 val64] else []
                      have hApply : arm64ApplyRegs rb' s = Arm64Loc.writeLocs s ((updates.map Prod.fst).zip gprVals) := by
                        rw [hRbEq]
                        rcases hGprShape0 with ⟨n, hloc, hlocs⟩ | ⟨hz, hlocs⟩
                        · have hgv : gprVals = [.int .w64 val64] := by simp [gprVals, hloc]
                          rw [hgv]
                          simpa [AtomSep.applyOptPState] using
                            arm64ApplyRegs_writeReg64_pstate s rd val64 none (updates.map Prod.fst) [.int .w64 val64] (Or.inl ⟨n, hloc, hlocs, rfl⟩)
                        · have hloc : arm64GprLoc? rd = none := by
                            cases rd with | xzr => rfl | gpr idx => simp [isArm64ZeroReg] at hz; subst hz; simp [arm64GprLoc?] | sp => simp [isArm64ZeroReg] at hz
                          have hgv : gprVals = [] := by simp [gprVals, hloc]
                          rw [hgv]
                          simpa [AtomSep.applyOptPState] using
                            arm64ApplyRegs_writeReg64_pstate s rd val64 none (updates.map Prod.fst) [] (Or.inr ⟨hz, hlocs, rfl⟩)
                      refine ⟨rb', updates.map Prod.fst, gprVals,
                        rfl,
                        hApply, by rcases hGprShape0 with ⟨_, _, hlocs⟩ | ⟨_, hlocs⟩ <;> simp [hlocs],
                        hDisjS, hDisjR, ?_⟩
                      have hApp := wpOps_append arm64V4Arch lm envCtx cfg ab onExit cOps e3.opsRev.reverse env k
                      rw [hApp]
                      have hCondWp := arm64CondOps_wp lm envCtx cfg ab onExit cond st.locMap cOps condVar env s
                        (fun env1 => wpOps arm64V4Arch lm envCtx cfg ab onExit e3.opsRev.reverse env1 k) hMatch hco
                      ipm enter as Hops
                      ipm have exists pushed, [pure hPushed, Hrest] consuming [Hops] by hCondWp
                      rcases hPushed with ⟨hLen, hCondGet⟩
                      have hMatch1 : LocMap.EnvMatches Arm64Loc.readLoc m1 (pushed ++ env) s := by
                        dsimp only [m1]; rw [← hLen]; exact LocMap.envMatches_shift hMatch
                      have hr1 := emitReadReg_spec symAddr ab tls (pushed ++ env) s m1 {} e1 rn _ tValH emitOk_empty hMatch1 hrn
                      have hr2 := emitReadReg_spec symAddr ab tls (pushed ++ env) s m1 e1 e2 rm _ mValH hr1.1 hMatch1 hrm
                      have hCondH2 : HVal symAddr ab tls (pushed ++ env) e2 (.base condVar) (.bool (ConditionHolds cond s.pstate)) :=
                        hr2.2.1 _ _ (hr1.2.1 _ _ ⟨trivial, by simpa [FlagHandle.toVar, evalPureRev] using hCondGet⟩)
                      obtain ⟨hok3, _, gprVals', _, hGprShape', hF2⟩ :=
                        emitCondSelect_spec symAddr ab tls (pushed ++ env) e2 e3 w op rd (.base condVar)
                          tValH mValH (ConditionHolds cond s.pstate) tV mV updates hr2.1 hCondH2
                          (hr2.2.1 _ _ hr1.2.2) hr2.2.2 hcs
                      have hGvEq : gprVals' = gprVals := by
                        rcases hGprShape' with ⟨_, hloc, _, rfl⟩ | ⟨hz, _, rfl⟩
                        · simp only [gprVals, hloc, Option.isSome_some, ↓reduceIte, val64, selW, fV, tV, mV]
                          cases op <;> rfl
                        · have hloc : arm64GprLoc? rd = none := by
                            cases rd with | xzr => rfl | gpr idx => simp [isArm64ZeroReg] at hz; subst hz; simp [arm64GprLoc?] | sp => simp [isArm64ZeroReg] at hz
                          simp [gprVals, hloc]
                      rw [hGvEq] at hF2
                      have hTail := wpOps_pureRev_entails lm envCtx cfg ab onExit e3 m1
                        (applyFlagLocUpdates m1 e3.depth updates) (pushed ++ env) s (arm64ApplyRegs rb' s) k updates
                        gprVals hok3 hMatch1 rfl hApply hF2
                      ipm have Hout consuming [Hrest] by hTail
                      ipm frame!

private theorem checkArm64Flags_fpCondSelect_v128_tail
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ftype : BitVec 2) (toScalarId fromScalarId : RawId)
    (rm : _root_.Arm64.VReg) (cond : BitVec 4) (rn rd : _root_.Arm64.VReg)
    (m1 : LocMap Arm64Loc) (condVar rnVar rmVar : VarId)
    (pushed env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hFtype : (ftype = 0b00#2 ∧ toScalarId = 0x106 ∧ fromScalarId = 0x102) ∨
      (ftype = 0b01#2 ∧ toScalarId = 0x107 ∧ fromScalarId = 0x103))
    (hMatch1 : LocMap.EnvMatches Arm64Loc.readLoc m1 (pushed ++ env) s)
    (hCondGet : envGet (pushed ++ env) condVar = .bool (ConditionHolds (CondCode.ofBits cond) s.pstate))
    (hrn : @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rn) = some rnVar)
    (hrm : @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rm) = some rmVar) :
    let holds := ConditionHolds (CondCode.ofBits cond) s.pstate
    let sel128 := if holds then s.readVReg128 rn else s.readVReg128 rm
    let out128 : BitVec 128 :=
      if ftype == 0b00#2 then (sel128.truncate 32).zeroExtend 128
      else (sel128.truncate 64).zeroExtend 128
    wpOps arm64V4Arch .erased envCtx cfg ab onExit
      [Op.pure (.select .v128) [condVar, rnVar, rmVar],
       Op.isaRaw toScalarId [0], Op.isaRaw fromScalarId [0]]
      (pushed ++ env) k ⊢
    ∃ₛ env' : List Val,
      ⌜LocMap.EnvMatches Arm64Loc.readLoc
        (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m1 3) (Arm64Loc.ofVReg rd) 0)
        env' (Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip [.v128 out128]))⌝ ∗ k env' := by
  intro holds sel128 out128
  let vn := s.readVReg128 rn
  let vm := s.readVReg128 rm
  have hRnVal : envGet (pushed ++ env) rnVar = .v128 vn := by
    have := (hMatch1 (Arm64Loc.ofVReg rn) rnVar hrn).symm
    simpa [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128, vn] using this
  have hRmVal : envGet (pushed ++ env) rmVar = .v128 vm := by
    have := (hMatch1 (Arm64Loc.ofVReg rm) rmVar hrm).symm
    simpa [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128, vm] using this
  have hSelEval : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab
      (arm64V4Arch.tlsBase cfg) (.select .v128)
      (envGetList (pushed ++ env) [condVar, rnVar, rmVar]) =
      .v128 sel128 := by
    simp only [envGetList, List.map, hCondGet, hRnVal, hRmVal,
      evalCorePureOp, argAt, Val.asBool, holds, sel128]
    by_cases hH : ConditionHolds (CondCode.ofBits cond) s.pstate = true <;>
      simp [hH, vn, vm]
  have hMkMatch : ∀ (mid : Val),
      LocMap.EnvMatches Arm64Loc.readLoc
        (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m1 3) (Arm64Loc.ofVReg rd) 0)
        (.v128 out128 :: mid :: .v128 sel128 :: (pushed ++ env))
        (Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip [.v128 out128])) := by
    intro mid l v hlu
    rw [List.zip_cons_cons, List.zip_nil_right,
      Arm64Loc.writeLocs_cons, Arm64Loc.writeLocs_nil]
    by_cases hld : l = Arm64Loc.ofVReg rd
    · subst hld
      rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu
      cases hlu
      rw [Arm64Loc.readLoc_writeLoc_same s (Arm64Loc.ofVReg rd) (.v128 out128) rfl]
      rfl
    · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld,
          @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
      cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq m1 l with
      | none => simp [hlu0] at hlu
      | some v0 =>
          simp only [hlu0, Option.map_some, Option.some.injEq] at hlu
          subst hlu
          rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld)]
          simpa [envGet] using hMatch1 l v0 hlu0
  have hRawStep : ∀ (r : RawId) (retTy : Ty) (envC : List Val)
      (inVal outVal : Val) (kC : List Val → AtomSep.SepProp),
      envGet envC 0 = inVal →
      arm64RawTable r = some (.pureDet, .ditSafe, [retTy]) →
      arm64RawRel cfg r [inVal] [outVal] →
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw r [0]) envC kC ⊢
        kC (outVal :: envC) := by
    intro r retTy envC inVal outVal kC hIn hTab hRel
    have hwp :
        wpOp arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw r [0]) envC kC =
          (∀ₛ outs : List Val,
            ⌜arm64RawRel cfg r [inVal] outs ∧ outs.length = 1⌝ -∗
              kC (outs.reverse ++ envC)) := by
      simp only [wpOp, arm64V4Arch, arm64IslandSpec_table, arm64IslandSpec_rawRel,
        hTab, envGetList, List.map, List.length_singleton, hIn]
      exact AtomSep.emp_sepConj _
    rw [hwp]
    refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ [outVal]) ?_
    have hPure : arm64RawRel cfg r [inVal] [outVal] ∧
        ([outVal] : List Val).length = 1 := ⟨hRel, rfl⟩
    exact AtomSep.Entails.trans
      (AtomSep.pure_sepConj_intro_left hPure (AtomSep.Entails.refl _))
      (AtomSep.sepImp_mp_symm _ _)
  have hSelStep : ∀ (r1 r2 : RawId),
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        [Op.pure (.select .v128) [condVar, rnVar, rmVar],
         Op.isaRaw r1 [0], Op.isaRaw r2 [0]]
        (pushed ++ env) k =
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw r1 [0])
        (.v128 sel128 :: (pushed ++ env))
        (fun env1 => wpOp arm64V4Arch .erased envCtx cfg ab onExit
          (Op.isaRaw r2 [0]) env1 k) := by
    intro r1 r2
    simp only [wpOps, wpOp, hSelEval]
  rcases hFtype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hOutEq : out128 = (sel128.truncate 32).zeroExtend 128 := rfl
    have hId106 : (SimdRawKey.v128ToScalar .w32).toRawId = 0x106 := rfl
    have hId102 : (SimdRawKey.scalarToV128 .w32).toRawId = 0x102 := rfl
    rw [hSelStep 0x106 0x102]
    refine AtomSep.Entails.trans
      (hRawStep 0x106 (.int .w32) (.v128 sel128 :: (pushed ++ env))
        (.v128 sel128) (.int .w32 (sel128.truncate 32)) _ rfl rfl
        ((arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr
          (hId106 ▸ arm64RawSimdRel_v128ToScalar .w32 sel128))) ?_
    refine AtomSep.Entails.trans
      (hRawStep 0x102 .v128
        (.int .w32 (sel128.truncate 32) :: .v128 sel128 :: (pushed ++ env))
        (.int .w32 (sel128.truncate 32)) (.v128 ((sel128.truncate 32).zeroExtend 128)) k rfl rfl
        ((arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr
          (hId102 ▸ arm64RawSimdRel_scalarToV128 .w32 (sel128.truncate 32)))) ?_
    rw [← hOutEq]
    refine AtomSep.Entails.trans ?_
      (AtomSep.sepExists_intro
        (fun env' =>
          ⌜LocMap.EnvMatches Arm64Loc.readLoc
            (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m1 3) (Arm64Loc.ofVReg rd) 0)
            env' (Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip [.v128 out128]))⌝ ∗ k env')
        (.v128 out128 :: .int .w32 (sel128.truncate 32) :: .v128 sel128 :: (pushed ++ env)))
    exact AtomSep.pure_sepConj_intro_left
      (hMkMatch (.int .w32 (sel128.truncate 32))) (AtomSep.Entails.refl _)
  · have hOutEq : out128 = (sel128.truncate 64).zeroExtend 128 := rfl
    have hId107 : (SimdRawKey.v128ToScalar .w64).toRawId = 0x107 := rfl
    have hId103 : (SimdRawKey.scalarToV128 .w64).toRawId = 0x103 := rfl
    rw [hSelStep 0x107 0x103]
    refine AtomSep.Entails.trans
      (hRawStep 0x107 (.int .w64) (.v128 sel128 :: (pushed ++ env))
        (.v128 sel128) (.int .w64 (sel128.truncate 64)) _ rfl rfl
        ((arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr
          (hId107 ▸ arm64RawSimdRel_v128ToScalar .w64 sel128))) ?_
    refine AtomSep.Entails.trans
      (hRawStep 0x103 .v128
        (.int .w64 (sel128.truncate 64) :: .v128 sel128 :: (pushed ++ env))
        (.int .w64 (sel128.truncate 64)) (.v128 ((sel128.truncate 64).zeroExtend 128)) k rfl rfl
        ((arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr
          (hId103 ▸ arm64RawSimdRel_scalarToV128 .w64 (sel128.truncate 64)))) ?_
    rw [← hOutEq]
    refine AtomSep.Entails.trans ?_
      (AtomSep.sepExists_intro
        (fun env' =>
          ⌜LocMap.EnvMatches Arm64Loc.readLoc
            (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m1 3) (Arm64Loc.ofVReg rd) 0)
            env' (Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip [.v128 out128]))⌝ ∗ k env')
        (.v128 out128 :: .int .w64 (sel128.truncate 64) :: .v128 sel128 :: (pushed ++ env)))
    exact AtomSep.pure_sepConj_intro_left
      (hMkMatch (.int .w64 (sel128.truncate 64))) (AtomSep.Entails.refl _)

private theorem checkArm64Flags_fpCondSelect_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (ftype : BitVec 2) (rm : _root_.Arm64.VReg)
    (cond : BitVec 4) (rn rd : _root_.Arm64.VReg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc (.fpCondSelect ftype rm cond rn rd) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.fpCondSelect ftype rm cond rn rd) st st' ops := by
    dsimp only [checkArm64FlagsInsn] at hChk
    cases lm with
    | traced => cases hChk
    | erased =>
        cases hIds : fcselBitcastIds? ftype with
        | none => simp only [hIds] at hChk; cases hChk
        | some idPair =>
            rcases idPair with ⟨toScalarId, fromScalarId⟩
            simp only [hIds] at hChk
            cases hco : arm64CondOps (CondCode.ofBits cond) st.locMap with
            | none => simp only [hco] at hChk; cases hChk
            | some p0 =>
                rcases p0 with ⟨cOps, condVar⟩
                simp only [hco] at hChk
                let m1 := LocMap.shift st.locMap cOps.length
                cases hrn : @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rn) with
                | none => dsimp only [m1] at hrn; rw [hrn] at hChk; cases hChk
                | some rnVar =>
                    have hrn' := hrn; dsimp only [m1] at hrn'; rw [hrn'] at hChk
                    cases hrm : @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rm) with
                    | none => dsimp only [m1] at hrm; rw [hrm] at hChk; cases hChk
                    | some rmVar =>
                        have hrm' := hrm; dsimp only [m1] at hrm'; rw [hrm'] at hChk; dsimp only at hChk
                        split at hChk
                        · rename_i hCond
                          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
                          rcases hCond with ⟨⟨hOpsEq, hNotSaved⟩, hRetDisj⟩
                          have hOps : ops = cOps ++ [Op.pure (.select .v128) [condVar, rnVar, rmVar],
                              Op.isaRaw toScalarId [0], Op.isaRaw fromScalarId [0]] := by
                            simpa using hOpsEq
                          subst hOps
                          cases hChk
                          have hFtype : (ftype = 0b00#2 ∧ toScalarId = 0x106 ∧ fromScalarId = 0x102) ∨
                              (ftype = 0b01#2 ∧ toScalarId = 0x107 ∧ fromScalarId = 0x103) := by
                            unfold fcselBitcastIds? at hIds
                            split at hIds
                            · rename_i h0; cases hIds; exact Or.inl ⟨eq_of_beq h0, rfl, rfl⟩
                            · split at hIds
                              · rename_i _ h1; cases hIds; exact Or.inr ⟨eq_of_beq h1, rfl, rfl⟩
                              · cases hIds
                          have hDit : ∀ s : _root_.Arm64.State,
                              (execInstPure (.fpCondSelect ftype rm cond rn rd) s).dit = s.dit := by
                            intro s
                            rcases hFtype with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> rfl
                          apply arm64InsnSimOk_of_pure_erased_step useTpidr ctx cc pc
                            (.fpCondSelect ftype rm cond rn rd) st _ _ rfl hDit
                          intro envCtx cfg ab onExit env s k hMatch
                          let holds := ConditionHolds (CondCode.ofBits cond) s.pstate
                          let vn := s.readVReg128 rn
                          let vm := s.readVReg128 rm
                          let sel128 := if holds then vn else vm
                          let out128 : BitVec 128 :=
                            if ftype == 0b00#2 then (sel128.truncate 32).zeroExtend 128
                            else (sel128.truncate 64).zeroExtend 128
                          let rb' : AtomSep.MachineRegs :=
                            (AtomSep.MachineRegs.ofState s).writeVReg128 rd out128
                          have hEval : AtomSep.evalPureInstr? pc (.fpCondSelect ftype rm cond rn rd)
                              (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') := by
                            have hp : (AtomSep.MachineRegs.ofState s).pstate = s.pstate := rfl
                            rcases hFtype with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                            · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpCondSelectPure?,
                                rb', out128, sel128, holds, vn, vm]
                              rw [hp]
                              by_cases hH : ConditionHolds (CondCode.ofBits cond) s.pstate = true <;>
                                simp [AtomSep.MachineRegs.writeVReg32,
                                  AtomSep.MachineRegs.readVReg32,
                                  AtomSep.MachineRegs.readVReg128_ofState,
                                  CpuState.readVReg128, hH]
                            · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpCondSelectPure?,
                                rb', out128, sel128, holds, vn, vm]
                              rw [hp]
                              by_cases hH : ConditionHolds (CondCode.ofBits cond) s.pstate = true <;>
                                simp [AtomSep.MachineRegs.writeVReg64,
                                  AtomSep.MachineRegs.readVReg64,
                                  AtomSep.MachineRegs.readVReg128_ofState,
                                  CpuState.readVReg128, hH]
                          have hOfState : rb' = AtomSep.MachineRegs.ofState
                              (Arm64Loc.writeLocs s ([Arm64Loc.ofVReg rd].zip [.v128 out128])) := by
                            have hBit : BitVec.ofNat 5 rd.toNat = rd := by
                              apply BitVec.eq_of_toNat_eq; simp
                            simp only [rb', List.zip_cons_cons, List.zip_nil_right,
                              Arm64Loc.writeLocs_cons, Arm64Loc.writeLocs_nil, Arm64Loc.writeLoc,
                              Arm64Loc.ofVReg, hBit, Val.as128,
                              AtomSep.MachineRegs.ofState_writeVReg128]
                          have hNoSp : ∀ l ∈ [Arm64Loc.ofVReg rd], l ≠ .sp := by
                            intro l hl
                            simp only [List.mem_singleton] at hl
                            subst hl
                            intro hEq
                            cases hEq
                          have hDisjS : PreservedMap.disjointInReg st.savedMap [Arm64Loc.ofVReg rd] = true := by
                            simpa [PreservedMap.disjointInReg] using hNotSaved
                          refine ⟨rb', [Arm64Loc.ofVReg rd], [.v128 out128], hEval, hOfState,
                            hNoSp, hDisjS, hRetDisj, ?_⟩
                          rw [wpOps_append arm64V4Arch .erased envCtx cfg ab onExit cOps _ env k]
                          have hCondWp := arm64CondOps_wp .erased envCtx cfg ab onExit
                            (CondCode.ofBits cond) st.locMap cOps condVar env s
                            (fun env1 => wpOps arm64V4Arch .erased envCtx cfg ab onExit
                              [Op.pure (.select .v128) [condVar, rnVar, rmVar],
                               Op.isaRaw toScalarId [0], Op.isaRaw fromScalarId [0]] env1 k)
                            hMatch hco
                          ipm enter as Hops
                          ipm have exists pushed, [pure hPushed, Hrest] consuming [Hops] by hCondWp
                          rcases hPushed with ⟨hLen, hCondGet⟩
                          have hMatch1 : LocMap.EnvMatches Arm64Loc.readLoc m1 (pushed ++ env) s := by
                            dsimp only [m1]; rw [← hLen]; exact LocMap.envMatches_shift hMatch
                          have hTail := checkArm64Flags_fpCondSelect_v128_tail envCtx cfg ab onExit
                            ftype toScalarId fromScalarId rm cond rn rd m1 condVar rnVar rmVar
                            pushed env s k hFtype hMatch1 hCondGet hrn hrm
                          ipm have Hout consuming [Hrest] by hTail
                          ipm frame!
                        · split at hChk
                          · rename_i _ hFt
                            have hFtEq : ftype = 0b01#2 := eq_of_beq hFt
                            subst hFtEq
                            obtain ⟨rfl, hDisjS, hDisjR, rfl⟩ := finishFlagRule_destruct hChk
                            apply arm64InsnSimOk_of_pure_erased_step useTpidr ctx cc pc _ st _ _ rfl (fun _ => rfl)
                            intro envCtx cfg ab onExit env s k hMatch
                            let symAddr := arm64V4Arch.symAddr envCtx; let tls := arm64V4Arch.tlsBase cfg
                            let p1 := emitFpCondSelect64 {} rd (.base condVar) (.base rnVar) (.base rmVar)
                            let holds := ConditionHolds (CondCode.ofBits cond) s.pstate
                            let sel64 : BitVec 64 := if holds then s.readVReg64 rn else s.readVReg64 rm
                            let rb' := (AtomSep.MachineRegs.ofState s).writeVReg64 rd sel64
                            have hEval : AtomSep.evalPureInstr? pc (.fpCondSelect 0b01#2 rm cond rn rd)
                                (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') := by
                              dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpCondSelectPure?, rb', sel64, holds]
                              rw [AtomSep.MachineRegs.readVReg64_ofState, AtomSep.MachineRegs.readVReg64_ofState]
                              rfl
                            have hOfState : rb' = AtomSep.MachineRegs.ofState
                                (Arm64Loc.writeLocs s ((p1.2.map Prod.fst).zip [.v128 (sel64.zeroExtend 128)])) := by
                              exact ofState_writeVReg64_eq s rd sel64
                            have hNoSp : ∀ l ∈ p1.2.map Prod.fst, l ≠ .sp := by
                              intro l hl
                              simp [p1, emitFpCondSelect64, Arm64Loc.ofVReg] at hl
                              subst hl; intro h; cases h
                            refine ⟨rb', p1.2.map Prod.fst, [.v128 (sel64.zeroExtend 128)],
                              hEval, hOfState, hNoSp, hDisjS, hDisjR, ?_⟩
                            have hApp := wpOps_append arm64V4Arch .erased envCtx cfg ab onExit cOps p1.1.opsRev.reverse env k
                            rw [hApp]
                            have hCondWp := arm64CondOps_wp .erased envCtx cfg ab onExit
                              (CondCode.ofBits cond) st.locMap cOps condVar env s
                              (fun env1 => wpOps arm64V4Arch .erased envCtx cfg ab onExit p1.1.opsRev.reverse env1 k)
                              hMatch hco
                            ipm enter as Hops
                            ipm have exists pushed, [pure hPushed, Hrest] consuming [Hops] by hCondWp
                            rcases hPushed with ⟨hLen, hCondGet⟩
                            have hMatch1 : LocMap.EnvMatches Arm64Loc.readLoc m1 (pushed ++ env) s := by
                              dsimp only [m1]; rw [← hLen]; exact LocMap.envMatches_shift hMatch
                            have hCondH : HVal symAddr ab tls (pushed ++ env) {} (.base condVar) (.bool holds) :=
                              ⟨trivial, by simpa [FlagHandle.toVar, evalPureRev, holds] using hCondGet⟩
                            have hRnH : HVal symAddr ab tls (pushed ++ env) {} (.base rnVar) (.v128 (s.readVReg128 rn)) := by
                              have h := hval_base_of_envMatches symAddr ab tls (pushed ++ env) s m1 {}
                                (Arm64Loc.ofVReg rn) rnVar emitOk_empty hMatch1 hrn
                              simpa [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128] using h
                            have hRmH : HVal symAddr ab tls (pushed ++ env) {} (.base rmVar) (.v128 (s.readVReg128 rm)) := by
                              have h := hval_base_of_envMatches symAddr ab tls (pushed ++ env) s m1 {}
                                (Arm64Loc.ofVReg rm) rmVar emitOk_empty hMatch1 hrm
                              simpa [Arm64Loc.readLoc, Arm64Loc.ofVReg, CpuState.readVReg128] using h
                            obtain ⟨hok1, _, hF2⟩ := emitFpCondSelect64_spec symAddr ab tls (pushed ++ env) {}
                              rd (.base condVar) (.base rnVar) (.base rmVar) holds
                              (s.readVReg128 rn) (s.readVReg128 rm) emitOk_empty hCondH hRnH hRmH
                            have hTail := wpOps_pureRev_entails .erased envCtx cfg ab onExit p1.1 m1
                              (applyFlagLocUpdates m1 p1.1.depth p1.2) (pushed ++ env) s
                              (Arm64Loc.writeLocs s ((p1.2.map Prod.fst).zip [.v128 (sel64.zeroExtend 128)])) k p1.2
                              [.v128 (sel64.zeroExtend 128)] hok1 hMatch1 rfl rfl hF2
                            ipm have Hout consuming [Hrest] by hTail
                            ipm frame!
                          · cases hChk

/-! ## Public Soundness Theorem (`checkArm64FlagsInsn_sound`) -/

public section

/-- Parameterized soundness of `checkArm64FlagsInsn` over `arm64L0MachineOpt useTpidr`. -/
theorem checkArm64FlagsInsn_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc insn st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  cases insn with
  | addSubImm w op rd rn imm12 shift12 =>
      exact checkArm64Flags_addSubImm_soundOpt useTpidr lm ctx cc pc w op rd rn imm12 shift12 st st' ops hChk
  | addSubShift w op rd rn rm shift amount =>
      exact checkArm64Flags_addSubShift_soundOpt useTpidr lm ctx cc pc w op rd rn rm shift amount st st' ops hChk
  | addSubExt w op rd rn rm ext amount =>
      exact checkArm64Flags_addSubExt_soundOpt useTpidr lm ctx cc pc w op rd rn rm ext amount st st' ops hChk
  | logicalImm w op rd rn mask =>
      exact checkArm64Flags_logicalImm_soundOpt useTpidr lm ctx cc pc w op rd rn mask st st' ops hChk
  | logicalShift w op rd rn rm shift amount =>
      exact checkArm64Flags_logicalShift_soundOpt useTpidr lm ctx cc pc w op rd rn rm shift amount st st' ops hChk
  | addSubCarry w op rd rn rm =>
      exact checkArm64Flags_addSubCarry_soundOpt useTpidr lm ctx cc pc w op rd rn rm st st' ops hChk
  | condCompareReg w isSub rn rm nzcv cond =>
      exact checkArm64Flags_condCompareReg_soundOpt useTpidr lm ctx cc pc w isSub rn rm nzcv cond st st' ops hChk
  | condCompareImm w isSub rn imm5 nzcv cond =>
      exact checkArm64Flags_condCompareImm_soundOpt useTpidr lm ctx cc pc w isSub rn imm5 nzcv cond st st' ops hChk
  | condSelect w op rd rn rm cond =>
      exact checkArm64Flags_condSelect_soundOpt useTpidr lm ctx cc pc w op rd rn rm cond st st' ops hChk
  | fpCondSelect ftype rm cond rn rd =>
      exact checkArm64Flags_fpCondSelect_soundOpt useTpidr lm ctx cc pc ftype rm cond rn rd st st' ops hChk
  | _ =>
      dsimp only [checkArm64FlagsInsn] at hChk
      cases hChk

/-- Soundness of `checkArm64FlagsInsn`: every accepted flag-setting, carry, or branchless
    conditional instruction (`CCMP`/`ccmp32`/`ccmp64`/`CCMN`/`ccmn32`/`ccmn64`/`CSEL`/`csel32`/`csel64`/`CSINC`/`csinc32`/`csinc64`/`CSINV`/`csinv32`/`csinv64`/`CSNEG`/`csneg32`/`csneg64`)
    satisfies `Arm64InsnSimOk` across both `LeakModel.erased` and `LeakModel.traced`. -/
theorem checkArm64FlagsInsn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FlagsInsn lm cc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64FlagsInsn_soundOpt true lm ctx cc pc insn st st' ops hChk

end -- public section

end ProofLib.Arm64.V4
