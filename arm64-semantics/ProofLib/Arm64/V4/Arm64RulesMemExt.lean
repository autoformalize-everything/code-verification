/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.IPM.Dsl
import ProofLib.Core.V4.WP.Algebra
import ProofLib.BV.MemEval
import ProofLib.BV.EvalPure
import ProofLib.BV.Norm
import ProofLib.Logic.Core
import ProofLib.Logic.World
import ProofLib.Sep.Arm64
import ProofLib.Effects.Hoare
import ProofLib.Effects.Theory

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open ProofLib.V4
open ProofLib.V4.L1
open _root_.Arm64
open scoped AtomSep

/-! ## 1. Decidable Checkers -/

public section

/-- Decidable checker for general 64-bit pair loads (`LDP Xt1, Xt2, addr`), lowering to two
    64-bit `Op.load .w64` ops at `ea` and `ea + 8#64`. -/
@[expose] public def checkLdp64Insn (cc : CallConv Arm64Loc) (rt1 rt2 : _root_.Arm64.Reg)
    (addr : _root_.Arm64.AddrMode) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match checkAddrOps st addr .w64 ops with
  | none => none
  | some res =>
      let expected : List Op :=
        [ .load .w64 res.eaVar,
          .pure (.const .w64 8#64) [],
          .pure (.bin .add .w64) [res.eaVar + 2, 0],
          .load .w64 0 ]
      if arm64OpsEq res.restOps expected then
        let totalShift := res.pushed + 4
        match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
            (res.wbVar?.map (· + 4)) with
        | none => none
        | some (lm1, spOff1) =>
            match checkGprWriteUpdate cc st rt1 lm1 3 with
            | none => none
            | some lm2 =>
                match checkGprWriteUpdate cc st rt2 lm2 0 with
                | none => none
                | some lm3 => some { st with locMap := lm3, spOffset := spOff1 }
      else none

/-- Decidable checker for general 64-bit pair stores (`STP Xt1, Xt2, addr`), lowering to two
    64-bit `Op.store .w64` ops at `ea` and `ea + 8#64`. -/
@[expose] public def checkStp64Insn (cc : CallConv Arm64Loc) (rt1 rt2 : _root_.Arm64.Reg)
    (addr : _root_.Arm64.AddrMode) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match checkAddrOps st addr .w64 ops with
  | none => none
  | some res =>
      match lookupRegOps (LocMap.shift st.locMap res.pushed) rt1 with
      | none => none
      | some (v1Ops, k1, v1Var) =>
          match lookupRegOps (LocMap.shift st.locMap (res.pushed + k1)) rt2 with
          | none => none
          | some (v2Ops, k2, v2Var) =>
              let ea1 := res.eaVar + k1 + k2
              let v1' := v1Var + k2
              let v2' := v2Var
              let expected : List Op :=
                v1Ops ++ v2Ops ++
                [ .store .w64 ea1 v1',
                  .pure (.const .w64 8#64) [],
                  .pure (.bin .add .w64) [ea1 + 1, 0],
                  .store .w64 0 (v2' + 2) ]
              if arm64OpsEq res.restOps expected then
                let totalShift := res.pushed + k1 + k2 + 2
                match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
                    (res.wbVar?.map (· + (k1 + k2 + 2))) with
                | none => none
                | some (lm1, spOff1) => some { st with locMap := lm1, spOffset := spOff1 }
              else none

/-- Widening/zero-extension ops emitted after the two `.load .w32` ops of `LDP Wt1, Wt2` /
    `LDPSW Xt1, Xt2`, returning `(extOps, extraShift, v1Var, v2Var)`. -/
@[expose] public def ldp32ExtOps (signed : Bool) (rt1 rt2 : _root_.Arm64.Reg) :
    List Op × Nat × VarId × VarId :=
  if signed then
    ([.pure (.sext .w32 .w64) [3], .pure (.sext .w32 .w64) [1]], 2, 1, 0)
  else
    let has1 := (arm64GprLoc? rt1).isSome
    let has2 := (arm64GprLoc? rt2).isSome
    let ops1 : List Op := if has1 then [.pure (.zext .w32 .w64) [3]] else []
    let k1 : Nat := if has1 then 1 else 0
    let ops2 : List Op := if has2 then [.pure (.zext .w32 .w64) [k1]] else []
    let k2 : Nat := if has2 then 1 else 0
    (ops1 ++ ops2, k1 + k2, k2, 0)

/-- Emit the single 32-bit value-read op (`const .w32 0#32` for `xzr` or `trunc .w64 .w32` from
    a tracked GPR) used by 32-bit `STP Wt1, Wt2`. -/
@[expose] public def lookupReg32Op (locMap : LocMap Arm64Loc) (r : _root_.Arm64.Reg) : Option Op :=
  match r with
  | .xzr => some (.pure (.const .w32 0#32) [])
  | _ =>
      match arm64GprLoc? r with
      | none => none
      | some loc =>
          match @LocMap.lookup Arm64Loc arm64LocDecEq locMap loc with
          | none => none
          | some vVar => some (.pure (.trunc .w64 .w32) [vVar])

/-- Decidable checker for general 32-bit pair loads (`LDP Wt1, Wt2, addr` /
    `LDPSW Xt1, Xt2, addr`), lowering to two 32-bit `Op.load .w32` ops at `ea` and `ea + 4#64`
    plus widening/zero-extension ops. -/
@[expose] public def checkLdp32PairInsn (cc : CallConv Arm64Loc) (signed : Bool)
    (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match checkAddrOps st addr .w32 ops with
  | none => none
  | some res =>
      let ext := ldp32ExtOps signed rt1 rt2
      let expected : List Op :=
        [ .load .w32 res.eaVar,
          .pure (.const .w64 4#64) [],
          .pure (.bin .add .w64) [res.eaVar + 2, 0],
          .load .w32 0 ] ++ ext.1
      if arm64OpsEq res.restOps expected then
        let tailShift := 4 + ext.2.1
        let totalShift := res.pushed + tailShift
        match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
            (res.wbVar?.map (· + tailShift)) with
        | none => none
        | some (lm1, spOff1) =>
            match checkGprWriteUpdate cc st rt1 lm1 ext.2.2.1 with
            | none => none
            | some lm2 =>
                match checkGprWriteUpdate cc st rt2 lm2 ext.2.2.2 with
                | none => none
                | some lm3 => some { st with locMap := lm3, spOffset := spOff1 }
      else none

/-- Decidable checker for general 32-bit pair stores (`STP Wt1, Wt2, addr`), lowering to two
    32-bit value-read ops and two `Op.store .w32` ops at `ea` and `ea + 4#64`. -/
@[expose] public def checkStp32PairInsn (cc : CallConv Arm64Loc)
    (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match checkAddrOps st addr .w32 ops with
  | none => none
  | some res =>
      match lookupReg32Op (LocMap.shift st.locMap res.pushed) rt1 with
      | none => none
      | some v1Op =>
          match lookupReg32Op (LocMap.shift st.locMap (res.pushed + 1)) rt2 with
          | none => none
          | some v2Op =>
              let expected : List Op :=
                [ v1Op,
                  v2Op,
                  .store .w32 (res.eaVar + 2) 1,
                  .pure (.const .w64 4#64) [],
                  .pure (.bin .add .w64) [res.eaVar + 3, 0],
                  .store .w32 0 2 ]
              if arm64OpsEq res.restOps expected then
                let totalShift := res.pushed + 4
                match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
                    (res.wbVar?.map (· + 4)) with
                | none => none
                | some (lm1, spOff1) => some { st with locMap := lm1, spOffset := spOff1 }
              else none

/-- Decidable checker for single-register 64-bit prologue callee-saved/link-register spill
    `STR Xt, [SP, #imm]` / `STUR Xt, [SP, #imm]` / `STR Xt, [SP, #imm]!`, returning
    `(eaOffFromEntrySp, st')` with `savedMap`/`retState` transitioned from `.inReg` to `.spilled`
    and `spOffset` updated (with `.sp` killed in `locMap`) on `.PreIndex`. -/
@[expose] public def checkArm64PrologueStrSpill (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) : Option (Int × Arm64StepState) :=
  match insn with
  | .str .X64 rt addr =>
      let addrInfo? : Option (Int × Int × Bool) :=
        match addr with
        | .PreIndex .sp imm =>
            let off := st.spOffset + imm.toInt
            some (off, off, true)
        | .Offset .sp imm | .UnscaledOffset .sp imm =>
            some (st.spOffset + imm.toInt, st.spOffset, false)
        | _ => none
      match addrInfo? with
      | none => none
      | some (eaOff, newSpOff, isPre) =>
          if isPre && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
          else
            match spillSingleReg cc rt eaOff st with
            | none => none
            | some st1 =>
                let lm' :=
                  if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st1.locMap .sp
                  else st1.locMap
                some (eaOff, { st1 with locMap := lm', spOffset := newSpOff })
  | _ => none

/-- Decidable checker for single-register 64-bit epilogue callee-saved/link-register reload
    `LDR Xt, [SP, #imm]` / `LDUR Xt, [SP, #imm]` / `LDR Xt, [SP], #imm`, returning
    `(eaOffFromEntrySp, st')` with `savedMap`/`retState` restored from `.spilled` back to
    `.inReg`, `rt` killed in `locMap`, and `spOffset` updated (with `.sp` killed) on `.PostIndex`. -/
@[expose] public def checkArm64EpilogueLdrReload (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) : Option (Int × Arm64StepState) :=
  match insn with
  | .ldr .W64 .X64 false rt addr =>
      let addrInfo? : Option (Int × Int × Bool) :=
        match addr with
        | .PostIndex .sp imm =>
            some (st.spOffset, st.spOffset + imm.toInt, true)
        | .Offset .sp imm | .UnscaledOffset .sp imm =>
            some (st.spOffset + imm.toInt, st.spOffset, false)
        | _ => none
      match addrInfo? with
      | none => none
      | some (eaOff, newSpOff, isPost) =>
          match arm64GprLoc? rt with
          | none => none
          | some l =>
              if @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l ||
                  (isPost && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                  !@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [l] then
                none
              else
                match reloadSingleReg cc rt eaOff st with
                | none => none
                | some st1 =>
                    let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st1.locMap l
                    let lm2 :=
                      if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp
                      else lm1
                    some (eaOff, { st1 with locMap := lm2, spOffset := newSpOff })
  | _ => none

/-- True iff `vt` is an AAPCS64 callee-saved SIMD register (`d8..d15`, i.e., `v8..v15`). -/
@[expose] public def arm64IsD8To15 (vt : _root_.Arm64.VReg) : Bool :=
  decide (8 ≤ vt.toNat ∧ vt.toNat ≤ 15)

/-- Remove the first occurrence of `loc` from a `PreservedMap` (used when spilling the low 64 bits
    of `d8..d15` into `d64SpillRes`). -/
@[expose] public def savedMapRemoveFirst (pm : PreservedMap Arm64Loc) (loc : Arm64Loc) :
    PreservedMap Arm64Loc :=
  match pm with
  | [] => []
  | (l, st) :: rest =>
      if @decide (l = loc) (arm64LocDecEq l loc) then rest
      else (l, st) :: savedMapRemoveFirst rest loc

/-- Canonical index of `loc` within `ls` (used to re-insert restored `v8..v15` entries at their
    original `cc.preservedLocs` position). -/
@[expose] public def locOrderIdx (ls : List Arm64Loc) (loc : Arm64Loc) : Nat :=
  match ls with
  | [] => 0
  | l :: rest => if @decide (l = loc) (arm64LocDecEq l loc) then 0 else 1 + locOrderIdx rest loc

/-- Insert `(loc, st)` into `pm` according to the canonical ordering `order`, preserving the exact
    list order of `PreservedMap.allInReg .sp cc` once all spilled registers are reloaded. -/
@[expose] public def savedMapInsertByOrder (order : List Arm64Loc)
    (pm : PreservedMap Arm64Loc) (loc : Arm64Loc) (st : SavedLocState) :
    PreservedMap Arm64Loc :=
  match pm with
  | [] => [(loc, st)]
  | (l, s) :: rest =>
      if decide (locOrderIdx order loc ≤ locOrderIdx order l) then
        (loc, st) :: (l, s) :: rest
      else
        (l, s) :: savedMapInsertByOrder order rest loc st

/-- True iff `pm` contains any entry for `loc`. -/
@[expose] public def savedMapHasLoc (pm : PreservedMap Arm64Loc) (loc : Arm64Loc) : Bool :=
  pm.any fun p => @decide (p.1 = loc) (arm64LocDecEq p.1 loc)

/-- 8-byte stack-slot ownership resource holding the saved low 64 bits (`d8..d15`) of a callee-saved
    vector register `loc` at `fs.entrySp + intToBv64 eaOff`. -/
@[expose] public def d64SpillRes (fs : FrameState Arm64Loc) (loc : Arm64Loc) (eaOff : Int) :
    AtomSep.SepProp :=
  AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full
    (AsmCore.leBytes64 ((fs.savedPreserved loc).as128.truncate 64))

/-- Update `fs.savedPreserved loc` to zero-extend its low 64 bits into 128 bits, matching hardware
    `LDR D_t` / `LDP D_t1, D_t2` restoration of AAPCS64 callee-saved `d8..d15` registers while
    preserving the low-64-bit `FsCompat` invariant. -/
@[expose] public def fsRestoreD64 (fs : FrameState Arm64Loc) (loc : Arm64Loc) :
    FrameState Arm64Loc :=
  { fs with
    savedPreserved := fun l =>
      if l = loc then .v128 (((fs.savedPreserved loc).as128.truncate 64).zeroExtend 128)
      else fs.savedPreserved l }

/-- Decidable checker for single-register `D8..D15` prologue spill
    `STR Dt, [SP, #imm]` / `STUR Dt, [SP, #imm]` / `STR Dt, [SP, #-imm]!`, removing `Arm64Loc.ofVReg vt`
    from `savedMap` (transferring low-64-bit preservation into `d64SpillRes`) and updating `spOffset`
    on `.PreIndex`. -/
@[expose] public def checkArm64PrologueStrSimdD64Spill
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) :
    Option (Arm64Loc × Int × Arm64StepState) :=
  match insn with
  | .strSimd .D64 vt addr =>
      if !arm64IsD8To15 vt then none
      else
        let addrInfo? : Option (Int × Int × Bool) :=
          match addr with
          | .PreIndex .sp imm =>
              let off := st.spOffset + imm.toInt
              some (off, off, true)
          | .Offset .sp imm | .UnscaledOffset .sp imm =>
              some (st.spOffset + imm.toInt, st.spOffset, false)
          | _ => none
        match addrInfo? with
        | none => none
        | some (eaOff, newSpOff, isPre) =>
            let loc := Arm64Loc.ofVReg vt
            if (isPre && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                !(@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc == some .inReg) then
              none
            else
              let pm' := savedMapRemoveFirst st.savedMap loc
              let lm' :=
                if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp
                else st.locMap
              some (loc, eaOff, { st with locMap := lm', savedMap := pm', spOffset := newSpOff })
  | _ => none

/-- Decidable checker for pair `D8..D15` prologue spill
    `STP Dt1, Dt2, [SP, #imm]` / `[SP, #-imm]!`, removing both vector locations from `savedMap`
    (transferring low-64-bit preservation into two `d64SpillRes` slots at `eaOff` and `eaOff + 8`)
    and updating `spOffset` on `.PreIndex`. -/
@[expose] public def checkArm64PrologueStpSimdD64Spill
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) :
    Option (Arm64Loc × Arm64Loc × Int × Arm64StepState) :=
  match insn with
  | .stpSimd .D64 vt1 vt2 addr =>
      if decide (vt1 = vt2) || !arm64IsD8To15 vt1 || !arm64IsD8To15 vt2 then none
      else
        let addrInfo? : Option (Int × Int × Bool) :=
          match addr with
          | .PreIndex .sp imm =>
              let off := st.spOffset + imm.toInt
              some (off, off, true)
          | .Offset .sp imm | .UnscaledOffset .sp imm =>
              some (st.spOffset + imm.toInt, st.spOffset, false)
          | _ => none
        match addrInfo? with
        | none => none
        | some (eaOff, newSpOff, isPre) =>
            let l1 := Arm64Loc.ofVReg vt1
            let l2 := Arm64Loc.ofVReg vt2
            if (isPre && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                !(@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 == some .inReg) then
              none
            else
              let pm1 := savedMapRemoveFirst st.savedMap l1
              if !(@PreservedMap.lookup Arm64Loc arm64LocDecEq pm1 l2 == some .inReg) then none
              else
                let pm2 := savedMapRemoveFirst pm1 l2
                let lm' :=
                  if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp
                  else st.locMap
                some (l1, l2, eaOff, { st with locMap := lm', savedMap := pm2, spOffset := newSpOff })
  | _ => none

/-- Decidable checker for single-register `D8..D15` epilogue reload
    `LDR Dt, [SP, #imm]` / `LDUR Dt, [SP, #imm]` / `LDR Dt, [SP], #imm`, consuming `d64SpillRes`,
    re-inserting `(Arm64Loc.ofVReg vt, .inReg)` into `savedMap` in canonical `cc.preservedLocs`
    order, killing `vt` in `locMap`, and updating `spOffset` on `.PostIndex`. -/
@[expose] public def checkArm64EpilogueLdrSimdD64Reload (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) :
    Option (Arm64Loc × Int × Arm64StepState) :=
  match insn with
  | .ldrSimd .D64 vt addr =>
      if !arm64IsD8To15 vt then none
      else
        let addrInfo? : Option (Int × Int × Bool) :=
          match addr with
          | .PostIndex .sp imm =>
              some (st.spOffset, st.spOffset + imm.toInt, true)
          | .Offset .sp imm | .UnscaledOffset .sp imm =>
              some (st.spOffset + imm.toInt, st.spOffset, false)
          | _ => none
        match addrInfo? with
        | none => none
        | some (eaOff, newSpOff, isPost) =>
            let loc := Arm64Loc.ofVReg vt
            if savedMapHasLoc st.savedMap loc ||
                (isPost && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                !@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [loc] then
              none
            else
              let pm' := savedMapInsertByOrder cc.preservedLocs st.savedMap loc .inReg
              let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap loc
              let lm2 :=
                if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp
                else lm1
              some (loc, eaOff, { st with locMap := lm2, savedMap := pm', spOffset := newSpOff })
  | _ => none

/-- Decidable checker for pair `D8..D15` epilogue reload
    `LDP Dt1, Dt2, [SP, #imm]` / `[SP], #imm`, consuming two `d64SpillRes` slots at `eaOff` and
    `eaOff + 8`, re-inserting both vector locations `.inReg` into `savedMap` in canonical
    `cc.preservedLocs` order, killing both in `locMap`, and updating `spOffset` on `.PostIndex`. -/
@[expose] public def checkArm64EpilogueLdpSimdD64Reload (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) :
    Option (Arm64Loc × Arm64Loc × Int × Arm64StepState) :=
  match insn with
  | .ldpSimd .D64 vt1 vt2 addr =>
      if decide (vt1 = vt2) || !arm64IsD8To15 vt1 || !arm64IsD8To15 vt2 then none
      else
        let addrInfo? : Option (Int × Int × Bool) :=
          match addr with
          | .PostIndex .sp imm =>
              some (st.spOffset, st.spOffset + imm.toInt, true)
          | .Offset .sp imm | .UnscaledOffset .sp imm =>
              some (st.spOffset + imm.toInt, st.spOffset, false)
          | _ => none
        match addrInfo? with
        | none => none
        | some (eaOff, newSpOff, isPost) =>
            let l1 := Arm64Loc.ofVReg vt1
            let l2 := Arm64Loc.ofVReg vt2
            if savedMapHasLoc st.savedMap l1 || savedMapHasLoc st.savedMap l2 ||
                (isPost && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                !@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [l1, l2] then
              none
            else
              let pm1 := savedMapInsertByOrder cc.preservedLocs st.savedMap l1 .inReg
              let pm2 := savedMapInsertByOrder cc.preservedLocs pm1 l2 .inReg
              let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l1
              let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
              let lm3 :=
                if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp
                else lm2
              some (l1, l2, eaOff, { st with locMap := lm3, savedMap := pm2, spOffset := newSpOff })
  | _ => none

/-- Decidable checker for 0-op frame-pointer setup `ADD X29, SP, #imm` (including `MOV X29, SP`)
    when there are zero local allocas (`localBaseOff? = none`) and `X29` is already saved
    (not `.inReg` in `st.savedMap`), killing `.x29` in `st.locMap`. -/
@[expose] public def checkArm64FramePtrSetup (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match insn with
  | .addSubImm .W64 .ADD (.gpr 29#5) .sp _imm12 _shift12 =>
      if ops.isEmpty &&
          !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x29 &&
          @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x29] then
        some { st with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x29 }
      else none
  | _ => none

/-- Match an exact prefix `expected` of `ops` via `arm64OpEq`, returning the remaining tail. -/
@[expose] public def matchArm64OpsPrefix : List Op → List Op → Option (List Op)
  | [], rest => some rest
  | e :: es, o :: os => if arm64OpEq e o then matchArm64OpsPrefix es os else none
  | _ :: _, [] => none

/-- Check one ordering of a mixed 64-bit `STP` (`rtSaved` spilled to a `.saved` stack slot at
    `savedEaOff`, `rtLocal` stored to a local stack-alloca slot via `allocaAddr 0` at `localEaOff`). -/
@[expose] public def checkArm64MixedStpHalf (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (rtSaved rtLocal : _root_.Arm64.Reg) (savedEaOff localEaOff newSpOff : Int) (isPre : Bool)
    (st : Arm64StepState) (remOps : List Op) : Option (Int × Arm64StepState × List Op) :=
  match spillSingleReg cc rtSaved savedEaOff st with
  | none => none
  | some st1 =>
      match lookupRegOps (LocMap.shift st.locMap 1) rtLocal with
      | none => none
      | some (vOps, kv, vVar) =>
          let expected : List Op :=
            [.pure (.allocaAddr 0 (localEaOff - localBaseOff)) []] ++ vOps ++ [.store .w64 kv vVar]
          match matchArm64OpsPrefix expected remOps with
          | none => none
          | some opsRest =>
              let lm1 := LocMap.shift st1.locMap (1 + kv)
              let lm2 := if isPre then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
              some (savedEaOff, { st1 with locMap := lm2, spOffset := newSpOff }, opsRest)

/-- Decidable checker for mixed 64-bit `STP Xt1, Xt2, [SP, #imm]` / `[SP, #-imm]!` where one
    register is a callee-saved / `x30` spill to a `.saved` stack slot and the other is an
    ordinary GPR (or `xzr`) stored to a local stack-alloca slot (`allocaAddr 0`).
    Handles both `(saved/x30, local)` and `(local, saved/x30)` orderings. -/
@[expose] public def checkArm64MixedStpSpill (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (remOps : List Op) :
    Option (Int × Arm64StepState × List Op) :=
  if !(decide (st.spOffset % 16 = 0)) then none
  else
    match insn with
    | .stp .W64 rt1 rt2 addr =>
        let addrInfo? : Option (Int × Int × Bool) :=
          match addr with
          | .PreIndex .sp imm =>
              let off := st.spOffset + imm.toInt
              some (off, off, true)
          | .Offset .sp imm | .UnscaledOffset .sp imm =>
              some (st.spOffset + imm.toInt, st.spOffset, false)
          | _ => none
        match addrInfo? with
        | none => none
        | some (eaOff, newSpOff, isPre) =>
            if isPre && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
            else
              match checkArm64MixedStpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPre st remOps with
              | some res => some res
              | none =>
                  checkArm64MixedStpHalf cc localBaseOff rt2 rt1 (eaOff + 8) eaOff newSpOff isPre st remOps
    | _ => none

/-- Check one ordering of a mixed 64-bit `LDP` (`rtSaved` reloaded from its `.saved` stack slot at
    `savedEaOff`, `rtLocal` loaded from a local stack-alloca slot via `allocaAddr 0` at `localEaOff`). -/
@[expose] public def checkArm64MixedLdpHalf (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (rtSaved rtLocal : _root_.Arm64.Reg) (savedEaOff localEaOff newSpOff : Int) (isPost : Bool)
    (st : Arm64StepState) (remOps : List Op) : Option (Int × Arm64StepState × List Op) :=
  match arm64GprLoc? rtSaved with
  | none => none
  | some lSaved =>
      if @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap lSaved ||
          !@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [lSaved] then
        none
      else
        match reloadSingleReg cc rtSaved savedEaOff st with
        | none => none
        | some st1 =>
            let expected : List Op :=
              [.pure (.allocaAddr 0 (localEaOff - localBaseOff)) [], .load .w64 0]
            match matchArm64OpsPrefix expected remOps with
            | none => none
            | some opsRest =>
                let lm0 := LocMap.shift st1.locMap 2
                let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq lm0 lSaved
                let lm2 := if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
                match checkGprWriteUpdate cc st rtLocal lm2 0 with
                | none => none
                | some lm3 => some (savedEaOff, { st1 with locMap := lm3, spOffset := newSpOff }, opsRest)

/-- Decidable checker for mixed 64-bit `LDP Xt1, Xt2, [SP, #imm]` / `[SP], #imm` where one
    register is a callee-saved / `x30` reload from its `.saved` stack slot and the other is an
    ordinary GPR (or `xzr`) loaded from a local stack-alloca slot (`allocaAddr 0`).
    Handles both `(saved/x30, local)` and `(local, saved/x30)` orderings. -/
@[expose] public def checkArm64MixedLdpReload (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (remOps : List Op) :
    Option (Int × Arm64StepState × List Op) :=
  if !(decide (st.spOffset % 16 = 0)) then none
  else
    match insn with
    | .ldp .W64 false rt1 rt2 addr =>
        if decide (rt1 = rt2) then none
        else
          let addrInfo? : Option (Int × Int × Bool) :=
            match addr with
            | .PostIndex .sp imm =>
                some (st.spOffset, st.spOffset + imm.toInt, true)
            | .Offset .sp imm | .UnscaledOffset .sp imm =>
                some (st.spOffset + imm.toInt, st.spOffset, false)
            | _ => none
          match addrInfo? with
          | none => none
          | some (eaOff, newSpOff, isPost) =>
              if isPost && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
              else
                match checkArm64MixedLdpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPost st remOps with
                | some res => some res
                | none =>
                    checkArm64MixedLdpHalf cc localBaseOff rt2 rt1 (eaOff + 8) eaOff newSpOff isPost st remOps
    | _ => none

/-- Decidable checker for SP-relative 1-op `allocaAddr 0` address computation
    `ADD`/`SUB Xd, SP, #imm` (`rd ≠ .sp`) lowering directly to `[.pure (.allocaAddr 0 off) []]`,
    where `off = st.spOffset ± imm64.toInt - localBaseOff` (arbitrary signed `Int` offset). -/
@[expose] public def checkSpAllocaAddrInsn (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match insn with
  | .addSubImm .W64 op rd .sp imm12 shift12 =>
      match op with
      | .ADD | .SUB =>
          match rd with
          | .sp => none
          | _ =>
              let imm64 : BitVec 64 :=
                if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
              let signedImm : Int := match op with | .SUB => -imm64.toInt | _ => imm64.toInt
              let off : Int := st.spOffset + signedImm - localBaseOff
              if arm64OpsEq ops [.pure (.allocaAddr 0 off) []] then
                match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
                | none => none
                | some lm' => some { st with locMap := lm' }
              else none
      | _ => none
  | _ => none

/-- Memory width `MemW` corresponding to `SimdMemSize` for SP-relative alloca rules. -/
@[expose] public def spAllocaSimdMemW : SimdMemSize → MemW
  | .B8 => .w8
  | .H16 => .w16
  | .S32 => .w32
  | .D64 => .w64
  | .Q128 => .w128

/-- Scalar-to-`v128` bitcast `RawId` (`0x100..0x103`) for sub-128-bit SIMD loads (`none` for `Q128`). -/
@[expose] public def spAllocaV128FromRawId? : SimdMemSize → Option RawId
  | .B8 => some 0x100
  | .H16 => some 0x101
  | .S32 => some 0x102
  | .D64 => some 0x103
  | .Q128 => none

/-- `v128`-to-scalar bitcast `RawId` (`0x104..0x107`) for sub-128-bit SIMD stores (`none` for `Q128`). -/
@[expose] public def spAllocaV128ToRawId? : SimdMemSize → Option RawId
  | .B8 => some 0x104
  | .H16 => some 0x105
  | .S32 => some 0x106
  | .D64 => some 0x107
  | .Q128 => none

/-- Decidable checker for SP-relative 1-op `allocaAddr 0` memory accesses
    (`LDR*`/`STR*`, 32-bit and 64-bit `LDP`/`STP`, and SIMD/FP `LDR`/`STR`/`LDP`/`STP` across all
    widths `B8`/`H16`/`S32`/`D64`/`Q128` with `.Offset .sp imm` or `.UnscaledOffset .sp imm` when
    `st.spOffset % 16 = 0`), lowering the address prefix directly to
    `.pure (.allocaAddr 0 off) []`. -/
@[expose] public def checkSpAllocaMemInsn (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  if !(decide (st.spOffset % 16 = 0)) then none
  else
    match insn with
    | .ldr w sz signed rt (.Offset .sp imm)
    | .ldr w sz signed rt (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            let extOps := loadExtOps w sz signed
            let expected := [.load (arm64MemWidthToMemW sz) 0] ++ extOps
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) && arm64OpsEq rest expected then
              let totalShift := 2 + extOps.length
              match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
              | none => none
              | some lm' => some { st with locMap := lm' }
            else none
        | [] => none
    | .str sz rt (.Offset .sp imm)
    | .str sz rt (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) then
              match lookupRegOps (LocMap.shift st.locMap 1) rt with
              | none => none
              | some (vOps, kv, vVar) =>
                  let ti := strTruncInfo sz 0 vVar kv
                  let expected :=
                    vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
                  if arm64OpsEq rest expected then
                    let totalShift := 1 + kv + ti.2.1
                    some { st with locMap := LocMap.shift st.locMap totalShift }
                  else none
            else none
        | [] => none
    | .ldp .W32 signed rt1 rt2 (.Offset .sp imm)
    | .ldp .W32 signed rt1 rt2 (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) then
              let expectedInterleaved : List Op :=
                [ .load .w32 0,
                  .pure (.zext .w32 .w64) [0],
                  .pure (.const .w64 4#64) [],
                  .pure (.bin .add .w64) [3, 0],
                  .load .w32 0,
                  .pure (.zext .w32 .w64) [0] ]
              if !signed && arm64OpsEq rest expectedInterleaved then
                match checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 7) 4 with
                | none => none
                | some lm1 =>
                    match checkGprWriteUpdate cc st rt2 lm1 0 with
                    | none => none
                    | some lm2 => some { st with locMap := lm2 }
              else
                let ext := ldp32ExtOps signed rt1 rt2
                let expectedTrailing : List Op :=
                  [ .load .w32 0,
                    .pure (.const .w64 4#64) [],
                    .pure (.bin .add .w64) [2, 0],
                    .load .w32 0 ] ++ ext.1
                if arm64OpsEq rest expectedTrailing then
                  let totalShift := 5 + ext.2.1
                  match checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap totalShift) ext.2.2.1 with
                  | none => none
                  | some lm1 =>
                      match checkGprWriteUpdate cc st rt2 lm1 ext.2.2.2 with
                      | none => none
                      | some lm2 => some { st with locMap := lm2 }
                else none
            else none
        | [] => none
    | .ldp .W64 false rt1 rt2 (.Offset .sp imm)
    | .ldp .W64 false rt1 rt2 (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            let expected : List Op :=
              [ .load .w64 0,
                .pure (.const .w64 8#64) [],
                .pure (.bin .add .w64) [2, 0],
                .load .w64 0 ]
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) && arm64OpsEq rest expected then
              match checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 5) 3 with
              | none => none
              | some lm1 =>
                  match checkGprWriteUpdate cc st rt2 lm1 0 with
                  | none => none
                  | some lm2 => some { st with locMap := lm2 }
            else none
        | [] => none
    | .stp .W64 rt1 rt2 (.Offset .sp imm)
    | .stp .W64 rt1 rt2 (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) then
              match lookupRegOps (LocMap.shift st.locMap 1) rt1 with
              | none => none
              | some (v1Ops, k1, v1Var) =>
                  match lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                  | none => none
                  | some (v2Ops, k2, v2Var) =>
                      let ea1 := k1 + k2
                      let v1' := v1Var + k2
                      let v2' := v2Var
                      let expected : List Op :=
                        v1Ops ++ v2Ops ++
                        [ .store .w64 ea1 v1',
                          .pure (.const .w64 8#64) [],
                          .pure (.bin .add .w64) [ea1 + 1, 0],
                          .store .w64 0 (v2' + 2) ]
                      if arm64OpsEq rest expected then
                        let totalShift := 1 + k1 + k2 + 2
                        some { st with locMap := LocMap.shift st.locMap totalShift }
                      else none
            else none
        | [] => none
    | .stp .W32 rt1 rt2 (.Offset .sp imm)
    | .stp .W32 rt1 rt2 (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) then
              let compact? : Option Arm64StepState :=
                match lookupReg32Op (LocMap.shift st.locMap 1) rt1 with
                | none => none
                | some v1Op =>
                    match lookupReg32Op (LocMap.shift st.locMap 2) rt2 with
                    | none => none
                    | some v2Op =>
                        let expected : List Op :=
                          [ v1Op,
                            v2Op,
                            .store .w32 2 1,
                            .pure (.const .w64 4#64) [],
                            .pure (.bin .add .w64) [3, 0],
                            .store .w32 0 2 ]
                        if arm64OpsEq rest expected then
                          some { st with locMap := LocMap.shift st.locMap 5 }
                        else none
              match compact? with
              | some st' => some st'
              | none =>
                  match lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                  | none => none
                  | some (v1Ops, k1, v1Var) =>
                      match lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                      | none => none
                      | some (v2Ops, k2, v2Var) =>
                          let ea1 := k1 + k2
                          let v1' := v1Var + k2
                          let v2' := v2Var
                          let expected : List Op :=
                            v1Ops ++ v2Ops ++
                            [ .pure (.trunc .w64 .w32) [v1'],
                              .store .w32 (ea1 + 1) 0,
                              .pure (.const .w64 4#64) [],
                              .pure (.bin .add .w64) [ea1 + 2, 0],
                              .pure (.trunc .w64 .w32) [v2' + 3],
                              .store .w32 1 0 ]
                          if arm64OpsEq rest expected then
                            let totalShift := 1 + k1 + k2 + 4
                            some { st with locMap := LocMap.shift st.locMap totalShift }
                          else none
            else none
        | [] => none
    | .ldrSimd sz vt (.Offset .sp imm)
    | .ldrSimd sz vt (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            let vLoc := Arm64Loc.ofVReg vt
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) &&
                !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap vLoc &&
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [vLoc] then
              match spAllocaV128FromRawId? sz with
              | none =>
                  if arm64OpsEq rest [.load .w128 0] then
                    some { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 2) vLoc 0 }
                  else none
              | some rid =>
                  if arm64OpsEq rest [.load (spAllocaSimdMemW sz) 0, .isaRaw rid [0]] then
                    some { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) vLoc 0 }
                  else none
            else none
        | [] => none
    | .strSimd sz vt (.Offset .sp imm)
    | .strSimd sz vt (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) then
              match @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) with
              | none => none
              | some vVar =>
                  match spAllocaV128ToRawId? sz with
                  | none =>
                      if arm64OpsEq rest [.store .w128 0 vVar] then
                        some { st with locMap := LocMap.shift st.locMap 1 }
                      else none
                  | some rid =>
                      if arm64OpsEq rest [.isaRaw rid [vVar], .store (spAllocaSimdMemW sz) 1 0] then
                        some { st with locMap := LocMap.shift st.locMap 2 }
                      else none
            else none
        | [] => none
    | .ldpSimd sz vt1 vt2 (.Offset .sp imm)
    | .ldpSimd sz vt1 vt2 (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            let vLoc1 := Arm64Loc.ofVReg vt1
            let vLoc2 := Arm64Loc.ofVReg vt2
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) &&
                !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap vLoc1 &&
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [vLoc1] &&
                !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap vLoc2 &&
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [vLoc2] then
              match spAllocaV128FromRawId? sz with
              | none =>
                  let expected : List Op :=
                    [ .load .w128 0,
                      .pure (.const .w64 16#64) [],
                      .pure (.bin .add .w64) [2, 0],
                      .load .w128 0 ]
                  if arm64OpsEq rest expected then
                    let lm1 := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 5) vLoc1 3
                    let lm2 := @LocMap.set Arm64Loc arm64LocDecEq lm1 vLoc2 0
                    some { st with locMap := lm2 }
                  else none
              | some rid =>
                  let mw := spAllocaSimdMemW sz
                  let step := BitVec.ofNat 64 sz.bytes
                  let expected : List Op :=
                    [ .load mw 0,
                      .isaRaw rid [0],
                      .pure (.const .w64 step) [],
                      .pure (.bin .add .w64) [3, 0],
                      .load mw 0,
                      .isaRaw rid [0] ]
                  if arm64OpsEq rest expected then
                    let lm1 := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 7) vLoc1 4
                    let lm2 := @LocMap.set Arm64Loc arm64LocDecEq lm1 vLoc2 0
                    some { st with locMap := lm2 }
                  else none
            else none
        | [] => none
    | .stpSimd sz vt1 vt2 (.Offset .sp imm)
    | .stpSimd sz vt1 vt2 (.UnscaledOffset .sp imm) =>
        match ops with
        | op0 :: rest =>
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) then
              let lm1 := LocMap.shift st.locMap 1
              match @LocMap.lookup Arm64Loc arm64LocDecEq lm1 (Arm64Loc.ofVReg vt1),
                    @LocMap.lookup Arm64Loc arm64LocDecEq lm1 (Arm64Loc.ofVReg vt2) with
              | some v1Var, some v2Var =>
                  match spAllocaV128ToRawId? sz with
                  | none =>
                      let expected : List Op :=
                        [ .store .w128 0 v1Var,
                          .pure (.const .w64 16#64) [],
                          .pure (.bin .add .w64) [1, 0],
                          .store .w128 0 (v2Var + 2) ]
                      if arm64OpsEq rest expected then
                        some { st with locMap := LocMap.shift st.locMap 3 }
                      else none
                  | some rid =>
                      let mw := spAllocaSimdMemW sz
                      let step := BitVec.ofNat 64 sz.bytes
                      let expected : List Op :=
                        [ .isaRaw rid [v1Var],
                          .store mw 1 0,
                          .pure (.const .w64 step) [],
                          .pure (.bin .add .w64) [2, 0],
                          .isaRaw rid [v2Var + 3],
                          .store mw 1 0 ]
                      if arm64OpsEq rest expected then
                        some { st with locMap := LocMap.shift st.locMap 5 }
                      else none
              | _, _ => none
            else none
        | [] => none
    | _ => none

/-- Combined extended memory-rule checker dispatching SP-relative `allocaAddr 0` rules
    (`checkSpAllocaAddrInsn`, `checkSpAllocaMemInsn` when `localBaseOff? = some baseOff`) and
    general 32-bit/64-bit pair memory rules (`checkLdp64Insn`, `checkStp64Insn`,
    `checkLdp32PairInsn`, `checkStp32PairInsn`). -/
@[expose] public def checkArm64MemExtInsn (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match localBaseOff? with
  | some localBaseOff =>
      match checkSpAllocaAddrInsn cc localBaseOff insn st ops with
      | some st' => some st'
      | none =>
          match checkSpAllocaMemInsn cc localBaseOff insn st ops with
          | some st' => some st'
          | none =>
              match insn with
              | .ldp .W64 false rt1 rt2 addr => checkLdp64Insn cc rt1 rt2 addr st ops
              | .ldp .W32 signed rt1 rt2 addr => checkLdp32PairInsn cc signed rt1 rt2 addr st ops
              | .stp .W64 rt1 rt2 addr => checkStp64Insn cc rt1 rt2 addr st ops
              | .stp .W32 rt1 rt2 addr => checkStp32PairInsn cc rt1 rt2 addr st ops
              | _ => none
  | none =>
      match insn with
      | .ldp .W64 false rt1 rt2 addr => checkLdp64Insn cc rt1 rt2 addr st ops
      | .ldp .W32 signed rt1 rt2 addr => checkLdp32PairInsn cc signed rt1 rt2 addr st ops
      | .stp .W64 rt1 rt2 addr => checkStp64Insn cc rt1 rt2 addr st ops
      | .stp .W32 rt1 rt2 addr => checkStp32PairInsn cc rt1 rt2 addr st ops
      | .addSubImm .W64 .ADD (.gpr 29#5) .sp _ _ => checkArm64FramePtrSetup cc insn st ops
      | _ => none

end

/-! ## 2. Private Bridge & Framing Helpers -/

private theorem intToBv64_add (a b : Int) :
    intToBv64 (a + b) = intToBv64 a + intToBv64 b := by
  simp [intToBv64, BitVec.ofInt_add]

private theorem intToBv64_toInt (x : BitVec 64) : intToBv64 x.toInt = x := by
  simp only [intToBv64, BitVec.ofInt_toInt]

private theorem allocaAddr0_eq_sp_add
    (fs : FrameState Arm64Loc) (localBaseOff spOff : Int) (imm : BitVec 64)
    (s : _root_.Arm64.State)
    (hSp : s.sp = fs.entrySp + intToBv64 spOff)
    (hAb : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff) :
    fs.ab 0 + intToBv64 (spOff + imm.toInt - localBaseOff) = s.sp + imm := by
  rw [hAb, hSp, BitVec.add_assoc, BitVec.add_assoc, ← intToBv64_add]
  have hInt : localBaseOff + (spOff + imm.toInt - localBaseOff) = spOff + imm.toInt := by omega
  rw [hInt, intToBv64_add, intToBv64_toInt]

private theorem sp_aligned_of_entrySp_and_off
    (entrySp : BitVec 64) (spOff : Int)
    (hEntry : entrySp.toNat % 16 = 0) (hOff : spOff % 16 = 0) :
    ((entrySp + intToBv64 spOff) &&& 0xf#64) = 0#64 := by
  have hOffMod : (intToBv64 spOff).toNat % 16 = 0 := by
    simp only [intToBv64, BitVec.toNat_ofInt]
    have hDvd : (16 : Int) ∣ (2 ^ 64 : Int) := by decide
    have hMod : (spOff % (2 ^ 64 : Int)) % 16 = 0 := by
      have : spOff % 16 = (spOff % (2 ^ 64 : Int)) % 16 := by
        have h1 := Int.emod_emod_of_dvd spOff hDvd
        omega
      omega
    omega
  have hSum : (entrySp + intToBv64 spOff).toNat % 16 = 0 := by
    rw [BitVec.toNat_add]
    have : (entrySp.toNat + (intToBv64 spOff).toNat) % 16 = 0 := by omega
    have hDvd : (16 : Nat) ∣ 2 ^ 64 := by decide
    have h1 := Nat.mod_mod_of_dvd (entrySp.toNat + (intToBv64 spOff).toNat) hDvd
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hMask : (0xf#64 : BitVec 64).toNat = 15 := rfl
  rw [hMask, Nat.and_two_pow_sub_one_eq_mod _ 4]
  exact hSum

private theorem arm64L0Machine_readSp {useTpidr : Bool} (s : _root_.Arm64.State) :
    (arm64L0MachineOpt useTpidr).readSp s = s.sp := rfl

private theorem arm64L0Machine_readTls {useTpidr : Bool} (s : _root_.Arm64.State) :
    (arm64L0MachineOpt useTpidr).readTls s = s.tpidrEl0 := rfl

private theorem arm64L0Machine_readLoc {useTpidr : Bool} :
    (arm64L0MachineOpt useTpidr).readLoc = @Arm64Loc.readLoc _ _ := rfl

private theorem arm64L0Machine_stateOwn {useTpidr : Bool} (s : _root_.Arm64.State) :
    (arm64L0MachineOpt useTpidr).stateOwn s = arm64StateOwnOpt useTpidr s := rfl

private theorem arm64L0Machine_locDecEq {useTpidr : Bool} :
    (arm64L0MachineOpt useTpidr).locDecEq = arm64LocDecEq := rfl

private theorem arm64L0Machine_lrLoc? {useTpidr : Bool} :
    (arm64L0MachineOpt useTpidr).lrLoc? = some .x30 := rfl

private theorem arm64V4Arch_tlsBase (cfg : Arm64CallCfg) :
    arm64V4Arch.tlsBase cfg = cfg.tlsBase := rfl

private theorem arm64V4Arch_logic_pers (P : AtomSep.SepProp) :
    arm64V4Arch.logic.pers P = (□ P) := rfl

private theorem arm64_wpAtEffAt_conseq_frame
    {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P P' Q Q' R : AtomSep.SepProp}
    (hpre : P' ⊢ (P ∗ R))
    (hstep : P ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q)
    (hpost : (Q ∗ R) ⊢ Q') :
    P' ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q' :=
  L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr) hpre
    (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) R hstep) hpost

private theorem arm64_wpAtEffAt_conseq_frame_bupd
    {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P P' Q Q' R : AtomSep.SepProp}
    (hpre : P' ⊢ (P ∗ R))
    (hstep : P ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q)
    (hpost : (Q ∗ R) ⊢ |==> Q') :
    P' ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q' :=
  L0Machine.wpAtEffAt_conseq_bupd (arm64L0MachineOpt useTpidr) hpre
    (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) R hstep) hpost

local instance instElimBupdArm64WpAtEffAt
    (useTpidr : Bool)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc nextPc : BitVec 64) (Q : AtomSep.SepProp) :
    AtomSep.IPM.ElimBupd ((arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :=
  ⟨(arm64L0MachineOpt useTpidr).wpAtEff_bupd⟩

private theorem arm64_wpOps_append (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ops1 ops2 : List Op) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (ops1 ++ ops2) env k =
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops1 env
      (fun env' => wpOps arm64V4Arch lm envCtx cfg ab onExit ops2 env' k) :=
  wpOps_append arm64V4Arch lm envCtx cfg ab onExit ops1 ops2 env k

private theorem savedLocState_beq_inReg {s : SavedLocState} (h : (s == .inReg) = true) :
    s = .inReg := by
  cases s with
  | inReg => rfl
  | spilled _ _ => cases h

private theorem savedLocState_beq_spilled {s : SavedLocState} {off : Int} {w : MemW}
    (h : (s == .spilled off w) = true) : s = .spilled off w := by
  cases s with
  | inReg => cases h
  | spilled o' w' =>
      change ((o' == off) && (w' == w)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hw⟩
      cases w <;> cases w' <;> first | rfl | cases hw

private theorem optSavedLocState_beq_inReg {o : Option SavedLocState}
    (h : (o == some .inReg) = true) : o = some .inReg := by
  cases o with
  | none => cases h
  | some s => exact congrArg some (savedLocState_beq_inReg h)

private theorem optSavedLocState_beq_spilled {o : Option SavedLocState} {off : Int} {w : MemW}
    (h : (o == some (.spilled off w)) = true) : o = some (.spilled off w) := by
  cases o with
  | none => cases h
  | some s => exact congrArg some (savedLocState_beq_spilled h)

private theorem arm64MemWidthToMemW_bytes (sz : MemWidth) :
    (arm64MemWidthToMemW sz).bytes = sz.bytes := by
  cases sz <;> rfl

private theorem arm64ApplyRegs_sp (rb' : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    (arm64ApplyRegs rb' s).sp = rb'.sp := rfl

private theorem readLoc_arm64ApplyRegs_ofState (s : _root_.Arm64.State) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s) l = Arm64Loc.readLoc s l := by
  rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]

private theorem readLoc_applyRegs_writeReg_gpr
    (s : _root_.Arm64.State) (w : RegWidth) (r : Reg) (v : BitVec 64)
    (loc : Arm64Loc) (hr : arm64GprLoc? r = some loc) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg w r v) s) l =
      if l = loc then
        .int .w64 (match w with | .W64 => v | .W32 => (v.truncate 32).zeroExtend 64)
      else Arm64Loc.readLoc s l := by
  rw [← AtomSep.MachineRegs.ofState_writeReg, arm64ApplyRegs_readLoc,
    Arm64Loc.readMachineRegs_ofState]
  cases r with
  | sp => simp [arm64GprLoc?] at hr
  | xzr => simp [arm64GprLoc?] at hr
  | gpr idx =>
      simp only [arm64GprLoc?] at hr
      split at hr
      · rename_i hlt
        cases hr
        have hIdxNe31 : idx ≠ 31#5 := by
          intro hEq; rw [hEq] at hlt; exact absurd hlt (by decide)
        cases l with
        | x n =>
            by_cases hEq : Arm64Loc.x n = Arm64Loc.x ⟨idx.toNat, hlt⟩
            · have hVal : n.val = idx.toNat := by cases hEq; rfl
              have hBv : BitVec.ofNat 5 n.val = idx := by
                rw [hVal]; apply BitVec.eq_of_toNat_eq; simp
              cases w <;> simp [hEq, hBv, hIdxNe31, Arm64Loc.readLoc,
                _root_.Arm64.CpuState.writeReg, _root_.Arm64.CpuState.writeReg64,
                _root_.Arm64.RegFile.read,
                _root_.Arm64.RegFile.write]
            · have hBv : BitVec.ofNat 5 n.val ≠ idx := by
                intro hEqBv
                apply hEq
                congr 1
                apply Fin.ext
                have := congrArg BitVec.toNat hEqBv
                have hn : n.val < 31 := n.isLt
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n.val < 2 ^ 5)] at this
                exact this
              cases w <;> simp [hEq, hBv, hIdxNe31, Arm64Loc.readLoc,
                _root_.Arm64.CpuState.writeReg, _root_.Arm64.CpuState.writeReg64,
                _root_.Arm64.RegFile.read,
                _root_.Arm64.RegFile.write]
        | sp => cases w <;> simp [Arm64Loc.readLoc, _root_.Arm64.CpuState.writeReg,
            _root_.Arm64.CpuState.writeReg64]
        | v _ => cases w <;> simp [Arm64Loc.readLoc, _root_.Arm64.CpuState.writeReg,
            _root_.Arm64.CpuState.writeReg64]
        | flagN => cases w <;> simp [Arm64Loc.readLoc, _root_.Arm64.CpuState.writeReg,
            _root_.Arm64.CpuState.writeReg64]
        | flagZ => cases w <;> simp [Arm64Loc.readLoc, _root_.Arm64.CpuState.writeReg,
            _root_.Arm64.CpuState.writeReg64]
        | flagC => cases w <;> simp [Arm64Loc.readLoc, _root_.Arm64.CpuState.writeReg,
            _root_.Arm64.CpuState.writeReg64]
        | flagV => cases w <;> simp [Arm64Loc.readLoc, _root_.Arm64.CpuState.writeReg,
            _root_.Arm64.CpuState.writeReg64]
      · cases hr

private theorem writeReg_xzr_eq
    (rb : AtomSep.MachineRegs) (w : RegWidth) (r : Reg) (v : BitVec 64)
    (hr : arm64GprLoc? r = none) (hNotSp : r ≠ .sp) :
    rb.writeReg w r v = rb := by
  cases r with
  | sp => exact absurd rfl hNotSp
  | xzr => cases w <;> rfl
  | gpr idx =>
      simp only [arm64GprLoc?] at hr
      split at hr
      · cases hr
      · rename_i hge
        have h31 : idx = 31#5 := by
          apply BitVec.eq_of_toNat_eq
          have hlt := idx.isLt
          change idx.toNat = 31
          omega
        subst h31
        cases w <;> rfl

private theorem writeReg_ofState_sp_pres
    (s : _root_.Arm64.State) (w : RegWidth) (r : Reg) (v : BitVec 64)
    (hNotSp : r ≠ .sp) :
    ((AtomSep.MachineRegs.ofState s).writeReg w r v).sp = s.sp := by
  rw [← AtomSep.MachineRegs.ofState_writeReg]
  cases r with
  | sp => exact absurd rfl hNotSp
  | xzr => cases w <;> rfl
  | gpr idx => cases w <;> simp [AtomSep.MachineRegs.ofState, _root_.Arm64.CpuState.writeReg,
      _root_.Arm64.CpuState.writeReg64]

private theorem readLoc_gpr_eq_readReg64
    (s : _root_.Arm64.State) (r : Reg) (loc : Arm64Loc)
    (hr : arm64GprLoc? r = some loc) :
    Arm64Loc.readLoc s loc = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 r) := by
  cases r with
  | sp => simp [arm64GprLoc?] at hr
  | xzr => simp [arm64GprLoc?] at hr
  | gpr idx =>
      simp only [arm64GprLoc?] at hr
      split at hr
      · rename_i hlt
        cases hr
        have hIdxNe31 : (idx == 31#5) = false := by
          simp only [beq_eq_false_iff_ne]
          intro hEq; rw [hEq] at hlt; exact absurd hlt (by decide)
        have hBv : BitVec.ofNat 5 idx.toNat = idx := by apply BitVec.eq_of_toNat_eq; simp
        simp [Arm64Loc.readLoc, AtomSep.MachineRegs.readReg64,
          AtomSep.MachineRegs.readGpr_ofState, hIdxNe31, hBv]
      · cases hr

private theorem locTy_of_arm64GprLoc? {r : Reg} {loc : Arm64Loc}
    (hr : arm64GprLoc? r = some loc) : loc.ty = .int .w64 := by
  cases r with
  | sp => simp [arm64GprLoc?] at hr
  | xzr => simp [arm64GprLoc?] at hr
  | gpr idx =>
      simp only [arm64GprLoc?] at hr
      split at hr
      · cases hr; rfl
      · cases hr

private theorem preservedMap_interp_ext_state
    {useTpidr : Bool}
    (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc)
    (s s' : _root_.Arm64.State)
    (hAgree : ∀ l : Arm64Loc, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
      Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s' = PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l', st0⟩
      simp only [PreservedMap.interp]
      have hRest : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s' =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s := by
        apply ih
        intro l hIn
        apply hAgree l
        simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]
        exact Or.inr hIn
      rw [hRest]
      cases st0 with
      | spilled off w => rfl
      | inReg =>
          have hL : Arm64Loc.readLoc s' l' = Arm64Loc.readLoc s l' := by
            apply hAgree l'
            simp [PreservedMap.hasInReg, List.any_cons]
          simp [PreservedMap.entryRes, arm64L0MachineOpt, hL]

private theorem retAddrRes_ext_state
    {useTpidr : Bool}
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (retState : SavedLocState)
    (s s' : _root_.Arm64.State)
    (hAgree : cc.callerReturnSlot = false → retState = .inReg →
      Arm64Loc.readLoc s' .x30 = Arm64Loc.readLoc s .x30) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s' = retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s := by
  simp only [retAddrRes]
  cases hC : cc.callerReturnSlot
  · cases retState with
    | spilled off w => rfl
    | inReg =>
        simp only [Bool.false_eq_true, ↓reduceIte, arm64L0MachineOpt]
        rw [hAgree hC rfl]
  · simp

private theorem preservedMap_reload_borrow
    (useTpidr : Bool)
    (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc)
    (l : Arm64Loc) (off : Int) (s s' : _root_.Arm64.State)
    (hLookup : @PreservedMap.lookup Arm64Loc arm64LocDecEq pm l = some (.spilled off .w64))
    (hNotIn : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = false)
    (hOther : ∀ l' : Arm64Loc, l' ≠ l →
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l' = true →
      Arm64Loc.readLoc s' l' = Arm64Loc.readLoc s l')
    (hLoaded : Arm64Loc.readLoc s' l = fs.savedPreserved l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s ⊢
      (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs
        (@PreservedMap.setState Arm64Loc arm64LocDecEq pm l .inReg) s' ∗
       AtomSep.ptsTo (fs.entrySp + intToBv64 off) .full
         (Val.encodeLE .w64 (fs.savedPreserved l))) := by
  letI := arm64LocDecEq
  induction pm with
  | nil => simp [PreservedMap.lookup] at hLookup
  | cons p rest ih =>
      rcases p with ⟨l', st0⟩
      have hNotInRest : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq rest l = false := by
        simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_false_iff] at hNotIn
        exact hNotIn.2
      have hOtherRest : ∀ l2 : Arm64Loc, l2 ≠ l →
          @PreservedMap.hasInReg Arm64Loc arm64LocDecEq rest l2 = true →
          Arm64Loc.readLoc s' l2 = Arm64Loc.readLoc s l2 := by
        intro l2 hNe hIn2
        apply hOther l2 hNe
        simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]
        exact Or.inr hIn2
      by_cases hEq : l' = l
      · subst hEq
        simp only [PreservedMap.lookup, ↓reduceIte, Option.some.injEq] at hLookup
        subst hLookup
        simp only [PreservedMap.setState, ↓reduceIte, PreservedMap.interp, PreservedMap.entryRes]
        have hRestEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s' =
            PreservedMap.interp (arm64L0MachineOpt useTpidr) fs rest s := by
          apply preservedMap_interp_ext_state
          intro l2 hIn2
          by_cases h2 : l2 = l'
          · subst h2; rw [hIn2] at hNotInRest; cases hNotInRest
          · exact hOtherRest l2 h2 hIn2
        rw [hRestEq]
        ipm enter as [hPts, hRest]
        ipm frame!
      · simp only [PreservedMap.lookup, hEq, ↓reduceIte] at hLookup
        simp only [PreservedMap.setState, hEq, ↓reduceIte, PreservedMap.interp]
        have hHeadEq : PreservedMap.entryRes (arm64L0MachineOpt useTpidr) fs l' st0 s' =
            PreservedMap.entryRes (arm64L0MachineOpt useTpidr) fs l' st0 s := by
          cases st0 with
          | spilled _ _ => rfl
          | inReg =>
              have hInHead : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq
                  ((l', .inReg) :: rest) l' = true := by
                simp [PreservedMap.hasInReg]
              simp [PreservedMap.entryRes, arm64L0MachineOpt, hOther l' hEq hInHead]
        rw [hHeadEq]
        have hTail := ih hLookup hNotInRest hOtherRest
        ipm enter as [hHead, hRest]
        ipm have [hRest', hPts] consuming hRest by hTail
        ipm frame!

private theorem canClobberLoc_split {cc : CallConv Arm64Loc} {st : Arm64StepState} {loc : Arm64Loc}
    (h : canClobberLoc cc st loc = true) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc = false ∧
    @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc st.retState [loc] = true := by
  simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

private theorem checkGprWriteUpdate_sound
    (useTpidr : Bool)
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (st : Arm64StepState)
    (w : RegWidth) (rt : Reg) (lmCur lm' : LocMap Arm64Loc) (valVar : VarId)
    (rawVal : BitVec 64) (env' : List Val) (s : _root_.Arm64.State)
    (hUpd : checkGprWriteUpdate cc st rt lmCur valVar = some lm')
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmCur env' s)
    (hVal : envGet env' valVar =
      .int .w64 (match w with | .W64 => rawVal | .W32 => (rawVal.truncate 32).zeroExtend 64)) :
    let s' := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg w rt rawVal) s
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' env' s' ∧
    s'.sp = s.sp ∧
    s'.tpidrEl0 = s.tpidrEl0 ∧
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs st.savedMap s ∧
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s' =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs st.retState s := by
  intro s'
  cases w with
  | W64 =>
      cases rt with
      | sp => simp [checkGprWriteUpdate] at hUpd
      | xzr =>
          simp only [checkGprWriteUpdate, Option.some.injEq] at hUpd
          subst hUpd
          have hRb : (AtomSep.MachineRegs.ofState s).writeReg .W64 .xzr rawVal =
              AtomSep.MachineRegs.ofState s := writeReg_xzr_eq _ .W64 .xzr rawVal rfl (by intro h; cases h)
          have hRead : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
            intro l; simp only [s', hRb, readLoc_arm64ApplyRegs_ofState]
          refine ⟨?_, ?_, rfl, ?_, ?_⟩
          · intro l v hL; rw [hRead l]; exact hMatch l v hL
          · simp only [s', arm64ApplyRegs_sp, hRb]; rfl
          · exact preservedMap_interp_ext_state fs st.savedMap s s' (fun l _ => hRead l)
          · exact retAddrRes_ext_state cc fs st.retState s s' (fun _ _ => hRead .x30)
      | gpr idx =>
          simp only [checkGprWriteUpdate] at hUpd
          cases hLoc : arm64GprLoc? (.gpr idx) with
          | none =>
              simp only [hLoc, Option.some.injEq] at hUpd
              subst hUpd
              have hRb : (AtomSep.MachineRegs.ofState s).writeReg .W64 (.gpr idx) rawVal =
                  AtomSep.MachineRegs.ofState s :=
                writeReg_xzr_eq _ .W64 (.gpr idx) rawVal hLoc (by intro h; cases h)
              have hRead : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
                intro l; simp only [s', hRb, readLoc_arm64ApplyRegs_ofState]
              refine ⟨?_, ?_, rfl, ?_, ?_⟩
              · intro l v hL; rw [hRead l]; exact hMatch l v hL
              · simp only [s', arm64ApplyRegs_sp, hRb]; rfl
              · exact preservedMap_interp_ext_state fs st.savedMap s s' (fun l _ => hRead l)
              · exact retAddrRes_ext_state cc fs st.retState s s' (fun _ _ => hRead .x30)
          | some loc =>
              simp only [hLoc] at hUpd
              split at hUpd
              · rename_i hClob
                cases hUpd
                have ⟨hNotIn, hRetD⟩ := canClobberLoc_split hClob
                have hRead : ∀ l, Arm64Loc.readLoc s' l =
                    if l = loc then .int .w64 rawVal else Arm64Loc.readLoc s l := by
                  intro l
                  exact readLoc_applyRegs_writeReg_gpr s .W64 (.gpr idx) rawVal loc hLoc l
                refine ⟨?_, ?_, rfl, ?_, ?_⟩
                · intro l v hL
                  by_cases hEq : l = loc
                  · subst hEq
                    rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hL
                    cases hL
                    rw [hRead l]; simp only [↓reduceIte]; exact hVal.symm
                  · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hEq] at hL
                    rw [hRead l]; simp only [hEq, ↓reduceIte]
                    exact hMatch l v hL
                · exact writeReg_ofState_sp_pres s .W64 (.gpr idx) rawVal (by intro h; cases h)
                · apply preservedMap_interp_ext_state
                  intro l hIn
                  have hNe : l ≠ loc := by
                    intro hEq; subst hEq; rw [hIn] at hNotIn; cases hNotIn
                  rw [hRead l]; simp [hNe]
                · apply retAddrRes_ext_state
                  intro hC hRet
                  have hNe : Arm64Loc.x30 ≠ loc := by
                    intro hEq; subst hEq; simp [retAddrDisjoint, hC, hRet] at hRetD
                  rw [hRead .x30]; simp [hNe]
              · cases hUpd
  | W32 =>
      cases rt with
      | sp => simp [checkGprWriteUpdate] at hUpd
      | xzr =>
          simp only [checkGprWriteUpdate, Option.some.injEq] at hUpd
          subst hUpd
          have hRb : (AtomSep.MachineRegs.ofState s).writeReg .W32 .xzr rawVal =
              AtomSep.MachineRegs.ofState s := writeReg_xzr_eq _ .W32 .xzr rawVal rfl (by intro h; cases h)
          have hRead : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
            intro l; simp only [s', hRb, readLoc_arm64ApplyRegs_ofState]
          refine ⟨?_, ?_, rfl, ?_, ?_⟩
          · intro l v hL; rw [hRead l]; exact hMatch l v hL
          · simp only [s', arm64ApplyRegs_sp, hRb]; rfl
          · exact preservedMap_interp_ext_state fs st.savedMap s s' (fun l _ => hRead l)
          · exact retAddrRes_ext_state cc fs st.retState s s' (fun _ _ => hRead .x30)
      | gpr idx =>
          simp only [checkGprWriteUpdate] at hUpd
          cases hLoc : arm64GprLoc? (.gpr idx) with
          | none =>
              simp only [hLoc, Option.some.injEq] at hUpd
              subst hUpd
              have hRb : (AtomSep.MachineRegs.ofState s).writeReg .W32 (.gpr idx) rawVal =
                  AtomSep.MachineRegs.ofState s :=
                writeReg_xzr_eq _ .W32 (.gpr idx) rawVal hLoc (by intro h; cases h)
              have hRead : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
                intro l; simp only [s', hRb, readLoc_arm64ApplyRegs_ofState]
              refine ⟨?_, ?_, rfl, ?_, ?_⟩
              · intro l v hL; rw [hRead l]; exact hMatch l v hL
              · simp only [s', arm64ApplyRegs_sp, hRb]; rfl
              · exact preservedMap_interp_ext_state fs st.savedMap s s' (fun l _ => hRead l)
              · exact retAddrRes_ext_state cc fs st.retState s s' (fun _ _ => hRead .x30)
          | some loc =>
              simp only [hLoc] at hUpd
              split at hUpd
              · rename_i hClob
                cases hUpd
                have ⟨hNotIn, hRetD⟩ := canClobberLoc_split hClob
                have hRead : ∀ l, Arm64Loc.readLoc s' l =
                    if l = loc then .int .w64 ((rawVal.truncate 32).zeroExtend 64)
                    else Arm64Loc.readLoc s l := by
                  intro l
                  exact readLoc_applyRegs_writeReg_gpr s .W32 (.gpr idx) rawVal loc hLoc l
                refine ⟨?_, ?_, rfl, ?_, ?_⟩
                · intro l v hL
                  by_cases hEq : l = loc
                  · subst hEq
                    rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hL
                    cases hL
                    rw [hRead l]; simp only [↓reduceIte]; exact hVal.symm
                  · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hEq] at hL
                    rw [hRead l]; simp only [hEq, ↓reduceIte]
                    exact hMatch l v hL
                · exact writeReg_ofState_sp_pres s .W32 (.gpr idx) rawVal (by intro h; cases h)
                · apply preservedMap_interp_ext_state
                  intro l hIn
                  have hNe : l ≠ loc := by
                    intro hEq; subst hEq; rw [hIn] at hNotIn; cases hNotIn
                  rw [hRead l]; simp [hNe]
                · apply retAddrRes_ext_state
                  intro hC hRet
                  have hNe : Arm64Loc.x30 ≠ loc := by
                    intro hEq; subst hEq; simp [retAddrDisjoint, hC, hRet] at hRetD
                  rw [hRead .x30]; simp [hNe]
              · cases hUpd

private theorem lookupRegOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (locMap : LocMap Arm64Loc) (r : Reg) (vOps : List Op) (kv : Nat) (vVar : VarId)
    (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hLk : lookupRegOps locMap r = some (vOps, kv, vVar)) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit vOps env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = kv ∧
          envGet (pushed ++ env) vVar = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 r)⌝ ∗
        k (pushed ++ env) := by
  cases r with
  | xzr =>
      simp only [lookupRegOps, Option.some.injEq, Prod.mk.injEq] at hLk
      rcases hLk with ⟨rfl, rfl, rfl⟩
      simp only [wpOps, wpOp, evalCorePureOp]
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [.int .w64 0#64])
      exact AtomSep.pure_sepConj_intro_left ⟨rfl, by simp [envGet, AtomSep.MachineRegs.readReg64]⟩
        AtomSep.Entails.rfl
  | sp =>
      simp only [lookupRegOps, arm64RegOrSpLoc?] at hLk
      cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq locMap .sp with
      | none => simp [hLu] at hLk
      | some v =>
          simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hLk
          rcases hLk with ⟨rfl, rfl, rfl⟩
          simp only [wpOps]
          have hRead := hMatch .sp v hLu
          refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
          refine AtomSep.pure_sepConj_intro_left ⟨rfl, ?_⟩ AtomSep.Entails.rfl
          simpa [Arm64Loc.readLoc, AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64]
            using hRead.symm
  | gpr idx =>
      simp only [lookupRegOps] at hLk
      cases hLoc : arm64RegOrSpLoc? (.gpr idx) with
      | none => simp [hLoc] at hLk
      | some loc =>
          simp only [hLoc] at hLk
          cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq locMap loc with
          | none => simp [hLu] at hLk
          | some v =>
              simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hLk
              rcases hLk with ⟨rfl, rfl, rfl⟩
              simp only [wpOps]
              have hRead := hMatch loc v hLu
              have hGpr : arm64GprLoc? (.gpr idx) = some loc := hLoc
              have hEqReg := readLoc_gpr_eq_readReg64 s (.gpr idx) loc hGpr
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
              refine AtomSep.pure_sepConj_intro_left ⟨rfl, ?_⟩ AtomSep.Entails.rfl
              simpa [hEqReg] using hRead.symm

private theorem zext64_trunc32_zext64 {n : Nat} (hn : n ≤ 32) (x : BitVec n) :
    ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hn)
  have hlt64 : x.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (by decide)
  simp [BitVec.truncate, BitVec.zeroExtend, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt64]

private theorem zext64_trunc32_sext64 {n : Nat} (x : BitVec n) :
    ((x.signExtend 64).truncate 32).zeroExtend 64 = (x.signExtend 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  by_cases h32 : i < 32
  · have h64 : i < 64 := by omega
    simp [h32, h64]
  · simp [h32]

private theorem sext32_eq_self (x : BitVec 32) : x.signExtend 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp []

private theorem loadExtOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (w : RegWidth) (sz : MemWidth) (signed : Bool)
    (bs : List (BitVec 8)) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (loadExtOps w sz signed)
      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env) k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = (loadExtOps w sz signed).length ∧
          envGet (pushed ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: env) 0 =
            .int .w64 (match w with
              | .W64 => AtomSep.decodeMemSizedPure sz signed bs 0
              | .W32 => ((AtomSep.decodeMemSizedPure sz signed bs 0).truncate 32).zeroExtend 64)⌝ ∗
        k (pushed ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: env) := by
  cases sz with
  | X64 =>
      cases w with
      | W64 =>
          simp only [loadExtOps, wpOps, List.length_nil]
          refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
          exact AtomSep.pure_sepConj_intro_left
            ⟨rfl, by simp [envGet, arm64MemWidthToMemW, Val.decodeLE, AtomSep.decodeMemSizedPure]⟩
            AtomSep.Entails.rfl
      | W32 =>
          simp only [loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet, argAt, Val.asInt,
            arm64MemWidthToMemW, Val.decodeLE]
          refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
            .int .w64 (((AsmCore.word64OfBytesLE bs 0).truncate 32).zeroExtend 64),
            .int .w32 ((AsmCore.word64OfBytesLE bs 0).truncate 32)])
          exact AtomSep.pure_sepConj_intro_left
            ⟨rfl, by simp [AtomSep.decodeMemSizedPure]⟩
            AtomSep.Entails.rfl
  | W32 =>
      cases signed with
      | false =>
          cases w <;> (
            simp only [loadExtOps, envGet, 
              Bool.false_and, arm64MemWidthToMemW, Val.decodeLE]
            refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
              .int .w64 ((AsmCore.word32OfBytesLE bs 0).zeroExtend 64)])
            refine AtomSep.pure_sepConj_intro_left ⟨rfl, ?_⟩ AtomSep.Entails.rfl
            simp [AtomSep.decodeMemSizedPure])
      | true =>
          cases w with
          | W64 =>
              simp only [loadExtOps, envGet, 
                arm64MemWidthToMemW, Val.decodeLE]
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
                .int .w64 ((AsmCore.word32OfBytesLE bs 0).signExtend 64)])
              exact AtomSep.pure_sepConj_intro_left
                ⟨rfl, by simp [AtomSep.decodeMemSizedPure]⟩
                AtomSep.Entails.rfl
          | W32 =>
              simp only [loadExtOps, envGet, 
                arm64MemWidthToMemW, Val.decodeLE]
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
                .int .w64 ((AsmCore.word32OfBytesLE bs 0).zeroExtend 64)])
              refine AtomSep.pure_sepConj_intro_left ⟨rfl, ?_⟩ AtomSep.Entails.rfl
              simp [AtomSep.decodeMemSizedPure, zext64_trunc32_sext64]
  | H16 =>
      cases signed with
      | false =>
          cases w <;> (
            simp only [loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet, argAt, Val.asInt,
              Bool.false_eq_true, ↓reduceIte, arm64MemWidthToMemW, Val.decodeLE]
            refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
              .int .w64 ((AsmCore.word16OfBytesLE bs 0).zeroExtend 64)])
            refine AtomSep.pure_sepConj_intro_left ⟨rfl, ?_⟩ AtomSep.Entails.rfl
            simp [AtomSep.decodeMemSizedPure])
      | true =>
          cases w with
          | W64 =>
              simp only [loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet, argAt, Val.asInt,
                ↓reduceIte, arm64MemWidthToMemW, Val.decodeLE]
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
                .int .w64 ((AsmCore.word16OfBytesLE bs 0).signExtend 64)])
              exact AtomSep.pure_sepConj_intro_left
                ⟨rfl, by simp [AtomSep.decodeMemSizedPure]⟩
                AtomSep.Entails.rfl
          | W32 =>
              simp only [loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet, argAt, Val.asInt,
                ↓reduceIte, arm64MemWidthToMemW, Val.decodeLE]
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
                .int .w64 (((AsmCore.word16OfBytesLE bs 0).signExtend 32).zeroExtend 64),
                .int .w32 ((AsmCore.word16OfBytesLE bs 0).signExtend 32)])
              refine AtomSep.pure_sepConj_intro_left ⟨rfl, ?_⟩ AtomSep.Entails.rfl
              simp [AtomSep.decodeMemSizedPure, zext64_trunc32_sext64]
  | B8 =>
      cases signed with
      | false =>
          cases w <;> (
            simp only [loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet, argAt, Val.asInt,
              Bool.false_eq_true, ↓reduceIte, arm64MemWidthToMemW, Val.decodeLE]
            refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
              .int .w64 ((bs[0]?.getD 0#8).zeroExtend 64)])
            refine AtomSep.pure_sepConj_intro_left ⟨rfl, ?_⟩ AtomSep.Entails.rfl
            simp [AtomSep.decodeMemSizedPure])
      | true =>
          cases w with
          | W64 =>
              simp only [loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet, argAt, Val.asInt,
                ↓reduceIte, arm64MemWidthToMemW, Val.decodeLE]
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
                .int .w64 ((bs[0]?.getD 0#8).signExtend 64)])
              exact AtomSep.pure_sepConj_intro_left
                ⟨rfl, by simp [AtomSep.decodeMemSizedPure]⟩
                AtomSep.Entails.rfl
          | W32 =>
              simp only [loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet, argAt, Val.asInt,
                ↓reduceIte, arm64MemWidthToMemW, Val.decodeLE]
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [
                .int .w64 (((bs[0]?.getD 0#8).signExtend 32).zeroExtend 64),
                .int .w32 ((bs[0]?.getD 0#8).signExtend 32)])
              refine AtomSep.pure_sepConj_intro_left ⟨rfl, ?_⟩ AtomSep.Entails.rfl
              simp [AtomSep.decodeMemSizedPure, zext64_trunc32_sext64]

private theorem encodeLE_arm64MemWidth_eq (sz : MemWidth) (v : BitVec 64) :
    Val.encodeLE (arm64MemWidthToMemW sz)
      (match sz with
       | .X64 => .int .w64 v
       | .W32 => .int .w32 (v.truncate 32)
       | .H16 => .int .w16 (v.truncate 16)
       | .B8 => .int .w8 (v.truncate 8)) =
    AtomSep.encodeMemSizedPure sz v := by
  cases sz <;> rfl

private theorem disjoint_ea_add8 (ea : BitVec 64) :
    ∀ a : BitVec 64, (a - ea).toNat < 8 → ¬ (a - (ea + 8#64)).toNat < 8 := by
  intro a h1 h2
  have hEq : a - (ea + 8#64) = (a - ea) - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hEq, BitVec.toNat_sub] at h2
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [h8] at h2
  omega

private theorem arm64_wpAtEffAt_of_reachesEffAt
    {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q Q' R : AtomSep.SepProp}
    (hstep : AtomSep.Effects.ReachesEffAt onExit pc P nextPc Q)
    (hpost : (Q ∗ R) ⊢ Q') :
    (P ∗ R) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q' := by
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.Effects.wpAtEff_of_reachesEff hstep) AtomSep.Entails.rfl) ?_
  refine AtomSep.Entails.trans (AtomSep.Effects.wpAtEff_frame R) ?_
  refine AtomSep.Effects.wpAtEff_mono (fun pc' => ?_)
  rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure]
  ipm enter as [[pure hPc, hQ], hR]
  ipm have hQ' consuming [hQ, hR] by hpost
  ipm frame!

/-- Two-`Dfrac` 64-bit `LDP Xt1, Xt2, addr` single-step WP with independent fractional
    permissions `dq1` and `dq2` on `[ea, ea + 8)` and `[ea + 8, ea + 16)` (both `.erased`
    and `.traced` leak models). -/
private theorem arm64_ldp64_pair_wp_2dq
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {rt1 rt2 : Reg} {addr : AddrMode}
    {s : _root_.Arm64.State} {dq1 dq2 : AtomSep.Dfrac}
    {bs1 bs2 : List (BitVec 8)} {tr : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hea : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea)
    (hlen1 : bs1.length = 8) (hlen2 : bs2.length = 8) :
    let rb := AtomSep.MachineRegs.ofState s
    let rb1 := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
    let v1 := AsmCore.word64OfBytesLE bs1 0
    let v2 := AsmCore.word64OfBytesLE bs2 0
    let rb' := (rb1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + 8#64) dq2 bs2) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]) ∗
          AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + 8#64) dq2 bs2) := by
  dsimp only
  rcases hAddr : AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr with ⟨ea0, wb0⟩
  simp only [hAddr] at hea
  subst hea
  have hbs1 : bs1 = AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs1 0) := by
    have h1 := (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs1) (off := 0) (by omega)).symm
    simpa [← hlen1] using h1
  have hW1 : AsmCore.word64OfBytesLE (bs1 ++ bs2) 0 = AsmCore.word64OfBytesLE bs1 0 := by
    rw [hbs1]; rfl
  have hW2 : AsmCore.word64OfBytesLE (bs1 ++ bs2) 8 = AsmCore.word64OfBytesLE bs2 0 := by
    rw [hbs1]; exact AtomSep.word64OfBytesLE_append_leBytes64_eight _ bs2
  let rb := AtomSep.MachineRegs.ofState s
  let rb' := ((AtomSep.applyAddrWritebackPure rb wb0).writeReg .W64 rt1 (AsmCore.word64OfBytesLE bs1 0)).writeReg
    .W64 rt2 (AsmCore.word64OfBytesLE bs2 0)
  have hSpMem : AtomSep.checkMemSPAligned (.ldp .W64 false rt1 rt2 addr) rb = true := by
    simpa [AtomSep.checkMemSPAligned, rb] using hsp
  have hHad : AtomSep.evalMemReadAddr? pc (.ldp .W64 false rt1 rt2 addr) rb = some (ea0, 16) := by
    dsimp only [AtomSep.evalMemReadAddr?, rb]; rw [hAddr]; rfl
  have hLen16 : (bs1 ++ bs2).length = 16 := by simp [hlen1, hlen2]
  have hFin : AtomSep.evalMemReadFinish? pc (.ldp .W64 false rt1 rt2 addr) rb (bs1 ++ bs2) =
      some (pc + 4#64, rb') := by
    dsimp only [AtomSep.evalMemReadFinish?, rb, rb']
    rw [hAddr]
    simp only [MemWidth.bytes, AtomSep.decodeMemSizedPure, Bool.false_eq_true, ↓reduceIte]
    rw [hW1, hW2]
  have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldp .W64 false rt1 rt2 addr) rb =
      some [.memRead ea0 8, .memRead (ea0 + 8#64) 8] := by
    dsimp only [AtomSep.Effects.evalMemReadEff?, rb]; rw [hAddr]; rfl
  have hOff8 : BitVec.ofNat 64 bs1.length = 8#64 := by rw [hlen1]
  cases lm with
  | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
        arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [[hEffI, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, hPts1, hPts2]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_read_pair_mem_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) hAlign hDecWord hSpMem hHad hLen16 hFin hEff
      rw [hOff8] at hstep
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint 16
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent 16) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + 8#64) dq2 bs2)) ∗
           arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            AtomSep.emp ∗
            AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + 8#64) dq2 bs2) := by
        ipm enter as [[_, [hRegs', hPts1', hPts2']], hTp]
        ipm frame!
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      dsimp only [rb]
      ipm frame!
  | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
        arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEffI, hDit, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], hPts1, hPts2]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_read_pair_ct_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) (dqDit := .discarded) (ct0 := tr)
        hAlign hDecWord hSpMem hHad hLen16 hFin hEff rfl
      rw [hOff8] at hstep
      have hPost :
          (((AtomSep.effectsIgnored ∗
            AtomSep.ctTraceOwn (tr ++ [.pc pc, .memRead ea0 8, .memRead (ea0 + 8#64) 8]) ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent 16) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + 8#64) dq2 bs2)) ∗
           arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ [.pc pc, .memRead ea0 8, .memRead (ea0 + 8#64) 8]) ∗
             ⌜AsmCore.ctTrace? (tr ++ [.pc pc, .memRead ea0 8, .memRead (ea0 + 8#64) 8]) =
               some (tr ++ [.pc pc, .memRead ea0 8, .memRead (ea0 + 8#64) 8])⌝) ∗
            AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + 8#64) dq2 bs2) := by
        ipm enter as [[[_, hCt', _, _], [hRegs', hPts1', hPts2']], hTp]
        ipm frame!
        ipm goal pure
        have hEffCt : AsmCore.ctTrace?
            ([.pc pc, .memRead ea0 8, .memRead (ea0 + 8#64) 8] : List (AsmCore.Effect RegWidth)) =
            some [.pc pc, .memRead ea0 8, .memRead (ea0 + 8#64) 8] := rfl
        exact AtomSep.Effects.ctTrace?_append_some hTr hEffCt
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      dsimp only [rb]
      ipm frame!

private theorem arm64ApplyRegs_arm64ApplyRegs (rb1 rb2 : AtomSep.MachineRegs) (s : _root_.Arm64.State) :
    arm64ApplyRegs rb2 (arm64ApplyRegs rb1 s) = arm64ApplyRegs rb2 s := by
  rfl

private theorem preservedMap_interp_spOffset_indep
    {useTpidr : Bool}
    (fs : FrameState Arm64Loc) (off1 off2 : Int) (pm : PreservedMap Arm64Loc) (s : _root_.Arm64.State) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := off1 } pm s =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := off2 } pm s := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, st0⟩
      simp only [PreservedMap.interp, ih]
      cases st0 <;> rfl

private theorem retAddrRes_spOffset_indep
    {useTpidr : Bool}
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (off1 off2 : Int)
    (retState : SavedLocState) (s : _root_.Arm64.State) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := off1 } retState s =
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := off2 } retState s := by
  cases retState <;> simp [retAddrRes]

private theorem readLoc_applyRegs_writeReg64_sp
    (s : _root_.Arm64.State) (v : BitVec 64) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg64 .sp v) s) l =
      if l = .sp then .int .w64 v else Arm64Loc.readLoc s l := by
  rw [arm64ApplyRegs_readLoc, ← AtomSep.MachineRegs.ofState_writeReg64,
    Arm64Loc.readMachineRegs_ofState]
  cases l <;> simp [Arm64Loc.readLoc, _root_.Arm64.CpuState.writeReg64]

private def WbEnvMatch (wbVar? : Option VarId) (wb : Option (Reg × BitVec 64)) (env : List Val) : Prop :=
  match wbVar?, wb with
  | none, none => True
  | some wv, some (_, wbVal) => envGet env wv = .int .w64 wbVal
  | _, _ => False

private theorem checkAddrWbUpdate_sound
    (useTpidr : Bool)
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (st : Arm64StepState)
    (addr : AddrMode) (lmCur lm' : LocMap Arm64Loc) (spOff' : Int)
    (wbVar? : Option VarId) (env' : List Val) (s : _root_.Arm64.State)
    (hUpd : checkAddrWbUpdate cc st addr lmCur wbVar? = some (lm', spOff'))
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmCur env' s)
    (hSp : s.sp = fs.entrySp + intToBv64 st.spOffset)
    (hWbMatch : WbEnvMatch wbVar? (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env') :
    let rb1 := AtomSep.applyAddrWritebackPure (AtomSep.MachineRegs.ofState s)
      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2
    let s1 := arm64ApplyRegs rb1 s
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' env' s1 ∧
    s1.sp = fs.entrySp + intToBv64 spOff' ∧
    s1.tpidrEl0 = s.tpidrEl0 ∧
    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff' } st.savedMap s1 =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∧
    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff' } st.retState s1 =
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s := by
  dsimp only
  cases addr with
  | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      cases wbVar? with
      | some _ => simp [checkAddrWbUpdate] at hUpd
      | none =>
          simp only [checkAddrWbUpdate, Option.some.injEq, Prod.mk.injEq] at hUpd
          rcases hUpd with ⟨rfl, rfl⟩
          simp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure]
          refine ⟨fun l v hL => by rw [readLoc_arm64ApplyRegs_ofState]; exact hMatch l v hL,
            hSp, rfl,
            preservedMap_interp_ext_state _ _ _ _ (fun l _ => readLoc_arm64ApplyRegs_ofState s l),
            retAddrRes_ext_state _ _ _ _ _ (fun _ _ => readLoc_arm64ApplyRegs_ofState s .x30)⟩
  | PreIndex base imm | PostIndex base imm =>
      cases wbVar? with
      | none => simp [checkAddrWbUpdate] at hUpd
      | some wbV =>
          simp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure, WbEnvMatch] at hWbMatch ⊢
          have hSpRead : (AtomSep.MachineRegs.ofState s).readReg64 .sp = s.sp := rfl
          cases base with
          | sp =>
              simp only [checkAddrWbUpdate] at hUpd
              split at hUpd
              · cases hUpd
              · rename_i hNotSpIn
                simp only [Option.some.injEq, Prod.mk.injEq] at hUpd
                rcases hUpd with ⟨rfl, rfl⟩
                have hSpNew : (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg64 .sp
                    ((AtomSep.MachineRegs.ofState s).readReg64 .sp + imm)) s).sp =
                    fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
                  rw [arm64ApplyRegs_sp, ← AtomSep.MachineRegs.ofState_writeReg64]
                  change s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt)
                  rw [hSp, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
                refine ⟨?_, hSpNew, arm64ApplyRegs_tpidr _ s, ?_, ?_⟩
                · intro l v hLu
                  rw [readLoc_applyRegs_writeReg64_sp]
                  by_cases hEq : l = .sp
                  · subst hEq
                    rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hLu
                    cases hLu; simpa using hWbMatch.symm
                  · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hEq] at hLu
                    simp only [hEq, ↓reduceIte]; exact hMatch l v hLu
                · rw [preservedMap_interp_spOffset_indep fs (st.spOffset + imm.toInt) st.spOffset]
                  apply preservedMap_interp_ext_state
                  intro l hIn
                  have hNe : l ≠ .sp := by intro hE; subst hE; exact hNotSpIn hIn
                  rw [readLoc_applyRegs_writeReg64_sp]; simp [hNe]
                · rw [retAddrRes_spOffset_indep cc fs (st.spOffset + imm.toInt) st.spOffset]
                  apply retAddrRes_ext_state
                  intro _ _
                  rw [readLoc_applyRegs_writeReg64_sp]; simp
          | xzr =>
              simp only [checkAddrWbUpdate, Option.some.injEq, Prod.mk.injEq] at hUpd
              rcases hUpd with ⟨rfl, rfl⟩
              have hWrXzr : (AtomSep.MachineRegs.ofState s).writeReg64 .xzr
                  ((AtomSep.MachineRegs.ofState s).readReg64 .xzr + imm) =
                  AtomSep.MachineRegs.ofState s := rfl
              rw [hWrXzr]
              refine ⟨fun l v hL => by rw [readLoc_arm64ApplyRegs_ofState]; exact hMatch l v hL,
                hSp, rfl,
                preservedMap_interp_ext_state _ _ _ _ (fun l _ => readLoc_arm64ApplyRegs_ofState s l),
                retAddrRes_ext_state _ _ _ _ _ (fun _ _ => readLoc_arm64ApplyRegs_ofState s .x30)⟩
          | gpr idx =>
              simp only [checkAddrWbUpdate] at hUpd
              cases hLoc : arm64GprLoc? (.gpr idx) with
              | none =>
                  simp only [hLoc, Option.some.injEq, Prod.mk.injEq] at hUpd
                  rcases hUpd with ⟨rfl, rfl⟩
                  have hWrEq : (AtomSep.MachineRegs.ofState s).writeReg64 (.gpr idx)
                      ((AtomSep.MachineRegs.ofState s).readReg64 (.gpr idx) + imm) =
                      AtomSep.MachineRegs.ofState s :=
                    writeReg_xzr_eq (AtomSep.MachineRegs.ofState s) .W64 (.gpr idx) _ hLoc (by intro h; cases h)
                  rw [hWrEq]
                  refine ⟨fun l v hL => by rw [readLoc_arm64ApplyRegs_ofState]; exact hMatch l v hL,
                    hSp, rfl,
                    preservedMap_interp_ext_state _ _ _ _ (fun l _ => readLoc_arm64ApplyRegs_ofState s l),
                    retAddrRes_ext_state _ _ _ _ _ (fun _ _ => readLoc_arm64ApplyRegs_ofState s .x30)⟩
              | some loc =>
                  simp only [hLoc] at hUpd
                  split at hUpd
                  · rename_i hClob
                    simp only [Option.some.injEq, Prod.mk.injEq] at hUpd
                    rcases hUpd with ⟨rfl, rfl⟩
                    have hUpdGpr : checkGprWriteUpdate cc st (.gpr idx) lmCur wbV =
                        some (@LocMap.set Arm64Loc arm64LocDecEq lmCur loc wbV) := by
                      simp [checkGprWriteUpdate, hLoc, hClob]
                    have hG := checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := st.spOffset } st
                      .W64 (.gpr idx) lmCur (@LocMap.set Arm64Loc arm64LocDecEq lmCur loc wbV)
                      wbV ((AtomSep.MachineRegs.ofState s).readReg64 (.gpr idx) + imm) env' s
                      hUpdGpr hMatch hWbMatch
                    exact ⟨hG.1, hG.2.1.trans hSp, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2⟩
                  · cases hUpd

private theorem spAlignAssertOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (spVar : VarId) (spVal : BitVec 64) (env : List Val)
    (k : List Val → AtomSep.SepProp)
    (hSpVar : envGet env spVar = .int .w64 spVal) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (spAlignAssertOps spVar) env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = 4 ∧ ((spVal &&& 0xf#64) == 0#64) = true⌝ ∗
        k (pushed ++ env) := by
  have hSpGetD : env.getD spVar (Val.int .w64 0#64) = .int .w64 spVal := hSpVar
  simp only [spAlignAssertOps, wpOps, wpOp, BinOp.isDiv,
    Bool.false_eq_true, ↓reduceIte, evalCorePureOp, envGetList, argAt, envGet,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    hSpGetD, Val.asInt, Val.asBool, ↓reduceDIte, evalBinOp, evalCmpPred]
  rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure]
  ipm enter as [pure hEq, hK]
  ipm goal exists [
    Val.bool ((spVal &&& 15#64) == 0#64),
    Val.int .w64 0#64,
    Val.int .w64 (spVal &&& 15#64),
    Val.int .w64 15#64]
  simp only [List.cons_append, List.nil_append]
  ipm frame!

private theorem baseSpOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (base : Reg) (bVar : VarId) (env : List Val) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hBaseVar : envGet env bVar = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base)) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (baseSpOps base bVar).1 env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = (baseSpOps base bVar).2.1 ∧
          envGet (pushed ++ env) (baseSpOps base bVar).2.2 =
            .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base) ∧
          AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) base = true⌝ ∗
        k (pushed ++ env) := by
  cases base with
  | sp =>
      simp only [baseSpOps]
      have hSpRead : (AtomSep.MachineRegs.ofState s).readReg64 .sp = s.sp := rfl
      rw [hSpRead] at hBaseVar ⊢
      ipm enter as hWp
      ipm have [exists pushed, [pure hP, hK]] consuming hWp by
        spAlignAssertOps_wp lm envCtx cfg ab onExit bVar s.sp env k hBaseVar
      rcases hP with ⟨hLen, hAl⟩
      ipm goal exists pushed
      ipm frame!
      ipm goal pure
      refine ⟨hLen, ?_, ?_⟩
      · have hLe : pushed.length ≤ bVar + 4 := by omega
        rw [List.getElem?_append_right hLe, hLen, Nat.add_sub_cancel]
        exact hBaseVar
      · change ((s.sp &&& 15#64) == 0#64) = true
        exact hAl
  | xzr | gpr _ =>
      simp only [baseSpOps, wpOps]
      ipm enter as hK
      ipm goal exists []
      ipm frame!
      ipm goal pure
      refine ⟨?_, rfl⟩
      simpa [AtomSep.MachineRegs.readReg64_ofState] using hBaseVar

private theorem extendIdxOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (idxVar : VarId) (ext : ExtendType) (amount : Nat) (idxVal : BitVec 64)
    (env : List Val) (k : List Val → AtomSep.SepProp)
    (hAmt : amount < 64)
    (hIdx : envGet env idxVar = .int .w64 idxVal) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (extendIdxOps idxVar ext amount).1 env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = (extendIdxOps idxVar ext amount).2.1 ∧
          envGet (pushed ++ env) (extendIdxOps idxVar ext amount).2.2 =
            .int .w64 (_root_.Arm64.extendVal .W64 idxVal ext amount)⌝ ∗
        k (pushed ++ env) := by
  let ext64 : BitVec 64 :=
    match ext with
    | .UXTB => (idxVal.truncate 8).zeroExtend 64
    | .UXTH => (idxVal.truncate 16).zeroExtend 64
    | .UXTW => (idxVal.truncate 32).zeroExtend 64
    | .UXTX => idxVal
    | .SXTB => (idxVal.truncate 8).signExtend 64
    | .SXTH => (idxVal.truncate 16).signExtend 64
    | .SXTW => (idxVal.truncate 32).signExtend 64
    | .SXTX => idxVal
  let extStep :=
    match ext with
    | .UXTB => ([Op.pure (.trunc .w64 .w8) [idxVar], Op.pure (.zext .w8 .w64) [0]], 2, 0)
    | .UXTH => ([Op.pure (.trunc .w64 .w16) [idxVar], Op.pure (.zext .w16 .w64) [0]], 2, 0)
    | .UXTW => ([Op.pure (.trunc .w64 .w32) [idxVar], Op.pure (.zext .w32 .w64) [0]], 2, 0)
    | .UXTX => ([], 0, idxVar)
    | .SXTB => ([Op.pure (.trunc .w64 .w8) [idxVar], Op.pure (.sext .w8 .w64) [0]], 2, 0)
    | .SXTH => ([Op.pure (.trunc .w64 .w16) [idxVar], Op.pure (.sext .w16 .w64) [0]], 2, 0)
    | .SXTW => ([Op.pure (.trunc .w64 .w32) [idxVar], Op.pure (.sext .w32 .w64) [0]], 2, 0)
    | .SXTX => ([], 0, idxVar)
  have hExtWp : ∀ (k' : List Val → AtomSep.SepProp),
      wpOps arm64V4Arch lm envCtx cfg ab onExit extStep.1 env k' ⊢
        ∃ₛ p1 : List Val,
          ⌜p1.length = extStep.2.1 ∧ envGet (p1 ++ env) extStep.2.2 = .int .w64 ext64⌝ ∗
          k' (p1 ++ env) := by
    intro k'
    cases ext <;>
      simp only [extStep, ext64, wpOps, wpOp, evalCorePureOp, envGetList, argAt,
        List.map_cons, List.map_nil, List.getD_cons_zero, hIdx, Val.asInt, ↓reduceDIte, envGet]
    · ipm enter as hK
      ipm goal exists [Val.int .w64 ((idxVal.truncate 8).zeroExtend 64), Val.int .w8 (idxVal.truncate 8)]
      ipm frame!
    · ipm enter as hK
      ipm goal exists [Val.int .w64 ((idxVal.truncate 16).zeroExtend 64), Val.int .w16 (idxVal.truncate 16)]
      ipm frame!
    · ipm enter as hK
      ipm goal exists [Val.int .w64 ((idxVal.truncate 32).zeroExtend 64), Val.int .w32 (idxVal.truncate 32)]
      ipm frame!
    · ipm enter as hK
      ipm goal exists []
      ipm frame!
    · ipm enter as hK
      ipm goal exists [Val.int .w64 ((idxVal.truncate 8).signExtend 64), Val.int .w8 (idxVal.truncate 8)]
      ipm frame!
    · ipm enter as hK
      ipm goal exists [Val.int .w64 ((idxVal.truncate 16).signExtend 64), Val.int .w16 (idxVal.truncate 16)]
      ipm frame!
    · ipm enter as hK
      ipm goal exists [Val.int .w64 ((idxVal.truncate 32).signExtend 64), Val.int .w32 (idxVal.truncate 32)]
      ipm frame!
    · ipm enter as hK
      ipm goal exists []
      ipm frame!
  dsimp only [extendIdxOps]
  by_cases hZero : amount = 0
  · subst hZero
    simp only [beq_self_eq_true, ↓reduceIte]
    have hValEq : _root_.Arm64.extendVal .W64 idxVal ext 0 = ext64 := by
      cases ext <;> simp [_root_.Arm64.extendVal, ext64]
    rw [hValEq]
    exact hExtWp k
  · have hBeq : (amount == 0) = false := beq_false_of_ne hZero
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    rw [arm64_wpOps_append]
    ipm enter as hWp
    ipm have [exists p1, [pure hP1, hShl]] consuming hWp by hExtWp _
    rcases hP1 with ⟨hLen1, hV1⟩
    have hV1Shift : envGet (Val.int .w64 (BitVec.ofNat 64 amount) :: (p1 ++ env)) (extStep.2.2 + 1) =
        .int .w64 ext64 := by
      simpa [envGet] using hV1
    have hShlEq : evalBinOp .shl .w64 ext64 (BitVec.ofNat 64 amount) = ext64 <<< amount := by
      simp only [evalBinOp, W.bits, BitVec.toNat_ofNat]
      have hMod1 : amount % 2 ^ 64 = amount := Nat.mod_eq_of_lt (by omega)
      have hMod2 : amount % 64 = amount := Nat.mod_eq_of_lt hAmt
      rw [hMod1, hMod2]
    have hValEq : _root_.Arm64.extendVal .W64 idxVal ext amount = ext64 <<< amount := by
      cases ext <;> rfl
    have hShlRed :
        wpOps arm64V4Arch lm envCtx cfg ab onExit
          [.pure (.const .w64 (BitVec.ofNat 64 amount)) [],
           .pure (.bin .shl .w64) [extStep.2.2 + 1, 0]] (p1 ++ env) k ⊢
        k (Val.int .w64 (ext64 <<< amount) :: Val.int .w64 (BitVec.ofNat 64 amount) :: (p1 ++ env)) := by
      simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
        evalCorePureOp, envGetList, argAt,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        hV1Shift, Val.asInt, ↓reduceDIte, hShlEq]
      exact AtomSep.Entails.rfl
    ipm have hK consuming hShl by hShlRed
    ipm goal exists ([Val.int .w64 (ext64 <<< amount), Val.int .w64 (BitVec.ofNat 64 amount)] ++ p1)
    have hEnvEq :
        ([Val.int .w64 (ext64 <<< amount), Val.int .w64 (BitVec.ofNat 64 amount)] ++ p1) ++ env =
        Val.int .w64 (ext64 <<< amount) :: Val.int .w64 (BitVec.ofNat 64 amount) :: (p1 ++ env) := by
      simp
    rw [hEnvEq, hValEq]
    ipm frame!

private theorem checkSpillDemotePrefix_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (st : Arm64StepState) (spVar : VarId) (imm : BitVec 64) (accessW : MemW)
    (ops : List Op) (res : AddrCheckRes) (env : List Val) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hSpVar : envGet env spVar = .int .w64 s.sp)
    (hChk : checkSpillDemotePrefix st spVar imm accessW ops = some res) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = res.pushed ∧
          envGet (pushed ++ env) res.eaVar = .int .w64 (s.sp + imm) ∧
          res.wbVar? = none ∧
          ((s.sp &&& 0xf#64) == 0#64) = true⌝ ∗
        wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps (pushed ++ env) k := by
  cases ops with
  | nil => simp [checkSpillDemotePrefix] at hChk
  | cons op0 rest =>
      cases op0 with
      | pure pop args =>
          cases pop with
          | allocaAddr slot slotOff =>
              cases args with
              | nil =>
                  simp only [checkSpillDemotePrefix] at hChk
                  split at hChk
                  · split at hChk
                    · rename_i _ hPref
                      simp only [Option.some.injEq] at hChk
                      subst hChk
                      rw [arm64OpsEq_iff] at hPref
                      let expectedTail : List Op :=
                        [ .pure (.const .w64 imm) [],
                          .pure (.bin .add .w64) [spVar + 2, 0],
                          .pure (.cmp .eq .w64) [2, 0],
                          .assert 0 ] ++ spAlignAssertOps (spVar + 4)
                      have hSplit : rest = expectedTail ++ rest.drop expectedTail.length := by
                        have hTake := List.take_append_drop expectedTail.length rest
                        rw [hPref] at hTake
                        exact hTake.symm
                      have hOpsEq :
                          Op.pure (.allocaAddr slot slotOff) [] :: rest =
                          ([Op.pure (.allocaAddr slot slotOff) [],
                            Op.pure (.const .w64 imm) [],
                            Op.pure (.bin .add .w64) [spVar + 2, 0],
                            Op.pure (.cmp .eq .w64) [2, 0],
                            Op.assert 0] ++ spAlignAssertOps (spVar + 4)) ++
                          rest.drop expectedTail.length := by
                        rw [hSplit]; rfl
                      have hSpGetD : env.getD spVar (Val.int .w64 0#64) = .int .w64 s.sp := hSpVar
                      rw [hOpsEq, arm64_wpOps_append, arm64_wpOps_append]
                      simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                        evalCorePureOp, envGetList, argAt, envGet,
                        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
                        hSpGetD, Val.asInt, ↓reduceDIte, evalBinOp, evalCmpPred, Val.asBool]
                      rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure]
                      ipm enter as [pure hEqAlloca, hSpAlWp]
                      have hSp4 : envGet
                          (Val.bool ((ab slot + BitVec.ofInt 64 slotOff) == (s.sp + imm)) ::
                           Val.int .w64 (s.sp + imm) ::
                           Val.int .w64 imm ::
                           Val.int .w64 (ab slot + BitVec.ofInt 64 slotOff) :: env) (spVar + 4) =
                          .int .w64 s.sp := by
                        simpa [envGet] using hSpVar
                      ipm have [exists pAl, [pure hPAl, hRestWp]] consuming hSpAlWp by
                        spAlignAssertOps_wp lm envCtx cfg ab onExit (spVar + 4) s.sp _ _ hSp4
                      rcases hPAl with ⟨hLenAl, hAl⟩
                      have hEqBv : ab slot + BitVec.ofInt 64 slotOff = s.sp + imm := beq_iff_eq.mp hEqAlloca
                      ipm goal exists (pAl ++ [
                        Val.bool ((ab slot + BitVec.ofInt 64 slotOff) == (s.sp + imm)),
                        Val.int .w64 (s.sp + imm),
                        Val.int .w64 imm,
                        Val.int .w64 (ab slot + BitVec.ofInt 64 slotOff)])
                      have hEnvEq :
                          (pAl ++ [Val.bool ((ab slot + BitVec.ofInt 64 slotOff) == (s.sp + imm)),
                            Val.int .w64 (s.sp + imm), Val.int .w64 imm,
                            Val.int .w64 (ab slot + BitVec.ofInt 64 slotOff)]) ++ env =
                          pAl ++ (Val.bool ((ab slot + BitVec.ofInt 64 slotOff) == (s.sp + imm)) ::
                            Val.int .w64 (s.sp + imm) :: Val.int .w64 imm ::
                            Val.int .w64 (ab slot + BitVec.ofInt 64 slotOff) :: env) := by
                        simp [List.append_assoc]
                      rw [hEnvEq]
                      ipm frame!
                      ipm goal pure
                      have hLe7 : pAl.length ≤ 7 := by omega
                      rw [List.getElem?_append_right hLe7, hLenAl]
                      refine ⟨rfl, ?_, beq_iff_eq.mp hAl⟩
                      simp only [show 7 - 4 = 3 by decide,
                        List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.getD_some, hEqBv]
                    · cases hChk
                  · cases hChk
              | cons _ _ => simp [checkSpillDemotePrefix] at hChk
          | _ => simp [checkSpillDemotePrefix] at hChk
      | _ => simp [checkSpillDemotePrefix] at hChk

private theorem checkAddrOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (st : Arm64StepState) (addr : AddrMode) (accessW : MemW)
    (ops : List Op) (res : AddrCheckRes) (env : List Val) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hChk : checkAddrOps st addr accessW ops = some res) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = res.pushed ∧
          envGet (pushed ++ env) res.eaVar =
            .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 ∧
          WbEnvMatch res.wbVar? (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 (pushed ++ env) ∧
          AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true⌝ ∗
        wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps (pushed ++ env) k := by
  have hMatchPrefix : ∀ (pref : List Op) (kp : Nat) (eaV : VarId) (wb? : Option VarId),
      matchOpsPrefix ops pref kp eaV wb? = some res →
      ops = pref ++ res.restOps ∧ res.pushed = kp ∧ res.eaVar = eaV ∧ res.wbVar? = wb? := by
    intro pref kp eaV wb? hM
    simp only [matchOpsPrefix] at hM
    split at hM
    · rename_i hEq
      rw [arm64OpsEq_iff] at hEq
      simp only [Option.some.injEq] at hM
      subst hM
      exact ⟨by
        have hTake := List.take_append_drop pref.length ops
        rw [hEq] at hTake
        exact hTake.symm, rfl, rfl, rfl⟩
    · cases hM
  have hAddOps : ∀ (env0 : List Val) (bV : VarId) (bVal imm : BitVec 64) (k0 : List Val → AtomSep.SepProp),
      envGet env0 bV = .int .w64 bVal →
      wpOps arm64V4Arch lm envCtx cfg ab onExit
        [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bV + 1, 0]] env0 k0 ⊢
      k0 (Val.int .w64 (bVal + imm) :: Val.int .w64 imm :: env0) := by
    intro env0 bV bVal imm k0 hB
    have hBGetD : env0.getD bV (Val.int .w64 0#64) = .int .w64 bVal := hB
    simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
      evalCorePureOp, envGetList, argAt, envGet,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      hBGetD, Val.asInt, ↓reduceDIte, evalBinOp]
    exact AtomSep.Entails.rfl
  cases addr with
  | Offset base imm | UnscaledOffset base imm =>
      simp only [checkAddrOps] at hChk
      cases hLk : lookupRegOps st.locMap base with
      | none => simp [hLk] at hChk
      | some bTuple =>
          rcases bTuple with ⟨bOps, kb, bVar⟩
          simp only [hLk] at hChk
          have hSpillCase : ∀ (hSp : base = .sp) (r0 : AddrCheckRes),
              checkSpillDemotePrefix st bVar imm accessW ops = some r0 →
              r0 = res →
              wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
                ∃ₛ pushed : List Val,
                  ⌜pushed.length = res.pushed ∧
                    envGet (pushed ++ env) res.eaVar = .int .w64 (s.sp + imm) ∧
                    WbEnvMatch res.wbVar? none (pushed ++ env) ∧
                    AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) .sp = true⌝ ∗
                  wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps (pushed ++ env) k := by
            intro hSp r0 hDem hEqR
            subst hSp; subst hEqR
            have hSpVar : envGet env bVar = .int .w64 s.sp := by
              simp only [lookupRegOps, arm64RegOrSpLoc?] at hLk
              cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .sp with
              | none => simp [hLu] at hLk
              | some v =>
                  simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hLk
                  rcases hLk with ⟨_, _, rfl⟩
                  exact (hMatch .sp v hLu).symm
            ipm enter as hWp
            ipm have [exists pushed, [pure hP, hRest]] consuming hWp by
              checkSpillDemotePrefix_wp lm envCtx cfg ab onExit st bVar imm accessW ops r0 env s k hSpVar hDem
            rcases hP with ⟨hLen, hEa, hWb, hAl⟩
            ipm goal exists pushed
            ipm frame!
            ipm goal pure
            refine ⟨hLen, hEa, ?_, ?_⟩
            · rw [hWb]; trivial
            · change ((s.sp &&& 15#64) == 0#64) = true; exact hAl
          split at hChk
          · rename_i r0 hSpillEq
            simp only [Option.some.injEq] at hChk
            cases base with
            | sp =>
                simpa [AtomSep.evalAddrModePure, AtomSep.checkAddrSPAlignedPure,
                  _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64] using
                  hSpillCase rfl r0 hSpillEq hChk
            | xzr | gpr _ => simp at hSpillEq
          · rename_i _
            have hBaseCase : ∀ (res' : AddrCheckRes),
                (ops = (bOps ++ (baseSpOps base bVar).1) ++ res'.restOps ∧
                  res'.pushed = kb + (baseSpOps base bVar).2.1 ∧
                  res'.eaVar = (baseSpOps base bVar).2.2 ∧ res'.wbVar? = none ∧ imm = 0#64) ∨
                (ops = ((bOps ++ (baseSpOps base bVar).1) ++
                    [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [(baseSpOps base bVar).2.2 + 1, 0]]) ++
                    res'.restOps ∧
                  res'.pushed = kb + (baseSpOps base bVar).2.1 + 2 ∧
                  res'.eaVar = 0 ∧ res'.wbVar? = none) →
                wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢
                  ∃ₛ pushed : List Val,
                    ⌜pushed.length = res'.pushed ∧
                      envGet (pushed ++ env) res'.eaVar =
                        .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm) ∧
                      WbEnvMatch res'.wbVar? none (pushed ++ env) ∧
                      AtomSep.checkRegSPAlignedPure (AtomSep.MachineRegs.ofState s) base = true⌝ ∗
                    wpOps arm64V4Arch lm envCtx cfg ab onExit res'.restOps (pushed ++ env) k := by
              intro res' hCases
              rcases hCases with ⟨hOps, hPush, hEaV, hWb, hImm0⟩ | ⟨hOps, hPush, hEaV, hWb⟩
              · rw [hOps, arm64_wpOps_append, arm64_wpOps_append]
                ipm enter as hWp
                ipm have [exists pb, [pure hPb, hSpWp]] consuming hWp by
                  lookupRegOps_wp lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s _ hMatch hLk
                rcases hPb with ⟨hLenB, hValB⟩
                ipm have [exists ps, [pure hPs, hRestWp]] consuming hSpWp by
                  baseSpOps_wp lm envCtx cfg ab onExit base bVar (pb ++ env) s _ hValB
                rcases hPs with ⟨hLenS, hValS, hAl⟩
                ipm goal exists (ps ++ pb)
                rw [List.append_assoc]
                ipm frame!
                ipm goal pure
                refine ⟨?_, ?_, by simp [hWb, WbEnvMatch], hAl⟩
                · simp only [hPush, hLenS, hLenB]
                  change (baseSpOps base bVar).2.1 + kb = kb + (baseSpOps base bVar).2.1
                  omega
                · rw [hEaV, hImm0, BitVec.add_zero]
                  simpa [envGet, AtomSep.MachineRegs.readReg64_ofState] using hValS
              · rw [hOps, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
                ipm enter as hWp
                ipm have [exists pb, [pure hPb, hSpWp]] consuming hWp by
                  lookupRegOps_wp lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s _ hMatch hLk
                rcases hPb with ⟨hLenB, hValB⟩
                ipm have [exists ps, [pure hPs, hAddWp]] consuming hSpWp by
                  baseSpOps_wp lm envCtx cfg ab onExit base bVar (pb ++ env) s _ hValB
                rcases hPs with ⟨hLenS, hValS, hAl⟩
                ipm have hRestWp consuming hAddWp by
                  hAddOps (ps ++ (pb ++ env)) (baseSpOps base bVar).2.2
                    ((AtomSep.MachineRegs.ofState s).readReg64 base) imm _ hValS
                ipm goal exists ([Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm),
                  Val.int .w64 imm] ++ ps ++ pb)
                have hEnvEq :
                    ([Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm),
                      Val.int .w64 imm] ++ ps ++ pb) ++ env =
                    Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm) ::
                    Val.int .w64 imm :: (ps ++ (pb ++ env)) := by
                  simp [List.append_assoc]
                rw [hEnvEq]
                ipm frame!
                ipm goal pure
                refine ⟨?_, ?_, by simp [hWb, WbEnvMatch], hAl⟩
                · simp only [hPush, hLenS, hLenB]
                  change (baseSpOps base bVar).2.1 + kb + 1 + 1 = kb + (baseSpOps base bVar).2.1 + 2
                  omega
                · rw [hEaV]; rfl
            split at hChk
            · rename_i hImmZ
              have hImm0 : imm = 0#64 := beq_iff_eq.mp hImmZ
              split at hChk
              · rename_i r0 hM
                simp only [Option.some.injEq] at hChk
                subst hChk
                rcases hMatchPrefix _ _ _ _ hM with ⟨hO, hP, hE, hW⟩
                simpa [AtomSep.evalAddrModePure, AtomSep.checkAddrSPAlignedPure,
                  _root_.Arm64.AddrMode.baseReg] using
                  hBaseCase r0 (Or.inl ⟨hO, hP, hE, hW, hImm0⟩)
              · rcases hMatchPrefix _ _ _ _ hChk with ⟨hO, hP, hE, hW⟩
                simpa [AtomSep.evalAddrModePure, AtomSep.checkAddrSPAlignedPure,
                  _root_.Arm64.AddrMode.baseReg] using
                  hBaseCase res (Or.inr ⟨hO, hP, hE, hW⟩)
            · rcases hMatchPrefix _ _ _ _ hChk with ⟨hO, hP, hE, hW⟩
              simpa [AtomSep.evalAddrModePure, AtomSep.checkAddrSPAlignedPure,
                _root_.Arm64.AddrMode.baseReg] using
                hBaseCase res (Or.inr ⟨hO, hP, hE, hW⟩)
  | PreIndex base imm =>
      simp only [checkAddrOps] at hChk
      cases hLk : lookupRegOps st.locMap base with
      | none => simp [hLk] at hChk
      | some bTuple =>
          rcases bTuple with ⟨bOps, kb, bVar⟩
          simp only [hLk] at hChk
          rcases hMatchPrefix _ _ _ _ hChk with ⟨hOps, hPush, hEaV, hWb⟩
          rw [hOps, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
          ipm enter as hWp
          ipm have [exists pb, [pure hPb, hSpWp]] consuming hWp by
            lookupRegOps_wp lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s _ hMatch hLk
          rcases hPb with ⟨hLenB, hValB⟩
          ipm have [exists ps, [pure hPs, hAddWp]] consuming hSpWp by
            baseSpOps_wp lm envCtx cfg ab onExit base bVar (pb ++ env) s _ hValB
          rcases hPs with ⟨hLenS, hValS, hAl⟩
          ipm have hRestWp consuming hAddWp by
            hAddOps (ps ++ (pb ++ env)) (baseSpOps base bVar).2.2
              ((AtomSep.MachineRegs.ofState s).readReg64 base) imm _ hValS
          ipm goal exists ([Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm),
            Val.int .w64 imm] ++ ps ++ pb)
          have hEnvEq :
              ([Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm),
                Val.int .w64 imm] ++ ps ++ pb) ++ env =
              Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm) ::
              Val.int .w64 imm :: (ps ++ (pb ++ env)) := by
            simp [List.append_assoc]
          rw [hEnvEq]
          ipm frame!
          ipm goal pure
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [hPush, hLenS, hLenB]
            change (baseSpOps base bVar).2.1 + kb + 1 + 1 = kb + (baseSpOps base bVar).2.1 + 2
            omega
          · rw [hEaV]; rfl
          · rw [hWb]; rfl
          · exact hAl
  | PostIndex base imm =>
      simp only [checkAddrOps] at hChk
      cases hLk : lookupRegOps st.locMap base with
      | none => simp [hLk] at hChk
      | some bTuple =>
          rcases bTuple with ⟨bOps, kb, bVar⟩
          simp only [hLk] at hChk
          rcases hMatchPrefix _ _ _ _ hChk with ⟨hOps, hPush, hEaV, hWb⟩
          rw [hOps, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
          ipm enter as hWp
          ipm have [exists pb, [pure hPb, hSpWp]] consuming hWp by
            lookupRegOps_wp lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s _ hMatch hLk
          rcases hPb with ⟨hLenB, hValB⟩
          ipm have [exists ps, [pure hPs, hAddWp]] consuming hSpWp by
            baseSpOps_wp lm envCtx cfg ab onExit base bVar (pb ++ env) s _ hValB
          rcases hPs with ⟨hLenS, hValS, hAl⟩
          ipm have hRestWp consuming hAddWp by
            hAddOps (ps ++ (pb ++ env)) (baseSpOps base bVar).2.2
              ((AtomSep.MachineRegs.ofState s).readReg64 base) imm _ hValS
          ipm goal exists ([Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm),
            Val.int .w64 imm] ++ ps ++ pb)
          have hEnvEq :
              ([Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm),
                Val.int .w64 imm] ++ ps ++ pb) ++ env =
              Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base + imm) ::
              Val.int .w64 imm :: (ps ++ (pb ++ env)) := by
            simp [List.append_assoc]
          rw [hEnvEq]
          ipm frame!
          ipm goal pure
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [hPush, hLenS, hLenB]
            change (baseSpOps base bVar).2.1 + kb + 1 + 1 = kb + (baseSpOps base bVar).2.1 + 2
            omega
          · rw [hEaV]
            simp only [List.getElem?_cons_succ]
            simpa [envGet, _root_.Arm64.evalAddrMode,
              AtomSep.MachineRegs.readReg64_ofState] using hValS
          · rw [hWb]; rfl
          · exact hAl
  | RegOffset base index ext amount =>
      simp only [checkAddrOps] at hChk
      by_cases hAmt : amount < 64
      · simp only [decide_eq_true hAmt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
        cases hLkB : lookupRegOps st.locMap base with
        | none => simp [hLkB] at hChk
        | some bTuple =>
            rcases bTuple with ⟨bOps, kb, bVar⟩
            cases hLkI : lookupRegOps st.locMap index with
            | none => simp [hLkB, hLkI] at hChk
            | some iTuple =>
                rcases iTuple with ⟨iOps, ki, iVar0⟩
                simp only [hLkB, hLkI] at hChk
                rcases hMatchPrefix _ _ _ _ hChk with ⟨hOps, hPush, hEaV, hWb⟩
                let spT := baseSpOps base bVar
                let iVar := if ki == 0 then iVar0 + kb + spT.2.1 else iVar0
                let eT := extendIdxOps iVar ext amount
                have hOpsSplit : ops =
                    bOps ++ spT.1 ++ iOps ++ eT.1 ++
                    [.pure (.bin .add .w64) [spT.2.2 + ki + eT.2.1, eT.2.2]] ++ res.restOps := by
                  simpa [spT, iVar, eT, List.append_assoc] using hOps
                rw [hOpsSplit, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append,
                  arm64_wpOps_append, arm64_wpOps_append]
                ipm enter as hWp
                ipm have [exists pb, [pure hPb, hSpWp]] consuming hWp by
                  lookupRegOps_wp lm envCtx cfg ab onExit st.locMap base bOps kb bVar env s _ hMatch hLkB
                rcases hPb with ⟨hLenB, hValB⟩
                ipm have [exists ps, [pure hPs, hIdxWp]] consuming hSpWp by
                  baseSpOps_wp lm envCtx cfg ab onExit base bVar (pb ++ env) s _ hValB
                rcases hPs with ⟨hLenS, hValS, hAl⟩
                have hLkIShift : lookupRegOps (LocMap.shift st.locMap (kb + spT.2.1)) index =
                    some (iOps, ki, iVar) := by
                  cases index with
                  | xzr =>
                      simp only [lookupRegOps, Option.some.injEq, Prod.mk.injEq] at hLkI ⊢
                      rcases hLkI with ⟨rfl, rfl, rfl⟩
                      simp [iVar]
                  | sp | gpr _ =>
                      simp only [lookupRegOps] at hLkI ⊢
                      cases hLocI : arm64RegOrSpLoc? _ with
                      | none => simp [hLocI] at hLkI
                      | some locI =>
                          simp only [hLocI] at hLkI ⊢
                          cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap locI with
                          | none => simp [hLu] at hLkI
                          | some vI =>
                              simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hLkI
                              rcases hLkI with ⟨rfl, rfl, rfl⟩
                              rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq, hLu]
                              simp [iVar, Nat.add_assoc]
                have hMatchBS : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
                    Arm64Loc.readLoc (LocMap.shift st.locMap (kb + spT.2.1)) ((ps ++ pb) ++ env) s := by
                  have hLenBS : (ps ++ pb).length = kb + spT.2.1 := by
                    rw [List.length_append, hLenS, hLenB, Nat.add_comm]
                  rw [← hLenBS]
                  exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
                have hEnvBS : ps ++ (pb ++ env) = (ps ++ pb) ++ env := (List.append_assoc _ _ _).symm
                rw [hEnvBS]
                ipm have [exists pi, [pure hPi, hExtWp]] consuming hIdxWp by
                  lookupRegOps_wp lm envCtx cfg ab onExit (LocMap.shift st.locMap (kb + spT.2.1))
                    index iOps ki iVar ((ps ++ pb) ++ env) s _ hMatchBS hLkIShift
                rcases hPi with ⟨hLenI, hValI⟩
                ipm have [exists pe, [pure hPe, hAddWp]] consuming hExtWp by
                  extendIdxOps_wp lm envCtx cfg ab onExit iVar ext amount
                    ((AtomSep.MachineRegs.ofState s).readReg64 index)
                    (pi ++ ((ps ++ pb) ++ env)) _ hAmt hValI
                rcases hPe with ⟨hLenE, hValE⟩
                have hBaseInE : envGet (pe ++ (pi ++ ((ps ++ pb) ++ env))) (spT.2.2 + ki + eT.2.1) =
                    .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base) := by
                  have hLeI : pi.length ≤ spT.2.2 + ki := hLenI ▸ Nat.le_add_left ki spT.2.2
                  have hLeE : pe.length ≤ spT.2.2 + ki + eT.2.1 :=
                    hLenE ▸ Nat.le_add_left eT.2.1 (spT.2.2 + ki)
                  have h1 : envGet (pi ++ ((ps ++ pb) ++ env)) (spT.2.2 + ki) =
                      .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base) := by
                    simp only [envGet, List.getD_eq_getElem?_getD]
                    rw [List.getElem?_append_right hLeI, hLenI, Nat.add_sub_cancel, ← hEnvBS]
                    exact hValS
                  simp only [envGet, List.getD_eq_getElem?_getD]
                  rw [List.getElem?_append_right hLeE, hLenE, Nat.add_sub_cancel]
                  exact h1
                have hFinalAdd :
                    wpOps arm64V4Arch lm envCtx cfg ab onExit
                      [.pure (.bin .add .w64) [spT.2.2 + ki + eT.2.1, eT.2.2]]
                      (pe ++ (pi ++ ((ps ++ pb) ++ env)))
                      (fun env' => wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps env' k) ⊢
                    wpOps arm64V4Arch lm envCtx cfg ab onExit res.restOps
                      (Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base +
                        _root_.Arm64.extendVal .W64 ((AtomSep.MachineRegs.ofState s).readReg64 index) ext amount) ::
                        (pe ++ (pi ++ ((ps ++ pb) ++ env)))) k := by
                  have hBaseGetD : (pe ++ (pi ++ ((ps ++ pb) ++ env))).getD (spT.2.2 + ki + eT.2.1)
                      (Val.int .w64 0#64) = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base) := hBaseInE
                  have hValGetD : (pe ++ (pi ++ ((ps ++ pb) ++ env))).getD eT.2.2
                      (Val.int .w64 0#64) = .int .w64 (_root_.Arm64.extendVal .W64
                        ((AtomSep.MachineRegs.ofState s).readReg64 index) ext amount) := hValE
                  simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                    evalCorePureOp, envGetList, argAt, envGet,
                    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
                    hBaseGetD, hValGetD, Val.asInt, ↓reduceDIte, evalBinOp]
                  exact AtomSep.Entails.rfl
                ipm have hRestWp consuming hAddWp by hFinalAdd
                ipm goal exists ([Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base +
                  _root_.Arm64.extendVal .W64 ((AtomSep.MachineRegs.ofState s).readReg64 index) ext amount)] ++
                  pe ++ pi ++ ps ++ pb)
                have hEnvEq :
                    ([Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base +
                      _root_.Arm64.extendVal .W64 ((AtomSep.MachineRegs.ofState s).readReg64 index) ext amount)] ++
                      pe ++ pi ++ ps ++ pb) ++ env =
                    Val.int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 base +
                      _root_.Arm64.extendVal .W64 ((AtomSep.MachineRegs.ofState s).readReg64 index) ext amount) ::
                    (pe ++ (pi ++ ((ps ++ pb) ++ env))) := by
                  simp [List.append_assoc]
                rw [hEnvEq]
                ipm frame!
                ipm goal pure
                refine ⟨?_, ?_, ?_, ?_⟩
                · simp only [hPush, hLenE, hLenI, hLenS, hLenB, spT, iVar]
                  change (extendIdxOps (if (ki == 0) = true then iVar0 + kb + (baseSpOps base bVar).2.1 else iVar0) ext amount).2.1 +
                    (ki + ((baseSpOps base bVar).2.1 + kb)) + 1 =
                    kb + (baseSpOps base bVar).2.1 + ki +
                    (extendIdxOps (if (ki == 0) = true then iVar0 + kb + (baseSpOps base bVar).2.1 else iVar0) ext amount).2.1 + 1
                  omega
                · rw [hEaV]; rfl
                · rw [hWb]; simp [WbEnvMatch, _root_.Arm64.evalAddrMode]
                · exact hAl
      · simp [hAmt] at hChk

private theorem arm64_emitLeak_memRead8_weaken (lm : LeakModel) (ea : BitVec 64) :
    arm64V4Arch.emitLeak lm (.memRead ea .w64) ⊢
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) := by
  cases lm with
  | erased => simp only [arm64V4Arch_emitLeak_erased]; exact AtomSep.Entails.rfl
  | traced =>
      simp only [arm64V4Arch_emitLeak_traced_memRead, MemW.bytes]
      exact AtomSep.sepConj_elim_left _ _

private theorem arm64_emitLeak_memWrite8_weaken (lm : LeakModel) (ea : BitVec 64) :
    arm64V4Arch.emitLeak lm (.memWrite ea .w64) ⊢
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) := by
  cases lm with
  | erased => simp only [arm64V4Arch_emitLeak_erased]; exact AtomSep.Entails.rfl
  | traced =>
      simp only [arm64V4Arch_emitLeak_traced_memWrite, MemW.bytes]
      exact AtomSep.sepConj_elim_left _ _

private theorem arm64_memCred8_pair (lm : LeakModel) :
    ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
     (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8)) ⊢
    (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) := by
  cases lm with
  | erased => exact AtomSep.sepConj_elim_left _ _
  | traced =>
      have h16 : AtomSep.memCredits 16 = (AtomSep.memCredits 8 ∗ AtomSep.memCredits 8) :=
        AtomSep.memCredits_add 8 8
      rw [h16]; exact AtomSep.Entails.rfl

private theorem arm64_wpAtEffAt_load_uninit_elim {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {n : Nat} {P Q : AtomSep.SepProp}
    {K : List (BitVec 8) → AtomSep.SepProp}
    (hInit :
      (P ∗
        ∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = n⌝ ∗ AtomSep.ptsTo ea dq bs ∗
          (AtomSep.ptsTo ea dq bs -∗ K bs)) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (P ∗
      ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = n⌝ ∗ AtomSep.ptsTo ea dq bs ∗
          (AtomSep.ptsTo ea dq bs -∗ K bs))
       ∨ₛ
       (AtomSep.ptsToUninit ea n ∗
          ∀ₛ bs : List (BitVec 8),
            ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K bs))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.sepOr_elim hInit ?_
  refine AtomSep.Entails.trans (by sep_perm :
    (P ∗ (AtomSep.ptsToUninit ea n ∗
      ∀ₛ bs : List (BitVec 8),
        ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K bs)) ⊢
    (AtomSep.ptsToUninit ea n ∗
      (P ∗ ∀ₛ bs : List (BitVec 8),
        ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K bs))) ?_
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq]
  refine AtomSep.Effects.WpAtEff.materialize_uninit ea n fun bs hLen => ?_
  have hSpec :
      (∀ₛ bs' : List (BitVec 8),
        ⌜bs'.length = n⌝ -∗ AtomSep.ptsTo ea .full bs' -∗ K bs') ⊢
      (AtomSep.ptsTo ea .full bs -∗ K bs) := by
    refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs) ?_
    refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_right hLen (AtomSep.Entails.refl _)) ?_
    exact AtomSep.sepImp_mp _ _
  refine AtomSep.Entails.trans ?_ hInit
  refine AtomSep.Entails.trans (by sep_perm :
    (AtomSep.ptsTo ea .full bs ∗
      (P ∗ ∀ₛ bs' : List (BitVec 8),
        ⌜bs'.length = n⌝ -∗ AtomSep.ptsTo ea .full bs' -∗ K bs')) ⊢
    (P ∗ (AtomSep.ptsTo ea .full bs ∗
      ∀ₛ bs' : List (BitVec 8),
        ⌜bs'.length = n⌝ -∗ AtomSep.ptsTo ea .full bs' -∗ K bs'))) ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ AtomSep.Dfrac.full)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
  refine AtomSep.pure_sepConj_intro_left hLen ?_
  exact AtomSep.sepConj_mono_right _ hSpec

private theorem arm64_wpAtEffAt_load_branch_elim {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {n : Nat} {A B C D Emit Q : AtomSep.SepProp}
    {K : List (BitVec 8) → AtomSep.SepProp}
    (hInit :
      (A ∗ B ∗ C ∗ D ∗ (Emit ∗
        ∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = n⌝ ∗ AtomSep.ptsTo ea dq bs ∗
          (AtomSep.ptsTo ea dq bs -∗ K bs))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (A ∗ B ∗ C ∗ D ∗ (Emit ∗
      ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = n⌝ ∗ AtomSep.ptsTo ea dq bs ∗
          (AtomSep.ptsTo ea dq bs -∗ K bs))
       ∨ₛ
       (AtomSep.ptsToUninit ea n ∗
          ∀ₛ bs : List (BitVec 8),
            ⌜bs.length = n⌝ -∗ AtomSep.ptsTo ea .full bs -∗ K bs)))) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  refine AtomSep.Entails.trans (by sep_perm :
    (A ∗ B ∗ C ∗ D ∗ (Emit ∗ _)) ⊢ ((A ∗ B ∗ C ∗ D ∗ Emit) ∗ _)) ?_
  refine arm64_wpAtEffAt_load_uninit_elim ?_
  refine AtomSep.Entails.trans (by sep_perm :
    ((A ∗ B ∗ C ∗ D ∗ Emit) ∗ _) ⊢ (A ∗ B ∗ C ∗ D ∗ (Emit ∗ _))) hInit

private theorem disjoint_ea_add_n (ea : BitVec 64) (n : Nat) (hn : n ≤ 16) :
    ∀ a : BitVec 64, (a - ea).toNat < n → ¬ (a - (ea + BitVec.ofNat 64 n)).toNat < n := by
  intro a h1 h2
  have hSub : a - (ea + BitVec.ofNat 64 n) = (a - ea) - BitVec.ofNat 64 n := by bv_omega
  rw [hSub] at h2
  bv_omega

private theorem arm64_wpAtEffAt_ptsTo_pair_load_or_extract {useTpidr : Bool}
    (n : Nat) (hn : n ≤ 16)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea ea2 : BitVec 64} {dq1 : AtomSep.Dfrac} {bs1 : List (BitVec 8)}
    {R2 : AtomSep.SepProp} [AtomSep.SepEffFrag R2]
    {K : List (BitVec 8) → AtomSep.SepProp} {Qpost : AtomSep.SepProp}
    (hlen1 : bs1.length = n) (hEa2 : ea2 = ea + BitVec.ofNat 64 n := by rfl) :
    (AtomSep.ptsTo ea dq1 bs1 ∗
      (AtomSep.ptsTo ea dq1 bs1 -∗
        (R2 ∗
          ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
              (AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2))
           ∨ₛ
           (AtomSep.ptsToUninit ea2 n ∗
              ∀ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2 -∗ K bs2)))) ∗
      ((AtomSep.ptsTo ea dq1 bs1 ∗ R2 ∗
        ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
          (AtomSep.ptsTo ea dq1 bs1 -∗ AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2)) -∗
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost)) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost := by
  subst hEa2
  have hle1 : bs1.length ≤ 2 ^ 64 := by omega
  have hle2 : n ≤ 2 ^ 64 := by omega
  have hdisj : ∀ a : BitVec 64, (a - ea).toNat < bs1.length →
      ¬ (a - (ea + BitVec.ofNat 64 n)).toNat < n := by
    simpa [hlen1] using disjoint_ea_add_n ea n hn
  let Init2 : AtomSep.SepProp :=
    ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
      ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2 ∗
      (AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2 -∗ K bs2)
  let Uninit2 : AtomSep.SepProp :=
    AtomSep.ptsToUninit (ea + BitVec.ofNat 64 n) n ∗
      ∀ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2 -∗ K bs2
  let Cont : AtomSep.SepProp :=
    (AtomSep.ptsTo ea dq1 bs1 ∗ R2 ∗
      ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2 ∗
        (AtomSep.ptsTo ea dq1 bs1 -∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2 -∗ K bs2)) -∗
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost
  change (AtomSep.ptsTo ea dq1 bs1 ∗
    (AtomSep.ptsTo ea dq1 bs1 -∗ (R2 ∗ (Init2 ∨ₛ Uninit2))) ∗ Cont) ⊢ _
  rw [AtomSep.sepOr_sepConj_right]
  refine AtomSep.Entails.trans (by sep_perm :
    (AtomSep.ptsTo ea dq1 bs1 ∗
      (AtomSep.ptsTo ea dq1 bs1 -∗ ((R2 ∗ Init2) ∨ₛ (R2 ∗ Uninit2))) ∗ Cont) ⊢
    ((AtomSep.ptsTo ea dq1 bs1 ∗
      (AtomSep.ptsTo ea dq1 bs1 -∗ ((R2 ∗ Init2) ∨ₛ (R2 ∗ Uninit2)))) ∗ Cont)) ?_
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_left _ AtomSep.ptsTo_wand_sepOr) ?_
  rw [AtomSep.sepOr_sepConj_left]
  refine AtomSep.sepOr_elim ?_ ?_
  · refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_left _
        (AtomSep.ptsTo_disjoint_wand_extract_exists
          (R2 := R2)
          (Q := fun dq2 bs2 => AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2 -∗ K bs2)
          hle1 hle2 hdisj)) ?_
    exact AtomSep.sepImp_mp_symm _ _
  · refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono_left _
        (AtomSep.ptsTo_disjoint_wand_extract_uninit
          (R2 := R2) hle1 hle2 hdisj)) ?_
    refine AtomSep.Entails.trans (by sep_perm :
      ((AtomSep.ptsTo ea dq1 bs1 ∗ R2 ∗ AtomSep.ptsToUninit (ea + BitVec.ofNat 64 n) n ∗
        (AtomSep.ptsTo ea dq1 bs1 -∗
          ∀ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2 -∗ K bs2)) ∗ Cont) ⊢
      (AtomSep.ptsToUninit (ea + BitVec.ofNat 64 n) n ∗
        ((AtomSep.ptsTo ea dq1 bs1 ∗ R2 ∗
          (AtomSep.ptsTo ea dq1 bs1 -∗
            ∀ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2 -∗ K bs2)) ∗ Cont))) ?_
    unfold L0Machine.wpAtEffAt
    rw [arm64L0MachineOpt_wpAtEff_eq]
    refine AtomSep.Effects.WpAtEff.materialize_uninit (ea + BitVec.ofNat 64 n) n fun bs2 hLen2 => ?_
    have hSpec :
        (AtomSep.ptsTo ea dq1 bs1 -∗
          ∀ₛ bs2' : List (BitVec 8),
            ⌜bs2'.length = n⌝ -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2' -∗ K bs2') ⊢
        (AtomSep.ptsTo ea dq1 bs1 -∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2 -∗ K bs2) := by
      refine AtomSep.sepImp_mono AtomSep.Entails.rfl ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ bs2) ?_
      refine AtomSep.Entails.trans
        (AtomSep.pure_sepConj_intro_right hLen2 (AtomSep.Entails.refl _)) ?_
      exact AtomSep.sepImp_mp _ _
    refine AtomSep.Entails.trans (by sep_perm :
      (AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2 ∗
        ((AtomSep.ptsTo ea dq1 bs1 ∗ R2 ∗
          (AtomSep.ptsTo ea dq1 bs1 -∗
            ∀ₛ bs2' : List (BitVec 8),
              ⌜bs2'.length = n⌝ -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2' -∗ K bs2')) ∗ Cont)) ⊢
      ((AtomSep.ptsTo ea dq1 bs1 ∗ R2 ∗
        (AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2 ∗
          (AtomSep.ptsTo ea dq1 bs1 -∗
            ∀ₛ bs2' : List (BitVec 8),
              ⌜bs2'.length = n⌝ -∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2' -∗ K bs2'))) ∗ Cont)) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ ?_) (AtomSep.sepImp_mp_symm _ _)
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ AtomSep.Dfrac.full)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs2)
    refine AtomSep.pure_sepConj_intro_left hLen2 ?_
    exact AtomSep.sepConj_mono_right _ hSpec

private theorem sepEffFrag_lm_memCredits (lm : LeakModel) (n : Nat) :
    AtomSep.SepEffFrag (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n) := by
  cases lm <;> dsimp only <;> infer_instance

private theorem arm64_wpAtEffAt_ptsTo_pair_load_or_extract_lm {useTpidr : Bool}
    (lm : LeakModel) (n : Nat) (hn : n ≤ 16)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea ea2 : BitVec 64} {dq1 : AtomSep.Dfrac} {bs1 : List (BitVec 8)}
    {K : List (BitVec 8) → AtomSep.SepProp} {Qpost : AtomSep.SepProp}
    (hlen1 : bs1.length = n) (hEa2 : ea2 = ea + BitVec.ofNat 64 n := by rfl) :
    (AtomSep.ptsTo ea dq1 bs1 ∗
      (AtomSep.ptsTo ea dq1 bs1 -∗
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n) ∗
          ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
              (AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2))
           ∨ₛ
           (AtomSep.ptsToUninit ea2 n ∗
              ∀ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = n⌝ -∗ AtomSep.ptsTo ea2 .full bs2 -∗ K bs2)))) ∗
      ((AtomSep.ptsTo ea dq1 bs1 ∗
        (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n) ∗
        ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo ea2 dq2 bs2 ∗
          (AtomSep.ptsTo ea dq1 bs1 -∗ AtomSep.ptsTo ea2 dq2 bs2 -∗ K bs2)) -∗
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost)) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost :=
  @arm64_wpAtEffAt_ptsTo_pair_load_or_extract useTpidr n hn onExit pc nextPc ea ea2 dq1 bs1
    (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n)
    (sepEffFrag_lm_memCredits lm n) K Qpost hlen1 hEa2

private theorem arm64_ptsTo_pair_wand_extract
    (lm : LeakModel) {ea : BitVec 64} {dq1 : AtomSep.Dfrac} {bs1 : List (BitVec 8)}
    {Q : AtomSep.Dfrac → List (BitVec 8) → AtomSep.SepProp}
    (hlen1 : bs1.length = 8) :
    (AtomSep.ptsTo ea dq1 bs1 ∗
      (AtomSep.ptsTo ea dq1 bs1 -∗
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
          ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = 8⌝ ∗ AtomSep.ptsTo (ea + 8#64) dq2 bs2 ∗ Q dq2 bs2))) ⊢
    (AtomSep.ptsTo ea dq1 bs1 ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = 8⌝ ∗ AtomSep.ptsTo (ea + 8#64) dq2 bs2 ∗
        (AtomSep.ptsTo ea dq1 bs1 -∗ Q dq2 bs2)) := by
  have hle1 : bs1.length ≤ 2 ^ 64 := by omega
  have hle2 : (8 : Nat) ≤ 2 ^ 64 := by decide
  have hdisj : ∀ a : BitVec 64, (a - ea).toNat < bs1.length → ¬ (a - (ea + 8#64)).toNat < 8 := by
    simpa [hlen1] using disjoint_ea_add8 ea
  cases lm with
  | erased =>
      exact AtomSep.ptsTo_disjoint_wand_extract_exists
        (R2 := AtomSep.emp) (Q := Q) hle1 hle2 hdisj
  | traced =>
      exact AtomSep.ptsTo_disjoint_wand_extract_exists
        (R2 := AtomSep.memCredits 8) (Q := Q) hle1 hle2 hdisj

private theorem wpWritable_eq_ptsToWritable (addr : BitVec 64) (n : Nat) :
    wpWritable arm64V4Arch.logic addr n = AtomSep.ptsToWritable addr n := rfl

private theorem arm64_wpAtEffAt_ptsToWritable_extract
    {useTpidr : Bool} (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {newBs1 : List (BitVec 8)}
    {Q Qpost : AtomSep.SepProp}
    (hlen1 : newBs1.length = 8) :
    (wpWritable arm64V4Arch.logic ea 8 ∗
      (AtomSep.ptsTo ea .full newBs1 -∗
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
          |==> (wpWritable arm64V4Arch.logic (ea + 8#64) 8 ∗ Q))) ∗
      ((wpWritable arm64V4Arch.logic ea 8 ∗
        (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
        wpWritable arm64V4Arch.logic (ea + 8#64) 8 ∗
        (AtomSep.ptsTo ea .full newBs1 -∗ |==> Q)) -∗
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost)) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost := by
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq, wpWritable_eq_ptsToWritable, wpWritable_eq_ptsToWritable]
  have hle : (8 : Nat) ≤ 2 ^ 64 := by decide
  cases lm with
  | erased =>
      exact AtomSep.Effects.wpAtEff_ptsToWritable_disjoint_wand_extract_bupd
        (R2 := AtomSep.emp) (Q := Q) hlen1 hle hle (disjoint_ea_add8 ea)
  | traced =>
      exact AtomSep.Effects.wpAtEff_ptsToWritable_disjoint_wand_extract_bupd
        (R2 := AtomSep.memCredits 8) (Q := Q) hlen1 hle hle (disjoint_ea_add8 ea)

/-- Shared 64-bit `LDP` tail simulation: given an already-evaluated addressing prefix (`env1`,
    `eaVar`, `wbVar?`) whose `ea` and optional writeback match `addr`, discharges the 4-op pair-load
    tail `[.load .w64 eaVar, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [eaVar + 2, 0], .load .w64 0]`
    in both `.erased` and `.traced` modes with independent `dq1, dq2 : Dfrac`. -/
private theorem ldp64_tail_wp
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (envCtx : Arm64EnvCtx) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (rt1 rt2 : Reg) (addr : AddrMode)
    (st : Arm64StepState) (lm1 lm2 lm3 : LocMap Arm64Loc) (spOff1 : Int)
    (eaVar : VarId) (wbVar? : Option VarId) (pushed : Nat)
    (env env1 : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hEnv1Shift : ∃ p0 : List Val, p0.length = pushed ∧ env1 = p0 ++ env)
    (hEaVar : envGet env1 eaVar = .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1)
    (hWbMatch : WbEnvMatch wbVar? (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1)
    (hSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hWbUpd : checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (pushed + 4))
        (wbVar?.map (· + 4)) = some (lm1, spOff1))
    (hRt1Upd : checkGprWriteUpdate cc st rt1 lm1 3 = some lm2)
    (hRt2Upd : checkGprWriteUpdate cc st rt2 lm2 0 = some lm3) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        [.load .w64 eaVar,
         .pure (.const .w64 8#64) [],
         .pure (.bin .add .w64) [eaVar + 2, 0],
         .load .w64 0] env1 k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm3 st.savedMap st.retState env' tr' s' ∗
        k env') := by
  let ea := (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers]
  have hTailHead :
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        [.load .w64 eaVar,
         .pure (.const .w64 8#64) [],
         .pure (.bin .add .w64) [eaVar + 2, 0],
         .load .w64 0] env1 k =
      (arm64V4Arch.emitLeak lm (.memRead ea .w64) ∗
        ((∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 8⌝ ∗ AtomSep.ptsTo ea dq1 bs1 ∗
            (AtomSep.ptsTo ea dq1 bs1 -∗
              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                [.pure (.const .w64 8#64) [], .pure (.bin .add .w64) [eaVar + 2, 0], .load .w64 0]
                (Val.decodeLE .w64 bs1 :: env1) k))
         ∨ₛ
         (AtomSep.ptsToUninit ea 8 ∗
            ∀ₛ bs1 : List (BitVec 8),
              ⌜bs1.length = 8⌝ -∗ AtomSep.ptsTo ea .full bs1 -∗
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                  [.pure (.const .w64 8#64) [], .pure (.bin .add .w64) [eaVar + 2, 0], .load .w64 0]
                  (Val.decodeLE .w64 bs1 :: env1) k))) := by
    change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.load .w64 eaVar) env1 _ = _
    simp only [wpOp, hEaVar, Val.as64, MemW.bytes]; rfl
  rw [hTailHead]
  clear hTailHead
  refine arm64_wpAtEffAt_load_branch_elim ?_
  ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]],
    [hEm1, exists dq1, exists bs1, [pure hLen1, [hPts1, hW1]]]]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  ipm have hCr1 consuming hEm1 by arm64_emitLeak_memRead8_weaken lm ea
  have hWandBody :
      (AtomSep.ptsTo ea dq1 bs1 -∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
          [.pure (.const .w64 8#64) [],
           .pure (.bin .add .w64) [eaVar + 2, 0],
           .load .w64 0] (Val.decodeLE .w64 bs1 :: env1) k) ⊢
      (AtomSep.ptsTo ea dq1 bs1 -∗
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
          ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = 8⌝ ∗ AtomSep.ptsTo (ea + 8#64) dq2 bs2 ∗
              (AtomSep.ptsTo (ea + 8#64) dq2 bs2 -∗
                k (Val.decodeLE .w64 bs2 :: Val.int .w64 (ea + 8#64) :: Val.int .w64 8#64 ::
                  Val.decodeLE .w64 bs1 :: env1)))
           ∨ₛ
           (AtomSep.ptsToUninit (ea + 8#64) 8 ∗
              ∀ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = 8⌝ -∗ AtomSep.ptsTo (ea + 8#64) .full bs2 -∗
                  k (Val.decodeLE .w64 bs2 :: Val.int .w64 (ea + 8#64) :: Val.int .w64 8#64 ::
                    Val.decodeLE .w64 bs1 :: env1))))) := by
    refine AtomSep.sepImp_mono AtomSep.Entails.rfl ?_
    have hEaGetD : env1.getD eaVar (Val.int .w64 0#64) = .int .w64 ea := hEaVar
    simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
      evalCorePureOp, envGetList, argAt, envGet,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      hEaGetD, Val.asInt, ↓reduceDIte, evalBinOp, Val.as64,
      MemW.bytes, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure]
    exact AtomSep.sepConj_mono (arm64_emitLeak_memRead8_weaken lm (ea + 8#64)) (AtomSep.Entails.refl _)
  ipm have hW1Clean consuming hW1 by hWandBody
  ipm goal apply by arm64_wpAtEffAt_ptsTo_pair_load_or_extract_lm lm 8 (by omega)
    (ea2 := ea + 8#64)
    (K := fun bs2 => k (Val.decodeLE .w64 bs2 :: Val.int .w64 (ea + 8#64) :: Val.int .w64 8#64 ::
      Val.decodeLE .w64 bs1 :: env1)) hLen1
  ipm frame [hPts1, hW1Clean]
  ipm intro [hPts1', hCr2, exists dq2, exists bs2, [pure hLen2, hPts2, hW12]]
  ipm have hCr16 consuming [hCr1, hCr2] by arm64_memCred8_pair lm
  have hStep := arm64_ldp64_pair_wp_2dq useTpidr lm (onExit := onExit) (pc := pc) (ea := ea)
    (rt1 := rt1) (rt2 := rt2) (addr := addr) (s := s) (dq1 := dq1) (dq2 := dq2)
    (bs1 := bs1) (bs2 := bs2) (tr := tr) hSpAl rfl hLen1 hLen2
  let rb := AtomSep.MachineRegs.ofState s
  let rb1 := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
  let v1 := AsmCore.word64OfBytesLE bs1 0
  let v2 := AsmCore.word64OfBytesLE bs2 0
  let s1 := arm64ApplyRegs rb1 s
  let s2 := arm64ApplyRegs (rb1.writeReg .W64 rt1 v1) s
  let s3 := arm64ApplyRegs ((rb1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2) s
  let env' := Val.decodeLE .w64 bs2 :: Val.int .w64 (ea + 8#64) :: Val.int .w64 8#64 ::
    Val.decodeLE .w64 bs1 :: env1
  let tr' := tr ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]
  rcases hEnv1Shift with ⟨p0, hLenP0, hEnv1Eq⟩
  have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap (pushed + 4)) env' s := by
    have hEq : env' = ([Val.decodeLE .w64 bs2, Val.int .w64 (ea + 8#64), Val.int .w64 8#64,
        Val.decodeLE .w64 bs1] ++ p0) ++ env := by
      simp [env', hEnv1Eq]
    have hLen : ([Val.decodeLE .w64 bs2, Val.int .w64 (ea + 8#64), Val.int .w64 8#64,
        Val.decodeLE .w64 bs1] ++ p0).length = pushed + 4 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hLenP0]; omega
    rw [hEq, ← hLen]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  have hWbShift : WbEnvMatch (wbVar?.map (· + 4))
      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env' := by
    cases wbVar? with
    | none =>
        cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
        | none => trivial
        | some _ => rw [hWb] at hWbMatch; exact hWbMatch
    | some wv =>
        cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
        | none =>
            rw [hWb] at hWbMatch
            exact hWbMatch
        | some p =>
            rw [hWb] at hWbMatch
            simp only [Option.map_some, WbEnvMatch] at hWbMatch ⊢
            simpa [env', envGet] using hWbMatch
  have ⟨hM1, hSp1, hTls1, hPres1, hRet1⟩ :=
    checkAddrWbUpdate_sound useTpidr cc fs st addr (LocMap.shift st.locMap (pushed + 4)) lm1 spOff1
      (wbVar?.map (· + 4)) env' s hWbUpd hMatchShift hSp hWbShift
  have hS2Eq : s2 = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg .W64 rt1 v1) s1 := by
    simp only [s2, s1, arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
  have hVal3 : envGet env' 3 = .int .w64 v1 := rfl
  have ⟨hM2, hSp2, hTls2, hPres2, hRet2⟩ :=
    checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := spOff1 } st .W64 rt1 lm1 lm2 3 v1 env' s1
      hRt1Upd hM1 hVal3
  rw [← hS2Eq] at hM2 hSp2 hTls2 hPres2 hRet2
  have hS3Eq : s3 = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s2).writeReg .W64 rt2 v2) s2 := by
    simp only [s3, s2, arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
  have hVal0 : envGet env' 0 = .int .w64 v2 := rfl
  have ⟨hM3, hSp3, hTls3, hPres3, hRet3⟩ :=
    checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := spOff1 } st .W64 rt2 lm2 lm3 0 v2 env' s2
      hRt2Upd hM2 hVal0
  rw [← hS3Eq] at hM3 hSp3 hTls3 hPres3 hRet3
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  have hPresAll : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff1 } st.savedMap s3 =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
    hPres3.trans (hPres2.trans hPres1)
  have hRetAll : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff1 } st.retState s3 =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
    hRet3.trans (hRet2.trans hRet1)
  have hPost :
      ((arm64StateOwnOpt useTpidr s3 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + 8#64) dq2 bs2) ∗
       (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
        (AtomSep.ptsTo ea dq1 bs1 -∗ (AtomSep.ptsTo (ea + 8#64) dq2 bs2 -∗ k env')))) ⊢
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm3 st.savedMap st.retState env2 tr1 s' ∗
        k env2) := by
    ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hW0]]
    ipm have hW2 consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
    ipm have hK0 consuming [hW2, hP2] by AtomSep.sepImp_mp _ _
    ipm goal exists s3
    ipm goal exists env'
    ipm goal exists tr'
    dsimp only [L1StepRel, FrameState.currentSp]
    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
      hPresAll, hRetAll]
    ipm frame!
    ipm goal pure
    exact ⟨hM3, hSp3.trans (hSp2.trans hSp1), hTls3.trans (hTls2.trans (hTls1.trans hTls))⟩
  have hMain := arm64_wpAtEffAt_conseq_frame
    (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
      (AtomSep.ptsTo ea dq1 bs1 -∗ (AtomSep.ptsTo (ea + 8#64) dq2 bs2 -∗ k env')))
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by hMain
  cases lm <;> (dsimp only [fs0, env']; ipm frame!)

/-- Shared 64-bit `STP` tail simulation: given an already-evaluated addressing prefix (`env1`,
    `eaVar`, `wbVar?`) and `rt1`/`rt2` lookup ops (`v1Ops`, `v2Ops`), discharges the pair-store
    tail in both `.erased` and `.traced` modes (including `.xzr` operands). -/
private theorem stp64_tail_wp
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (envCtx : Arm64EnvCtx) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (rt1 rt2 : Reg) (addr : AddrMode)
    (st : Arm64StepState) (lm1 : LocMap Arm64Loc) (spOff1 : Int)
    (eaVar : VarId) (wbVar? : Option VarId) (pushed : Nat)
    (v1Ops v2Ops : List Op) (k1 k2 : Nat) (v1Var v2Var : VarId)
    (env env1 : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hEnv1Shift : ∃ p0 : List Val, p0.length = pushed ∧ env1 = p0 ++ env)
    (hEaVar : envGet env1 eaVar = .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1)
    (hWbMatch : WbEnvMatch wbVar? (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1)
    (hSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hLk1 : lookupRegOps (LocMap.shift st.locMap pushed) rt1 = some (v1Ops, k1, v1Var))
    (hLk2 : lookupRegOps (LocMap.shift st.locMap (pushed + k1)) rt2 = some (v2Ops, k2, v2Var))
    (hWbUpd : checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (pushed + k1 + k2 + 2))
        (wbVar?.map (· + (k1 + k2 + 2))) = some (lm1, spOff1)) :
    let ea1 := eaVar + k1 + k2
    let v1' := v1Var + k2
    let v2' := v2Var
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        (v1Ops ++ v2Ops ++
          [.store .w64 ea1 v1',
           .pure (.const .w64 8#64) [],
           .pure (.bin .add .w64) [ea1 + 1, 0],
           .store .w64 0 (v2' + 2)]) env1 k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm1 st.savedMap st.retState env' tr' s' ∗
        k env') := by
  dsimp only
  let ea := (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1
  let rb := AtomSep.MachineRegs.ofState s
  let v1Val := rb.readReg64 rt1
  let v2Val := rb.readReg64 rt2
  let bs1 := AsmCore.leBytes64 v1Val
  let bs2 := AsmCore.leBytes64 v2Val
  rw [arm64_wpOps_append, arm64_wpOps_append]
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers]
  ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWp1]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  rcases hEnv1Shift with ⟨p0, hLenP0, hEnv1Eq⟩
  have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap pushed) env1 s := by
    rw [hEnv1Eq, ← hLenP0]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  ipm have [exists pv1, [pure hPv1, hWp2]] consuming hWp1 by
    lookupRegOps_wp lm envCtx cfg fs.ab onExit (LocMap.shift st.locMap pushed)
      rt1 v1Ops k1 v1Var env1 s _ hMatch1 hLk1
  rcases hPv1 with ⟨hLen1, hV1⟩
  have hMatch2 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap (pushed + k1)) (pv1 ++ env1) s := by
    have hEq : pv1 ++ env1 = (pv1 ++ p0) ++ env := by simp [hEnv1Eq, List.append_assoc]
    have hLen : (pv1 ++ p0).length = pushed + k1 := by simp [hLen1, hLenP0]; omega
    rw [hEq, ← hLen]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  ipm have [exists pv2, [pure hPv2, hWpTail]] consuming hWp2 by
    lookupRegOps_wp lm envCtx cfg fs.ab onExit (LocMap.shift st.locMap (pushed + k1))
      rt2 v2Ops k2 v2Var (pv1 ++ env1) s _ hMatch2 hLk2
  rcases hPv2 with ⟨hLen2, hV2⟩
  let env3 := pv2 ++ (pv1 ++ env1)
  have hEa3 : envGet env3 (eaVar + k1 + k2) = .int .w64 ea := by
    have hLe1 : pv1.length ≤ eaVar + k1 := hLen1 ▸ Nat.le_add_left k1 eaVar
    have hLe2 : pv2.length ≤ eaVar + k1 + k2 := hLen2 ▸ Nat.le_add_left k2 (eaVar + k1)
    have h1 : envGet (pv1 ++ env1) (eaVar + k1) = .int .w64 ea := by
      simp only [envGet, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right hLe1, hLen1, Nat.add_sub_cancel]
      exact hEaVar
    simp only [env3, envGet, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right hLe2, hLen2, Nat.add_sub_cancel]
    exact h1
  have hV1_3 : envGet env3 (v1Var + k2) = .int .w64 v1Val := by
    have hLe2 : pv2.length ≤ v1Var + k2 := hLen2 ▸ Nat.le_add_left k2 v1Var
    simp only [env3, envGet, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right hLe2, hLen2, Nat.add_sub_cancel]
    exact hV1
  have hV2_3 : envGet env3 v2Var = .int .w64 v2Val := hV2
  let env' := Val.int .w64 (ea + 8#64) :: Val.int .w64 8#64 :: env3
  have hTailUnfold :
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        [.store .w64 (eaVar + k1 + k2) (v1Var + k2),
         .pure (.const .w64 8#64) [],
         .pure (.bin .add .w64) [eaVar + k1 + k2 + 1, 0],
         .store .w64 0 (v2Var + 2)] env3 k ⊢
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      |==> (wpWritable arm64V4Arch.logic ea 8 ∗
        (AtomSep.ptsTo ea .full bs1 -∗
          ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
            |==> (wpWritable arm64V4Arch.logic (ea + 8#64) 8 ∗
              (AtomSep.ptsTo (ea + 8#64) .full bs2 -∗ k env'))))) := by
    change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.store .w64 (eaVar + k1 + k2) (v1Var + k2)) env3
      (fun env4 => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        [.pure (.const .w64 8#64) [], .pure (.bin .add .w64) [eaVar + k1 + k2 + 1, 0],
         .store .w64 0 (v2Var + 2)] env4 k) ⊢ _
    dsimp only [wpOp]
    rw [hEa3, hV1_3]
    simp only [Val.as64, MemW.bytes, Val.encodeLE, arm64V4Arch_logic_sepConj]
    ipm enter as [hEm1, hBupd1]
    ipm have hCr1 consuming hEm1 by arm64_emitLeak_memWrite8_weaken lm ea
    have hWandBody :
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
          [.pure (.const .w64 8#64) [],
           .pure (.bin .add .w64) [eaVar + k1 + k2 + 1, 0],
           .store .w64 0 (v2Var + 2)] env3 k ⊢
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
          |==> (wpWritable arm64V4Arch.logic (ea + 8#64) 8 ∗
            (AtomSep.ptsTo (ea + 8#64) .full bs2 -∗ k env'))) := by
      have hEaGetD : env3.getD (eaVar + k1 + k2) (Val.int .w64 0#64) = .int .w64 ea := hEa3
      have hV2Shift : envGet env' (v2Var + 2) = .int .w64 v2Val := by
        simpa [env', envGet] using hV2_3
      simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
        evalCorePureOp, envGetList, argAt, envGet,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        hEaGetD, Val.asInt, ↓reduceDIte, evalBinOp, Val.as64, MemW.bytes, arm64V4Arch_logic_sepConj]
      change (arm64V4Arch.emitLeak lm (.memWrite (ea + 8#64) .w64) ∗
        |==> (wpWritable arm64V4Arch.logic (ea + 8#64) 8 ∗
          (AtomSep.ptsTo (ea + 8#64) .full (Val.encodeLE .w64 (envGet env' (v2Var + 2))) -∗ k env'))) ⊢ _
      rw [hV2Shift]
      simp only [Val.encodeLE, Val.as64]
      ipm enter as [hEm2, hBupd2]
      ipm have hCr2 consuming hEm2 by arm64_emitLeak_memWrite8_weaken lm (ea + 8#64)
      ipm frame!
    have hBupdMono := AtomSep.bupd_mono
      (AtomSep.sepConj_mono_right (wpWritable arm64V4Arch.logic ea 8)
        (AtomSep.sepImp_mono (P1 := AtomSep.ptsTo ea .full bs1) AtomSep.Entails.rfl hWandBody))
    ipm have hBupd1Clean consuming hBupd1 by hBupdMono
    ipm frame!
  ipm have [hCr1, hBupd1] consuming hWpTail by hTailUnfold
  ipm update [hWr1, hW1] from hyp hBupd1
  have hLenBs1 : bs1.length = 8 := rfl
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap (pushed + k1 + k2 + 2)) env' s := by
    have hEq : env' = ([Val.int .w64 (ea + 8#64), Val.int .w64 8#64] ++ pv2 ++ pv1 ++ p0) ++ env := by
      simp [env', env3, hEnv1Eq, List.append_assoc]
    have hLen : ([Val.int .w64 (ea + 8#64), Val.int .w64 8#64] ++ pv2 ++ pv1 ++ p0).length =
        pushed + k1 + k2 + 2 := by
      simp [hLen2, hLen1, hLenP0]; omega
    rw [hEq, ← hLen]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  have hWbShift : WbEnvMatch (wbVar?.map (· + (k1 + k2 + 2)))
      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env' := by
    cases wbVar? with
    | none =>
        cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
        | none => trivial
        | some _ => rw [hWb] at hWbMatch; exact hWbMatch
    | some wv =>
        cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
        | none =>
            rw [hWb] at hWbMatch
            exact hWbMatch
        | some p =>
            rw [hWb] at hWbMatch
            simp only [Option.map_some, WbEnvMatch] at hWbMatch ⊢
            have hLe1 : pv1.length ≤ wv + k1 := hLen1 ▸ Nat.le_add_left k1 wv
            have hLe2 : pv2.length ≤ wv + k1 + k2 := hLen2 ▸ Nat.le_add_left k2 (wv + k1)
            have h1 : envGet (pv1 ++ env1) (wv + k1) = .int .w64 p.2 := by
              simp only [envGet, List.getD_eq_getElem?_getD,
                List.getElem?_append_right hLe1, hLen1, Nat.add_sub_cancel]
              exact hWbMatch
            have h2 : envGet env3 (wv + k1 + k2) = .int .w64 p.2 := by
              simp only [env3, envGet, List.getD_eq_getElem?_getD,
                List.getElem?_append_right hLe2, hLen2, Nat.add_sub_cancel]
              exact h1
            have h3 : envGet env' (wv + k1 + k2 + 2) = .int .w64 p.2 := by
              simpa [env', envGet] using h2
            simpa [Nat.add_assoc] using h3
  have ⟨hM1, hSp1, hTls1, hPres1, hRet1⟩ :=
    checkAddrWbUpdate_sound useTpidr cc fs st addr (LocMap.shift st.locMap (pushed + k1 + k2 + 2)) lm1 spOff1
      (wbVar?.map (· + (k1 + k2 + 2))) env' s hWbUpd hMatchShift hSp hWbShift
  let rb' := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
  let s' := arm64ApplyRegs rb' s
  let tr' := tr ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]
  have hStep := arm64_stp64_pair_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (ea := ea)
    (rt1 := rt1) (rt2 := rt2) (addr := addr) (s := s) (tr := tr) hSpAl rfl
  have hPost :
      ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + 8#64) .full bs2) ∗
       (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
        (AtomSep.ptsTo ea .full bs1 -∗ |==> (AtomSep.ptsTo (ea + 8#64) .full bs2 -∗ k env')))) ⊢
      |==> (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm1 st.savedMap st.retState env2 tr1 s1 ∗
        k env2) := by
    ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hW0]]
    ipm have hW2Bupd consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
    ipm update hW2 from hyp hW2Bupd
    ipm have hK0 consuming [hW2, hP2] by AtomSep.sepImp_mp _ _
    ipm update intro
    ipm goal exists s'
    ipm goal exists env'
    ipm goal exists tr'
    dsimp only [L1StepRel, FrameState.currentSp]
    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
      hPres1, hRet1]
    dsimp only [fs0]
    ipm frame!
  have hMain := arm64_wpAtEffAt_conseq_frame_bupd
    (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
      (AtomSep.ptsTo ea .full bs1 -∗ |==> (AtomSep.ptsTo (ea + 8#64) .full bs2 -∗ k env')))
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by arm64_wpAtEffAt_ptsToWritable_extract lm (ea := ea) (newBs1 := bs1)
    (Q := (AtomSep.ptsTo (ea + 8#64) .full bs2 -∗ k env')) hLenBs1
  ipm frame [hWr1, hW1]
  ipm intro [hWr1', hCr2, hWr2', hW12]
  ipm have hCr16 consuming [hCr1, hCr2] by arm64_memCred8_pair lm
  ipm goal apply by hMain
  cases lm <;> (dsimp only [fs0, env']; ipm frame!)

/-! ## 3. Soundness Theorems -/

public section

/-- Soundness of general 64-bit pair loads (`checkLdp64Insn`) in both `.erased` and `.traced`
    leak models (`0 sorry`, `0 bv_decide`). -/
public theorem checkLdp64Insn_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkLdp64Insn cc rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldp .W64 false rt1 rt2 addr) st st' ops := by
  simp only [checkLdp64Insn] at hChk
  cases hAddr : checkAddrOps st addr .w64 ops with
  | none => simp [hAddr] at hChk
  | some res =>
      simp only [hAddr] at hChk
      split at hChk
      · rename_i hRest
        rw [arm64OpsEq_iff] at hRest
        cases hWb : checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + 4))
            (res.wbVar?.map (· + 4)) with
        | none => simp [hWb] at hChk
        | some wbPair =>
            rcases wbPair with ⟨lm1, spOff1⟩
            simp only [hWb] at hChk
            cases hRt1 : checkGprWriteUpdate cc st rt1 lm1 3 with
            | none => simp [hRt1] at hChk
            | some lm2 =>
                simp only [hRt1] at hChk
                cases hRt2 : checkGprWriteUpdate cc st rt2 lm2 0 with
                | none => simp [hRt2] at hChk
                | some lm3 =>
                    simp only [hRt2, Option.some.injEq] at hChk
                    subst hChk
                    intro envCtx cfg fs onExit env tr s k
                    ipm enter as [hL1, hMode, hDec, hStepRel, hWp]
                    have hMatchOfRel :
                        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env tr s ⊢
                        ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                          st.locMap env s⌝ ∗
                        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env tr s := by
                      dsimp only [L1StepRel]
                      rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_readLoc]
                      ipm enter as [pure hP, hRestRel]
                      ipm frame!
                      ipm goal pure; exact hP.1
                    ipm have [pure hMatch, hStepRel'] consuming hStepRel by hMatchOfRel
                    ipm have [exists p0, [pure hP0, hTailWp]] consuming hWp by
                      checkAddrOps_wp lm envCtx cfg fs.ab onExit st addr .w64 ops res env s k hMatch hAddr
                    rcases hP0 with ⟨hLen0, hEaV, hWbM, hSpAl⟩
                    have hCast :
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit res.restOps (p0 ++ env) k ⊢
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                          [.load .w64 res.eaVar, .pure (.const .w64 8#64) [],
                           .pure (.bin .add .w64) [res.eaVar + 2, 0], .load .w64 0] (p0 ++ env) k := by
                      rw [hRest]; exact AtomSep.Entails.rfl
                    ipm have hTailWp' consuming hTailWp by hCast
                    have hTail := ldp64_tail_wp useTpidr lm ctx cfg cc envCtx fs onExit pc rt1 rt2 addr
                      st lm1 lm2 lm3 spOff1 res.eaVar res.wbVar? res.pushed env (p0 ++ env) tr s k
                      ⟨p0, hLen0, rfl⟩ hEaV hWbM hSpAl hWb hRt1 hRt2
                    ipm goal apply by hTail
                    ipm frame!
      · cases hChk

public theorem checkLdp64Insn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkLdp64Insn cc rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.ldp .W64 false rt1 rt2 addr) st st' ops :=
  checkLdp64Insn_soundOpt true lm ctx cc pc rt1 rt2 addr st st' ops hChk

/-- Soundness of general 64-bit pair stores (`checkStp64Insn`) in both `.erased` and `.traced`
    leak models (`0 sorry`, `0 bv_decide`, including `.xzr` operands). -/
public theorem checkStp64Insn_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkStp64Insn cc rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.stp .W64 rt1 rt2 addr) st st' ops := by
  simp only [checkStp64Insn] at hChk
  cases hAddr : checkAddrOps st addr .w64 ops with
  | none => simp [hAddr] at hChk
  | some res =>
      simp only [hAddr] at hChk
      cases hLk1 : lookupRegOps (LocMap.shift st.locMap res.pushed) rt1 with
      | none => simp [hLk1] at hChk
      | some t1 =>
          rcases t1 with ⟨v1Ops, k1, v1Var⟩
          simp only [hLk1] at hChk
          cases hLk2 : lookupRegOps (LocMap.shift st.locMap (res.pushed + k1)) rt2 with
          | none => simp [hLk2] at hChk
          | some t2 =>
              rcases t2 with ⟨v2Ops, k2, v2Var⟩
              simp only [hLk2] at hChk
              split at hChk
              · rename_i hRest
                rw [arm64OpsEq_iff] at hRest
                cases hWb : checkAddrWbUpdate cc st addr
                    (LocMap.shift st.locMap (res.pushed + k1 + k2 + 2))
                    (res.wbVar?.map (· + (k1 + k2 + 2))) with
                | none => simp [hWb] at hChk
                | some wbPair =>
                    rcases wbPair with ⟨lm1, spOff1⟩
                    simp only [hWb, Option.some.injEq] at hChk
                    subst hChk
                    intro envCtx cfg fs onExit env tr s k
                    ipm enter as [hL1, hMode, hDec, hStepRel, hWp]
                    have hMatchOfRel :
                        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env tr s ⊢
                        ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                          st.locMap env s⌝ ∗
                        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env tr s := by
                      dsimp only [L1StepRel]
                      rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_readLoc]
                      ipm enter as [pure hP, hRestRel]
                      ipm frame!
                      ipm goal pure; exact hP.1
                    ipm have [pure hMatch, hStepRel'] consuming hStepRel by hMatchOfRel
                    ipm have [exists p0, [pure hP0, hTailWp]] consuming hWp by
                      checkAddrOps_wp lm envCtx cfg fs.ab onExit st addr .w64 ops res env s k hMatch hAddr
                    rcases hP0 with ⟨hLen0, hEaV, hWbM, hSpAl⟩
                    have hCast :
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit res.restOps (p0 ++ env) k ⊢
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                          (v1Ops ++ v2Ops ++
                            [.store .w64 (res.eaVar + k1 + k2) (v1Var + k2),
                             .pure (.const .w64 8#64) [],
                             .pure (.bin .add .w64) [res.eaVar + k1 + k2 + 1, 0],
                             .store .w64 0 (v2Var + 2)]) (p0 ++ env) k := by
                      rw [hRest]; exact AtomSep.Entails.rfl
                    ipm have hTailWp' consuming hTailWp by hCast
                    have hTail := stp64_tail_wp useTpidr lm ctx cfg cc envCtx fs onExit pc rt1 rt2 addr
                      st lm1 spOff1 res.eaVar res.wbVar? res.pushed v1Ops v2Ops k1 k2 v1Var v2Var
                      env (p0 ++ env) tr s k ⟨p0, hLen0, rfl⟩ hEaV hWbM hSpAl hLk1 hLk2 hWb
                    ipm goal apply by hTail
                    ipm frame!
              · cases hChk

private theorem preservedMap_interp_spOffset_irrel {useTpidr : Bool}
    (fs : FrameState Arm64Loc) (off : Int) (pm : PreservedMap Arm64Loc) (s : _root_.Arm64.State) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := off } pm s =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, st⟩
      cases st <;> simp [PreservedMap.interp, PreservedMap.entryRes, ih]

private theorem retAddrRes_spOffset_irrel {useTpidr : Bool}
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (off : Int)
    (rs : SavedLocState) (s : _root_.Arm64.State) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := off } rs s =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs rs s := by
  cases rs <;> simp [retAddrRes]

private theorem readLoc_applyRegs_writeSp
    (s : _root_.Arm64.State) (v : BitVec 64) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg64 .sp v) s) l =
      if l = .sp then .int .w64 v else Arm64Loc.readLoc s l := by
  rw [arm64ApplyRegs_readLoc, ← AtomSep.MachineRegs.ofState_writeReg64,
    Arm64Loc.readMachineRegs_ofState]
  cases l <;> simp [Arm64Loc.readLoc, CpuState.writeReg64]

public theorem checkStp64Insn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkStp64Insn cc rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.stp .W64 rt1 rt2 addr) st st' ops :=
  checkStp64Insn_soundOpt true lm ctx cc pc rt1 rt2 addr st st' ops hChk

/-- Soundness of single-register 64-bit prologue callee-saved/link-register spill
    (`checkArm64PrologueStrSpill`): consumes one carved 8-byte stack slot (`wpWritable`) plus
    8 bytes of `memCredits` in `.traced` mode, steps hardware `STR`/`STUR` (including pre-indexed
    `STR Xt, [SP, #-imm]!`), transitions the spilled register from `.inReg` to `.spilled` via
    `PreservedMap.spill` or `retAddrRes_spill`, and updates `spOffset` on `.PreIndex`. -/
public theorem checkArm64PrologueStrSpill_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64PrologueStrSpill cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env tr' s') := by
  have hForm : ∃ (rt : Reg) (imm : BitVec 64) (addr : AddrMode)
      (newSpOff : Int) (isPre : Bool) (st1 : Arm64StepState),
      ((addr = .PreIndex .sp imm ∧ newSpOff = st.spOffset + imm.toInt ∧ isPre = true) ∨
       ((addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
         newSpOff = st.spOffset ∧ isPre = false)) ∧
      insn = .str .X64 rt addr ∧
      eaOff = st.spOffset + imm.toInt ∧
      (isPre = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
      spillSingleReg cc rt eaOff st = some st1 ∧
      st' = { st1 with
        locMap := if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st1.locMap .sp else st1.locMap,
        spOffset := newSpOff } := by
    cases insn with
    | str sz rt addr =>
        cases sz with
        | X64 =>
            cases addr with
            | PreIndex base imm =>
                cases base with
                | sp =>
                    simp only [checkArm64PrologueStrSpill, Bool.true_and] at hChk
                    split at hChk
                    · cases hChk
                    · rename_i hNotSpIn
                      have hSpFalse : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false := by
                        cases h : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp
                        · rfl
                        · exact absurd h hNotSpIn
                      cases hSpill : spillSingleReg cc rt (st.spOffset + imm.toInt) st with
                      | none => simp [hSpill] at hChk
                      | some st1 =>
                          simp only [hSpill, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
                          rcases hChk with ⟨rfl, rfl⟩
                          exact ⟨rt, imm, .PreIndex .sp imm, st.spOffset + imm.toInt, true, st1,
                            Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ => hSpFalse, hSpill, rfl⟩
                | _ => simp [checkArm64PrologueStrSpill] at hChk
            | Offset base imm =>
                cases base with
                | sp =>
                    simp only [checkArm64PrologueStrSpill, Bool.false_and, Bool.false_eq_true,
                      ↓reduceIte] at hChk
                    cases hSpill : spillSingleReg cc rt (st.spOffset + imm.toInt) st with
                    | none => simp [hSpill] at hChk
                    | some st1 =>
                        simp only [hSpill, Option.some.injEq, Prod.mk.injEq] at hChk
                        rcases hChk with ⟨rfl, rfl⟩
                        exact ⟨rt, imm, .Offset .sp imm, st.spOffset, false, st1,
                          Or.inr ⟨Or.inl rfl, rfl, rfl⟩, rfl, rfl, (fun h => by cases h), hSpill, rfl⟩
                | _ => simp [checkArm64PrologueStrSpill] at hChk
            | UnscaledOffset base imm =>
                cases base with
                | sp =>
                    simp only [checkArm64PrologueStrSpill, Bool.false_and, Bool.false_eq_true,
                      ↓reduceIte] at hChk
                    cases hSpill : spillSingleReg cc rt (st.spOffset + imm.toInt) st with
                    | none => simp [hSpill] at hChk
                    | some st1 =>
                        simp only [hSpill, Option.some.injEq, Prod.mk.injEq] at hChk
                        rcases hChk with ⟨rfl, rfl⟩
                        exact ⟨rt, imm, .UnscaledOffset .sp imm, st.spOffset, false, st1,
                          Or.inr ⟨Or.inr rfl, rfl, rfl⟩, rfl, rfl, (fun h => by cases h), hSpill, rfl⟩
                | _ => simp [checkArm64PrologueStrSpill] at hChk
            | _ => simp [checkArm64PrologueStrSpill] at hChk
        | _ => simp [checkArm64PrologueStrSpill] at hChk
    | _ => simp [checkArm64PrologueStrSpill] at hChk
  rcases hForm with ⟨rt, imm, addr, newSpOff, isPre, st1, hAddr, rfl, rfl, hSpNotIn, hSpill, rfl⟩
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase]
  ipm enter as [[_hCtx, hDit], hMode, hDec, hCred, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWr]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  have hEa : s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
    rw [hSp, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
  have hSpAligned : AtomSep.checkMemSPAligned (.str .X64 rt addr) (AtomSep.MachineRegs.ofState s) = true := by
    rcases hAddr with ⟨rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl⟩ <;>
      simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
        AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
  let newBs : List (BitVec 8) := AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s).readReg64 rt)
  have hLenNew : newBs.length = 8 := rfl
  let rb' : AtomSep.MachineRegs :=
    if isPre then (AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)
    else AtomSep.MachineRegs.ofState s
  have hEval : AtomSep.evalMemWrite? pc (.str .X64 rt addr) (AtomSep.MachineRegs.ofState s) =
      some (fs.entrySp + intToBv64 (st.spOffset + imm.toInt), newBs, pc + 4#64, rb') := by
    rcases hAddr with ⟨rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl⟩ <;>
      simp [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, AtomSep.encodeMemSizedPure,
        hEa, newBs, rb']
  have hEff : AtomSep.Effects.evalMemWriteEff? (.str .X64 rt addr) (AtomSep.MachineRegs.ofState s) =
      some [.memWrite (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) 8] := by
    rcases hAddr with ⟨rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl⟩ <;>
      simp [AtomSep.Effects.evalMemWriteEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEa, MemWidth.bytes]
  have hEffCt : AsmCore.ctTrace?
      ([.memWrite (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) 8] : List (AsmCore.Effect RegWidth)) =
      some [.memWrite (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) 8] := rfl
  have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
    (nextPc := pc + 4#64) (ea := fs.entrySp + intToBv64 (st.spOffset + imm.toInt))
    (insn := .str .X64 rt addr) (s := s) (rb' := rb')
    (newBs := newBs) (tr := tr) hSpAligned hEval hEff hEffCt
  simp only [hLenNew] at hStep
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  let fs1 : FrameState Arm64Loc := { fs with spOffset := newSpOff }
  let s' := arm64ApplyRegs rb' s
  let tr' := tr ++ (.pc pc :: [.memWrite (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) 8])
  have hReadNeSp : ∀ l, l ≠ .sp → Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
    intro l hNe
    rcases hAddr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp only [s', rb', ↓reduceIte, readLoc_applyRegs_writeReg64_sp, hNe]
    · simp only [s', rb', Bool.false_eq_true, ↓reduceIte]
      exact readLoc_arm64ApplyRegs_ofState s l
  have hSp' : s'.sp = fs.entrySp + intToBv64 newSpOff := by
    rcases hAddr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · simp only [s', rb', ↓reduceIte, arm64ApplyRegs_sp, AtomSep.MachineRegs.writeReg64,
        AtomSep.MachineRegs.ofState]
      exact hEa
    · simp only [s', rb', Bool.false_eq_true, ↓reduceIte, arm64ApplyRegs_sp,
        AtomSep.MachineRegs.ofState]
      exact hSp
  have hTls' : s'.tpidrEl0 = cfg.tlsBase := hTls
  have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap) env s' := by
    rcases hAddr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp only [↓reduceIte]
      intro l v hLu
      by_cases hEq : l = .sp
      · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
      · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hLu
        rw [hReadNeSp l hEq]; exact hMatch l v hLu
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro l v hLu
      have hReadAll : Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
        simp only [s', rb', Bool.false_eq_true, ↓reduceIte]
        exact readLoc_arm64ApplyRegs_ofState s l
      rw [hReadAll]; exact hMatch l v hLu
  have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
    (preservedMap_interp_spOffset_indep fs newSpOff st.spOffset st.savedMap s').trans <|
      preservedMap_interp_ext_state fs0 st.savedMap s s' (fun l hIn => by
        by_cases hEq : l = .sp
        · subst hEq
          rcases hAddr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · have hFalse := hSpNotIn rfl
            rw [hIn] at hFalse; cases hFalse
          · simp only [s', rb', Bool.false_eq_true, ↓reduceIte]
            exact readLoc_arm64ApplyRegs_ofState s .sp
        · exact hReadNeSp l hEq)
  have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st.retState s' =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
    (retAddrRes_spOffset_indep cc fs newSpOff st.spOffset st.retState s').trans <|
      retAddrRes_ext_state cc fs0 st.retState s s' (fun _ _ => hReadNeSp .x30 (by intro h; cases h))
  have hPost :
      ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        AtomSep.ptsTo (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) .full newBs) ∗
        (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
         retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s)) ⊢
      (∃ₛ s1 : _root_.Arm64.State, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs1
          (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st1.locMap .sp else st1.locMap)
          st1.savedMap st1.retState env tr1 s1) := by
    simp only [spillSingleReg] at hSpill
    cases hLoc : arm64GprLoc? rt with
    | none => simp [hLoc] at hSpill
    | some loc =>
        simp only [hLoc] at hSpill
        have hLocNeSp : loc ≠ .sp := by
          cases rt with
          | sp => simp [arm64GprLoc?] at hLoc
          | xzr => simp [arm64GprLoc?] at hLoc
          | gpr idx =>
              simp only [arm64GprLoc?] at hLoc
              split at hLoc
              · cases hLoc; intro h; cases h
              · cases hLoc
        have hNewBsEq : newBs = Val.encodeLE .w64 (Arm64Loc.readLoc s' loc) := by
          rw [hReadNeSp loc hLocNeSp, readLoc_gpr_eq_readReg64 s rt loc hLoc]; rfl
        split at hSpill
        · rename_i hCond
          cases hSpill
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨hNoSlot, hLocX30⟩, hRetIn⟩
          have hRetEqIn : st.retState = .inReg := savedLocState_beq_inReg hRetIn
          subst hLocX30
          rw [hRetEqIn] at hRetEq ⊢
          have hSpillRet : (retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 .inReg s ∗
              AtomSep.ptsTo (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) .full newBs) ⊢
              retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 (.spilled (st.spOffset + imm.toInt) .w64) s' := by
            rw [← hRetEq, hNewBsEq]
            exact retAddrRes_spill (arm64L0MachineOpt useTpidr) cc fs1 .x30
              (st.spOffset + imm.toInt) .w64 s' hNoSlot rfl
          ipm enter as [[hSt', hLeak', hPts], [hPres0, hRet0]]
          ipm have hRetSpilled consuming [hRet0, hPts] by hSpillRet
          ipm goal exists s'
          ipm goal exists tr'
          dsimp only [L1StepRel, FrameState.currentSp]
          rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
            arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPresEq]
          ipm frame!
        · split at hSpill
          · rename_i _ hLu
            cases hSpill
            have hLuEq := optSavedLocState_beq_inReg hLu
            have hSpillPm : (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                AtomSep.ptsTo (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) .full newBs) ⊢
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1
                  (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap loc
                    (.spilled (st.spOffset + imm.toInt) .w64)) s' := by
              rw [← hPresEq, hNewBsEq]
              exact PreservedMap.spill (arm64L0MachineOpt useTpidr) fs1 st.savedMap loc
                (st.spOffset + imm.toInt) .w64 s' hLuEq
            ipm enter as [[hSt', hLeak', hPts], [hPres0, hRet0]]
            ipm have hPresSpilled consuming [hPres0, hPts] by hSpillPm
            ipm goal exists s'
            ipm goal exists tr'
            dsimp only [L1StepRel, FrameState.currentSp]
            rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
              arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hRetEq]
            ipm frame!
          · cases hSpill
  have hMain := arm64_wpAtEffAt_conseq_frame
    (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s)
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by hMain
  cases lm <;> (dsimp only [fs0, fs1]; ipm frame!)

public theorem checkArm64PrologueStrSpill_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64PrologueStrSpill cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env tr' s') :=
  checkArm64PrologueStrSpill_soundOpt true lm ctx cfg cc onExit pc insn st st' eaOff fs env tr s
    hChk hSpAl

/-- Soundness of single-register 64-bit epilogue callee-saved/link-register reload
    (`checkArm64EpilogueLdrReload`): borrows the `.spilled` 8-byte stack slot from
    `PreservedMap.interp` or `retAddrRes`, steps hardware `LDR`/`LDUR` (including post-indexed
    `LDR Xt, [SP], #imm`), restores the register to `.inReg`, kills it (and `SP` on `.PostIndex`)
    in `locMap`, updates `spOffset` on `.PostIndex`, and returns ownership of the released
    8-byte stack slot. -/
public theorem checkArm64EpilogueLdrReload_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64EpilogueLdrReload cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = 8⌝ ∗
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full bs) := by
  have hForm : ∃ (rt : Reg) (imm : BitVec 64) (addr : AddrMode) (l : Arm64Loc)
      (newSpOff : Int) (isPost : Bool) (st1 : Arm64StepState),
      ((addr = .PostIndex .sp imm ∧ eaOff = st.spOffset ∧
          newSpOff = st.spOffset + imm.toInt ∧ isPost = true) ∨
       ((addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
          eaOff = st.spOffset + imm.toInt ∧ newSpOff = st.spOffset ∧ isPost = false)) ∧
      insn = .ldr .W64 .X64 false rt addr ∧
      arm64GprLoc? rt = some l ∧
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l = false ∧
      (isPost = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [l] = true ∧
      reloadSingleReg cc rt eaOff st = some st1 ∧
      st' = { st1 with
        locMap :=
          if isPost then
            @LocMap.kill Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq st1.locMap l) .sp
          else @LocMap.kill Arm64Loc arm64LocDecEq st1.locMap l,
        spOffset := newSpOff } := by
    cases insn with
    | ldr w sz signed rt addr =>
        cases w with
        | W32 => simp [checkArm64EpilogueLdrReload] at hChk
        | W64 =>
            cases sz with
            | X64 =>
                cases signed with
                | true => simp [checkArm64EpilogueLdrReload] at hChk
                | false =>
                    cases addr with
                    | PostIndex base imm =>
                        cases base with
                        | sp =>
                            simp only [checkArm64EpilogueLdrReload, Bool.true_and] at hChk
                            cases hLoc : arm64GprLoc? rt with
                            | none => simp [hLoc] at hChk
                            | some l =>
                                simp only [hLoc] at hChk
                                split at hChk
                                · cases hChk
                                · rename_i hGuard
                                  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or,
                                    Bool.not_eq_true, Bool.not_eq_false] at hGuard
                                  cases hRel : reloadSingleReg cc rt st.spOffset st with
                                  | none => simp [hRel] at hChk
                                  | some st1 =>
                                      simp only [hRel, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
                                      rcases hChk with ⟨rfl, rfl⟩
                                      exact ⟨rt, imm, .PostIndex .sp imm, l, st.spOffset + imm.toInt,
                                        true, st1, Or.inl ⟨rfl, rfl, rfl, rfl⟩, rfl, hLoc,
                                        hGuard.1.1, fun _ => hGuard.1.2, hGuard.2, hRel, rfl⟩
                        | _ => simp [checkArm64EpilogueLdrReload] at hChk
                    | Offset base imm =>
                        cases base with
                        | sp =>
                            simp only [checkArm64EpilogueLdrReload, Bool.false_and,
                              Bool.or_false] at hChk
                            cases hLoc : arm64GprLoc? rt with
                            | none => simp [hLoc] at hChk
                            | some l =>
                                simp only [hLoc] at hChk
                                split at hChk
                                · cases hChk
                                · rename_i hGuard
                                  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or,
                                    Bool.not_eq_true, Bool.not_eq_false] at hGuard
                                  cases hRel : reloadSingleReg cc rt (st.spOffset + imm.toInt) st with
                                  | none => simp [hRel] at hChk
                                  | some st1 =>
                                      simp only [hRel, Bool.false_eq_true, ↓reduceIte,
                                        Option.some.injEq, Prod.mk.injEq] at hChk
                                      rcases hChk with ⟨rfl, rfl⟩
                                      exact ⟨rt, imm, .Offset .sp imm, l, st.spOffset, false, st1,
                                        Or.inr ⟨Or.inl rfl, rfl, rfl, rfl⟩, rfl, hLoc,
                                        hGuard.1, (fun h => by cases h), hGuard.2, hRel, rfl⟩
                        | _ => simp [checkArm64EpilogueLdrReload] at hChk
                    | UnscaledOffset base imm =>
                        cases base with
                        | sp =>
                            simp only [checkArm64EpilogueLdrReload, Bool.false_and,
                              Bool.or_false] at hChk
                            cases hLoc : arm64GprLoc? rt with
                            | none => simp [hLoc] at hChk
                            | some l =>
                                simp only [hLoc] at hChk
                                split at hChk
                                · cases hChk
                                · rename_i hGuard
                                  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or,
                                    Bool.not_eq_true, Bool.not_eq_false] at hGuard
                                  cases hRel : reloadSingleReg cc rt (st.spOffset + imm.toInt) st with
                                  | none => simp [hRel] at hChk
                                  | some st1 =>
                                      simp only [hRel, Bool.false_eq_true, ↓reduceIte,
                                        Option.some.injEq, Prod.mk.injEq] at hChk
                                      rcases hChk with ⟨rfl, rfl⟩
                                      exact ⟨rt, imm, .UnscaledOffset .sp imm, l, st.spOffset, false, st1,
                                        Or.inr ⟨Or.inr rfl, rfl, rfl, rfl⟩, rfl, hLoc,
                                        hGuard.1, (fun h => by cases h), hGuard.2, hRel, rfl⟩
                        | _ => simp [checkArm64EpilogueLdrReload] at hChk
                    | _ => simp [checkArm64EpilogueLdrReload] at hChk
            | _ => simp [checkArm64EpilogueLdrReload] at hChk
    | _ => simp [checkArm64EpilogueLdrReload] at hChk
  rcases hForm with ⟨rt, imm, addr, l, newSpOff, isPost, st1, hAddr, rfl, hLoc,
    hNotIn, hSpNotIn, hRetD, hRel, rfl⟩
  have hNotSp : rt ≠ .sp := by intro h; subst h; simp [arm64GprLoc?] at hLoc
  have hLocNeSp : l ≠ .sp := by
    cases rt with
    | sp => simp [arm64GprLoc?] at hLoc
    | xzr => simp [arm64GprLoc?] at hLoc
    | gpr idx =>
        simp only [arm64GprLoc?] at hLoc
        split at hLoc
        · cases hLoc; intro h; cases h
        · cases hLoc
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase]
  ipm enter as [[_hCtx, hDit], hMode, hDec, hCred, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]]]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  have hSpImm : s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
    rw [hSp, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
  let ea := fs.entrySp + intToBv64 eaOff
  have hSpAligned : AtomSep.checkMemSPAligned (.ldr .W64 .X64 false rt addr)
      (AtomSep.MachineRegs.ofState s) = true := by
    rcases hAddr with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl, rfl⟩ <;>
      simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
        AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
  have hHad : AtomSep.evalMemReadAddr? pc (.ldr .W64 .X64 false rt addr)
      (AtomSep.MachineRegs.ofState s) = some (ea, 8) := by
    dsimp only [ea]
    rcases hAddr with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl, rfl⟩
    · simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSp, MemWidth.bytes]
    · simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSpImm, MemWidth.bytes]
    · simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSpImm, MemWidth.bytes]
  have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldr .W64 .X64 false rt addr)
      (AtomSep.MachineRegs.ofState s) = some [.memRead ea 8] := by
    dsimp only [ea]
    rcases hAddr with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl, rfl⟩
    · simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSp, MemWidth.bytes]
    · simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSpImm, MemWidth.bytes]
    · simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSpImm, MemWidth.bytes]
  have hEffCt : AsmCore.ctTrace? ([.memRead ea 8] : List (AsmCore.Effect RegWidth)) =
      some [.memRead ea 8] := rfl
  have hDitCov : _root_.Arm64.isDitCovered (.ldr .W64 .X64 false rt addr) = true := rfl
  let rb1 : AtomSep.MachineRegs :=
    if isPost then (AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)
    else AtomSep.MachineRegs.ofState s
  have hStepHelper : ∀ (val : BitVec 64) (R : AtomSep.SepProp),
      let bs := AsmCore.leBytes64 val
      let rb' := rb1.writeReg .W64 rt val
      let s' := arm64ApplyRegs rb' s
      let tr' := tr ++ (.pc pc :: [.memRead ea 8])
      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldr .W64 .X64 false rt addr) ∗
        (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        AtomSep.ptsTo ea .full bs ∗ R) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
          AtomSep.ptsTo ea .full bs) ∗ R) := by
    intro val R bs rb' s' tr'
    have hLenBs : bs.length = 8 := rfl
    have hWord : AtomSep.decodeMemSizedPure .X64 false bs 0 = val := by
      simp [AtomSep.decodeMemSizedPure, bs]
    have hFin : AtomSep.evalMemReadFinish? pc (.ldr .W64 .X64 false rt addr)
        (AtomSep.MachineRegs.ofState s) bs = some (pc + 4#64, rb') := by
      rcases hAddr with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl, rfl⟩
      · change some (pc + 4#64,
          ((AtomSep.MachineRegs.ofState s).writeReg64 .sp
            ((AtomSep.MachineRegs.ofState s).readReg64 .sp + imm)).writeReg .W64 rt
            (AtomSep.decodeMemSizedPure .X64 false bs 0)) = some (pc + 4#64, rb')
        have hSpRd : (AtomSep.MachineRegs.ofState s).readReg64 .sp = s.sp := rfl
        rw [hSpRd, hWord]; rfl
      · change some (pc + 4#64,
          (AtomSep.MachineRegs.ofState s).writeReg .W64 rt
            (AtomSep.decodeMemSizedPure .X64 false bs 0)) = some (pc + 4#64, rb')
        rw [hWord]; rfl
      · change some (pc + 4#64,
          (AtomSep.MachineRegs.ofState s).writeReg .W64 rt
            (AtomSep.decodeMemSizedPure .X64 false bs 0)) = some (pc + 4#64, rb')
        rw [hWord]; rfl
    have hStep := arm64_step_mem_read_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
      (nextPc := pc + 4#64) (ea := ea)
      (insn := .ldr .W64 .X64 false rt addr) (s := s) (rb' := rb') (dq := .full)
      (width := 8) (bs := bs) (tr := tr) hSpAligned hHad hLenBs hFin hEff hDitCov hEffCt
    exact arm64_wpAtEffAt_conseq_frame
      (by simp only [AtomSep.sepConj_assoc]; exact AtomSep.Entails.rfl)
      hStep
      AtomSep.Entails.rfl
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  let fs1 : FrameState Arm64Loc := { fs with spOffset := newSpOff }
  have hStateProps : ∀ (val : BitVec 64),
      let rb' := rb1.writeReg .W64 rt val
      let s' := arm64ApplyRegs rb' s
      (∀ l', l' ≠ .sp → Arm64Loc.readLoc s' l' =
          if l' = l then .int .w64 val else Arm64Loc.readLoc s l') ∧
      (isPost = false → ∀ l', Arm64Loc.readLoc s' l' =
          if l' = l then .int .w64 val else Arm64Loc.readLoc s l') ∧
      s'.sp = fs.entrySp + intToBv64 newSpOff ∧
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (if isPost then
          @LocMap.kill Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap l) .sp
        else @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l) env s' := by
    intro val rb' s'
    let s1 := arm64ApplyRegs rb1 s
    have hS'Eq : s' = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg .W64 rt val) s1 := by
      simp only [s', s1, rb', arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
    have hReadS1NeSp : ∀ l', l' ≠ .sp → Arm64Loc.readLoc s1 l' = Arm64Loc.readLoc s l' := by
      intro l' hNe
      rcases hAddr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp only [s1, rb1, ↓reduceIte, readLoc_applyRegs_writeReg64_sp, hNe]
      · simp only [s1, rb1, Bool.false_eq_true, ↓reduceIte]
        exact readLoc_arm64ApplyRegs_ofState s l'
    have hReadNeSp : ∀ l', l' ≠ .sp → Arm64Loc.readLoc s' l' =
        if l' = l then .int .w64 val else Arm64Loc.readLoc s l' := by
      intro l' hNe
      rw [hS'Eq, readLoc_applyRegs_writeReg_gpr s1 .W64 rt val l hLoc l']
      by_cases hEq : l' = l
      · simp [hEq]
      · simp [hEq, hReadS1NeSp l' hNe]
    have hReadNoPost : isPost = false → ∀ l', Arm64Loc.readLoc s' l' =
        if l' = l then .int .w64 val else Arm64Loc.readLoc s l' := by
      intro hF l'
      simp only [s', rb', rb1, hF, Bool.false_eq_true, ↓reduceIte]
      exact readLoc_applyRegs_writeReg_gpr s .W64 rt val l hLoc l'
    have hSp' : s'.sp = fs.entrySp + intToBv64 newSpOff := by
      rw [hS'Eq, arm64ApplyRegs_sp, writeReg_ofState_sp_pres s1 .W64 rt val hNotSp]
      rcases hAddr with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · simp only [s1, rb1, ↓reduceIte, arm64ApplyRegs_sp, AtomSep.MachineRegs.writeReg64,
          AtomSep.MachineRegs.ofState]
        exact hSpImm
      · simp only [s1, rb1, Bool.false_eq_true, ↓reduceIte, arm64ApplyRegs_sp,
          AtomSep.MachineRegs.ofState]
        exact hSp
    have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (if isPost then
          @LocMap.kill Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap l) .sp
        else @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l) env s' := by
      rcases hAddr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp only [↓reduceIte]
        intro l' v hLu'
        by_cases hEqSp : l' = .sp
        · subst hEqSp; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu'; cases hLu'
        · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEqSp] at hLu'
          by_cases hEqL : l' = l
          · subst hEqL; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu'; cases hLu'
          · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEqL] at hLu'
            simp only [hReadNeSp l' hEqSp, hEqL, ↓reduceIte]; exact hMatch l' v hLu'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro l' v hLu'
        by_cases hEqL : l' = l
        · subst hEqL; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu'; cases hLu'
        · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEqL] at hLu'
          simp only [hReadNoPost rfl l', hEqL, ↓reduceIte]; exact hMatch l' v hLu'
    exact ⟨hReadNeSp, hReadNoPost, hSp', hMatch'⟩
  simp only [reloadSingleReg, hLoc] at hRel
  split at hRel
  · rename_i hCond
    cases hRel
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨hNoSlot, hLocX30⟩, hRetSpilled⟩
    have hRetEqSp : st.retState = .spilled eaOff .w64 :=
      savedLocState_beq_spilled hRetSpilled
    subst hLocX30
    let val := fs.retAddr
    let bs := AsmCore.leBytes64 val
    let rb' := rb1.writeReg .W64 rt val
    let s' := arm64ApplyRegs rb' s
    let tr' := tr ++ (.pc pc :: [.memRead ea 8])
    obtain ⟨hReadNeSp, hReadNoPost, hSp', hMatch'⟩ := hStateProps val
    have hRetToPts : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ⊢
        AtomSep.ptsTo ea .full bs := by
      rw [hRetEqSp]
      simp only [retAddrRes, hNoSlot, Bool.false_eq_true, ↓reduceIte, Val.encodeLE, Val.as64, fs0, ea]
      exact AtomSep.Entails.rfl
    ipm have hPtsRet consuming hRet by hRetToPts
    have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st.savedMap s' =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
      (preservedMap_interp_spOffset_indep fs newSpOff st.spOffset st.savedMap s').trans <|
        preservedMap_interp_ext_state fs0 st.savedMap s s' (fun l' hIn => by
          have hNeX30 : l' ≠ .x30 := by intro hEq; subst hEq; rw [hIn] at hNotIn; cases hNotIn
          by_cases hEqSp : l' = .sp
          · subst hEqSp
            rcases hAddr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
            · have hF := hSpNotIn rfl; rw [hIn] at hF; cases hF
            · rw [hReadNoPost rfl .sp]; simp only [hNeX30, ↓reduceIte]
          · rw [hReadNeSp l' hEqSp]; simp only [hNeX30, ↓reduceIte])
    have hPost :
        ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
          AtomSep.ptsTo ea .full bs) ∗
         PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s) ⊢
        (∃ₛ s1 : _root_.Arm64.State, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
          ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 8⌝ ∗
            L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs1
              (if isPost then
                @LocMap.kill Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x30) .sp
              else @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x30)
              st.savedMap .inReg env tr1 s1 ∗
            AtomSep.ptsTo ea .full bs1) := by
      ipm enter as [[hSt', hLeak', hPts], hPres0]
      ipm goal exists s'
      ipm goal exists tr'
      ipm goal exists bs
      dsimp only [L1StepRel, FrameState.currentSp]
      rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
        arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPresEq]
      simp only [retAddrRes, hNoSlot, Bool.false_eq_true, ↓reduceIte,
        arm64L0Machine_lrLoc?, arm64L0Machine_readLoc, arm64V4Arch_logic_pure]
      ipm frame!
      ipm goal pure
      rw [hReadNeSp .x30 (by intro h; cases h)]; simp [val, fs1]
    have hMain := L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr)
      AtomSep.Entails.rfl
      (hStepHelper val (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s))
      hPost
    ipm goal apply by hMain
    cases lm <;> (dsimp only [fs0, fs1, ea]; ipm frame!)
  · split at hRel
    · rename_i _ hLu
      cases hRel
      have hLuEq := optSavedLocState_beq_spilled hLu
      have hTyL : (fs.savedPreserved l).ty = .int .w64 := by
        rw [hSavedTy l, locTy_of_arm64GprLoc? hLoc]
      have hSavedInt : ∃ val : BitVec 64, fs.savedPreserved l = .int .w64 val := by
        cases hV : fs.savedPreserved l with
        | int w v =>
            rw [hV] at hTyL
            cases w <;> simp [Val.ty] at hTyL
            exact ⟨v, rfl⟩
        | v128 _ => rw [hV] at hTyL; simp [Val.ty] at hTyL
        | bool _ => rw [hV] at hTyL; simp [Val.ty] at hTyL
      rcases hSavedInt with ⟨val, hValEq⟩
      let bs := AsmCore.leBytes64 val
      let rb' := rb1.writeReg .W64 rt val
      let s' := arm64ApplyRegs rb' s
      let tr' := tr ++ (.pc pc :: [.memRead ea 8])
      obtain ⟨hReadNeSp, hReadNoPost, hSp', hMatch'⟩ := hStateProps val
      have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st.retState s' =
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
        (retAddrRes_spOffset_indep cc fs newSpOff st.spOffset st.retState s').trans <|
          retAddrRes_ext_state cc fs0 st.retState s s' (fun hC hRetIn => by
            have hNe : Arm64Loc.x30 ≠ l := by
              intro hEq; subst hEq; simp [retAddrDisjoint, hC, hRetIn] at hRetD
            rw [hReadNeSp .x30 (by intro h; cases h)]; simp [hNe])
      have hBorrow := preservedMap_reload_borrow useTpidr fs0 st.savedMap l eaOff s s'
        hLuEq hNotIn
        (fun l' hNe hIn' => by
          by_cases hEqSp : l' = .sp
          · subst hEqSp
            rcases hAddr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
            · have hF := hSpNotIn rfl; rw [hIn'] at hF; cases hF
            · rw [hReadNoPost rfl .sp]; simp only [hNe, ↓reduceIte]
          · rw [hReadNeSp l' hEqSp]; simp only [hNe, ↓reduceIte])
        (by rw [hReadNeSp l hLocNeSp]; simp [fs0, hValEq])
      have hValEq0 : fs0.savedPreserved l = .int .w64 val := hValEq
      rw [hValEq0] at hBorrow
      simp only [Val.encodeLE, Val.as64, fs0] at hBorrow
      ipm have [hPres', hPts] consuming hPres by hBorrow
      have hPresFs1 :
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1
            (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l .inReg) s' =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0
            (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l .inReg) s' :=
        preservedMap_interp_spOffset_indep fs newSpOff st.spOffset _ s'
      have hPost :
          ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
            AtomSep.ptsTo ea .full bs) ∗
           (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0
              (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l .inReg) s' ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s)) ⊢
          (∃ₛ s1 : _root_.Arm64.State, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
            ∃ₛ bs1 : List (BitVec 8),
              ⌜bs1.length = 8⌝ ∗
              L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs1
                (if isPost then
                  @LocMap.kill Arm64Loc arm64LocDecEq (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap l) .sp
                else @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l)
                (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l .inReg)
                st.retState env tr1 s1 ∗
              AtomSep.ptsTo ea .full bs1) := by
        ipm enter as [[hSt', hLeak', hPts'], [hPres1, hRet0]]
        ipm goal exists s'
        ipm goal exists tr'
        ipm goal exists bs
        dsimp only [L1StepRel, FrameState.currentSp]
        rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
          arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
          hRetEq, hPresFs1]
        ipm frame!
      have hMain := L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr)
        AtomSep.Entails.rfl
        (hStepHelper val
          (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0
            (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l .inReg) s' ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s))
        hPost
      ipm goal apply by hMain
      cases lm <;> (dsimp only [fs0, fs1, ea]; ipm frame!)
    · cases hRel

public theorem checkArm64EpilogueLdrReload_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64EpilogueLdrReload cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = 8⌝ ∗
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full bs) :=
  checkArm64EpilogueLdrReload_soundOpt true lm ctx cfg cc onExit pc insn st st' eaOff fs env tr s
    hChk hSpAl hSavedTy

/-- Soundness of SP-relative 1-op `allocaAddr 0` address computation (`checkSpAllocaAddrInsn`)
    for both `.erased` and `.traced` leak models under `fs.ab 0 = fs.entrySp + intToBv64 localBaseOff`. -/
public theorem checkSpAllocaAddrInsn_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSpAllocaAddrInsn cc localBaseOff insn st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
  have hForm : ∃ (op : AddSubOp) (rd : Reg) (imm12 : BitVec 12) (shift12 : Bool) (lm' : LocMap Arm64Loc),
      (op = .ADD ∨ op = .SUB) ∧
      insn = .addSubImm .W64 op rd .sp imm12 shift12 ∧
      rd ≠ .sp ∧
      let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
      let signedImm : Int := match op with | .SUB => -imm64.toInt | _ => imm64.toInt
      let off : Int := st.spOffset + signedImm - localBaseOff
      ops = [.pure (.allocaAddr 0 off) []] ∧
      checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 = some lm' ∧
      st' = { st with locMap := lm' } := by
    cases insn with
    | addSubImm w op rd rn imm12 shift12 =>
        cases w with
        | W32 => simp [checkSpAllocaAddrInsn] at hChk
        | W64 =>
            cases op with
            | ADD | SUB =>
                cases rn with
                | sp =>
                    cases rd with
                    | sp => simp [checkSpAllocaAddrInsn] at hChk
                    | xzr =>
                        simp only [checkSpAllocaAddrInsn, Option.ite_none_right_eq_some,
                          arm64OpsEq_iff] at hChk
                        rcases hChk with ⟨hOps, hChk⟩
                        cases hUpd : checkGprWriteUpdate cc st .xzr (LocMap.shift st.locMap 1) 0 with
                        | none => simp [hUpd] at hChk
                        | some lm' =>
                            simp only [hUpd, Option.some.injEq] at hChk
                            exact ⟨_, .xzr, imm12, shift12, lm', (by first | exact Or.inl rfl | exact Or.inr rfl),
                              rfl, (by intro h; cases h), hOps, hUpd, hChk.symm⟩
                    | gpr idx =>
                        simp only [checkSpAllocaAddrInsn, Option.ite_none_right_eq_some,
                          arm64OpsEq_iff] at hChk
                        rcases hChk with ⟨hOps, hChk⟩
                        cases hUpd : checkGprWriteUpdate cc st (.gpr idx) (LocMap.shift st.locMap 1) 0 with
                        | none => simp [hUpd] at hChk
                        | some lm' =>
                            simp only [hUpd, Option.some.injEq] at hChk
                            exact ⟨_, .gpr idx, imm12, shift12, lm', (by first | exact Or.inl rfl | exact Or.inr rfl),
                              rfl, (by intro h; cases h), hOps, hUpd, hChk.symm⟩
                | _ => simp [checkSpAllocaAddrInsn] at hChk
            | _ => cases rn <;> simp [checkSpAllocaAddrInsn] at hChk
    | _ => simp [checkSpAllocaAddrInsn] at hChk
  rcases hForm with ⟨op, rd, imm12, shift12, lm', hOp, rfl, _hNotSp, hOps, hUpd, rfl⟩
  intro envCtx cfg fs onExit env tr s k hAb
  rw [hOps]
  rcases hOp with rfl | rfl
  · let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
    let off : Int := st.spOffset + imm64.toInt - localBaseOff
    simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
      arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
      wpOps, wpOp, evalCorePureOp]
    ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hK]
    rcases hStepP with ⟨hMatch, hSp, hTls⟩
    have hAddr : fs.ab 0 + intToBv64 off = s.sp + imm64 :=
      allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm64 s hSp hAb
    let rb' := (AtomSep.MachineRegs.ofState s).writeReg .W64 rd (s.sp + imm64)
    have hEval : AtomSep.evalPureInstr? pc (.addSubImm .W64 .ADD rd .sp imm12 shift12)
        (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') := by
      change some (pc + 4#64,
        AtomSep.applyOptPState
          ((AtomSep.MachineRegs.ofState s).writeReg .W64 rd (s.sp + imm64)) none) =
        some (pc + 4#64, rb')
      rfl
    have hPure : AtomSep.Effects.isCtPureNoEff (.addSubImm .W64 .ADD rd .sp imm12 shift12) = true := rfl
    have hDitPres : ∀ u : _root_.Arm64.State,
        (execInstPure (.addSubImm .W64 .ADD rd .sp imm12 shift12) u).dit = u.dit :=
      AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl
    have hStep := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
      (insn := .addSubImm .W64 .ADD rd .sp imm12 shift12) (s := s) (rb' := rb') (tr := tr)
      hEval hPure hDitPres
    let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
    let env' := Val.int .w64 (fs.ab 0 + intToBv64 off) :: env
    have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (LocMap.shift st.locMap 1) env' s :=
      @LocMap.envMatches_shift_one _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
    have hVal0 : envGet env' 0 = .int .w64 (s.sp + imm64) := by
      simp [env', envGet, hAddr]
    have ⟨hMatch', hSp', hTls', hPres', hRet'⟩ :=
      checkGprWriteUpdate_sound useTpidr cc fs0 st .W64 rd (LocMap.shift st.locMap 1) lm' 0
        (s.sp + imm64) env' s hUpd hMatchShift hVal0
    let s' := arm64ApplyRegs rb' s
    have hPost :
        ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
         (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗ k env')) ⊢
        (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env1 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0
            lm' st.savedMap st.retState env1 tr1 s1 ∗
          k env1) := by
      ipm enter as [[hSt', hLeak'], [hPres0, hRet0, hK0]]
      ipm goal exists s'
      ipm goal exists env'
      ipm goal exists (tr ++ [.pc pc])
      dsimp only [L1StepRel, FrameState.currentSp]
      rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
        arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPres', hRet']
      ipm frame!
      ipm goal pure
      exact ⟨hMatch', hSp'.trans hSp, hTls'.trans hTls⟩
    have hMain := arm64_wpAtEffAt_conseq_frame
      (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗ k env')
      AtomSep.Entails.rfl hStep hPost
    ipm goal apply by hMain
    dsimp only [fs0, env', off, imm64, intToBv64]
    ipm frame!
  · let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
    let off : Int := st.spOffset + -imm64.toInt - localBaseOff
    simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
      arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
      wpOps, wpOp, evalCorePureOp]
    ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hK]
    rcases hStepP with ⟨hMatch, hSp, hTls⟩
    have hAddr : fs.ab 0 + intToBv64 off = s.sp - imm64 := by
      simp only [off]
      rw [hAb, hSp, BitVec.add_assoc, ← intToBv64_add]
      have hInt : localBaseOff + (st.spOffset + -imm64.toInt - localBaseOff) =
          st.spOffset + (-imm64.toInt) := by omega
      rw [hInt, intToBv64_add]
      have hNeg : intToBv64 (-imm64.toInt) = -imm64 := by
        simp [intToBv64, BitVec.ofInt_neg, BitVec.ofInt_toInt]
      rw [hNeg, ← BitVec.add_assoc, BitVec.sub_eq_add_neg]
    let rb' := (AtomSep.MachineRegs.ofState s).writeReg .W64 rd (s.sp - imm64)
    have hEval : AtomSep.evalPureInstr? pc (.addSubImm .W64 .SUB rd .sp imm12 shift12)
        (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') := by
      change some (pc + 4#64,
        AtomSep.applyOptPState
          ((AtomSep.MachineRegs.ofState s).writeReg .W64 rd (s.sp - imm64)) none) =
        some (pc + 4#64, rb')
      rfl
    have hPure : AtomSep.Effects.isCtPureNoEff (.addSubImm .W64 .SUB rd .sp imm12 shift12) = true := rfl
    have hDitPres : ∀ u : _root_.Arm64.State,
        (execInstPure (.addSubImm .W64 .SUB rd .sp imm12 shift12) u).dit = u.dit :=
      AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl
    have hStep := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
      (insn := .addSubImm .W64 .SUB rd .sp imm12 shift12) (s := s) (rb' := rb') (tr := tr)
      hEval hPure hDitPres
    let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
    let env' := Val.int .w64 (fs.ab 0 + intToBv64 off) :: env
    have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (LocMap.shift st.locMap 1) env' s :=
      @LocMap.envMatches_shift_one _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
    have hVal0 : envGet env' 0 = .int .w64 (s.sp - imm64) := by
      simp [env', envGet, hAddr]
    have ⟨hMatch', hSp', hTls', hPres', hRet'⟩ :=
      checkGprWriteUpdate_sound useTpidr cc fs0 st .W64 rd (LocMap.shift st.locMap 1) lm' 0
        (s.sp - imm64) env' s hUpd hMatchShift hVal0
    let s' := arm64ApplyRegs rb' s
    have hPost :
        ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
         (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗ k env')) ⊢
        (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env1 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0
            lm' st.savedMap st.retState env1 tr1 s1 ∗
          k env1) := by
      ipm enter as [[hSt', hLeak'], [hPres0, hRet0, hK0]]
      ipm goal exists s'
      ipm goal exists env'
      ipm goal exists (tr ++ [.pc pc])
      dsimp only [L1StepRel, FrameState.currentSp]
      rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
        arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPres', hRet']
      ipm frame!
      ipm goal pure
      exact ⟨hMatch', hSp'.trans hSp, hTls'.trans hTls⟩
    have hMain := arm64_wpAtEffAt_conseq_frame
      (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗ k env')
      AtomSep.Entails.rfl hStep hPost
    ipm goal apply by hMain
    dsimp only [fs0, env', off, imm64, intToBv64]
    ipm frame!

public theorem checkSpAllocaAddrInsn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSpAllocaAddrInsn cc localBaseOff insn st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      (l1Ctx arm64L0Machine lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') :=
  checkSpAllocaAddrInsn_soundOpt true lm ctx cc localBaseOff pc insn st st' ops hChk
private theorem arm64_emitLeak_memRead_weaken (lm : LeakModel) (ea : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak lm (.memRead ea w) ⊢
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits w.bytes) := by
  cases lm with
  | erased => simp only [arm64V4Arch_emitLeak_erased]; exact AtomSep.Entails.rfl
  | traced =>
      simp only [arm64V4Arch_emitLeak_traced_memRead]
      exact AtomSep.sepConj_elim_left _ _

private theorem arm64_emitLeak_memWrite_weaken (lm : LeakModel) (ea : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak lm (.memWrite ea w) ⊢
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits w.bytes) := by
  cases lm with
  | erased => simp only [arm64V4Arch_emitLeak_erased]; exact AtomSep.Entails.rfl
  | traced =>
      simp only [arm64V4Arch_emitLeak_traced_memWrite]
      exact AtomSep.sepConj_elim_left _ _

private theorem arm64_memCred_pair (lm : LeakModel) (n : Nat) :
    ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n) ∗
     (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n)) ⊢
    (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits (n + n)) := by
  cases lm with
  | erased => exact AtomSep.sepConj_elim_left _ _
  | traced =>
      rw [AtomSep.memCredits_add n n]
      exact AtomSep.Entails.rfl

private theorem arm64_ptsTo_pair_wand_extract_n
    (lm : LeakModel) (n : Nat) (hn : n ≤ 16)
    {ea : BitVec 64} {dq1 : AtomSep.Dfrac} {bs1 : List (BitVec 8)}
    {Q : AtomSep.Dfrac → List (BitVec 8) → AtomSep.SepProp}
    (hlen1 : bs1.length = n) :
    (AtomSep.ptsTo ea dq1 bs1 ∗
      (AtomSep.ptsTo ea dq1 bs1 -∗
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n) ∗
          ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
            ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2 ∗ Q dq2 bs2))) ⊢
    (AtomSep.ptsTo ea dq1 bs1 ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n) ∗
      ∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
        ⌜bs2.length = n⌝ ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2 ∗
        (AtomSep.ptsTo ea dq1 bs1 -∗ Q dq2 bs2)) := by
  have hle1 : bs1.length ≤ 2 ^ 64 := by omega
  have hle2 : n ≤ 2 ^ 64 := by omega
  have hdisj : ∀ a : BitVec 64, (a - ea).toNat < bs1.length →
      ¬ (a - (ea + BitVec.ofNat 64 n)).toNat < n := by
    simpa [hlen1] using disjoint_ea_add_n ea n hn
  cases lm with
  | erased =>
      exact AtomSep.ptsTo_disjoint_wand_extract_exists
        (R2 := AtomSep.emp) (Q := Q) hle1 hle2 hdisj
  | traced =>
      exact AtomSep.ptsTo_disjoint_wand_extract_exists
        (R2 := AtomSep.memCredits n) (Q := Q) hle1 hle2 hdisj

private theorem arm64_wpAtEffAt_ptsToWritable_extract_n
    {useTpidr : Bool} (lm : LeakModel) (n : Nat) (hn : n ≤ 16)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc ea : BitVec 64} {newBs1 : List (BitVec 8)}
    {Q Qpost : AtomSep.SepProp}
    (hlen1 : newBs1.length = n) :
    (wpWritable arm64V4Arch.logic ea n ∗
      (AtomSep.ptsTo ea .full newBs1 -∗
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n) ∗
          |==> (wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 n) n ∗ Q))) ∗
      ((wpWritable arm64V4Arch.logic ea n ∗
        (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits n) ∗
        wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 n) n ∗
        (AtomSep.ptsTo ea .full newBs1 -∗ |==> Q)) -∗
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost)) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Qpost := by
  unfold L0Machine.wpAtEffAt
  rw [arm64L0MachineOpt_wpAtEff_eq, wpWritable_eq_ptsToWritable, wpWritable_eq_ptsToWritable]
  have hle : n ≤ 2 ^ 64 := by omega
  cases lm with
  | erased =>
      exact AtomSep.Effects.wpAtEff_ptsToWritable_disjoint_wand_extract_bupd
        (R2 := AtomSep.emp) (Q := Q) hlen1 hle hle (disjoint_ea_add_n ea n hn)
  | traced =>
      exact AtomSep.Effects.wpAtEff_ptsToWritable_disjoint_wand_extract_bupd
        (R2 := AtomSep.memCredits n) (Q := Q) hlen1 hle hle (disjoint_ea_add_n ea n hn)

private theorem wpWritable_to_uninit_local (a : BitVec 64) (n : Nat) :
    wpWritable arm64V4Arch.logic a n ⊢ |==> AtomSep.ptsToUninit a n := by
  change (AtomSep.ptsToUninit a n ∨ₛ ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ AtomSep.ptsTo a .full bs) ⊢ _
  refine AtomSep.sepOr_elim (AtomSep.bupd_intro _) ?_
  apply AtomSep.sepExists_elim; intro bs
  refine AtomSep.pure_sepConj_elim_left fun hlen => ?_
  subst hlen
  exact AtomSep.ptsTo_uninit_of_full a bs

private theorem wpWritable_pair_to_combined_local (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    (wpWritable arm64V4Arch.logic a n ∗
      wpWritable arm64V4Arch.logic (a + BitVec.ofNat 64 n) m) ⊢
      |==> wpWritable arm64V4Arch.logic a (n + m) := by
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono (wpWritable_to_uninit_local a n)
      (wpWritable_to_uninit_local (a + BitVec.ofNat 64 n) m)) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_sepConj _ _) ?_
  rw [← AtomSep.ptsToUninit_add h]
  refine AtomSep.bupd_mono ?_
  exact AtomSep.sepOr_intro_left _ _

private theorem arm64_wpAtEffAt_bupd_elim_local
    {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P Q : AtomSep.SepProp}
    (h : P ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q) :
    (|==> P) ⊢ (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc Q := by
  refine AtomSep.Entails.trans (AtomSep.bupd_mono h) ?_
  simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq]
  exact (AtomSep.Effects.instElimBupdWpAtEff onExit pc _).1

private theorem readLoc_applyRegs_writeVReg128_local
    (s : _root_.Arm64.State) (vt : VReg) (v : BitVec 128) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeVReg128 vt v) s) l =
      Arm64Loc.readLoc (Arm64Loc.writeLoc s (Arm64Loc.ofVReg vt) (.v128 v)) l := by
  have hBit : BitVec.ofNat 5 vt.toNat = vt := by
    apply BitVec.eq_of_toNat_eq; simp
  have hEq : (AtomSep.MachineRegs.ofState s).writeVReg128 vt v =
      AtomSep.MachineRegs.ofState (Arm64Loc.writeLoc s (Arm64Loc.ofVReg vt) (.v128 v)) := by
    simp only [Arm64Loc.ofVReg, Arm64Loc.writeLoc, hBit, Val.as128,
      AtomSep.MachineRegs.ofState_writeVReg128]
  rw [arm64ApplyRegs_readLoc, hEq, Arm64Loc.readMachineRegs_ofState]

private theorem word32OfBytesLE_append_exact (bs1 bs2 : List (BitVec 8)) (h : bs1.length = 4) :
    AsmCore.word32OfBytesLE (bs1 ++ bs2) 0 = AsmCore.word32OfBytesLE bs1 0 ∧
    AsmCore.word32OfBytesLE (bs1 ++ bs2) 4 = AsmCore.word32OfBytesLE bs2 0 := by
  match bs1, h with
  | [b0, b1, b2, b3], _ =>
      exact ⟨rfl, rfl⟩

private theorem word128OfBytesLE_append_exact (bs1 bs2 : List (BitVec 8)) (h : bs1.length = 16) :
    AsmCore.word128OfBytesLE (bs1 ++ bs2) 0 = AsmCore.word128OfBytesLE bs1 0 ∧
    AsmCore.word128OfBytesLE (bs1 ++ bs2) 16 = AsmCore.word128OfBytesLE bs2 0 := by
  have h1 : bs1 = AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs1 0) := by
    have hTake := (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs1) (off := 0) (by omega)).symm
    simpa [← h] using hTake
  constructor
  · conv => lhs; rw [h1]
    exact AtomSep.word128OfBytesLE_append_leBytes128_zero _ bs2
  · rw [h1]
    exact AtomSep.word128OfBytesLE_append_leBytes128_sixteen _ bs2

private theorem decodeSimdSizedPure_append_exact (sz : SimdMemSize) (bs1 bs2 : List (BitVec 8))
    (h : bs1.length = sz.bytes) :
    AtomSep.decodeSimdSizedPure sz (bs1 ++ bs2) 0 = AtomSep.decodeSimdSizedPure sz bs1 0 ∧
    AtomSep.decodeSimdSizedPure sz (bs1 ++ bs2) sz.bytes = AtomSep.decodeSimdSizedPure sz bs2 0 := by
  cases sz with
  | B8 =>
      match bs1, h with
      | [b0], _ => exact ⟨rfl, rfl⟩
  | H16 =>
      match bs1, h with
      | [b0, b1], _ => exact ⟨rfl, rfl⟩
  | S32 =>
      match bs1, h with
      | [b0, b1, b2, b3], _ => exact ⟨rfl, rfl⟩
  | D64 =>
      match bs1, h with
      | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨rfl, rfl⟩
  | Q128 =>
      exact word128OfBytesLE_append_exact bs1 bs2 h

private theorem spAllocaSimdMemW_bytes (sz : SimdMemSize) :
    (spAllocaSimdMemW sz).bytes = sz.bytes := by
  cases sz <;> rfl

private theorem spAllocaSimdMemW_bytes_le (sz : SimdMemSize) :
    sz.bytes ≤ 16 := by
  cases sz <;> decide

private def spAllocaScalarW : SimdMemSize → W
  | .B8 => .w8
  | .H16 => .w16
  | .S32 => .w32
  | .D64 => .w64
  | .Q128 => .w64

private theorem spAllocaV128FromRawId_table {sz : SimdMemSize} {rid : RawId}
    (h : spAllocaV128FromRawId? sz = some rid) :
    arm64RawTable rid = some (.pureDet, .ditSafe, [.v128]) := by
  cases sz <;> simp only [spAllocaV128FromRawId?, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> rfl

private theorem spAllocaV128FromRawId_rel (cfg : Arm64CallCfg) {sz : SimdMemSize} {rid : RawId}
    (h : spAllocaV128FromRawId? sz = some rid) (bs : List (BitVec 8)) :
    arm64RawRel cfg rid [Val.decodeLE (spAllocaSimdMemW sz) bs]
      [.v128 (AtomSep.decodeSimdSizedPure sz bs 0)] := by
  cases sz <;> simp only [spAllocaV128FromRawId?, Option.some.injEq, reduceCtorEq] at h <;>
    subst h
  · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w8 _)
  · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w16 _)
  · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w32 _)
  · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w64 _)

private theorem spAllocaV128ToRawId_table {sz : SimdMemSize} {rid : RawId}
    (h : spAllocaV128ToRawId? sz = some rid) :
    arm64RawTable rid = some (.pureDet, .ditSafe, [.int (spAllocaScalarW sz)]) := by
  cases sz <;> simp only [spAllocaV128ToRawId?, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> rfl

private theorem spAllocaV128ToRawId_rel (cfg : Arm64CallCfg) {sz : SimdMemSize} {rid : RawId}
    (h : spAllocaV128ToRawId? sz = some rid) (v : BitVec 128) :
    arm64RawRel cfg rid [.v128 v]
      [.int (spAllocaScalarW sz) (v.truncate (spAllocaScalarW sz).bits)] := by
  cases sz <;> simp only [spAllocaV128ToRawId?, Option.some.injEq, reduceCtorEq] at h <;>
    subst h
  · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w8 v)
  · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w16 v)
  · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w32 v)
  · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w64 v)

private theorem spAllocaV128ToRawId_encodeLE {sz : SimdMemSize} {rid : RawId}
    (h : spAllocaV128ToRawId? sz = some rid) (v : BitVec 128) :
    Val.encodeLE (spAllocaSimdMemW sz)
      (.int (spAllocaScalarW sz) (v.truncate (spAllocaScalarW sz).bits)) =
    AtomSep.encodeSimdSizedPure sz v := by
  cases sz <;> simp only [spAllocaV128ToRawId?, Option.some.injEq, reduceCtorEq] at h <;> rfl

private theorem arm64_ldp32_pair_wp_2dq
    (useTpidr : Bool) (lm : LeakModel)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {rt1 rt2 : Reg} {addr : AddrMode}
    {s : _root_.Arm64.State} {dq1 dq2 : AtomSep.Dfrac}
    {bs1 bs2 : List (BitVec 8)} {tr : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hea : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea)
    (hnoWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 = none)
    (hlen1 : bs1.length = 4) (hlen2 : bs2.length = 4) :
    let rb := AtomSep.MachineRegs.ofState s
    let v1 := (AsmCore.word32OfBytesLE bs1 0).zeroExtend 64
    let v2 := (AsmCore.word32OfBytesLE bs2 0).zeroExtend 64
    let rb' := (rb.writeReg .W32 rt1 v1).writeReg .W32 rt2 v2
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldp .W32 false rt1 rt2 addr) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + 4#64) dq2 bs2) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea 4, .memRead (ea + 4#64) 4]) ∗
          AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + 4#64) dq2 bs2) := by
  dsimp only
  rcases hAddr : AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr with ⟨ea0, wb0⟩
  simp only [hAddr] at hea hnoWb
  subst hea; subst hnoWb
  obtain ⟨hW1, hW2⟩ := word32OfBytesLE_append_exact bs1 bs2 hlen1
  let rb := AtomSep.MachineRegs.ofState s
  let v1 := (AsmCore.word32OfBytesLE bs1 0).zeroExtend 64
  let v2 := (AsmCore.word32OfBytesLE bs2 0).zeroExtend 64
  let rb' := (rb.writeReg .W32 rt1 v1).writeReg .W32 rt2 v2
  have hSpMem : AtomSep.checkMemSPAligned (.ldp .W32 false rt1 rt2 addr) rb = true := by
    simpa [AtomSep.checkMemSPAligned, rb] using hsp
  have hHad : AtomSep.evalMemReadAddr? pc (.ldp .W32 false rt1 rt2 addr) rb = some (ea0, 8) := by
    dsimp only [AtomSep.evalMemReadAddr?, rb]; rw [hAddr]; rfl
  have hLen8 : (bs1 ++ bs2).length = 8 := by simp [hlen1, hlen2]
  have hFin : AtomSep.evalMemReadFinish? pc (.ldp .W32 false rt1 rt2 addr) rb (bs1 ++ bs2) =
      some (pc + 4#64, rb') := by
    dsimp only [AtomSep.evalMemReadFinish?, rb, rb']
    rw [hAddr]
    simp only [AtomSep.applyAddrWritebackPure, MemWidth.bytes, AtomSep.decodeMemSizedPure,
      Bool.false_eq_true, ↓reduceIte, hW1, hW2, v1, v2]
  have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldp .W32 false rt1 rt2 addr) rb =
      some [.memRead ea0 4, .memRead (ea0 + 4#64) 4] := by
    dsimp only [AtomSep.Effects.evalMemReadEff?, rb]; rw [hAddr]; rfl
  have hOff4 : BitVec.ofNat 64 bs1.length = 4#64 := by rw [hlen1]
  cases lm with
  | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
        arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [[hEffI, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, hPts1, hPts2]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_read_pair_mem_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) hAlign hDecWord hSpMem hHad hLen8 hFin hEff
      rw [hOff4] at hstep
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint 8
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent 8) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + 4#64) dq2 bs2)) ∗
           arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            AtomSep.emp ∗
            AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + 4#64) dq2 bs2) := by
        ipm enter as [[_, [hRegs', hPts1', hPts2']], hTp]
        ipm frame!
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      dsimp only [rb]
      ipm frame!
  | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
        arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEffI, hDit, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], hPts1, hPts2]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_read_pair_ct_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) (dqDit := .discarded) (ct0 := tr)
        hAlign hDecWord hSpMem hHad hLen8 hFin hEff rfl
      rw [hOff4] at hstep
      have hPost :
          (((AtomSep.effectsIgnored ∗
            AtomSep.ctTraceOwn (tr ++ [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4]) ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent 8) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + 4#64) dq2 bs2)) ∗
           arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4]) ∗
             ⌜AsmCore.ctTrace? (tr ++ [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4]) =
               some (tr ++ [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4])⌝) ∗
            AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + 4#64) dq2 bs2) := by
        ipm enter as [[[_, hCt', _, _], [hRegs', hPts1', hPts2']], hTp]
        ipm frame!
        ipm goal pure
        have hEffCt : AsmCore.ctTrace?
            ([.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4] : List (AsmCore.Effect RegWidth)) =
            some [.pc pc, .memRead ea0 4, .memRead (ea0 + 4#64) 4] := rfl
        exact AtomSep.Effects.ctTrace?_append_some hTr hEffCt
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      dsimp only [rb]
      ipm frame!

private theorem arm64_ldpSimd_pair_wp_2dq
    (useTpidr : Bool) (lm : LeakModel) (sz : SimdMemSize)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {vt1 vt2 : VReg} {addr : AddrMode}
    {s : _root_.Arm64.State} {dq1 dq2 : AtomSep.Dfrac}
    {bs1 bs2 : List (BitVec 8)} {tr : List (AsmCore.Effect RegWidth)}
    (hsp : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hea : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea)
    (hnoWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 = none)
    (hlen1 : bs1.length = sz.bytes) (hlen2 : bs2.length = sz.bytes) :
    let rb := AtomSep.MachineRegs.ofState s
    let step := BitVec.ofNat 64 sz.bytes
    let v1 := AtomSep.decodeSimdSizedPure sz bs1 0
    let v2 := AtomSep.decodeSimdSizedPure sz bs2 0
    let rb' := (rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc (.ldpSimd sz vt1 vt2 addr) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits (sz.bytes + sz.bytes)) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + step) dq2 bs2) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memRead ea sz.bytes, .memRead (ea + step) sz.bytes]) ∗
          AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + step) dq2 bs2) := by
  dsimp only
  rcases hAddr : AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr with ⟨ea0, wb0⟩
  simp only [hAddr] at hea hnoWb
  subst hea; subst hnoWb
  obtain ⟨hW1, hW2⟩ := decodeSimdSizedPure_append_exact sz bs1 bs2 hlen1
  let rb := AtomSep.MachineRegs.ofState s
  let step := BitVec.ofNat 64 sz.bytes
  let v1 := AtomSep.decodeSimdSizedPure sz bs1 0
  let v2 := AtomSep.decodeSimdSizedPure sz bs2 0
  let rb' := (rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2
  have hSpMem : AtomSep.checkMemSPAligned (.ldpSimd sz vt1 vt2 addr) rb = true := by
    simpa [AtomSep.checkMemSPAligned, rb] using hsp
  have hHad : AtomSep.evalMemReadAddr? pc (.ldpSimd sz vt1 vt2 addr) rb = some (ea0, sz.bytes + sz.bytes) := by
    have h2 : 2 * sz.bytes = sz.bytes + sz.bytes := by omega
    rw [← h2]
    cases sz <;> simp [AtomSep.evalMemReadAddr?, rb, hAddr]
  have hLenPair : (bs1 ++ bs2).length = sz.bytes + sz.bytes := by simp [hlen1, hlen2]
  have hFin : AtomSep.evalMemReadFinish? pc (.ldpSimd sz vt1 vt2 addr) rb (bs1 ++ bs2) =
      some (pc + 4#64, rb') := by
    dsimp only [AtomSep.evalMemReadFinish?, rb, rb']
    rw [hAddr]
    simp only [AtomSep.applyAddrWritebackPure, hW1, hW2, v1, v2]
  have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldpSimd sz vt1 vt2 addr) rb =
      some [.memRead ea0 sz.bytes, .memRead (ea0 + step) sz.bytes] := by
    dsimp only [AtomSep.Effects.evalMemReadEff?, rb]; rw [hAddr]
  have hOffStep : BitVec.ofNat 64 bs1.length = step := by rw [hlen1]
  cases lm with
  | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
        arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [[hEffI, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _, [hRegs, hTpidr], _, hPts1, hPts2]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_read_pair_mem_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) hAlign hDecWord hSpMem hHad hLenPair hFin hEff
      rw [hOffStep] at hstep
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint (sz.bytes + sz.bytes)
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent (sz.bytes + sz.bytes)) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + step) dq2 bs2)) ∗
           arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            AtomSep.emp ∗
            AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + step) dq2 bs2) := by
        ipm enter as [[_, [hRegs', hPts1', hPts2']], hTp]
        ipm frame!
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      dsimp only [rb]
      ipm frame!
  | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
        arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEffI, hDit, exists word, [pure hDecP, hCode], hCred, [hRegs, hTpidr], [hCt, pure hTr], hPts1, hPts2]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_read_pair_ct_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) (dqDit := .discarded) (ct0 := tr)
        hAlign hDecWord hSpMem hHad hLenPair hFin hEff rfl
      rw [hOffStep] at hstep
      have hPost :
          (((AtomSep.effectsIgnored ∗
            AtomSep.ctTraceOwn (tr ++ [.pc pc, .memRead ea0 sz.bytes, .memRead (ea0 + step) sz.bytes]) ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent (sz.bytes + sz.bytes)) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + step) dq2 bs2)) ∗
           arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ [.pc pc, .memRead ea0 sz.bytes, .memRead (ea0 + step) sz.bytes]) ∗
             ⌜AsmCore.ctTrace? (tr ++ [.pc pc, .memRead ea0 sz.bytes, .memRead (ea0 + step) sz.bytes]) =
               some (tr ++ [.pc pc, .memRead ea0 sz.bytes, .memRead (ea0 + step) sz.bytes])⌝) ∗
            AtomSep.ptsTo ea0 dq1 bs1 ∗ AtomSep.ptsTo (ea0 + step) dq2 bs2) := by
        ipm enter as [[[_, hCt', _, _], [hRegs', hPts1', hPts2']], hTp]
        ipm frame!
        ipm goal pure
        have hEffCt : AsmCore.ctTrace?
            ([.pc pc, .memRead ea0 sz.bytes, .memRead (ea0 + step) sz.bytes] : List (AsmCore.Effect RegWidth)) =
            some [.pc pc, .memRead ea0 sz.bytes, .memRead (ea0 + step) sz.bytes] := rfl
        exact AtomSep.Effects.ctTrace?_append_some hTr hEffCt
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      dsimp only [rb]
      ipm frame!

private theorem wpOp_isaRaw_ditSafe_elim_local (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (r : RawId) (eff : RawEffect) (retTy : Ty) (argVar : VarId) (env : List Val)
    (outVal : Val) (k : List Val → AtomSep.SepProp)
    (hTab : arm64RawTable r = some (eff, .ditSafe, [retTy]))
    (hRel : arm64RawRel cfg r [envGet env argVar] [outVal]) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.isaRaw r [argVar]) env k ⊢
      k (outVal :: env) := by
  have hwp :
      wpOp arm64V4Arch lm envCtx cfg ab onExit (.isaRaw r [argVar]) env k =
        (∀ₛ outs : List Val,
          ⌜arm64RawRel cfg r [envGet env argVar] outs ∧ outs.length = 1⌝ -∗
            k (outs.reverse ++ env)) := by
    cases lm <;> simp only [wpOp, arm64V4Arch, arm64IslandSpec_table, arm64IslandSpec_rawRel,
      hTab, envGetList, List.map, List.length_singleton] <;>
      exact AtomSep.emp_sepConj _
  rw [hwp]
  refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ [outVal]) ?_
  have hPure :
      (⌜arm64RawRel cfg r [envGet env argVar] [outVal] ∧ ([outVal] : List Val).length = 1⌝ -∗
        k ([outVal].reverse ++ env)) ⊢
      (⌜arm64RawRel cfg r [envGet env argVar] [outVal] ∧ ([outVal] : List Val).length = 1⌝ ∗
        (⌜arm64RawRel cfg r [envGet env argVar] [outVal] ∧ ([outVal] : List Val).length = 1⌝ -∗
          k ([outVal].reverse ++ env))) :=
    AtomSep.pure_sepConj_intro_left ⟨hRel, rfl⟩ (AtomSep.Entails.refl _)
  exact AtomSep.Entails.trans hPure (AtomSep.sepImp_mp_symm _ _)

private theorem arm64_pair_write_wp
    (useTpidr : Bool) (lm : LeakModel) (n : Nat)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea ea2 : BitVec 64} {insn : _root_.Arm64.Instr}
    {s : _root_.Arm64.State} {rb' : AtomSep.MachineRegs}
    {bs1 bs2 : List (BitVec 8)} {tr effs : List (AsmCore.Effect RegWidth)}
    (hn : 2 * n ≤ 2 ^ 64) (hea2 : ea2 = ea + BitVec.ofNat 64 n)
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (hlen1 : bs1.length = n) (hlen2 : bs2.length = n)
    (heval : AtomSep.evalMemWrite? pc insn (AtomSep.MachineRegs.ofState s) =
      some (ea, bs1 ++ bs2, pc + 4#64, rb'))
    (heff : AtomSep.Effects.evalMemWriteEff? insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits (n + n)) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      wpWritable arm64V4Arch.logic ea n ∗
      wpWritable arm64V4Arch.logic ea2 n) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
        (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: effs)) ∗
        AtomSep.ptsTo ea .full bs1 ∗
        AtomSep.ptsTo ea2 .full bs2) := by
  subst hea2
  have hLenTot : (bs1 ++ bs2).length = n + n := by simp [hlen1, hlen2]
  have hBound : n + n ≤ 2 ^ 64 := by omega
  have hComb :
      (wpWritable arm64V4Arch.logic ea n ∗
        wpWritable arm64V4Arch.logic (ea + BitVec.ofNat 64 n) n) ⊢
      |==> wpWritable arm64V4Arch.logic ea (n + n) :=
    wpWritable_pair_to_combined_local ea n n hBound
  have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (ea := ea) (insn := insn) (s := s) (rb' := rb') (newBs := bs1 ++ bs2) (tr := tr) (effs := effs)
    hsp heval heff hEffCt
  rw [hLenTot] at hStep
  have hSplit : AtomSep.ptsTo ea .full (bs1 ++ bs2) =
      (AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2) := by
    have h1 := AtomSep.ptsTo_append (addr := ea) (dq := .full) (bs1 := bs1) (bs2 := bs2)
      (by omega)
    simpa [hlen1] using h1
  have hStep' :
      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
        (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits (n + n)) ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        wpWritable arm64V4Arch.logic ea (n + n)) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: effs)) ∗
          AtomSep.ptsTo ea .full bs1 ∗
          AtomSep.ptsTo (ea + BitVec.ofNat 64 n) .full bs2) := by
    refine L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr) ?_ hStep ?_
    · cases lm <;> exact AtomSep.Entails.rfl
    · rw [hSplit]
      ipm enter as [hSt', hLeak', [hP1, hP2]]
      ipm frame!
  ipm enter as [hMode, hDit, hDec, hCred, hSt, hLeak, hWr1, hWr2]
  ipm have hBupd consuming [hWr1, hWr2] by hComb
  ipm update hWrAll from hyp hBupd
  ipm goal apply by hStep'
  cases lm <;> ipm frame!

private theorem arm64_pair_read_wp_2dq
    (useTpidr : Bool) (lm : LeakModel) (n : Nat)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea ea2 : BitVec 64} {insn : _root_.Arm64.Instr}
    {s : _root_.Arm64.State} {rb' : AtomSep.MachineRegs}
    {dq1 dq2 : AtomSep.Dfrac} {bs1 bs2 : List (BitVec 8)}
    {tr effs : List (AsmCore.Effect RegWidth)}
    (hea2 : ea2 = ea + BitVec.ofNat 64 n)
    (hsp : AtomSep.checkMemSPAligned insn (AtomSep.MachineRegs.ofState s) = true)
    (had : AtomSep.evalMemReadAddr? pc insn (AtomSep.MachineRegs.ofState s) = some (ea, n + n))
    (hlen1 : bs1.length = n) (hlen2 : bs2.length = n)
    (hfin : AtomSep.evalMemReadFinish? pc insn (AtomSep.MachineRegs.ofState s) (bs1 ++ bs2) =
      some (pc + 4#64, rb'))
    (heff : AtomSep.Effects.evalMemReadEff? pc insn (AtomSep.MachineRegs.ofState s) = some effs)
    (hditCov : _root_.Arm64.isDitCovered insn = true)
    (hEffCt : AsmCore.ctTrace? effs = some effs) :
    (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits (n + n)) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo ea2 dq2 bs2) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
        (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: effs)) ∗
        AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo ea2 dq2 bs2) := by
  subst hea2
  have hLenTot : (bs1 ++ bs2).length = n + n := by simp [hlen1, hlen2]
  have hOffN : BitVec.ofNat 64 bs1.length = BitVec.ofNat 64 n := by rw [hlen1]
  cases lm with
  | erased =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt,
        arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [[hEffI, hCt, hSysc, hMem], _, exists word, [pure hDecP, hCode], _,
        [hRegs, hTpidr], _, hPts1, hPts2]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_read_pair_mem_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) hAlign hDecWord hsp had hLenTot hfin heff
      rw [hOffN] at hstep
      ipm have hMC consuming hMem by AtomSep.memCreditsUnbounded_mint (n + n)
      have hPost :
          (((AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.memSpent (n + n)) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea dq1 bs1 ∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2)) ∗
           arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            AtomSep.emp ∗
            AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2) := by
        ipm enter as [[_, [hRegs', hPts1', hPts2']], hTp]
        ipm frame!
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt
        (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      ipm frame!
  | traced =>
      simp only [arm64ModeCtx, arm64DecodedAt, arm64StateOwnOpt, arm64LeakInv,
        arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced,
        arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
      ipm enter as [hEffI, hDit, exists word, [pure hDecP, hCode], hCred,
        [hRegs, hTpidr], [hCt, pure hTr], hPts1, hPts2]
      rcases hDecP with ⟨hAlign, hDecWord, _⟩
      have hstep := AtomSep.Effects.step_mem_read_pair_ct_spend (onExit := onExit)
        (dq1 := dq1) (dq2 := dq2) (dqDit := .discarded) (ct0 := tr)
        hAlign hDecWord hsp had hLenTot hfin heff hditCov
      rw [hOffN] at hstep
      have hPost :
          (((AtomSep.effectsIgnored ∗
            AtomSep.ctTraceOwn (tr ++ (.pc pc :: effs)) ∗
            AtomSep.ditOwn .discarded true ∗ AtomSep.memSpent (n + n)) ∗
            (AtomSep.regsOwn rb' ∗ AtomSep.ptsTo ea dq1 bs1 ∗
              AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2)) ∗
           arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
          ((AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
            (AtomSep.ctTraceOwn (tr ++ (.pc pc :: effs)) ∗
             ⌜AsmCore.ctTrace? (tr ++ (.pc pc :: effs)) = some (tr ++ (.pc pc :: effs))⌝) ∗
            AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + BitVec.ofNat 64 n) dq2 bs2) := by
        ipm enter as [[[_, hCt', _, _], [hRegs', hPts1', hPts2']], hTp]
        ipm frame!
        ipm goal pure
        have hPcEff : AsmCore.ctTrace? (.pc pc :: effs) = some (.pc pc :: effs) := by
          change AsmCore.ctTrace? ([.pc pc] ++ effs) = some ([.pc pc] ++ effs)
          exact AtomSep.Effects.ctTrace?_append_some rfl hEffCt
        exact AtomSep.Effects.ctTrace?_append_some hTr hPcEff
      ipm goal apply by arm64_wpAtEffAt_of_reachesEffAt
        (R := arm64TpidrOwnOpt useTpidr s.tpidrEl0) hstep hPost
      ipm frame!


private theorem lookupReg32Op_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (locMap : LocMap Arm64Loc) (r : Reg) (op : Op)
    (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hLk : lookupReg32Op locMap r = some op) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit op env k ⊢
      k (Val.int .w32 (((AtomSep.MachineRegs.ofState s).readReg64 r).truncate 32) :: env) := by
  cases r with
  | xzr =>
      simp only [lookupReg32Op, Option.some.injEq] at hLk
      subst hLk
      simp only [wpOp, evalCorePureOp, AtomSep.MachineRegs.readReg64]
      exact AtomSep.Entails.rfl
  | sp => simp [lookupReg32Op, arm64GprLoc?] at hLk
  | gpr idx =>
      simp only [lookupReg32Op] at hLk
      cases hLoc : arm64GprLoc? (.gpr idx) with
      | none => simp [hLoc] at hLk
      | some loc =>
          simp only [hLoc] at hLk
          cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq locMap loc with
          | none => simp [hLu] at hLk
          | some vVar =>
              simp only [hLu, Option.some.injEq] at hLk
              subst hLk
              have hEnv : envGet env vVar = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 (.gpr idx)) := by
                have hm := hMatch loc vVar hLu
                rw [readLoc_gpr_eq_readReg64 s (.gpr idx) loc hLoc] at hm
                exact hm.symm
              have hEnvD : env.getD vVar (Val.int .w64 0#64) =
                  .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 (.gpr idx)) := hEnv
              simp only [wpOp, evalCorePureOp, envGetList, argAt, envGet, List.map_cons,
                List.map_nil, List.getD_cons_zero, hEnvD, Val.asInt, ↓reduceDIte]
              exact AtomSep.Entails.rfl

private theorem ldp32ExtOps_wp
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (signed : Bool) (rt1 rt2 : Reg) (v1 v2 : BitVec 32) (a b : Val) (envRest : List Val)
    (k : List Val → AtomSep.SepProp) :
    let ext := ldp32ExtOps signed rt1 rt2
    let env0 := Val.int .w32 v2 :: a :: b :: Val.int .w32 v1 :: envRest
    wpOps arm64V4Arch lm envCtx cfg ab onExit ext.1 env0 k ⊢
      ∃ₛ pushed : List Val,
        ⌜pushed.length = ext.2.1 ∧
          ((arm64GprLoc? rt1).isSome = true →
            envGet (pushed ++ env0) ext.2.2.1 =
              .int .w64 (if signed then v1.signExtend 64 else v1.zeroExtend 64)) ∧
          ((arm64GprLoc? rt2).isSome = true →
            envGet (pushed ++ env0) ext.2.2.2 =
              .int .w64 (if signed then v2.signExtend 64 else v2.zeroExtend 64))⌝ ∗
        k (pushed ++ env0) := by
  dsimp only
  cases signed with
  | true =>
      simp only [ldp32ExtOps, ↓reduceIte, wpOps, wpOp, evalCorePureOp, envGetList, argAt, envGet,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Val.asInt,
        ↓reduceDIte]
      ipm intro hK
      ipm goal exists [Val.int .w64 (v2.signExtend 64), Val.int .w64 (v1.signExtend 64)]
      ipm frame!
  | false =>
      simp only [ldp32ExtOps, Bool.false_eq_true, ↓reduceIte]
      cases h1 : (arm64GprLoc? rt1).isSome <;> cases h2 : (arm64GprLoc? rt2).isSome
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, wpOps]
        ipm intro hK
        ipm goal exists []
        ipm frame!
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, wpOps, wpOp, evalCorePureOp,
          envGetList, argAt, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, Val.asInt,
          ↓reduceDIte]
        ipm intro hK
        ipm goal exists [Val.int .w64 (v2.zeroExtend 64)]
        ipm frame!
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, wpOps, wpOp, evalCorePureOp,
          envGetList, argAt, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
          List.getD_cons_succ, Val.asInt, ↓reduceDIte]
        ipm intro hK
        ipm goal exists [Val.int .w64 (v1.zeroExtend 64)]
        ipm frame!
      · simp only [↓reduceIte, List.cons_append, List.nil_append, wpOps, wpOp, evalCorePureOp,
          envGetList, argAt, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
          List.getD_cons_succ, Val.asInt, ↓reduceDIte]
        ipm intro hK
        ipm goal exists [Val.int .w64 (v2.zeroExtend 64), Val.int .w64 (v1.zeroExtend 64)]
        ipm frame!

/-- Shared 32-bit `LDP`/`LDPSW` tail simulation: given an already-evaluated addressing prefix
    (`env1`, `eaVar`, `wbVar?`) whose `ea` and optional writeback match `addr`, discharges the
    pair-load tail `[.load .w32 eaVar, const 4, add, .load .w32 0] ++ ldp32ExtOps` in both
    `.erased` and `.traced` modes with independent `dq1, dq2 : Dfrac`. -/
private theorem ldp32_tail_wp
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (envCtx : Arm64EnvCtx) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (st : Arm64StepState) (lm1 lm2 lm3 : LocMap Arm64Loc) (spOff1 : Int)
    (eaVar : VarId) (wbVar? : Option VarId) (pushed : Nat)
    (env env1 : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hEnv1Shift : ∃ p0 : List Val, p0.length = pushed ∧ env1 = p0 ++ env)
    (hEaVar : envGet env1 eaVar = .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1)
    (hWbMatch : WbEnvMatch wbVar? (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1)
    (hSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hWbUpd : checkAddrWbUpdate cc st addr
        (LocMap.shift st.locMap (pushed + (4 + (ldp32ExtOps signed rt1 rt2).2.1)))
        (wbVar?.map (· + (4 + (ldp32ExtOps signed rt1 rt2).2.1))) = some (lm1, spOff1))
    (hRt1Upd : checkGprWriteUpdate cc st rt1 lm1 (ldp32ExtOps signed rt1 rt2).2.2.1 = some lm2)
    (hRt2Upd : checkGprWriteUpdate cc st rt2 lm2 (ldp32ExtOps signed rt1 rt2).2.2.2 = some lm3) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.ldp .W32 signed rt1 rt2 addr) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        ([.load .w32 eaVar,
          .pure (.const .w64 4#64) [],
          .pure (.bin .add .w64) [eaVar + 2, 0],
          .load .w32 0] ++ (ldp32ExtOps signed rt1 rt2).1) env1 k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm3 st.savedMap st.retState env' tr' s' ∗
        k env') := by
  let ea := (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1
  let ext := ldp32ExtOps signed rt1 rt2
  rw [arm64_wpOps_append]
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers]
  have hTailHead :
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        [.load .w32 eaVar,
         .pure (.const .w64 4#64) [],
         .pure (.bin .add .w64) [eaVar + 2, 0],
         .load .w32 0] env1
        (fun env2 => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ext.1 env2 k) =
      (arm64V4Arch.emitLeak lm (.memRead ea .w32) ∗
        ((∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
            ⌜bs1.length = 4⌝ ∗ AtomSep.ptsTo ea dq1 bs1 ∗
            (AtomSep.ptsTo ea dq1 bs1 -∗
              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                [.pure (.const .w64 4#64) [], .pure (.bin .add .w64) [eaVar + 2, 0], .load .w32 0]
                (Val.decodeLE .w32 bs1 :: env1)
                (fun env2 => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ext.1 env2 k)))
         ∨ₛ
         (AtomSep.ptsToUninit ea 4 ∗
            ∀ₛ bs1 : List (BitVec 8),
              ⌜bs1.length = 4⌝ -∗ AtomSep.ptsTo ea .full bs1 -∗
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                  [.pure (.const .w64 4#64) [], .pure (.bin .add .w64) [eaVar + 2, 0], .load .w32 0]
                  (Val.decodeLE .w32 bs1 :: env1)
                  (fun env2 => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ext.1 env2 k)))) := by
    change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.load .w32 eaVar) env1 _ = _
    simp only [wpOp, hEaVar, Val.as64, MemW.bytes]; rfl
  rw [hTailHead]
  clear hTailHead
  refine arm64_wpAtEffAt_load_branch_elim ?_
  ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]],
    [hEm1, exists dq1, exists bs1, [pure hLen1, [hPts1, hW1]]]]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  ipm have hCr1 consuming hEm1 by arm64_emitLeak_memRead_weaken lm ea .w32
  have hWandBody :
      (AtomSep.ptsTo ea dq1 bs1 -∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
          [.pure (.const .w64 4#64) [],
           .pure (.bin .add .w64) [eaVar + 2, 0],
           .load .w32 0] (Val.decodeLE .w32 bs1 :: env1)
          (fun env2 => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ext.1 env2 k)) ⊢
      (AtomSep.ptsTo ea dq1 bs1 -∗
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 4) ∗
          ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
              ⌜bs2.length = 4⌝ ∗ AtomSep.ptsTo (ea + 4#64) dq2 bs2 ∗
              (AtomSep.ptsTo (ea + 4#64) dq2 bs2 -∗
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ext.1
                  (Val.decodeLE .w32 bs2 :: Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 ::
                    Val.decodeLE .w32 bs1 :: env1) k))
           ∨ₛ
           (AtomSep.ptsToUninit (ea + 4#64) 4 ∗
              ∀ₛ bs2 : List (BitVec 8),
                ⌜bs2.length = 4⌝ -∗ AtomSep.ptsTo (ea + 4#64) .full bs2 -∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ext.1
                    (Val.decodeLE .w32 bs2 :: Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 ::
                      Val.decodeLE .w32 bs1 :: env1) k)))) := by
    refine AtomSep.sepImp_mono AtomSep.Entails.rfl ?_
    have hEaGetD : env1.getD eaVar (Val.int .w64 0#64) = .int .w64 ea := hEaVar
    simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
      evalCorePureOp, envGetList, argAt, envGet,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      hEaGetD, Val.asInt, ↓reduceDIte, evalBinOp, Val.as64,
      MemW.bytes, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure]
    exact AtomSep.sepConj_mono (arm64_emitLeak_memRead_weaken lm (ea + 4#64) .w32)
      (AtomSep.Entails.refl _)
  ipm have hW1Clean consuming hW1 by hWandBody
  ipm goal apply by arm64_wpAtEffAt_ptsTo_pair_load_or_extract_lm lm 4 (by omega)
    (ea2 := ea + 4#64)
    (K := fun bs2 => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ext.1
      (Val.decodeLE .w32 bs2 :: Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 ::
        Val.decodeLE .w32 bs1 :: env1) k) hLen1
  ipm frame [hPts1, hW1Clean]
  ipm intro [hPts1', hCr2, exists dq2, exists bs2, [pure hLen2, hPts2, hW12]]
  ipm have hCr8 consuming [hCr1, hCr2] by arm64_memCred_pair lm 4
  let rb := AtomSep.MachineRegs.ofState s
  let rb1 := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
  let w1 := AsmCore.word32OfBytesLE bs1 0
  let w2 := AsmCore.word32OfBytesLE bs2 0
  let outW : RegWidth := if signed then .W64 else .W32
  let v1 : BitVec 64 := if signed then w1.signExtend 64 else w1.zeroExtend 64
  let v2 : BitVec 64 := if signed then w2.signExtend 64 else w2.zeroExtend 64
  let s1 := arm64ApplyRegs rb1 s
  let s2 := arm64ApplyRegs (rb1.writeReg outW rt1 v1) s
  let s3 := arm64ApplyRegs ((rb1.writeReg outW rt1 v1).writeReg outW rt2 v2) s
  let effs : List (AsmCore.Effect RegWidth) := [.memRead ea 4, .memRead (ea + 4#64) 4]
  let tr' := tr ++ (.pc pc :: effs)
  have hSpMem : AtomSep.checkMemSPAligned (.ldp .W32 signed rt1 rt2 addr) rb = true := by
    simpa [AtomSep.checkMemSPAligned, rb] using hSpAl
  have hHad : AtomSep.evalMemReadAddr? pc (.ldp .W32 signed rt1 rt2 addr) rb = some (ea, 4 + 4) := by
    cases signed <;> rfl
  have hApp := word32OfBytesLE_append_exact bs1 bs2 hLen1
  have hFin : AtomSep.evalMemReadFinish? pc (.ldp .W32 signed rt1 rt2 addr) rb (bs1 ++ bs2) =
      some (pc + 4#64, (rb1.writeReg outW rt1 v1).writeReg outW rt2 v2) := by
    cases signed
    · change some (pc + 4#64,
        (rb1.writeReg .W32 rt1 ((AsmCore.word32OfBytesLE (bs1 ++ bs2) 0).zeroExtend 64)).writeReg
          .W32 rt2 ((AsmCore.word32OfBytesLE (bs1 ++ bs2) 4).zeroExtend 64)) = _
      rw [hApp.1, hApp.2]; rfl
    · change some (pc + 4#64,
        (rb1.writeReg .W64 rt1 ((AsmCore.word32OfBytesLE (bs1 ++ bs2) 0).signExtend 64)).writeReg
          .W64 rt2 ((AsmCore.word32OfBytesLE (bs1 ++ bs2) 4).signExtend 64)) = _
      rw [hApp.1, hApp.2]; rfl
  have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldp .W32 signed rt1 rt2 addr) rb = some effs := by
    cases signed <;> rfl
  have hDitCov : _root_.Arm64.isDitCovered (.ldp .W32 signed rt1 rt2 addr) = true := rfl
  have hEffCt : AsmCore.ctTrace? effs = some effs := rfl
  have hStep := arm64_pair_read_wp_2dq useTpidr lm 4 (onExit := onExit) (pc := pc) (ea := ea)
    (ea2 := ea + 4#64) (insn := .ldp .W32 signed rt1 rt2 addr) (s := s)
    (rb' := (rb1.writeReg outW rt1 v1).writeReg outW rt2 v2)
    (dq1 := dq1) (dq2 := dq2) (bs1 := bs1) (bs2 := bs2) (tr := tr) (effs := effs)
    rfl hSpMem hHad hLen1 hLen2 hFin hEff hDitCov hEffCt
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  let env0 := Val.decodeLE .w32 bs2 :: Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 ::
    Val.decodeLE .w32 bs1 :: env1
  rcases hEnv1Shift with ⟨p0, hLenP0, hEnv1Eq⟩
  have hPost :
      ((arm64StateOwnOpt useTpidr s3 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + 4#64) dq2 bs2) ∗
       (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
        (AtomSep.ptsTo ea dq1 bs1 -∗
          (AtomSep.ptsTo (ea + 4#64) dq2 bs2 -∗
            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ext.1 env0 k)))) ⊢
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm3 st.savedMap st.retState env2 tr1 s' ∗
        k env2) := by
    ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hW0]]
    ipm have hW2 consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
    ipm have hExtWp consuming [hW2, hP2] by AtomSep.sepImp_mp _ _
    ipm have [exists pExt, [pure hPExt, hK0]] consuming hExtWp by
      ldp32ExtOps_wp lm envCtx cfg fs.ab onExit signed rt1 rt2 w1 w2
        (Val.int .w64 (ea + 4#64)) (Val.int .w64 4#64) env1 k
    rcases hPExt with ⟨hLenExt, hV1Eq, hV2Eq⟩
    let env' := pExt ++ env0
    have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (LocMap.shift st.locMap (pushed + (4 + ext.2.1))) env' s := by
      have hEq : env' = (pExt ++ [Val.decodeLE .w32 bs2, Val.int .w64 (ea + 4#64),
          Val.int .w64 4#64, Val.decodeLE .w32 bs1] ++ p0) ++ env := by
        simp [env', env0, hEnv1Eq, List.append_assoc]
      have hLen : (pExt ++ [Val.decodeLE .w32 bs2, Val.int .w64 (ea + 4#64),
          Val.int .w64 4#64, Val.decodeLE .w32 bs1] ++ p0).length = pushed + (4 + ext.2.1) := by
        simp [hLenExt, hLenP0, ext]; omega
      rw [hEq, ← hLen]
      exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
    have hWbShift : WbEnvMatch (wbVar?.map (· + (4 + ext.2.1)))
        (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env' := by
      cases wbVar? with
      | none =>
          cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
          | none => trivial
          | some _ => rw [hWb] at hWbMatch; exact hWbMatch
      | some wv =>
          cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
          | none => rw [hWb] at hWbMatch; exact hWbMatch
          | some p =>
              rw [hWb] at hWbMatch
              simp only [Option.map_some, WbEnvMatch] at hWbMatch ⊢
              have hEq : env' = (pExt ++ [Val.decodeLE .w32 bs2, Val.int .w64 (ea + 4#64),
                  Val.int .w64 4#64, Val.decodeLE .w32 bs1]) ++ env1 := by
                simp [env', env0, List.append_assoc]
              have hPreLen : (pExt ++ [Val.decodeLE .w32 bs2, Val.int .w64 (ea + 4#64),
                  Val.int .w64 4#64, Val.decodeLE .w32 bs1]).length = 4 + ext.2.1 := by
                simp [hLenExt, ext]; omega
              rw [hEq]
              simp only [envGet, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by omega), hPreLen, Nat.add_sub_cancel]
              exact hWbMatch
    have ⟨hM1, hSp1, hTls1, hPres1, hRet1⟩ :=
      checkAddrWbUpdate_sound useTpidr cc fs st addr
        (LocMap.shift st.locMap (pushed + (4 + ext.2.1))) lm1 spOff1
        (wbVar?.map (· + (4 + ext.2.1))) env' s hWbUpd hMatchShift hSp hWbShift
    have hWriteGpr : ∀ (rt : Reg) (lmA lmB : LocMap Arm64Loc) (vVar : VarId)
        (v : BitVec 64) (sA : _root_.Arm64.State),
        checkGprWriteUpdate cc st rt lmA vVar = some lmB →
        @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmA env' sA →
        ((arm64GprLoc? rt).isSome = true →
          envGet env' vVar = .int .w64 (if signed then v else (v.truncate 32).zeroExtend 64)) →
        let sB := arm64ApplyRegs ((AtomSep.MachineRegs.ofState sA).writeReg outW rt v) sA
        @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmB env' sB ∧
        sB.sp = sA.sp ∧ sB.tpidrEl0 = sA.tpidrEl0 ∧
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff1 } st.savedMap sB =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff1 } st.savedMap sA ∧
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff1 } st.retState sB =
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff1 } st.retState sA := by
      intro rt lmA lmB vVar v sA hUpd hMA hVEq
      cases hLoc : arm64GprLoc? rt with
      | some loc =>
          have hIsSome : (arm64GprLoc? rt).isSome = true := by simp [hLoc]
          have hVal := hVEq hIsSome
          cases signed with
          | true =>
              exact checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := spOff1 } st .W64 rt lmA lmB
                vVar v env' sA hUpd hMA hVal
          | false =>
              exact checkGprWriteUpdate_sound useTpidr cc { fs with spOffset := spOff1 } st .W32 rt lmA lmB
                vVar v env' sA hUpd hMA hVal
      | none =>
          have hNotSp : rt ≠ .sp := by
            intro hSpEq; subst hSpEq; simp [checkGprWriteUpdate] at hUpd
          have hLmEq : lmA = lmB := by
            cases rt with
            | sp => exact absurd rfl hNotSp
            | xzr => simp [checkGprWriteUpdate] at hUpd; exact hUpd
            | gpr idx => simp [checkGprWriteUpdate, hLoc] at hUpd; exact hUpd
          subst hLmEq
          have hEqS : arm64ApplyRegs ((AtomSep.MachineRegs.ofState sA).writeReg outW rt v) sA =
              arm64ApplyRegs (AtomSep.MachineRegs.ofState sA) sA := by
            rw [writeReg_xzr_eq _ outW rt v hLoc hNotSp]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro l' w' hLu'; rw [hEqS, readLoc_arm64ApplyRegs_ofState]; exact hMA l' w' hLu'
          · rw [hEqS]; rfl
          · rw [hEqS]; rfl
          · rw [hEqS]; exact preservedMap_interp_ext_state _ _ _ _ (fun l _ => readLoc_arm64ApplyRegs_ofState sA l)
          · rw [hEqS]; exact retAddrRes_ext_state _ _ _ _ _ (fun _ _ => readLoc_arm64ApplyRegs_ofState sA .x30)
    have hV1Norm : (arm64GprLoc? rt1).isSome = true →
        envGet env' ext.2.2.1 =
          .int .w64 (if signed then v1 else (v1.truncate 32).zeroExtend 64) := by
      intro hS
      dsimp only [env', env0, Val.decodeLE, ext]
      rw [hV1Eq hS]
      cases signed with
      | true => rfl
      | false =>
          dsimp only [v1]
          congr 1
          exact (zext64_trunc32_zext64 (by decide) w1).symm
    have hV2Norm : (arm64GprLoc? rt2).isSome = true →
        envGet env' ext.2.2.2 =
          .int .w64 (if signed then v2 else (v2.truncate 32).zeroExtend 64) := by
      intro hS
      dsimp only [env', env0, Val.decodeLE, ext]
      rw [hV2Eq hS]
      cases signed with
      | true => rfl
      | false =>
          dsimp only [v2]
          congr 1
          exact (zext64_trunc32_zext64 (by decide) w2).symm
    have hS2Eq : s2 = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg outW rt1 v1) s1 := by
      simp only [s2, s1, arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
    have ⟨hM2, hSp2, hTls2, hPres2, hRet2⟩ := hWriteGpr rt1 lm1 lm2 ext.2.2.1 v1 s1 hRt1Upd hM1 hV1Norm
    rw [← hS2Eq] at hM2 hSp2 hTls2 hPres2 hRet2
    have hS3Eq : s3 = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s2).writeReg outW rt2 v2) s2 := by
      simp only [s3, s2, arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
    have ⟨hM3, hSp3, hTls3, hPres3, hRet3⟩ := hWriteGpr rt2 lm2 lm3 ext.2.2.2 v2 s2 hRt2Upd hM2 hV2Norm
    rw [← hS3Eq] at hM3 hSp3 hTls3 hPres3 hRet3
    have hPresAll : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := spOff1 } st.savedMap s3 =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
      hPres3.trans (hPres2.trans hPres1)
    have hRetAll : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := spOff1 } st.retState s3 =
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
      hRet3.trans (hRet2.trans hRet1)
    ipm goal exists s3
    ipm goal exists env'
    ipm goal exists tr'
    dsimp only [L1StepRel, FrameState.currentSp]
    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
      hPresAll, hRetAll]
    ipm frame!
    ipm goal pure
    exact ⟨hM3, hSp3.trans (hSp2.trans hSp1), hTls3.trans (hTls2.trans (hTls1.trans hTls))⟩
  have hMain := arm64_wpAtEffAt_conseq_frame
    (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
      (AtomSep.ptsTo ea dq1 bs1 -∗
        (AtomSep.ptsTo (ea + 4#64) dq2 bs2 -∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ext.1 env0 k)))
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by hMain
  cases lm <;> (dsimp only [fs0, env0]; ipm frame!)

/-- Shared 32-bit `STP` tail simulation: given an already-evaluated addressing prefix (`env1`,
    `eaVar`, `wbVar?`) and 32-bit value ops (`v1Op`, `v2Op`), discharges the pair-store tail
    in both `.erased` and `.traced` modes (including `.xzr` operands). -/
private theorem stp32_tail_wp
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (envCtx : Arm64EnvCtx) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (rt1 rt2 : Reg) (addr : AddrMode)
    (st : Arm64StepState) (lm1 : LocMap Arm64Loc) (spOff1 : Int)
    (eaVar : VarId) (wbVar? : Option VarId) (pushed : Nat)
    (v1Op v2Op : Op)
    (env env1 : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hEnv1Shift : ∃ p0 : List Val, p0.length = pushed ∧ env1 = p0 ++ env)
    (hEaVar : envGet env1 eaVar = .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1)
    (hWbMatch : WbEnvMatch wbVar? (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1)
    (hSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hLk1 : lookupReg32Op (LocMap.shift st.locMap pushed) rt1 = some v1Op)
    (hLk2 : lookupReg32Op (LocMap.shift st.locMap (pushed + 1)) rt2 = some v2Op)
    (hWbUpd : checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (pushed + 4))
        (wbVar?.map (· + 4)) = some (lm1, spOff1)) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.stp .W32 rt1 rt2 addr) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        [v1Op, v2Op,
         .store .w32 (eaVar + 2) 1,
         .pure (.const .w64 4#64) [],
         .pure (.bin .add .w64) [eaVar + 3, 0],
         .store .w32 0 2] env1 k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm1 st.savedMap st.retState env' tr' s' ∗
        k env') := by
  let ea := (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1
  let rb := AtomSep.MachineRegs.ofState s
  let w1 := (rb.readReg64 rt1).truncate 32
  let w2 := (rb.readReg64 rt2).truncate 32
  let bs1 := AsmCore.leBytes32 w1
  let bs2 := AsmCore.leBytes32 w2
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers]
  ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWp1]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  rcases hEnv1Shift with ⟨p0, hLenP0, hEnv1Eq⟩
  have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap pushed) env1 s := by
    rw [hEnv1Eq, ← hLenP0]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  ipm have hWp2 consuming hWp1 by
    lookupReg32Op_wp lm envCtx cfg fs.ab onExit (LocMap.shift st.locMap pushed)
      rt1 v1Op env1 s _ hMatch1 hLk1
  have hMatch2 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap (pushed + 1)) (Val.int .w32 w1 :: env1) s := by
    have hEq : Val.int .w32 w1 :: env1 = (Val.int .w32 w1 :: p0) ++ env := by simp [hEnv1Eq]
    have hLen : (Val.int .w32 w1 :: p0).length = pushed + 1 := by simp [hLenP0]
    rw [hEq, ← hLen]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  ipm have hWpTail consuming hWp2 by
    lookupReg32Op_wp lm envCtx cfg fs.ab onExit (LocMap.shift st.locMap (pushed + 1))
      rt2 v2Op (Val.int .w32 w1 :: env1) s _ hMatch2 hLk2
  let env3 := Val.int .w32 w2 :: Val.int .w32 w1 :: env1
  let env' := Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 :: env3
  have hEa3 : envGet env3 (eaVar + 2) = .int .w64 ea := by
    simp only [env3, envGet, List.getD_cons_succ]
    exact hEaVar
  have hTailUnfold :
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        [.store .w32 (eaVar + 2) 1,
         .pure (.const .w64 4#64) [],
         .pure (.bin .add .w64) [eaVar + 3, 0],
         .store .w32 0 2] env3 k ⊢
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 4) ∗
      |==> (wpWritable arm64V4Arch.logic ea 4 ∗
        (AtomSep.ptsTo ea .full bs1 -∗
          ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 4) ∗
            |==> (wpWritable arm64V4Arch.logic (ea + 4#64) 4 ∗
              (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env'))))) := by
    change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.store .w32 (eaVar + 2) 1) env3 _ ⊢ _
    dsimp only [wpOp]
    rw [hEa3]
    simp only [env3, envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, MemW.bytes,
      Val.encodeLE, Val.asInt, ↓reduceDIte, arm64V4Arch_logic_sepConj]
    ipm enter as [hEm1, hBupd1]
    ipm have hCr1 consuming hEm1 by arm64_emitLeak_memWrite_weaken lm ea .w32
    have hWandBody :
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
          [.pure (.const .w64 4#64) [],
           .pure (.bin .add .w64) [eaVar + 3, 0],
           .store .w32 0 2] env3 k ⊢
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 4) ∗
          |==> (wpWritable arm64V4Arch.logic (ea + 4#64) 4 ∗
            (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env'))) := by
      have hEaGetD : env1.getD eaVar (Val.int .w64 0#64) = .int .w64 ea := hEaVar
      simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
        evalCorePureOp, envGetList, argAt, envGet, env3,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        hEaGetD, Val.asInt, ↓reduceDIte, evalBinOp, Val.as64, MemW.bytes,
        Val.encodeLE, arm64V4Arch_logic_sepConj]
      ipm enter as [hEm2, hBupd2]
      ipm have hCr2 consuming hEm2 by arm64_emitLeak_memWrite_weaken lm (ea + 4#64) .w32
      ipm frame!
    have hBupdMono := AtomSep.bupd_mono
      (AtomSep.sepConj_mono_right (wpWritable arm64V4Arch.logic ea 4)
        (AtomSep.sepImp_mono (P1 := AtomSep.ptsTo ea .full bs1) AtomSep.Entails.rfl hWandBody))
    ipm have hBupd1Clean consuming hBupd1 by hBupdMono
    ipm frame!
  ipm have [hCr1, hBupd1] consuming hWpTail by hTailUnfold
  ipm update [hWr1, hW1] from hyp hBupd1
  have hLenBs1 : bs1.length = 4 := rfl
  have hLenBs2 : bs2.length = 4 := rfl
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap (pushed + 4)) env' s := by
    have hEq : env' = ([Val.int .w64 (ea + 4#64), Val.int .w64 4#64,
        Val.int .w32 w2, Val.int .w32 w1] ++ p0) ++ env := by
      simp [env', env3, hEnv1Eq]
    have hLen : ([Val.int .w64 (ea + 4#64), Val.int .w64 4#64,
        Val.int .w32 w2, Val.int .w32 w1] ++ p0).length = pushed + 4 := by
      simp [hLenP0]
    rw [hEq, ← hLen]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  have hWbShift : WbEnvMatch (wbVar?.map (· + 4))
      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env' := by
    cases wbVar? with
    | none =>
        cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
        | none => trivial
        | some _ => rw [hWb] at hWbMatch; exact hWbMatch
    | some wv =>
        cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
        | none => rw [hWb] at hWbMatch; exact hWbMatch
        | some p =>
            rw [hWb] at hWbMatch
            simp only [Option.map_some, WbEnvMatch] at hWbMatch ⊢
            simpa [env', env3, envGet] using hWbMatch
  have ⟨hM1, hSp1, hTls1, hPres1, hRet1⟩ :=
    checkAddrWbUpdate_sound useTpidr cc fs st addr (LocMap.shift st.locMap (pushed + 4)) lm1 spOff1
      (wbVar?.map (· + 4)) env' s hWbUpd hMatchShift hSp hWbShift
  let rb' := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
  let s' := arm64ApplyRegs rb' s
  let effs : List (AsmCore.Effect RegWidth) := [.memWrite ea 4, .memWrite (ea + 4#64) 4]
  let tr' := tr ++ (.pc pc :: effs)
  have hSpMem : AtomSep.checkMemSPAligned (.stp .W32 rt1 rt2 addr) rb = true := by
    simpa [AtomSep.checkMemSPAligned, rb] using hSpAl
  have hEval : AtomSep.evalMemWrite? pc (.stp .W32 rt1 rt2 addr) rb =
      some (ea, bs1 ++ bs2, pc + 4#64, rb') := rfl
  have hEff : AtomSep.Effects.evalMemWriteEff? (.stp .W32 rt1 rt2 addr) rb = some effs := rfl
  have hEffCt : AsmCore.ctTrace? effs = some effs := rfl
  have hStep := arm64_pair_write_wp useTpidr lm 4 (onExit := onExit) (pc := pc) (ea := ea)
    (ea2 := ea + 4#64) (insn := .stp .W32 rt1 rt2 addr) (s := s) (rb' := rb')
    (bs1 := bs1) (bs2 := bs2) (tr := tr) (effs := effs)
    (by decide) rfl hSpMem hLenBs1 hLenBs2 hEval hEff hEffCt
  have hPost :
      ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + 4#64) .full bs2) ∗
       (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
        (AtomSep.ptsTo ea .full bs1 -∗ |==> (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env')))) ⊢
      |==> (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm1 st.savedMap st.retState env2 tr1 s1 ∗
        k env2) := by
    ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hW0]]
    ipm have hW2Bupd consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
    ipm update hW2 from hyp hW2Bupd
    ipm have hK0 consuming [hW2, hP2] by AtomSep.sepImp_mp _ _
    ipm update intro
    ipm goal exists s'
    ipm goal exists env'
    ipm goal exists tr'
    dsimp only [L1StepRel, FrameState.currentSp]
    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
      hPres1, hRet1]
    dsimp only [fs0]
    ipm frame!
  have hMain := arm64_wpAtEffAt_conseq_frame_bupd
    (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
      (AtomSep.ptsTo ea .full bs1 -∗ |==> (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env')))
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by arm64_wpAtEffAt_ptsToWritable_extract_n lm 4 (by decide) (ea := ea)
    (newBs1 := bs1) (Q := (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env')) hLenBs1
  ipm frame [hWr1, hW1]
  ipm intro [hWr1', hCr2, hWr2', hW12]
  ipm have hCr8 consuming [hCr1, hCr2] by arm64_memCred_pair lm 4
  ipm goal apply by hMain
  cases lm <;> (dsimp only [fs0, env']; ipm frame!)

private theorem stp32_interleaved_tail_wp
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (envCtx : Arm64EnvCtx) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (rt1 rt2 : Reg) (addr : AddrMode)
    (st : Arm64StepState) (lm1 : LocMap Arm64Loc) (spOff1 : Int)
    (eaVar : VarId) (wbVar? : Option VarId) (pushed : Nat)
    (v1Ops v2Ops : List Op) (k1 k2 : Nat) (v1Var v2Var : VarId)
    (env env1 : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hEnv1Shift : ∃ p0 : List Val, p0.length = pushed ∧ env1 = p0 ++ env)
    (hEaVar : envGet env1 eaVar = .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1)
    (hWbMatch : WbEnvMatch wbVar? (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1)
    (hSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true)
    (hLk1 : lookupRegOps (LocMap.shift st.locMap pushed) rt1 = some (v1Ops, k1, v1Var))
    (hLk2 : lookupRegOps (LocMap.shift st.locMap (pushed + k1)) rt2 = some (v2Ops, k2, v2Var))
    (hWbUpd : checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (pushed + k1 + k2 + 4))
        (wbVar?.map (· + (k1 + k2 + 4))) = some (lm1, spOff1)) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.stp .W32 rt1 rt2 addr) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        (v1Ops ++ v2Ops ++
          [.pure (.trunc .w64 .w32) [v1Var + k2],
           .store .w32 (eaVar + k1 + k2 + 1) 0,
           .pure (.const .w64 4#64) [],
           .pure (.bin .add .w64) [eaVar + k1 + k2 + 2, 0],
           .pure (.trunc .w64 .w32) [v2Var + 3],
           .store .w32 1 0]) env1 k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm1 st.savedMap st.retState env' tr' s' ∗
        k env') := by
  let ea := (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1
  let rb := AtomSep.MachineRegs.ofState s
  let v1Val := rb.readReg64 rt1
  let v2Val := rb.readReg64 rt2
  let w1 := v1Val.truncate 32
  let w2 := v2Val.truncate 32
  let bs1 := AsmCore.leBytes32 w1
  let bs2 := AsmCore.leBytes32 w2
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers]
  ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWp1]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  rcases hEnv1Shift with ⟨p0, hLenP0, hEnv1Eq⟩
  rw [arm64_wpOps_append, arm64_wpOps_append]
  have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap pushed) env1 s := by
    rw [hEnv1Eq, ← hLenP0]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  ipm have [exists pv1, [pure hPv1, hWp2]] consuming hWp1 by
    lookupRegOps_wp lm envCtx cfg fs.ab onExit (LocMap.shift st.locMap pushed)
      rt1 v1Ops k1 v1Var env1 s _ hMatch1 hLk1
  rcases hPv1 with ⟨hLenPv1, hV1⟩
  have hMatch2 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap (pushed + k1)) (pv1 ++ env1) s := by
    have hEq : pv1 ++ env1 = (pv1 ++ p0) ++ env := by simp [hEnv1Eq, List.append_assoc]
    have hLen : (pv1 ++ p0).length = pushed + k1 := by simp [hLenPv1, hLenP0]; omega
    rw [hEq, ← hLen]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  ipm have [exists pv2, [pure hPv2, hWpTail]] consuming hWp2 by
    lookupRegOps_wp lm envCtx cfg fs.ab onExit (LocMap.shift st.locMap (pushed + k1))
      rt2 v2Ops k2 v2Var (pv1 ++ env1) s _ hMatch2 hLk2
  rcases hPv2 with ⟨hLenPv2, hV2⟩
  let env3 := pv2 ++ (pv1 ++ env1)
  let env4 := Val.int .w32 w1 :: env3
  let env' := Val.int .w32 w2 :: Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 :: env4
  have hEa3 : envGet env3 (eaVar + k1 + k2) = .int .w64 ea := by
    have hLe1 : pv1.length ≤ eaVar + k1 := hLenPv1 ▸ Nat.le_add_left k1 eaVar
    have hLe2 : pv2.length ≤ eaVar + k1 + k2 := hLenPv2 ▸ Nat.le_add_left k2 (eaVar + k1)
    have h1 : envGet (pv1 ++ env1) (eaVar + k1) = .int .w64 ea := by
      simp only [envGet, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right hLe1, hLenPv1, Nat.add_sub_cancel]
      exact hEaVar
    simp only [env3, envGet, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right hLe2, hLenPv2, Nat.add_sub_cancel]
    exact h1
  have hV1_3 : envGet env3 (v1Var + k2) = .int .w64 v1Val := by
    have hLe2 : pv2.length ≤ v1Var + k2 := hLenPv2 ▸ Nat.le_add_left k2 v1Var
    simp only [env3, envGet, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right hLe2, hLenPv2, Nat.add_sub_cancel]
    exact hV1
  have hV2_3 : envGet env3 v2Var = .int .w64 v2Val := hV2
  have hTailUnfold :
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
        [.pure (.trunc .w64 .w32) [v1Var + k2],
         .store .w32 (eaVar + k1 + k2 + 1) 0,
         .pure (.const .w64 4#64) [],
         .pure (.bin .add .w64) [eaVar + k1 + k2 + 2, 0],
         .pure (.trunc .w64 .w32) [v2Var + 3],
         .store .w32 1 0] env3 k ⊢
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 4) ∗
      |==> (wpWritable arm64V4Arch.logic ea 4 ∗
        (AtomSep.ptsTo ea .full bs1 -∗
          ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 4) ∗
            |==> (wpWritable arm64V4Arch.logic (ea + 4#64) 4 ∗
              (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env'))))) := by
    have hV1GetD : env3.getD (v1Var + k2) (Val.int .w64 0#64) = .int .w64 v1Val := hV1_3
    have hEaGetD : env3.getD (eaVar + k1 + k2) (Val.int .w64 0#64) = .int .w64 ea := hEa3
    have hV2GetD : env3.getD v2Var (Val.int .w64 0#64) = .int .w64 v2Val := hV2_3
    change wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.pure (.trunc .w64 .w32) [v1Var + k2]) env3
      (fun e1 => wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.store .w32 (eaVar + k1 + k2 + 1) 0) e1
        (fun e2 => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
          [.pure (.const .w64 4#64) [],
           .pure (.bin .add .w64) [eaVar + k1 + k2 + 2, 0],
           .pure (.trunc .w64 .w32) [v2Var + 3],
           .store .w32 1 0] e2 k)) ⊢ _
    simp only [wpOp, evalCorePureOp, envGetList, argAt, envGet,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      hV1GetD, hEaGetD, Val.asInt, Val.as64, MemW.bytes, Val.encodeLE,
      ↓reduceDIte, W.bits, arm64V4Arch_logic_sepConj]
    ipm enter as [hEm1, hBupd1]
    ipm have hCr1 consuming hEm1 by arm64_emitLeak_memWrite_weaken lm ea .w32
    have hWandBody :
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
          [.pure (.const .w64 4#64) [],
           .pure (.bin .add .w64) [eaVar + k1 + k2 + 2, 0],
           .pure (.trunc .w64 .w32) [v2Var + 3],
           .store .w32 1 0] env4 k ⊢
        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 4) ∗
          |==> (wpWritable arm64V4Arch.logic (ea + 4#64) 4 ∗
            (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env'))) := by
      simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
        evalCorePureOp, envGetList, argAt, envGet, env4,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        hEaGetD, hV2GetD, Val.asInt, ↓reduceDIte, evalBinOp, Val.as64, MemW.bytes,
        Val.encodeLE, W.bits, arm64V4Arch_logic_sepConj]
      ipm enter as [hEm2, hBupd2]
      ipm have hCr2 consuming hEm2 by arm64_emitLeak_memWrite_weaken lm (ea + 4#64) .w32
      ipm frame!
    have hBupdMono := AtomSep.bupd_mono
      (AtomSep.sepConj_mono_right (wpWritable arm64V4Arch.logic ea 4)
        (AtomSep.sepImp_mono (P1 := AtomSep.ptsTo ea .full bs1) AtomSep.Entails.rfl hWandBody))
    ipm have hBupd1Clean consuming hBupd1 by hBupdMono
    ipm frame!
  ipm have [hCr1, hBupd1] consuming hWpTail by hTailUnfold
  ipm update [hWr1, hW1] from hyp hBupd1
  have hLenBs1 : bs1.length = 4 := rfl
  have hLenBs2 : bs2.length = 4 := rfl
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap (pushed + k1 + k2 + 4)) env' s := by
    have hEq : env' = ([Val.int .w32 w2, Val.int .w64 (ea + 4#64),
        Val.int .w64 4#64, Val.int .w32 w1] ++ pv2 ++ pv1 ++ p0) ++ env := by
      simp [env', env4, env3, hEnv1Eq, List.append_assoc]
    have hLen : ([Val.int .w32 w2, Val.int .w64 (ea + 4#64),
        Val.int .w64 4#64, Val.int .w32 w1] ++ pv2 ++ pv1 ++ p0).length = pushed + k1 + k2 + 4 := by
      simp [hLenPv1, hLenPv2, hLenP0]; omega
    rw [hEq, ← hLen]
    exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
  have hWbShift : WbEnvMatch (wbVar?.map (· + (k1 + k2 + 4)))
      (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env' := by
    cases wbVar? with
    | none =>
        cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
        | none => trivial
        | some _ => rw [hWb] at hWbMatch; exact hWbMatch
    | some wv =>
        cases hWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 with
        | none => rw [hWb] at hWbMatch; exact hWbMatch
        | some p =>
            rw [hWb] at hWbMatch
            simp only [Option.map_some, WbEnvMatch] at hWbMatch ⊢
            have hEq : env' = ([Val.int .w32 w2, Val.int .w64 (ea + 4#64),
                Val.int .w64 4#64, Val.int .w32 w1] ++ pv2 ++ pv1) ++ env1 := by
              simp [env', env4, env3, List.append_assoc]
            have hLen : ([Val.int .w32 w2, Val.int .w64 (ea + 4#64),
                Val.int .w64 4#64, Val.int .w32 w1] ++ pv2 ++ pv1).length = k1 + k2 + 4 := by
              simp [hLenPv1, hLenPv2]; omega
            simp only [envGet, List.getD_eq_getElem?_getD] at hWbMatch ⊢
            rw [hEq, List.getElem?_append_right (by omega : ([Val.int .w32 w2, Val.int .w64 (ea + 4#64),
                Val.int .w64 4#64, Val.int .w32 w1] ++ pv2 ++ pv1).length ≤ wv + (k1 + k2 + 4)),
                hLen, Nat.add_sub_cancel]
            exact hWbMatch
  have ⟨hM1, hSp1, hTls1, hPres1, hRet1⟩ :=
    checkAddrWbUpdate_sound useTpidr cc fs st addr (LocMap.shift st.locMap (pushed + k1 + k2 + 4)) lm1 spOff1
      (wbVar?.map (· + (k1 + k2 + 4))) env' s hWbUpd hMatchShift hSp hWbShift
  let rb' := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
  let s' := arm64ApplyRegs rb' s
  let effs : List (AsmCore.Effect RegWidth) := [.memWrite ea 4, .memWrite (ea + 4#64) 4]
  let tr' := tr ++ (.pc pc :: effs)
  have hSpMem : AtomSep.checkMemSPAligned (.stp .W32 rt1 rt2 addr) rb = true := by
    simpa [AtomSep.checkMemSPAligned, rb] using hSpAl
  have hEval : AtomSep.evalMemWrite? pc (.stp .W32 rt1 rt2 addr) rb =
      some (ea, bs1 ++ bs2, pc + 4#64, rb') := rfl
  have hEff : AtomSep.Effects.evalMemWriteEff? (.stp .W32 rt1 rt2 addr) rb = some effs := rfl
  have hEffCt : AsmCore.ctTrace? effs = some effs := rfl
  have hStep := arm64_pair_write_wp useTpidr lm 4 (onExit := onExit) (pc := pc) (ea := ea)
    (ea2 := ea + 4#64) (insn := .stp .W32 rt1 rt2 addr) (s := s) (rb' := rb')
    (bs1 := bs1) (bs2 := bs2) (tr := tr) (effs := effs)
    (by decide) rfl hSpMem hLenBs1 hLenBs2 hEval hEff hEffCt
  have hPost :
      ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
        AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + 4#64) .full bs2) ∗
       (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
        (AtomSep.ptsTo ea .full bs1 -∗ |==> (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env')))) ⊢
      |==> (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := spOff1 }
          lm1 st.savedMap st.retState env2 tr1 s1 ∗
        k env2) := by
    ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hW0]]
    ipm have hW2Bupd consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
    ipm update hW2 from hyp hW2Bupd
    ipm have hK0 consuming [hW2, hP2] by AtomSep.sepImp_mp _ _
    ipm update intro
    ipm goal exists s'
    ipm goal exists env'
    ipm goal exists tr'
    dsimp only [L1StepRel, FrameState.currentSp]
    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
      hPres1, hRet1]
    dsimp only [fs0]
    ipm frame!
  have hMain := arm64_wpAtEffAt_conseq_frame_bupd
    (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
      (AtomSep.ptsTo ea .full bs1 -∗ |==> (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env')))
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by arm64_wpAtEffAt_ptsToWritable_extract_n lm 4 (by decide) (ea := ea)
    (newBs1 := bs1) (Q := (AtomSep.ptsTo (ea + 4#64) .full bs2 -∗ k env')) hLenBs1
  ipm frame [hWr1, hW1]
  ipm intro [hWr1', hCr2, hWr2', hW12]
  ipm have hCr8 consuming [hCr1, hCr2] by arm64_memCred_pair lm 4
  ipm goal apply by hMain
  cases lm <;> (dsimp only [fs0, env']; ipm frame!)


/-- Soundness of general 32-bit pair loads (`checkLdp32PairInsn`, both `LDP Wt1, Wt2` and
    `LDPSW Xt1, Xt2`) in both `.erased` and `.traced` leak models (`0 sorry`, `0 bv_decide`). -/
public theorem checkLdp32PairInsn_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (signed : Bool) (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkLdp32PairInsn cc signed rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.ldp .W32 signed rt1 rt2 addr) st st' ops := by
  simp only [checkLdp32PairInsn] at hChk
  cases hAddr : checkAddrOps st addr .w32 ops with
  | none => simp [hAddr] at hChk
  | some res =>
      simp only [hAddr] at hChk
      split at hChk
      · rename_i hRest
        rw [arm64OpsEq_iff] at hRest
        cases hWb : checkAddrWbUpdate cc st addr
            (LocMap.shift st.locMap (res.pushed + (4 + (ldp32ExtOps signed rt1 rt2).2.1)))
            (res.wbVar?.map (· + (4 + (ldp32ExtOps signed rt1 rt2).2.1))) with
        | none => simp [hWb] at hChk
        | some wbPair =>
            rcases wbPair with ⟨lm1, spOff1⟩
            simp only [hWb] at hChk
            cases hRt1 : checkGprWriteUpdate cc st rt1 lm1 (ldp32ExtOps signed rt1 rt2).2.2.1 with
            | none => simp [hRt1] at hChk
            | some lm2 =>
                simp only [hRt1] at hChk
                cases hRt2 : checkGprWriteUpdate cc st rt2 lm2 (ldp32ExtOps signed rt1 rt2).2.2.2 with
                | none => simp [hRt2] at hChk
                | some lm3 =>
                    simp only [hRt2, Option.some.injEq] at hChk
                    subst hChk
                    intro envCtx cfg fs onExit env tr s k
                    ipm enter as [hL1, hMode, hDec, hStepRel, hWp]
                    have hMatchOfRel :
                        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env tr s ⊢
                        ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                          st.locMap env s⌝ ∗
                        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env tr s := by
                      dsimp only [L1StepRel]
                      rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_readLoc]
                      ipm enter as [pure hP, hRestRel]
                      ipm frame!
                      ipm goal pure; exact hP.1
                    ipm have [pure hMatch, hStepRel'] consuming hStepRel by hMatchOfRel
                    ipm have [exists p0, [pure hP0, hTailWp]] consuming hWp by
                      checkAddrOps_wp lm envCtx cfg fs.ab onExit st addr .w32 ops res env s k hMatch hAddr
                    rcases hP0 with ⟨hLen0, hEaV, hWbM, hSpAl⟩
                    have hCast :
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit res.restOps (p0 ++ env) k ⊢
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                          ([.load .w32 res.eaVar,
                            .pure (.const .w64 4#64) [],
                            .pure (.bin .add .w64) [res.eaVar + 2, 0],
                            .load .w32 0] ++ (ldp32ExtOps signed rt1 rt2).1) (p0 ++ env) k := by
                      rw [hRest]; exact AtomSep.Entails.rfl
                    ipm have hTailWp' consuming hTailWp by hCast
                    have hTail := ldp32_tail_wp useTpidr lm ctx cfg cc envCtx fs onExit pc signed rt1 rt2 addr
                      st lm1 lm2 lm3 spOff1 res.eaVar res.wbVar? res.pushed env (p0 ++ env) tr s k
                      ⟨p0, hLen0, rfl⟩ hEaV hWbM hSpAl hWb hRt1 hRt2
                    ipm goal apply by hTail
                    ipm frame!
      · cases hChk

public theorem checkLdp32PairInsn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (signed : Bool) (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkLdp32PairInsn cc signed rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.ldp .W32 signed rt1 rt2 addr) st st' ops :=
  checkLdp32PairInsn_soundOpt true lm ctx cc pc signed rt1 rt2 addr st st' ops hChk

/-- Soundness of general 32-bit pair stores (`checkStp32PairInsn`) in both `.erased` and `.traced`
    leak models (`0 sorry`, `0 bv_decide`, including `.xzr` operands). -/
public theorem checkStp32PairInsn_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkStp32PairInsn cc rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.stp .W32 rt1 rt2 addr) st st' ops := by
  simp only [checkStp32PairInsn] at hChk
  cases hAddr : checkAddrOps st addr .w32 ops with
  | none => simp [hAddr] at hChk
  | some res =>
      simp only [hAddr] at hChk
      cases hLk1 : lookupReg32Op (LocMap.shift st.locMap res.pushed) rt1 with
      | none => simp [hLk1] at hChk
      | some v1Op =>
          simp only [hLk1] at hChk
          cases hLk2 : lookupReg32Op (LocMap.shift st.locMap (res.pushed + 1)) rt2 with
          | none => simp [hLk2] at hChk
          | some v2Op =>
              simp only [hLk2] at hChk
              split at hChk
              · rename_i hRest
                rw [arm64OpsEq_iff] at hRest
                cases hWb : checkAddrWbUpdate cc st addr
                    (LocMap.shift st.locMap (res.pushed + 4))
                    (res.wbVar?.map (· + 4)) with
                | none => simp [hWb] at hChk
                | some wbPair =>
                    rcases wbPair with ⟨lm1, spOff1⟩
                    simp only [hWb, Option.some.injEq] at hChk
                    subst hChk
                    intro envCtx cfg fs onExit env tr s k
                    ipm enter as [hL1, hMode, hDec, hStepRel, hWp]
                    have hMatchOfRel :
                        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env tr s ⊢
                        ⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                          st.locMap env s⌝ ∗
                        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env tr s := by
                      dsimp only [L1StepRel]
                      rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_readLoc]
                      ipm enter as [pure hP, hRestRel]
                      ipm frame!
                      ipm goal pure; exact hP.1
                    ipm have [pure hMatch, hStepRel'] consuming hStepRel by hMatchOfRel
                    ipm have [exists p0, [pure hP0, hTailWp]] consuming hWp by
                      checkAddrOps_wp lm envCtx cfg fs.ab onExit st addr .w32 ops res env s k hMatch hAddr
                    rcases hP0 with ⟨hLen0, hEaV, hWbM, hSpAl⟩
                    have hCast :
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit res.restOps (p0 ++ env) k ⊢
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                          [v1Op, v2Op,
                           .store .w32 (res.eaVar + 2) 1,
                           .pure (.const .w64 4#64) [],
                           .pure (.bin .add .w64) [res.eaVar + 3, 0],
                           .store .w32 0 2] (p0 ++ env) k := by
                      rw [hRest]; exact AtomSep.Entails.rfl
                    ipm have hTailWp' consuming hTailWp by hCast
                    have hTail := stp32_tail_wp useTpidr lm ctx cfg cc envCtx fs onExit pc rt1 rt2 addr
                      st lm1 spOff1 res.eaVar res.wbVar? res.pushed v1Op v2Op
                      env (p0 ++ env) tr s k ⟨p0, hLen0, rfl⟩ hEaV hWbM hSpAl hLk1 hLk2 hWb
                    ipm goal apply by hTail
                    ipm frame!
              · cases hChk

public theorem checkStp32PairInsn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (rt1 rt2 : _root_.Arm64.Reg) (addr : _root_.Arm64.AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkStp32PairInsn cc rt1 rt2 addr st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.stp .W32 rt1 rt2 addr) st st' ops :=
  checkStp32PairInsn_soundOpt true lm ctx cc pc rt1 rt2 addr st st' ops hChk

private theorem arm64_wpOps_allocaAddr0_cons
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (off : Int) (rest : List Op) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (.pure (.allocaAddr 0 off) [] :: rest) env k =
      wpOps arm64V4Arch lm envCtx cfg ab onExit rest
        (Val.int .w64 (ab 0 + intToBv64 off) :: env) k := by
  change wpOp arm64V4Arch lm envCtx cfg ab onExit (.pure (.allocaAddr 0 off) []) env
    (fun env1 => wpOps arm64V4Arch lm envCtx cfg ab onExit rest env1 k) = _
  simp only [wpOp, evalCorePureOp, intToBv64]

private theorem checkSpAllocaMem_ldr_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64)
    (w : RegWidth) (sz : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hOffMod : st.spOffset % 16 = 0)
    (hChk : checkSpAllocaMemInsn cc localBaseOff (.ldr w sz signed rt addr) st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc (.ldr w sz signed rt addr) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
        simp only [checkSpAllocaMemInsn, decide_eq_true hOffMod, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hChk
        have hAddrInfo : ∃ imm : BitVec 64,
            (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
            ∃ rest lm',
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let extOps := loadExtOps w sz signed
              ops = .pure (.allocaAddr 0 off) [] :: rest ∧
              rest = [.load (arm64MemWidthToMemW sz) 0] ++ extOps ∧
              checkGprWriteUpdate cc st rt (LocMap.shift st.locMap (2 + extOps.length)) 0 = some lm' ∧
              st' = { st with locMap := lm' } := by
          cases addr with
          | Offset base imm =>
              cases base with
              | sp =>
                  cases ops with
                  | nil => simp at hChk
                  | cons op0 rest =>
                      dsimp only at hChk
                      split at hChk
                      · rename_i hCond
                        simp only [Bool.and_eq_true, arm64OpEq_iff, arm64OpsEq_iff] at hCond
                        cases hUpd : checkGprWriteUpdate cc st rt
                            (LocMap.shift st.locMap (2 + (loadExtOps w sz signed).length)) 0 with
                        | none => simp [hUpd] at hChk
                        | some lm' =>
                            simp only [hUpd, Option.some.injEq] at hChk
                            exact ⟨imm, Or.inl rfl, rest, lm', hCond.1 ▸ rfl, hCond.2, hUpd, hChk.symm⟩
                      · cases hChk
              | _ => simp at hChk
          | UnscaledOffset base imm =>
              cases base with
              | sp =>
                  cases ops with
                  | nil => simp at hChk
                  | cons op0 rest =>
                      dsimp only at hChk
                      split at hChk
                      · rename_i hCond
                        simp only [Bool.and_eq_true, arm64OpEq_iff, arm64OpsEq_iff] at hCond
                        cases hUpd : checkGprWriteUpdate cc st rt
                            (LocMap.shift st.locMap (2 + (loadExtOps w sz signed).length)) 0 with
                        | none => simp [hUpd] at hChk
                        | some lm' =>
                            simp only [hUpd, Option.some.injEq] at hChk
                            exact ⟨imm, Or.inr rfl, rest, lm', hCond.1 ▸ rfl, hCond.2, hUpd, hChk.symm⟩
                      · cases hChk
              | _ => simp at hChk
          | _ => simp at hChk
        rcases hAddrInfo with ⟨imm, hAddr, rest, lm', rfl, rfl, hUpd, rfl⟩
        intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
        let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
        let off : Int := st.spOffset + imm.toInt - localBaseOff
        let extOps := loadExtOps w sz signed
        rw [show (.pure (.allocaAddr 0 off) [] :: ([.load (arm64MemWidthToMemW sz) 0] ++ extOps)) =
            [.pure (.allocaAddr 0 off) [], .load (arm64MemWidthToMemW sz) 0] ++ extOps by rfl]
        rw [arm64_wpOps_append]
        simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
          arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
          arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers,
          wpOps, wpOp, evalCorePureOp, envGet, List.getD_cons_zero, Val.as64]
        refine arm64_wpAtEffAt_load_branch_elim ?_
        ipm enter as [[_hCtx, hDit], hMode, hDec,
          [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]],
          [hEmit, exists dq, exists bs, [pure hLenBs, [hPts, hWand]]]]
        rcases hStepP with ⟨hMatch, hSp, hTls⟩
        have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
          allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
        have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
          rw [hSp, beq_iff_eq]
          exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
        have hSpAligned : AtomSep.checkMemSPAligned (.ldr w sz signed rt addr)
            (AtomSep.MachineRegs.ofState s) = true := by
          rcases hAddr with rfl | rfl <;>
            simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
              AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
              AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
        let ea := fs.ab 0 + intToBv64 off
        have hHad : AtomSep.evalMemReadAddr? pc (.ldr w sz signed rt addr)
            (AtomSep.MachineRegs.ofState s) = some (ea, sz.bytes) := by
          rcases hAddr with rfl | rfl <;>
            simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
              AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, ea, hEa]
        let rawVal := AtomSep.decodeMemSizedPure sz signed bs 0
        let rb' := (AtomSep.MachineRegs.ofState s).writeReg w rt rawVal
        have hFin : AtomSep.evalMemReadFinish? pc (.ldr w sz signed rt addr)
            (AtomSep.MachineRegs.ofState s) bs = some (pc + 4#64, rb') := by
          rcases hAddr with rfl | rfl <;> rfl
        have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldr w sz signed rt addr)
            (AtomSep.MachineRegs.ofState s) = some [.memRead ea sz.bytes] := by
          rcases hAddr with rfl | rfl <;>
            simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
              AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, ea, hEa]
        have hEffCt : AsmCore.ctTrace?
            ([.memRead ea sz.bytes] : List (AsmCore.Effect RegWidth)) =
            some [.memRead ea sz.bytes] := rfl
        have hDitCov : _root_.Arm64.isDitCovered (.ldr w sz signed rt addr) = true := rfl
        have hLenSz : bs.length = sz.bytes := hLenBs.trans (arm64MemWidthToMemW_bytes sz)
        have hCredOfEmit : arm64V4Arch.emitLeak lm (.memRead ea (arm64MemWidthToMemW sz)) ⊢
            (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) := by
          cases lm with
          | erased => simp only [arm64V4Arch_emitLeak_erased]; exact AtomSep.Entails.rfl
          | traced =>
              simp only [arm64V4Arch_emitLeak_traced_memRead, arm64MemWidthToMemW_bytes]
              exact AtomSep.sepConj_elim_left _ _
        ipm have hCred consuming hEmit by hCredOfEmit
        have hStep := arm64_step_mem_read_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
          (nextPc := pc + 4#64) (ea := ea) (insn := .ldr w sz signed rt addr)
          (s := s) (rb' := rb') (dq := dq) (width := sz.bytes) (bs := bs) (tr := tr)
          hSpAligned hHad hLenSz hFin hEff hDitCov hEffCt
        let s' := arm64ApplyRegs rb' s
        let env1 := Val.int .w64 ea :: env
        have hPost :
            ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: [.memRead ea sz.bytes])) ∗
              AtomSep.ptsTo ea dq bs) ∗
             (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
              (AtomSep.ptsTo ea dq bs -∗
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                  (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env1) k))) ⊢
            (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
              L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0
                lm' st.savedMap st.retState env2 tr1 s1 ∗
              k env2) := by
          ipm enter as [[hSt', hLeak', hPts'], [hPres0, hRet0, hW0]]
          ipm have hExtWp consuming [hW0, hPts'] by AtomSep.sepImp_mp _ _
          ipm have [exists pushed, [pure hPushed, hK0]] consuming hExtWp by
            loadExtOps_wp lm envCtx cfg fs.ab onExit w sz signed bs env1 k
          rcases hPushed with ⟨hLenP, hVal0⟩
          let env' := pushed ++ Val.decodeLE (arm64MemWidthToMemW sz) bs :: env1
          have hShiftMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
              Arm64Loc.readLoc (LocMap.shift st.locMap (2 + extOps.length)) env' s := by
            have hEq : env' = (pushed ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs,
                Val.int .w64 ea]) ++ env := by
              simp [env', env1]
            have hLenAll : (pushed ++ [Val.decodeLE (arm64MemWidthToMemW sz) bs,
                Val.int .w64 ea]).length = 2 + extOps.length := by
              simp [hLenP, extOps]; omega
            rw [hEq, ← hLenAll]
            exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
          have ⟨hMatch', hSp', hTls', hPres', hRet'⟩ :=
            checkGprWriteUpdate_sound useTpidr cc fs0 st w rt
              (LocMap.shift st.locMap (2 + extOps.length)) lm' 0 rawVal env' s
              hUpd hShiftMatch hVal0
          ipm goal exists s'
          ipm goal exists env'
          ipm goal exists (tr ++ (.pc pc :: [.memRead ea sz.bytes]))
          dsimp only [L1StepRel, FrameState.currentSp]
          rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
            arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPres', hRet']
          ipm frame!
          ipm goal pure
          exact ⟨hMatch', hSp'.trans hSp, hTls'.trans hTls⟩
        have hMain := arm64_wpAtEffAt_conseq_frame
          (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
            (AtomSep.ptsTo ea dq bs -∗
              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit extOps
                (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env1) k))
          AtomSep.Entails.rfl hStep hPost
        ipm goal apply by hMain
        cases lm <;> (dsimp only [fs0, ea, env1, intToBv64]; ipm frame!)

private theorem checkSpAllocaMem_str_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64)
    (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hOffMod : st.spOffset % 16 = 0)
    (hChk : checkSpAllocaMemInsn cc localBaseOff (.str sz rt addr) st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc (.str sz rt addr) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
        simp only [checkSpAllocaMemInsn, decide_eq_true hOffMod, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hChk
        have hAddrInfo : ∃ imm : BitVec 64,
            (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
            ∃ rest vOps kv vVar,
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let ti := strTruncInfo sz 0 vVar kv
              ops = .pure (.allocaAddr 0 off) [] :: rest ∧
              lookupRegOps (LocMap.shift st.locMap 1) rt = some (vOps, kv, vVar) ∧
              rest = vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1] ∧
              st' = { st with locMap := LocMap.shift st.locMap (1 + kv + ti.2.1) } := by
          cases addr with
          | Offset base imm =>
              cases base with
              | sp =>
                  cases ops with
                  | nil => simp at hChk
                  | cons op0 rest =>
                      dsimp only at hChk
                      split at hChk
                      · rename_i hOp0
                        rw [arm64OpEq_iff] at hOp0
                        cases hLk : lookupRegOps (LocMap.shift st.locMap 1) rt with
                        | none => simp [hLk] at hChk
                        | some p =>
                            rcases p with ⟨vOps, kv, vVar⟩
                            simp only [hLk] at hChk
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              cases hChk
                              exact ⟨imm, Or.inl rfl, rest, vOps, kv, vVar,
                                hOp0 ▸ rfl, rfl, hRest, rfl⟩
                            · cases hChk
                      · cases hChk
              | _ => simp at hChk
          | UnscaledOffset base imm =>
              cases base with
              | sp =>
                  cases ops with
                  | nil => simp at hChk
                  | cons op0 rest =>
                      dsimp only at hChk
                      split at hChk
                      · rename_i hOp0
                        rw [arm64OpEq_iff] at hOp0
                        cases hLk : lookupRegOps (LocMap.shift st.locMap 1) rt with
                        | none => simp [hLk] at hChk
                        | some p =>
                            rcases p with ⟨vOps, kv, vVar⟩
                            simp only [hLk] at hChk
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              cases hChk
                              exact ⟨imm, Or.inr rfl, rest, vOps, kv, vVar,
                                hOp0 ▸ rfl, rfl, hRest, rfl⟩
                            · cases hChk
                      · cases hChk
              | _ => simp at hChk
          | _ => simp at hChk
        rcases hAddrInfo with ⟨imm, hAddr, rest, vOps, kv, vVar, rfl, hLk, rfl, rfl⟩
        intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
        let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
        let off : Int := st.spOffset + imm.toInt - localBaseOff
        let ti := strTruncInfo sz 0 vVar kv
        rw [show (.pure (.allocaAddr 0 off) [] ::
              (vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1])) =
            [.pure (.allocaAddr 0 off) []] ++
              (vOps ++ (ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1])) by
          simp [List.append_assoc]]
        simp only [arm64_wpOps_append]
        simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
          arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
          arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers,
          wpOps, wpOp, evalCorePureOp]
        ipm enter as [[_hCtx, hDit], hMode, hDec,
          [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWpV]
        rcases hStepP with ⟨hMatch, hSp, hTls⟩
        let env1 := Val.int .w64 (fs.ab 0 + intToBv64 off) :: env
        have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            (LocMap.shift st.locMap 1) env1 s :=
          @LocMap.envMatches_shift_one _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
        ipm have [exists pv, [pure hPvP, hWpT]] consuming hWpV by
          lookupRegOps_wp lm envCtx cfg fs.ab onExit (LocMap.shift st.locMap 1) rt vOps kv vVar
            env1 s _ hMatch1 hLk
        rcases hPvP with ⟨hLenPv, hValV⟩
        have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
          allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
        have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
          rw [hSp, beq_iff_eq]
          exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
        have hSpAligned : AtomSep.checkMemSPAligned (.str sz rt addr)
            (AtomSep.MachineRegs.ofState s) = true := by
          rcases hAddr with rfl | rfl <;>
            simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
              AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
              AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
        let rawVal := (AtomSep.MachineRegs.ofState s).readReg64 rt
        let newBs := AtomSep.encodeMemSizedPure sz rawVal
        have hLenNew : newBs.length = sz.bytes := by cases sz <;> rfl
        have hSpOf : (AtomSep.MachineRegs.ofState s).readReg64 .sp = s.sp := rfl
        have hEval : AtomSep.evalMemWrite? pc (.str sz rt addr) (AtomSep.MachineRegs.ofState s) =
            some (s.sp + imm, newBs, pc + 4#64, AtomSep.MachineRegs.ofState s) := by
          rcases hAddr with rfl | rfl <;>
            simp only [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure,
              AtomSep.applyAddrWritebackPure, hSpOf, rawVal, newBs]
        have hEff : AtomSep.Effects.evalMemWriteEff? (.str sz rt addr) (AtomSep.MachineRegs.ofState s) =
            some [.memWrite (s.sp + imm) sz.bytes] := by
          rcases hAddr with rfl | rfl <;>
            simp only [AtomSep.Effects.evalMemWriteEff?, AtomSep.evalAddrModePure, hSpOf]
        have hEffCt : AsmCore.ctTrace?
            ([.memWrite (s.sp + imm) sz.bytes] : List (AsmCore.Effect RegWidth)) =
            some [.memWrite (s.sp + imm) sz.bytes] := rfl
        have hTruncExtract :
            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ti.1 (pv ++ env1)
              (fun env' => wpOp arm64V4Arch lm envCtx cfg fs.ab onExit
                (.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1) env' k) ⊢
            ∃ₛ pt : List Val,
              ⌜pt.length = ti.2.1⌝ ∗
              (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) ∗
              |==> (wpWritable arm64V4Arch.logic (s.sp + imm) sz.bytes ∗
                (AtomSep.ptsTo (s.sp + imm) .full newBs -∗ k (pt ++ pv ++ env1))) := by
          have hEaInPv : envGet (pv ++ env1) kv = .int .w64 (s.sp + imm) := by
            simp only [envGet, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : pv.length ≤ kv),
              hLenPv, Nat.sub_self, env1, List.getElem?_cons_zero, Option.getD_some, hEa]
          have hEaShift : ∀ v : Val, envGet (v :: (pv ++ env1)) (0 + kv + 1) = .int .w64 (s.sp + imm) := by
            intro v
            simpa [envGet, Nat.zero_add] using hEaInPv
          have hCredOfEmit : ∀ a, arm64V4Arch.emitLeak lm (.memWrite a (arm64MemWidthToMemW sz)) ⊢
              (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes) := by
            intro a
            cases lm with
            | erased => simp only [arm64V4Arch_emitLeak_erased]; exact AtomSep.Entails.rfl
            | traced =>
                simp only [arm64V4Arch_emitLeak_traced_memWrite, arm64MemWidthToMemW_bytes]
                exact AtomSep.sepConj_elim_left _ _
          cases sz with
          | X64 =>
              simp only [ti, strTruncInfo, wpOps, wpOp, Nat.zero_add, hEaInPv, hValV, Val.as64,
                arm64MemWidthToMemW]
              refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ [])
              refine AtomSep.pure_sepConj_intro_left rfl ?_
              exact AtomSep.sepConj_mono (hCredOfEmit (s.sp + imm)) AtomSep.Entails.rfl
          | W32 =>
              have hEnc : Val.encodeLE .w32 (.int .w32 (((AtomSep.MachineRegs.ofState s).readReg64 rt).truncate 32)) = newBs :=
                encodeLE_arm64MemWidth_eq .W32 rawVal
              simp only [ti, strTruncInfo, wpOps, wpOp, evalCorePureOp, envGetList, argAt,
                List.map_cons, List.map_nil, List.getD_cons_zero, hValV, Val.asInt, ↓reduceDIte,
                arm64MemWidthToW, W.bits, hEaShift, envGet, Val.as64, arm64MemWidthToMemW, hEnc]
              refine AtomSep.Entails.trans ?_
                (AtomSep.sepExists_intro _ [Val.int .w32 (((AtomSep.MachineRegs.ofState s).readReg64 rt).truncate 32)])
              refine AtomSep.pure_sepConj_intro_left rfl ?_
              exact AtomSep.sepConj_mono (hCredOfEmit (s.sp + imm)) AtomSep.Entails.rfl
          | H16 =>
              have hEnc : Val.encodeLE .w16 (.int .w16 (((AtomSep.MachineRegs.ofState s).readReg64 rt).truncate 16)) = newBs :=
                encodeLE_arm64MemWidth_eq .H16 rawVal
              simp only [ti, strTruncInfo, wpOps, wpOp, evalCorePureOp, envGetList, argAt,
                List.map_cons, List.map_nil, List.getD_cons_zero, hValV, Val.asInt, ↓reduceDIte,
                arm64MemWidthToW, W.bits, hEaShift, envGet, Val.as64, arm64MemWidthToMemW, hEnc]
              refine AtomSep.Entails.trans ?_
                (AtomSep.sepExists_intro _ [Val.int .w16 (((AtomSep.MachineRegs.ofState s).readReg64 rt).truncate 16)])
              refine AtomSep.pure_sepConj_intro_left rfl ?_
              exact AtomSep.sepConj_mono (hCredOfEmit (s.sp + imm)) AtomSep.Entails.rfl
          | B8 =>
              have hEnc : Val.encodeLE .w8 (.int .w8 (((AtomSep.MachineRegs.ofState s).readReg64 rt).truncate 8)) = newBs :=
                encodeLE_arm64MemWidth_eq .B8 rawVal
              simp only [ti, strTruncInfo, wpOps, wpOp, evalCorePureOp, envGetList, argAt,
                List.map_cons, List.map_nil, List.getD_cons_zero, hValV, Val.asInt, ↓reduceDIte,
                arm64MemWidthToW, W.bits, hEaShift, envGet, Val.as64, arm64MemWidthToMemW, hEnc]
              refine AtomSep.Entails.trans ?_
                (AtomSep.sepExists_intro _ [Val.int .w8 (((AtomSep.MachineRegs.ofState s).readReg64 rt).truncate 8)])
              refine AtomSep.pure_sepConj_intro_left rfl ?_
              exact AtomSep.sepConj_mono (hCredOfEmit (s.sp + imm)) AtomSep.Entails.rfl
        ipm have [exists pt, [pure hLenPt, hCred, hBupd]] consuming hWpT by hTruncExtract
        ipm update [hWr, hWand] from hyp hBupd
        have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
          (nextPc := pc + 4#64) (ea := s.sp + imm) (insn := .str sz rt addr)
          (s := s) (rb' := AtomSep.MachineRegs.ofState s) (newBs := newBs) (tr := tr)
          hSpAligned hEval hEff hEffCt
        simp only [hLenNew] at hStep
        let s' := arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s
        let env' := pt ++ pv ++ env1
        have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l :=
          readLoc_arm64ApplyRegs_ofState s
        have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s' =
            PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
          preservedMap_interp_ext_state fs0 st.savedMap s s' (fun l _ => hReadEq l)
        have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s' =
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
          retAddrRes_ext_state cc fs0 st.retState s s' (fun _ _ => hReadEq .x30)
        have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            (LocMap.shift st.locMap (1 + kv + ti.2.1)) env' s' := by
          have hEq : env' = (pt ++ pv ++ [Val.int .w64 (fs.ab 0 + intToBv64 off)]) ++ env := by
            simp [env', env1, List.append_assoc]
          have hLenAll : (pt ++ pv ++ [Val.int .w64 (fs.ab 0 + intToBv64 off)]).length =
              1 + kv + ti.2.1 := by
            simp [hLenPt, hLenPv]; omega
          intro l v hLu
          rw [hReadEq l]
          rw [hEq, ← hLenAll] at *
          exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch l v hLu
        have hPost :
            ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: [.memWrite (s.sp + imm) sz.bytes])) ∗
              AtomSep.ptsTo (s.sp + imm) .full newBs) ∗
             (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
              (AtomSep.ptsTo (s.sp + imm) .full newBs -∗ k env'))) ⊢
            (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
              L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0
                (LocMap.shift st.locMap (1 + kv + ti.2.1)) st.savedMap st.retState env2 tr1 s1 ∗
              k env2) := by
          ipm enter as [[hSt', hLeak', hPts'], [hPres0, hRet0, hW0]]
          ipm have hK0 consuming [hW0, hPts'] by AtomSep.sepImp_mp _ _
          ipm goal exists s'
          ipm goal exists env'
          ipm goal exists (tr ++ (.pc pc :: [.memWrite (s.sp + imm) sz.bytes]))
          dsimp only [L1StepRel, FrameState.currentSp]
          rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
            arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPresEq, hRetEq]
          ipm frame!
        have hMain := arm64_wpAtEffAt_conseq_frame
          (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
            (AtomSep.ptsTo (s.sp + imm) .full newBs -∗ k env'))
          AtomSep.Entails.rfl hStep hPost
        ipm goal apply by hMain
        cases lm <;> (dsimp only [fs0, env']; ipm frame!)

private theorem checkSpAllocaMem_ldp_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64)
    (w : RegWidth) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hOffMod : st.spOffset % 16 = 0)
    (hChk : checkSpAllocaMemInsn cc localBaseOff (.ldp w signed rt1 rt2 addr) st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc (.ldp w signed rt1 rt2 addr) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
        simp only [checkSpAllocaMemInsn, decide_eq_true hOffMod, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hChk
        cases w with
        | W32 =>
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                let off : Int := st.spOffset + imm.toInt - localBaseOff
                ((∃ lm1 lm2,
                  signed = false ∧
                  ops = .pure (.allocaAddr 0 off) [] ::
                    [.load .w32 0, .pure (.zext .w32 .w64) [0],
                     .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [3, 0],
                     .load .w32 0, .pure (.zext .w32 .w64) [0]] ∧
                  checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 7) 4 = some lm1 ∧
                  checkGprWriteUpdate cc st rt2 lm1 0 = some lm2 ∧
                  st' = { st with locMap := lm2 }) ∨
                (∃ lm1 lm2,
                  let ext := ldp32ExtOps signed rt1 rt2
                  ops = .pure (.allocaAddr 0 off) [] ::
                    ([.load .w32 0, .pure (.const .w64 4#64) [],
                      .pure (.bin .add .w64) [2, 0], .load .w32 0] ++ ext.1) ∧
                  checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap (5 + ext.2.1)) ext.2.2.1 = some lm1 ∧
                  checkGprWriteUpdate cc st rt2 lm1 ext.2.2.2 = some lm2 ∧
                  st' = { st with locMap := lm2 })) := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            split at hChk
                            · rename_i hInter
                              simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpsEq_iff] at hInter
                              cases hU1 : checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 7) 4 with
                              | none => simp [hU1] at hChk
                              | some lm1 =>
                                  simp only [hU1] at hChk
                                  cases hU2 : checkGprWriteUpdate cc st rt2 lm1 0 with
                                  | none => simp [hU2] at hChk
                                  | some lm2 =>
                                      simp only [hU2, Option.some.injEq] at hChk
                                      exact ⟨imm, Or.inl rfl, Or.inl ⟨lm1, lm2, hInter.1,
                                        by rw [hOp0, hInter.2], rfl, hU2, hChk.symm⟩⟩
                            · split at hChk
                              · rename_i _ hTrail
                                rw [arm64OpsEq_iff] at hTrail
                                cases hU1 : checkGprWriteUpdate cc st rt1
                                    (LocMap.shift st.locMap (5 + (ldp32ExtOps signed rt1 rt2).2.1))
                                    (ldp32ExtOps signed rt1 rt2).2.2.1 with
                                | none => simp [hU1] at hChk
                                | some lm1 =>
                                    simp only [hU1] at hChk
                                    cases hU2 : checkGprWriteUpdate cc st rt2 lm1
                                        (ldp32ExtOps signed rt1 rt2).2.2.2 with
                                    | none => simp [hU2] at hChk
                                    | some lm2 =>
                                        simp only [hU2, Option.some.injEq] at hChk
                                        exact ⟨imm, Or.inl rfl, Or.inr ⟨lm1, lm2,
                                          by rw [hOp0, hTrail], hU1, hU2, hChk.symm⟩⟩
                              · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            split at hChk
                            · rename_i hInter
                              simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpsEq_iff] at hInter
                              cases hU1 : checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 7) 4 with
                              | none => simp [hU1] at hChk
                              | some lm1 =>
                                  simp only [hU1] at hChk
                                  cases hU2 : checkGprWriteUpdate cc st rt2 lm1 0 with
                                  | none => simp [hU2] at hChk
                                  | some lm2 =>
                                      simp only [hU2, Option.some.injEq] at hChk
                                      exact ⟨imm, Or.inr rfl, Or.inl ⟨lm1, lm2, hInter.1,
                                        by rw [hOp0, hInter.2], rfl, hU2, hChk.symm⟩⟩
                            · split at hChk
                              · rename_i _ hTrail
                                rw [arm64OpsEq_iff] at hTrail
                                cases hU1 : checkGprWriteUpdate cc st rt1
                                    (LocMap.shift st.locMap (5 + (ldp32ExtOps signed rt1 rt2).2.1))
                                    (ldp32ExtOps signed rt1 rt2).2.2.1 with
                                | none => simp [hU1] at hChk
                                | some lm1 =>
                                    simp only [hU1] at hChk
                                    cases hU2 : checkGprWriteUpdate cc st rt2 lm1
                                        (ldp32ExtOps signed rt1 rt2).2.2.2 with
                                    | none => simp [hU2] at hChk
                                    | some lm2 =>
                                        simp only [hU2, Option.some.injEq] at hChk
                                        exact ⟨imm, Or.inr rfl, Or.inr ⟨lm1, lm2,
                                          by rw [hOp0, hTrail], hU1, hU2, hChk.symm⟩⟩
                              · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr,
              ⟨lm1, lm2, rfl, rfl, hU1, hU2, rfl⟩ | ⟨lm1, lm2, rfl, hU1, hU2, rfl⟩⟩
            ·
                intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
                let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
                let off : Int := st.spOffset + imm.toInt - localBaseOff
                simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
                  arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
                  arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers,
                  wpOps, wpOp, evalCorePureOp, envGet, List.getD_cons_zero, Val.as64, MemW.bytes]
                refine arm64_wpAtEffAt_load_branch_elim ?_
                ipm enter as [[_hCtx, hDit], hMode, hDec,
                  [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]],
                  [hEm1, exists dq1, exists bs1, [pure hLen1, [hPts1, hW1]]]]
                rcases hStepP with ⟨hMatch, hSp, hTls⟩
                have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
                  allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
                let ea := fs.ab 0 + intToBv64 off
                let v1Raw := AsmCore.word32OfBytesLE bs1 0
                let v1Ext := v1Raw.zeroExtend 64
                have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
                  rw [hSp, beq_iff_eq]
                  exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
                have hAddrSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
                  rcases hAddr with rfl | rfl <;>
                    simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                      _root_.Arm64.AddrMode.baseReg,
                      AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
                have hEaEval : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea := by
                  rcases hAddr with rfl | rfl <;>
                    simp [AtomSep.evalAddrModePure, AtomSep.MachineRegs.ofState,
                      AtomSep.MachineRegs.readReg64, ea, hEa]
                have hNoWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 = none := by
                  rcases hAddr with rfl | rfl <;> rfl
                ipm have hCr1 consuming hEm1 by arm64_emitLeak_memRead_weaken lm ea .w32
                have hW1Step :
                    (AtomSep.ptsTo ea dq1 bs1 -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                        [.pure (.zext .w32 .w64) [0], .pure (.const .w64 4#64) [],
                         .pure (.bin .add .w64) [3, 0], .load .w32 0, .pure (.zext .w32 .w64) [0]]
                        (Val.decodeLE .w32 bs1 :: Val.int .w64 ea :: env) k) ⊢
                    (AtomSep.ptsTo ea dq1 bs1 -∗
                      ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 4) ∗
                        ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                            ⌜bs2.length = 4⌝ ∗ AtomSep.ptsTo (ea + 4#64) dq2 bs2 ∗
                            (AtomSep.ptsTo (ea + 4#64) dq2 bs2 -∗
                              k (Val.int .w64 ((AsmCore.word32OfBytesLE bs2 0).zeroExtend 64) ::
                                 Val.int .w32 (AsmCore.word32OfBytesLE bs2 0) ::
                                 Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 ::
                                 Val.int .w64 v1Ext :: Val.int .w32 v1Raw :: Val.int .w64 ea :: env)))
                         ∨ₛ
                         (AtomSep.ptsToUninit (ea + 4#64) 4 ∗
                            ∀ₛ bs2 : List (BitVec 8),
                              ⌜bs2.length = 4⌝ -∗ AtomSep.ptsTo (ea + 4#64) .full bs2 -∗
                                k (Val.int .w64 ((AsmCore.word32OfBytesLE bs2 0).zeroExtend 64) ::
                                   Val.int .w32 (AsmCore.word32OfBytesLE bs2 0) ::
                                   Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 ::
                                   Val.int .w64 v1Ext :: Val.int .w32 v1Raw :: Val.int .w64 ea :: env))))) := by
                  refine AtomSep.sepImp_mono AtomSep.Entails.rfl ?_
                  simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                    evalCorePureOp, envGetList, argAt, envGet, Val.decodeLE, Val.asInt, Val.as64,
                    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
                    ↓reduceDIte, evalBinOp, MemW.bytes, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure]
                  exact AtomSep.sepConj_mono (arm64_emitLeak_memRead_weaken lm (ea + 4#64) .w32)
                    (AtomSep.Entails.refl _)
                ipm have hW1Clean consuming hW1 by hW1Step
                ipm have hPts1Ea consuming hPts1 by (AtomSep.Entails.rfl : _ ⊢ AtomSep.ptsTo ea dq1 bs1)
                ipm goal apply by arm64_wpAtEffAt_ptsTo_pair_load_or_extract_lm lm 4 (by omega)
                  (ea2 := ea + 4#64)
                  (K := fun bs2 => k (Val.int .w64 ((AsmCore.word32OfBytesLE bs2 0).zeroExtend 64) ::
                     Val.int .w32 (AsmCore.word32OfBytesLE bs2 0) ::
                     Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 ::
                     Val.int .w64 v1Ext :: Val.int .w32 v1Raw :: Val.int .w64 ea :: env)) hLen1
                ipm frame [hPts1Ea, hW1Clean]
                ipm intro [hPts1', hCr2, exists dq2, exists bs2, [pure hLen2, hPts2, hWBoth]]
                ipm have hCr8 consuming [hCr1, hCr2] by arm64_memCred_pair lm 4
                let v2Raw := AsmCore.word32OfBytesLE bs2 0
                let v2Ext := v2Raw.zeroExtend 64
                let env' := Val.int .w64 v2Ext :: Val.int .w32 v2Raw ::
                  Val.int .w64 (ea + 4#64) :: Val.int .w64 4#64 ::
                  Val.int .w64 v1Ext :: Val.int .w32 v1Raw :: Val.int .w64 ea :: env
                let rb := AtomSep.MachineRegs.ofState s
                let rb1 := rb.writeReg .W32 rt1 v1Ext
                let rb2 := rb1.writeReg .W32 rt2 v2Ext
                let s1 := arm64ApplyRegs rb1 s
                let s2 := arm64ApplyRegs rb2 s
                have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (LocMap.shift st.locMap 7) env' s := by
                  have hEq : env' = ([Val.int .w64 v2Ext, Val.int .w32 v2Raw,
                      Val.int .w64 (ea + 4#64), Val.int .w64 4#64,
                      Val.int .w64 v1Ext, Val.int .w32 v1Raw, Val.int .w64 ea]) ++ env := rfl
                  rw [hEq]
                  exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _
                    [Val.int .w64 v2Ext, Val.int .w32 v2Raw, Val.int .w64 (ea + 4#64),
                     Val.int .w64 4#64, Val.int .w64 v1Ext, Val.int .w32 v1Raw, Val.int .w64 ea] _ hMatch
                have hV1Trunc : (v1Ext.truncate 32).zeroExtend 64 = v1Ext := by
                  dsimp only [v1Ext]; bv_omega
                have hV2Trunc : (v2Ext.truncate 32).zeroExtend 64 = v2Ext := by
                  dsimp only [v2Ext]; bv_omega
                have ⟨hM1, hSp1, hTls1, hPres1, hRet1⟩ :=
                  checkGprWriteUpdate_sound useTpidr cc fs0 st .W32 rt1 (LocMap.shift st.locMap 7) lm1 4 v1Ext env' s
                    hU1 hMatchShift (by simp [env', envGet, hV1Trunc])
                have hS2Eq : s2 = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg .W32 rt2 v2Ext) s1 := by
                  simp [s2, s1, rb2, rb1, arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
                have ⟨hM2, hSp2, hTls2, hPres2, hRet2⟩ :=
                  checkGprWriteUpdate_sound useTpidr cc fs0 st .W32 rt2 lm1 lm2 0 v2Ext env' s1
                    hU2 hM1 (by simp [env', envGet, hV2Trunc])
                rw [← hS2Eq] at hM2 hSp2 hTls2 hPres2 hRet2
                have hStep := arm64_ldp32_pair_wp_2dq useTpidr lm (onExit := onExit) (pc := pc) (ea := ea)
                  (rt1 := rt1) (rt2 := rt2) (addr := addr) (s := s) (dq1 := dq1) (dq2 := dq2)
                  (bs1 := bs1) (bs2 := bs2) (tr := tr) hAddrSpAl hEaEval hNoWb hLen1 hLen2
                let tr' := tr ++ [.pc pc, .memRead ea 4, .memRead (ea + 4#64) 4]
                have hPost :
                    ((arm64StateOwnOpt useTpidr s2 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                      AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + 4#64) dq2 bs2) ∗
                     (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                      (AtomSep.ptsTo ea dq1 bs1 -∗ (AtomSep.ptsTo (ea + 4#64) dq2 bs2 -∗ k env')))) ⊢
                    (∃ₛ s' : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0 lm2 st.savedMap st.retState env2 tr1 s' ∗
                      k env2) := by
                  ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hW0]]
                  ipm have hW2' consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
                  ipm have hK0 consuming [hW2', hP2] by AtomSep.sepImp_mp _ _
                  ipm goal exists s2
                  ipm goal exists env'
                  ipm goal exists tr'
                  dsimp only [L1StepRel, FrameState.currentSp]
                  rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                    arm64L0Machine_readSp, arm64L0Machine_readTls, arm64L0Machine_readLoc,
                    arm64V4Arch_tlsBase, hPres2, hPres1, hRet2, hRet1]
                  ipm frame!
                  ipm goal pure
                  exact ⟨hM2, by rw [hSp2, hSp1, hSp], by rw [hTls2, hTls1, hTls]⟩
                have hMain := arm64_wpAtEffAt_conseq_frame
                  (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                    (AtomSep.ptsTo ea dq1 bs1 -∗ (AtomSep.ptsTo (ea + 4#64) dq2 bs2 -∗ k env')))
                  AtomSep.Entails.rfl hStep hPost
                ipm goal apply by hMain
                dsimp only [fs0, env', v1Ext, v1Raw, v2Ext, v2Raw]
                ipm frame!
            · intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let env1 := Val.int .w64 (fs.ab 0 + intToBv64 off) :: env
              have hSpOfRel :
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                    st.locMap st.savedMap st.retState env tr s ⊢
                  ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                    st.locMap st.savedMap st.retState env tr s := by
                dsimp only [L1StepRel, FrameState.currentSp]
                rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_readSp]
                ipm enter as [pure hP, hRestRel]
                ipm frame!
                ipm goal pure; exact hP.2.1
              have hUnfoldHead :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    (.pure (.allocaAddr 0 off) [] ::
                      ([.load .w32 0, .pure (.const .w64 4#64) [],
                        .pure (.bin .add .w64) [2, 0], .load .w32 0] ++
                        (ldp32ExtOps signed rt1 rt2).1)) env k ⊢
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    ([.load .w32 0, .pure (.const .w64 4#64) [],
                      .pure (.bin .add .w64) [2, 0], .load .w32 0] ++
                      (ldp32ExtOps signed rt1 rt2).1) env1 k := by
                rw [arm64_wpOps_allocaAddr0_cons]
                exact AtomSep.Entails.rfl
              ipm enter as [hL1, hMode, hDec, hStepRel, hWp]
              ipm have [pure hSp, hStepRel'] consuming hStepRel by hSpOfRel
              ipm have hTailWp consuming hWp by hUnfoldHead
              have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
                allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
              have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
                rw [hSp, beq_iff_eq]
                exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
              have hAddrSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
                rcases hAddr with rfl | rfl <;>
                  simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                    _root_.Arm64.AddrMode.baseReg,
                    AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
              have hEaVar : envGet env1 0 =
                  .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 := by
                rcases hAddr with rfl | rfl <;>
                  simp [env1, envGet, hEa, AtomSep.evalAddrModePure,
                    AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64]
              have hWbM : WbEnvMatch none
                  (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1 := by
                rcases hAddr with rfl | rfl <;> simp [WbEnvMatch, AtomSep.evalAddrModePure]
              have hShiftEq : 1 + (4 + (ldp32ExtOps signed rt1 rt2).2.1) =
                  5 + (ldp32ExtOps signed rt1 rt2).2.1 := by omega
              have hWbUpd : checkAddrWbUpdate cc st addr
                  (LocMap.shift st.locMap (1 + (4 + (ldp32ExtOps signed rt1 rt2).2.1)))
                  (Option.map (· + (4 + (ldp32ExtOps signed rt1 rt2).2.1)) none) =
                  some (LocMap.shift st.locMap (5 + (ldp32ExtOps signed rt1 rt2).2.1), st.spOffset) := by
                rw [hShiftEq]; rcases hAddr with rfl | rfl <;> rfl
              have hTail := ldp32_tail_wp useTpidr lm ctx cfg cc envCtx fs onExit pc signed rt1 rt2 addr
                st (LocMap.shift st.locMap (5 + (ldp32ExtOps signed rt1 rt2).2.1)) lm1 lm2
                st.spOffset 0 none 1 env env1 tr s k
                ⟨[Val.int .w64 (fs.ab 0 + intToBv64 off)], rfl, rfl⟩
                hEaVar hWbM hAddrSpAl hWbUpd hU1 hU2
              ipm goal apply by hTail
              ipm frame!
        | W64 =>
            cases signed with
            | true => simp at hChk
            | false =>
                have hAddrInfo : ∃ imm : BitVec 64,
                    (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                    ∃ lm1 lm2,
                      let off : Int := st.spOffset + imm.toInt - localBaseOff
                      ops = .pure (.allocaAddr 0 off) [] ::
                        [.load .w64 0, .pure (.const .w64 8#64) [],
                         .pure (.bin .add .w64) [2, 0], .load .w64 0] ∧
                      checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 5) 3 = some lm1 ∧
                      checkGprWriteUpdate cc st rt2 lm1 0 = some lm2 ∧
                      st' = { st with locMap := lm2 } := by
                  cases addr with
                  | Offset base imm =>
                      cases base with
                      | sp =>
                          cases ops with
                          | nil => simp at hChk
                          | cons op0 rest =>
                              dsimp only at hChk
                              split at hChk
                              · rename_i hCond
                                simp only [Bool.and_eq_true, arm64OpEq_iff, arm64OpsEq_iff] at hCond
                                cases hU1 : checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 5) 3 with
                                | none => simp [hU1] at hChk
                                | some lm1 =>
                                    simp only [hU1] at hChk
                                    cases hU2 : checkGprWriteUpdate cc st rt2 lm1 0 with
                                    | none => simp [hU2] at hChk
                                    | some lm2 =>
                                        simp only [hU2, Option.some.injEq] at hChk
                                        exact ⟨imm, Or.inl rfl, lm1, lm2,
                                          by rw [hCond.1, hCond.2], rfl, hU2, hChk.symm⟩
                              · cases hChk
                      | _ => simp at hChk
                  | UnscaledOffset base imm =>
                      cases base with
                      | sp =>
                          cases ops with
                          | nil => simp at hChk
                          | cons op0 rest =>
                              dsimp only at hChk
                              split at hChk
                              · rename_i hCond
                                simp only [Bool.and_eq_true, arm64OpEq_iff, arm64OpsEq_iff] at hCond
                                cases hU1 : checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 5) 3 with
                                | none => simp [hU1] at hChk
                                | some lm1 =>
                                    simp only [hU1] at hChk
                                    cases hU2 : checkGprWriteUpdate cc st rt2 lm1 0 with
                                    | none => simp [hU2] at hChk
                                    | some lm2 =>
                                        simp only [hU2, Option.some.injEq] at hChk
                                        exact ⟨imm, Or.inr rfl, lm1, lm2,
                                          by rw [hCond.1, hCond.2], rfl, hU2, hChk.symm⟩
                              · cases hChk
                      | _ => simp at hChk
                  | _ => simp at hChk
                rcases hAddrInfo with ⟨imm, hAddr, lm1, lm2, rfl, hU1, hU2, rfl⟩
                intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
                let off : Int := st.spOffset + imm.toInt - localBaseOff
                let env1 := Val.int .w64 (fs.ab 0 + intToBv64 off) :: env
                have hSpOfRel :
                    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                      st.locMap st.savedMap st.retState env tr s ⊢
                    ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
                    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                      st.locMap st.savedMap st.retState env tr s := by
                  dsimp only [L1StepRel, FrameState.currentSp]
                  rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_readSp]
                  ipm enter as [pure hP, hRestRel]
                  ipm frame!
                  ipm goal pure; exact hP.2.1
                have hUnfoldHead :
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                      (.pure (.allocaAddr 0 off) [] ::
                        [.load .w64 0, .pure (.const .w64 8#64) [],
                         .pure (.bin .add .w64) [2, 0], .load .w64 0]) env k ⊢
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                      [.load .w64 0, .pure (.const .w64 8#64) [],
                       .pure (.bin .add .w64) [2, 0], .load .w64 0] env1 k := by
                  rw [arm64_wpOps_allocaAddr0_cons]
                  exact AtomSep.Entails.rfl
                ipm enter as [hL1, hMode, hDec, hStepRel, hWp]
                ipm have [pure hSp, hStepRel'] consuming hStepRel by hSpOfRel
                ipm have hTailWp consuming hWp by hUnfoldHead
                have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
                  allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
                have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
                  rw [hSp, beq_iff_eq]
                  exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
                have hAddrSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
                  rcases hAddr with rfl | rfl <;>
                    simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                      _root_.Arm64.AddrMode.baseReg,
                      AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
                have hEaVar : envGet env1 0 =
                    .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 := by
                  rcases hAddr with rfl | rfl <;>
                    simp [env1, envGet, hEa, AtomSep.evalAddrModePure,
                      AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64]
                have hWbM : WbEnvMatch none
                    (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1 := by
                  rcases hAddr with rfl | rfl <;> simp [WbEnvMatch, AtomSep.evalAddrModePure]
                have hWbUpd : checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (1 + 4))
                    (Option.map (· + 4) none) = some (LocMap.shift st.locMap 5, st.spOffset) := by
                  rcases hAddr with rfl | rfl <;> rfl
                have hTail := ldp64_tail_wp useTpidr lm ctx cfg cc envCtx fs onExit pc rt1 rt2 addr
                  st (LocMap.shift st.locMap 5) lm1 lm2 st.spOffset 0 none 1 env env1 tr s k
                  ⟨[Val.int .w64 (fs.ab 0 + intToBv64 off)], rfl, rfl⟩
                  hEaVar hWbM hAddrSpAl hWbUpd hU1 hU2
                ipm goal apply by hTail
                ipm frame!

private theorem checkSpAllocaMem_stp_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64)
    (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hOffMod : st.spOffset % 16 = 0)
    (hChk : checkSpAllocaMemInsn cc localBaseOff (.stp w rt1 rt2 addr) st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc (.stp w rt1 rt2 addr) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
        simp only [checkSpAllocaMemInsn, decide_eq_true hOffMod, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hChk
        cases w with
        | W32 =>
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                let off : Int := st.spOffset + imm.toInt - localBaseOff
                (∃ v1Op v2Op,
                  ops = .pure (.allocaAddr 0 off) [] ::
                    [v1Op, v2Op,
                     .store .w32 2 1,
                     .pure (.const .w64 4#64) [],
                     .pure (.bin .add .w64) [3, 0],
                     .store .w32 0 2] ∧
                  lookupReg32Op (LocMap.shift st.locMap 1) rt1 = some v1Op ∧
                  lookupReg32Op (LocMap.shift st.locMap 2) rt2 = some v2Op ∧
                  st' = { st with locMap := LocMap.shift st.locMap 5 }) ∨
                (∃ v1Ops k1 v1Var v2Ops k2 v2Var,
                  let ea1 := k1 + k2
                  let v1' := v1Var + k2
                  ops = .pure (.allocaAddr 0 off) [] ::
                    (v1Ops ++ v2Ops ++
                      [.pure (.trunc .w64 .w32) [v1'],
                       .store .w32 (ea1 + 1) 0,
                       .pure (.const .w64 4#64) [],
                       .pure (.bin .add .w64) [ea1 + 2, 0],
                       .pure (.trunc .w64 .w32) [v2Var + 3],
                       .store .w32 1 0]) ∧
                  lookupRegOps (LocMap.shift st.locMap 1) rt1 = some (v1Ops, k1, v1Var) ∧
                  lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 = some (v2Ops, k2, v2Var) ∧
                  st' = { st with locMap := LocMap.shift st.locMap (1 + k1 + k2 + 4) }) := by
              have hExtract : ∀ (imm : BitVec 64) (op0 : Op) (rest : List Op),
                  ops = op0 :: rest →
                  (let off : Int := st.spOffset + imm.toInt - localBaseOff
                   if arm64OpEq op0 (.pure (.allocaAddr 0 off) []) then
                     let compact? : Option Arm64StepState :=
                       match lookupReg32Op (LocMap.shift st.locMap 1) rt1 with
                       | none => none
                       | some v1Op =>
                           match lookupReg32Op (LocMap.shift st.locMap 2) rt2 with
                           | none => none
                           | some v2Op =>
                               let expected : List Op :=
                                 [ v1Op, v2Op, .store .w32 2 1,
                                   .pure (.const .w64 4#64) [],
                                   .pure (.bin .add .w64) [3, 0],
                                   .store .w32 0 2 ]
                               if arm64OpsEq rest expected then
                                 some { st with locMap := LocMap.shift st.locMap 5 }
                               else none
                     match compact? with
                     | some st'' => some st''
                     | none =>
                         match lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                         | none => none
                         | some (v1Ops, k1, v1Var) =>
                             match lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                             | none => none
                             | some (v2Ops, k2, v2Var) =>
                                 let ea1 := k1 + k2
                                 let v1' := v1Var + k2
                                 let expected : List Op :=
                                   v1Ops ++ v2Ops ++
                                   [ .pure (.trunc .w64 .w32) [v1'],
                                     .store .w32 (ea1 + 1) 0,
                                     .pure (.const .w64 4#64) [],
                                     .pure (.bin .add .w64) [ea1 + 2, 0],
                                     .pure (.trunc .w64 .w32) [v2Var + 3],
                                     .store .w32 1 0 ]
                                 if arm64OpsEq rest expected then
                                   some { st with locMap := LocMap.shift st.locMap (1 + k1 + k2 + 4) }
                                 else none
                   else none) = some st' →
                  let off : Int := st.spOffset + imm.toInt - localBaseOff
                  (∃ v1Op v2Op,
                    ops = .pure (.allocaAddr 0 off) [] ::
                      [v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                       .pure (.bin .add .w64) [3, 0], .store .w32 0 2] ∧
                    lookupReg32Op (LocMap.shift st.locMap 1) rt1 = some v1Op ∧
                    lookupReg32Op (LocMap.shift st.locMap 2) rt2 = some v2Op ∧
                    st' = { st with locMap := LocMap.shift st.locMap 5 }) ∨
                  (∃ v1Ops k1 v1Var v2Ops k2 v2Var,
                    let ea1 := k1 + k2
                    let v1' := v1Var + k2
                    ops = .pure (.allocaAddr 0 off) [] ::
                      (v1Ops ++ v2Ops ++
                        [.pure (.trunc .w64 .w32) [v1'], .store .w32 (ea1 + 1) 0,
                         .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [ea1 + 2, 0],
                         .pure (.trunc .w64 .w32) [v2Var + 3], .store .w32 1 0]) ∧
                    lookupRegOps (LocMap.shift st.locMap 1) rt1 = some (v1Ops, k1, v1Var) ∧
                    lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 = some (v2Ops, k2, v2Var) ∧
                    st' = { st with locMap := LocMap.shift st.locMap (1 + k1 + k2 + 4) }) := by
                intro imm op0 rest hOps hBody
                dsimp only at hBody
                split at hBody
                · rename_i hOp0
                  rw [arm64OpEq_iff] at hOp0
                  cases hCmp : (match lookupReg32Op (LocMap.shift st.locMap 1) rt1 with
                    | none => none
                    | some v1Op =>
                        match lookupReg32Op (LocMap.shift st.locMap 2) rt2 with
                        | none => none
                        | some v2Op =>
                            if arm64OpsEq rest
                              [v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                               .pure (.bin .add .w64) [3, 0], .store .w32 0 2] then
                              some { st with locMap := LocMap.shift st.locMap 5 }
                            else none) with
                  | some st'' =>
                      simp only [hCmp, Option.some.injEq] at hBody
                      subst hBody
                      cases hLk1 : lookupReg32Op (LocMap.shift st.locMap 1) rt1 with
                      | none => simp [hLk1] at hCmp
                      | some v1Op =>
                          simp only [hLk1] at hCmp
                          cases hLk2 : lookupReg32Op (LocMap.shift st.locMap 2) rt2 with
                          | none => simp [hLk2] at hCmp
                          | some v2Op =>
                              simp only [hLk2] at hCmp
                              split at hCmp
                              · rename_i hRest
                                rw [arm64OpsEq_iff] at hRest
                                simp only [Option.some.injEq] at hCmp
                                exact Or.inl ⟨v1Op, v2Op, by rw [hOps, hOp0, hRest], rfl, rfl, hCmp.symm⟩
                              · cases hCmp
                  | none =>
                      simp only [hCmp] at hBody
                      cases hLk1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                      | none => simp [hLk1] at hBody
                      | some t1 =>
                          rcases t1 with ⟨v1Ops, k1, v1Var⟩
                          simp only [hLk1] at hBody
                          cases hLk2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                          | none => simp [hLk2] at hBody
                          | some t2 =>
                              rcases t2 with ⟨v2Ops, k2, v2Var⟩
                              simp only [hLk2] at hBody
                              split at hBody
                              · rename_i hRest
                                rw [arm64OpsEq_iff] at hRest
                                simp only [Option.some.injEq] at hBody
                                exact Or.inr ⟨v1Ops, k1, v1Var, v2Ops, k2, v2Var,
                                  by rw [hOps, hOp0, hRest], rfl, hLk2, hBody.symm⟩
                              · cases hBody
                · cases hBody
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          exact ⟨imm, Or.inl rfl, hExtract imm op0 rest rfl hChk⟩
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          exact ⟨imm, Or.inr rfl, hExtract imm op0 rest rfl hChk⟩
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, hCase⟩
            rcases hCase with ⟨v1Op, v2Op, rfl, hLk1, hLk2, rfl⟩ | ⟨v1Ops, k1, v1Var, v2Ops, k2, v2Var, rfl, hLk1, hLk2, rfl⟩
            · intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let env1 := Val.int .w64 (fs.ab 0 + intToBv64 off) :: env
              have hSpOfRel :
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                    st.locMap st.savedMap st.retState env tr s ⊢
                  ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                    st.locMap st.savedMap st.retState env tr s := by
                dsimp only [L1StepRel, FrameState.currentSp]
                rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_readSp]
                ipm enter as [pure hP, hRestRel]
                ipm frame!
                ipm goal pure; exact hP.2.1
              have hUnfoldHead :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    (.pure (.allocaAddr 0 off) [] ::
                      [v1Op, v2Op, .store .w32 2 1,
                       .pure (.const .w64 4#64) [],
                       .pure (.bin .add .w64) [3, 0],
                       .store .w32 0 2]) env k ⊢
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [v1Op, v2Op, .store .w32 (0 + 2) 1,
                     .pure (.const .w64 4#64) [],
                     .pure (.bin .add .w64) [0 + 3, 0],
                     .store .w32 0 2] env1 k := by
                rw [arm64_wpOps_allocaAddr0_cons]
                simp only [Nat.zero_add]
                exact AtomSep.Entails.rfl
              ipm enter as [hL1, hMode, hDec, hStepRel, hWp]
              ipm have [pure hSp, hStepRel'] consuming hStepRel by hSpOfRel
              ipm have hTailWp consuming hWp by hUnfoldHead
              have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
                allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
              have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
                rw [hSp, beq_iff_eq]
                exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
              have hAddrSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
                rcases hAddr with rfl | rfl <;>
                  simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                    _root_.Arm64.AddrMode.baseReg,
                    AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
              have hEaVar : envGet env1 0 =
                  .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 := by
                rcases hAddr with rfl | rfl <;>
                  simp [env1, envGet, hEa, AtomSep.evalAddrModePure,
                    AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64]
              have hWbM : WbEnvMatch none
                  (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1 := by
                rcases hAddr with rfl | rfl <;> simp [WbEnvMatch, AtomSep.evalAddrModePure]
              have hWbUpd : checkAddrWbUpdate cc st addr
                  (LocMap.shift st.locMap (1 + 4))
                  (Option.map (· + 4) none) =
                  some (LocMap.shift st.locMap 5, st.spOffset) := by
                rcases hAddr with rfl | rfl <;> rfl
              have hTail := stp32_tail_wp useTpidr lm ctx cfg cc envCtx fs onExit pc rt1 rt2 addr
                st (LocMap.shift st.locMap 5) st.spOffset 0 none 1 v1Op v2Op
                env env1 tr s k ⟨[Val.int .w64 (fs.ab 0 + intToBv64 off)], rfl, rfl⟩
                hEaVar hWbM hAddrSpAl hLk1 hLk2 hWbUpd
              ipm goal apply by hTail
              ipm frame!
            · intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let env1 := Val.int .w64 (fs.ab 0 + intToBv64 off) :: env
              have hSpOfRel :
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                    st.locMap st.savedMap st.retState env tr s ⊢
                  ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                    st.locMap st.savedMap st.retState env tr s := by
                dsimp only [L1StepRel, FrameState.currentSp]
                rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_readSp]
                ipm enter as [pure hP, hRestRel]
                ipm frame!
                ipm goal pure; exact hP.2.1
              have hUnfoldHead :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    (.pure (.allocaAddr 0 off) [] ::
                      (v1Ops ++ v2Ops ++
                        [.pure (.trunc .w64 .w32) [v1Var + k2],
                         .store .w32 (k1 + k2 + 1) 0,
                         .pure (.const .w64 4#64) [],
                         .pure (.bin .add .w64) [k1 + k2 + 2, 0],
                         .pure (.trunc .w64 .w32) [v2Var + 3],
                         .store .w32 1 0])) env k ⊢
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    (v1Ops ++ v2Ops ++
                      [.pure (.trunc .w64 .w32) [v1Var + k2],
                       .store .w32 (0 + k1 + k2 + 1) 0,
                       .pure (.const .w64 4#64) [],
                       .pure (.bin .add .w64) [0 + k1 + k2 + 2, 0],
                       .pure (.trunc .w64 .w32) [v2Var + 3],
                       .store .w32 1 0]) env1 k := by
                rw [arm64_wpOps_allocaAddr0_cons]
                simp only [Nat.zero_add]
                exact AtomSep.Entails.rfl
              ipm enter as [hL1, hMode, hDec, hStepRel, hWp]
              ipm have [pure hSp, hStepRel'] consuming hStepRel by hSpOfRel
              ipm have hTailWp consuming hWp by hUnfoldHead
              have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
                allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
              have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
                rw [hSp, beq_iff_eq]
                exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
              have hAddrSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
                rcases hAddr with rfl | rfl <;>
                  simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                    _root_.Arm64.AddrMode.baseReg,
                    AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
              have hEaVar : envGet env1 0 =
                  .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 := by
                rcases hAddr with rfl | rfl <;>
                  simp [env1, envGet, hEa, AtomSep.evalAddrModePure,
                    AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64]
              have hWbM : WbEnvMatch none
                  (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1 := by
                rcases hAddr with rfl | rfl <;> simp [WbEnvMatch, AtomSep.evalAddrModePure]
              have hWbUpd : checkAddrWbUpdate cc st addr
                  (LocMap.shift st.locMap (1 + k1 + k2 + 4))
                  (Option.map (· + (k1 + k2 + 4)) none) =
                  some (LocMap.shift st.locMap (1 + k1 + k2 + 4), st.spOffset) := by
                rcases hAddr with rfl | rfl <;> rfl
              have hTail := stp32_interleaved_tail_wp useTpidr lm ctx cfg cc envCtx fs onExit pc rt1 rt2 addr
                st (LocMap.shift st.locMap (1 + k1 + k2 + 4)) st.spOffset 0 none 1
                v1Ops v2Ops k1 k2 v1Var v2Var env env1 tr s k
                ⟨[Val.int .w64 (fs.ab 0 + intToBv64 off)], rfl, rfl⟩
                hEaVar hWbM hAddrSpAl hLk1 hLk2 hWbUpd
              ipm goal apply by hTail
              ipm frame!
        | W64 =>
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                ∃ v1Ops k1 v1Var v2Ops k2 v2Var,
                  let off : Int := st.spOffset + imm.toInt - localBaseOff
                  let ea1 := k1 + k2
                  let v1' := v1Var + k2
                  ops = .pure (.allocaAddr 0 off) [] ::
                    (v1Ops ++ v2Ops ++
                      [.store .w64 ea1 v1',
                       .pure (.const .w64 8#64) [],
                       .pure (.bin .add .w64) [ea1 + 1, 0],
                       .store .w64 0 (v2Var + 2)]) ∧
                  lookupRegOps (LocMap.shift st.locMap 1) rt1 = some (v1Ops, k1, v1Var) ∧
                  lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 = some (v2Ops, k2, v2Var) ∧
                  st' = { st with locMap := LocMap.shift st.locMap (1 + k1 + k2 + 2) } := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                            | none => simp [hLk1] at hChk
                            | some t1 =>
                                rcases t1 with ⟨v1Ops, k1, v1Var⟩
                                simp only [hLk1] at hChk
                                cases hLk2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                                | none => simp [hLk2] at hChk
                                | some t2 =>
                                    rcases t2 with ⟨v2Ops, k2, v2Var⟩
                                    simp only [hLk2] at hChk
                                    split at hChk
                                    · rename_i hRest
                                      rw [arm64OpsEq_iff] at hRest
                                      simp only [Option.some.injEq] at hChk
                                      exact ⟨imm, Or.inl rfl, v1Ops, k1, v1Var, v2Ops, k2, v2Var,
                                        by rw [hOp0, hRest], rfl, hLk2, hChk.symm⟩
                                    · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                            | none => simp [hLk1] at hChk
                            | some t1 =>
                                rcases t1 with ⟨v1Ops, k1, v1Var⟩
                                simp only [hLk1] at hChk
                                cases hLk2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                                | none => simp [hLk2] at hChk
                                | some t2 =>
                                    rcases t2 with ⟨v2Ops, k2, v2Var⟩
                                    simp only [hLk2] at hChk
                                    split at hChk
                                    · rename_i hRest
                                      rw [arm64OpsEq_iff] at hRest
                                      simp only [Option.some.injEq] at hChk
                                      exact ⟨imm, Or.inr rfl, v1Ops, k1, v1Var, v2Ops, k2, v2Var,
                                        by rw [hOp0, hRest], rfl, hLk2, hChk.symm⟩
                                    · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, v1Ops, k1, v1Var, v2Ops, k2, v2Var, rfl, hLk1, hLk2, rfl⟩
            intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            let env1 := Val.int .w64 (fs.ab 0 + intToBv64 off) :: env
            have hSpOfRel :
                L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                  st.locMap st.savedMap st.retState env tr s ⊢
                ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
                L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                  st.locMap st.savedMap st.retState env tr s := by
              dsimp only [L1StepRel, FrameState.currentSp]
              rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_readSp]
              ipm enter as [pure hP, hRestRel]
              ipm frame!
              ipm goal pure; exact hP.2.1
            have hUnfoldHead :
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                  (.pure (.allocaAddr 0 off) [] ::
                    (v1Ops ++ v2Ops ++
                      [.store .w64 (k1 + k2) (v1Var + k2),
                       .pure (.const .w64 8#64) [],
                       .pure (.bin .add .w64) [k1 + k2 + 1, 0],
                       .store .w64 0 (v2Var + 2)])) env k ⊢
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                  (v1Ops ++ v2Ops ++
                    [.store .w64 (0 + k1 + k2) (v1Var + k2),
                     .pure (.const .w64 8#64) [],
                     .pure (.bin .add .w64) [0 + k1 + k2 + 1, 0],
                     .store .w64 0 (v2Var + 2)]) env1 k := by
              rw [arm64_wpOps_allocaAddr0_cons]
              simp only [Nat.zero_add]
              exact AtomSep.Entails.rfl
            ipm enter as [hL1, hMode, hDec, hStepRel, hWp]
            ipm have [pure hSp, hStepRel'] consuming hStepRel by hSpOfRel
            ipm have hTailWp consuming hWp by hUnfoldHead
            have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
              allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
            have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
              rw [hSp, beq_iff_eq]
              exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
            have hAddrSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
              rcases hAddr with rfl | rfl <;>
                simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                  _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
            have hEaVar : envGet env1 0 =
                .int .w64 (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 := by
              rcases hAddr with rfl | rfl <;>
                simp [env1, envGet, hEa, AtomSep.evalAddrModePure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64]
            have hWbM : WbEnvMatch none
                (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 env1 := by
              rcases hAddr with rfl | rfl <;> simp [WbEnvMatch, AtomSep.evalAddrModePure]
            have hWbUpd : checkAddrWbUpdate cc st addr
                (LocMap.shift st.locMap (1 + k1 + k2 + 2))
                (Option.map (· + (k1 + k2 + 2)) none) =
                some (LocMap.shift st.locMap (1 + k1 + k2 + 2), st.spOffset) := by
              rcases hAddr with rfl | rfl <;> rfl
            have hTail := stp64_tail_wp useTpidr lm ctx cfg cc envCtx fs onExit pc rt1 rt2 addr
              st (LocMap.shift st.locMap (1 + k1 + k2 + 2)) st.spOffset 0 none 1
              v1Ops v2Ops k1 k2 v1Var v2Var env env1 tr s k
              ⟨[Val.int .w64 (fs.ab 0 + intToBv64 off)], rfl, rfl⟩
              hEaVar hWbM hAddrSpAl hLk1 hLk2 hWbUpd
            ipm goal apply by hTail
            ipm frame!

private theorem checkSpAllocaMem_ldrSimd_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64)
    (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hOffMod : st.spOffset % 16 = 0)
    (hChk : checkSpAllocaMemInsn cc localBaseOff (.ldrSimd sz vt addr) st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc (.ldrSimd sz vt addr) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
        simp only [checkSpAllocaMemInsn, decide_eq_true hOffMod, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hChk
        cases hRid : spAllocaV128FromRawId? sz with
        | none =>
            have hQ128 : sz = .Q128 := by cases sz <;> simp [spAllocaV128FromRawId?] at hRid; rfl
            subst hQ128
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                let off : Int := st.spOffset + imm.toInt - localBaseOff
                let vLoc := Arm64Loc.ofVReg vt
                ops = [.pure (.allocaAddr 0 off) [], .load .w128 0] ∧
                @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap vLoc = false ∧
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [vLoc] = true ∧
                st' = { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 2) vLoc 0 } := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only [spAllocaV128FromRawId?] at hChk
                          split at hChk
                          · rename_i hCond
                            simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpEq_iff] at hCond
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              simp only [Option.some.injEq] at hChk
                              exact ⟨imm, Or.inl rfl, by rw [hCond.1.1, hRest], hCond.1.2, hCond.2, hChk.symm⟩
                            · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only [spAllocaV128FromRawId?] at hChk
                          split at hChk
                          · rename_i hCond
                            simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpEq_iff] at hCond
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              simp only [Option.some.injEq] at hChk
                              exact ⟨imm, Or.inr rfl, by rw [hCond.1.1, hRest], hCond.1.2, hCond.2, hChk.symm⟩
                            · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, rfl, hNotSaved, hRetDisj, rfl⟩
            intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
            let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
              arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
              arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers,
              wpOps, wpOp, evalCorePureOp, envGet, List.getD_cons_zero, Val.as64, MemW.bytes]
            refine arm64_wpAtEffAt_load_branch_elim ?_
            ipm enter as [[_hCtx, hDit], hMode, hDec,
              [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]],
              [hEmit, exists dq, exists bs, [pure hLenBs, [hPts, hWand]]]]
            rcases hStepP with ⟨hMatch, hSp, hTls⟩
            have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
              allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
            let ea := fs.ab 0 + intToBv64 off
            have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
              rw [hSp, beq_iff_eq]
              exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
            have hSpAligned : AtomSep.checkMemSPAligned (.ldrSimd .Q128 vt addr)
                (AtomSep.MachineRegs.ofState s) = true := by
              rcases hAddr with rfl | rfl <;>
                simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
                  AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
            have hHad : AtomSep.evalMemReadAddr? pc (.ldrSimd .Q128 vt addr)
                (AtomSep.MachineRegs.ofState s) = some (ea, 16) := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, ea, hEa]
            let v128 := AsmCore.word128OfBytesLE bs 0
            let rb' := (AtomSep.MachineRegs.ofState s).writeVReg128 vt v128
            let s' := arm64ApplyRegs rb' s
            have hFin : AtomSep.evalMemReadFinish? pc (.ldrSimd .Q128 vt addr)
                (AtomSep.MachineRegs.ofState s) bs = some (pc + 4#64, rb') := by
              rcases hAddr with rfl | rfl <;> rfl
            have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldrSimd .Q128 vt addr)
                (AtomSep.MachineRegs.ofState s) = some [.memRead ea 16] := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, ea, hEa]
            ipm have hCred consuming hEmit by arm64_emitLeak_memRead_weaken lm ea .w128
            have hLen16 : bs.length = 16 := hLenBs
            have hStep := arm64_step_mem_read_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .ldrSimd .Q128 vt addr) (s := s)
              (rb' := rb') (dq := dq) (width := 16) (bs := bs) (tr := tr) (effs := [.memRead ea 16])
              hSpAligned hHad hLen16 hFin hEff rfl rfl
            let env' := Val.decodeLE .w128 bs :: Val.int .w64 ea :: env
            have hReadEq := readLoc_applyRegs_writeVReg128_local s vt v128
            have hSp' : s'.sp = fs0.currentSp := by
              have h1 := hReadEq .sp
              simp only [Arm64Loc.ofVReg, Arm64Loc.readLoc, Arm64Loc.writeLoc,
                Val.int.injEq, heq_eq_eq, true_and] at h1
              exact h1.trans hSp
            have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 2) (Arm64Loc.ofVReg vt) 0)
                env' s' := by
              intro l v hlu
              rw [hReadEq l]
              by_cases hld : l = Arm64Loc.ofVReg vt
              · subst hld
                rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu
                cases hlu
                rw [Arm64Loc.readLoc_writeLoc_same s _ _ rfl]
                rfl
              · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld,
                    @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
                cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                | none => simp [hlu0] at hlu
                | some v0 =>
                    simp only [hlu0, Option.map_some, Option.some.injEq] at hlu
                    subst hlu
                    rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld)]
                    simpa [env', envGet] using hMatch l v0 hlu0
            have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s' =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s := by
              refine preservedMap_interp_ext_state fs0 st.savedMap s s' fun l hl => ?_
              rw [hReadEq l]
              have hne : l ≠ Arm64Loc.ofVReg vt := by intro heq; subst heq; rw [hl] at hNotSaved; cases hNotSaved
              exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
            have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s' =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s := by
              refine retAddrRes_ext_state cc fs0 st.retState s s' fun _ _ => ?_
              rw [hReadEq .x30]
              exact Arm64Loc.readLoc_writeLoc_other s (by intro h; cases h) _
            have hPost :
                ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: [.memRead ea 16])) ∗
                  AtomSep.ptsTo ea dq bs) ∗
                 (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                  (AtomSep.ptsTo ea dq bs -∗ k env'))) ⊢
                (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0
                    (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 2) (Arm64Loc.ofVReg vt) 0)
                    st.savedMap st.retState env2 tr1 s1 ∗
                  k env2) := by
              ipm enter as [[hSt', hLeak', hPts'], [hPres0, hRet0, hW0]]
              ipm have hK0 consuming [hW0, hPts'] by AtomSep.sepImp_mp _ _
              ipm goal exists s'
              ipm goal exists env'
              ipm goal exists (tr ++ (.pc pc :: [.memRead ea 16]))
              dsimp only [L1StepRel, FrameState.currentSp]
              rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                arm64L0Machine_readSp, arm64L0Machine_readTls, arm64L0Machine_readLoc,
                arm64V4Arch_tlsBase, hPresEq, hRetEq]
              ipm frame!
            have hMain := arm64_wpAtEffAt_conseq_frame
              (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea dq bs -∗ k env'))
              AtomSep.Entails.rfl hStep hPost
            ipm goal apply by hMain
            cases lm <;> (dsimp only [ea, fs0, env', MemW.bytes] at *; ipm frame!)
        | some rid =>
            let mw := spAllocaSimdMemW sz
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                let off : Int := st.spOffset + imm.toInt - localBaseOff
                let vLoc := Arm64Loc.ofVReg vt
                ops = [.pure (.allocaAddr 0 off) [], .load mw 0, .isaRaw rid [0]] ∧
                @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap vLoc = false ∧
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [vLoc] = true ∧
                st' = { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) vLoc 0 } := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          rw [hRid] at hChk
                          dsimp only at hChk
                          split at hChk
                          · rename_i hCond
                            simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpEq_iff] at hCond
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              simp only [Option.some.injEq] at hChk
                              exact ⟨imm, Or.inl rfl, by rw [hCond.1.1, hRest], hCond.1.2, hCond.2, hChk.symm⟩
                            · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          rw [hRid] at hChk
                          dsimp only at hChk
                          split at hChk
                          · rename_i hCond
                            simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpEq_iff] at hCond
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              simp only [Option.some.injEq] at hChk
                              exact ⟨imm, Or.inr rfl, by rw [hCond.1.1, hRest], hCond.1.2, hCond.2, hChk.symm⟩
                            · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, rfl, hNotSaved, hRetDisj, rfl⟩
            intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
            let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
              arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
              arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers,
              wpOps, wpOp, evalCorePureOp, envGet, List.getD_cons_zero, Val.as64]
            refine arm64_wpAtEffAt_load_branch_elim ?_
            ipm enter as [[_hCtx, hDit], hMode, hDec,
              [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]],
              [hEmit, exists dq, exists bs, [pure hLenBs, [hPts, hWand]]]]
            rcases hStepP with ⟨hMatch, hSp, hTls⟩
            have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
              allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
            let ea := fs.ab 0 + intToBv64 off
            have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
              rw [hSp, beq_iff_eq]
              exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
            have hSpAligned : AtomSep.checkMemSPAligned (.ldrSimd sz vt addr)
                (AtomSep.MachineRegs.ofState s) = true := by
              rcases hAddr with rfl | rfl <;>
                simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
                  AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
            have hHad : AtomSep.evalMemReadAddr? pc (.ldrSimd sz vt addr)
                (AtomSep.MachineRegs.ofState s) = some (ea, sz.bytes) := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, ea, hEa]
            let v128 := AtomSep.decodeSimdSizedPure sz bs 0
            let rb' := (AtomSep.MachineRegs.ofState s).writeVReg128 vt v128
            let s' := arm64ApplyRegs rb' s
            have hFin : AtomSep.evalMemReadFinish? pc (.ldrSimd sz vt addr)
                (AtomSep.MachineRegs.ofState s) bs = some (pc + 4#64, rb') := by
              rcases hAddr with rfl | rfl <;> rfl
            have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldrSimd sz vt addr)
                (AtomSep.MachineRegs.ofState s) = some [.memRead ea sz.bytes] := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, ea, hEa]
            have hBytesEq : mw.bytes = sz.bytes := spAllocaSimdMemW_bytes sz
            ipm have hCred consuming hEmit by arm64_emitLeak_memRead_weaken lm ea mw
            have hLenSz : bs.length = sz.bytes := hLenBs.trans hBytesEq
            have hStep := arm64_step_mem_read_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .ldrSimd sz vt addr) (s := s)
              (rb' := rb') (dq := dq) (width := sz.bytes) (bs := bs) (tr := tr) (effs := [.memRead ea sz.bytes])
              hSpAligned hHad hLenSz hFin hEff rfl rfl
            let env2 := Val.decodeLE mw bs :: Val.int .w64 ea :: env
            let env' := Val.v128 v128 :: env2
            have hTab : arm64RawTable rid = some (.pureDet, .ditSafe, [.v128]) :=
              spAllocaV128FromRawId_table hRid
            have hRel : arm64RawRel cfg rid [envGet env2 0] [.v128 v128] :=
              spAllocaV128FromRawId_rel cfg hRid bs
            have hWandCast :
                (AtomSep.ptsTo ea dq bs -∗
                  wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0]) env2 k) ⊢
                (AtomSep.ptsTo ea dq bs -∗ k env') :=
              AtomSep.sepImp_mono AtomSep.Entails.rfl
                (wpOp_isaRaw_ditSafe_elim_local lm envCtx cfg fs.ab onExit rid .pureDet .v128
                  0 env2 (.v128 v128) k hTab hRel)
            ipm have hWand' consuming hWand by hWandCast
            have hReadEq := readLoc_applyRegs_writeVReg128_local s vt v128
            have hSp' : s'.sp = fs0.currentSp := by
              have h1 := hReadEq .sp
              simp only [Arm64Loc.ofVReg, Arm64Loc.readLoc, Arm64Loc.writeLoc,
                Val.int.injEq, heq_eq_eq, true_and] at h1
              exact h1.trans hSp
            have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) (Arm64Loc.ofVReg vt) 0)
                env' s' := by
              intro l v hlu
              rw [hReadEq l]
              by_cases hld : l = Arm64Loc.ofVReg vt
              · subst hld
                rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu
                cases hlu
                rw [Arm64Loc.readLoc_writeLoc_same s _ _ rfl]
                rfl
              · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld,
                    @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
                cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                | none => simp [hlu0] at hlu
                | some v0 =>
                    simp only [hlu0, Option.map_some, Option.some.injEq] at hlu
                    subst hlu
                    rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld)]
                    simpa [env', env2, envGet] using hMatch l v0 hlu0
            have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s' =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s := by
              refine preservedMap_interp_ext_state fs0 st.savedMap s s' fun l hl => ?_
              rw [hReadEq l]
              have hne : l ≠ Arm64Loc.ofVReg vt := by intro heq; subst heq; rw [hl] at hNotSaved; cases hNotSaved
              exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
            have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s' =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s := by
              refine retAddrRes_ext_state cc fs0 st.retState s s' fun _ _ => ?_
              rw [hReadEq .x30]
              exact Arm64Loc.readLoc_writeLoc_other s (by intro h; cases h) _
            have hPost :
                ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: [.memRead ea sz.bytes])) ∗
                  AtomSep.ptsTo ea dq bs) ∗
                 (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                  (AtomSep.ptsTo ea dq bs -∗ k env'))) ⊢
                (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env3 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0
                    (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) (Arm64Loc.ofVReg vt) 0)
                    st.savedMap st.retState env3 tr1 s1 ∗
                  k env3) := by
              ipm enter as [[hSt', hLeak', hPts'], [hPres0, hRet0, hW0]]
              ipm have hK0 consuming [hW0, hPts'] by AtomSep.sepImp_mp _ _
              ipm goal exists s'
              ipm goal exists env'
              ipm goal exists (tr ++ (.pc pc :: [.memRead ea sz.bytes]))
              dsimp only [L1StepRel, FrameState.currentSp]
              rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                arm64L0Machine_readSp, arm64L0Machine_readTls, arm64L0Machine_readLoc,
                arm64V4Arch_tlsBase, hPresEq, hRetEq]
              ipm frame!
            have hMain := arm64_wpAtEffAt_conseq_frame
              (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea dq bs -∗ k env'))
              AtomSep.Entails.rfl hStep hPost
            ipm goal apply by hMain
            cases lm <;> (dsimp only [ea, fs0, env', env2] at *; rw [hBytesEq] at *; ipm frame!)

private theorem checkSpAllocaMem_strSimd_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64)
    (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hOffMod : st.spOffset % 16 = 0)
    (hChk : checkSpAllocaMemInsn cc localBaseOff (.strSimd sz vt addr) st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc (.strSimd sz vt addr) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
        simp only [checkSpAllocaMemInsn, decide_eq_true hOffMod, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hChk
        cases hRid : spAllocaV128ToRawId? sz with
        | some rid =>
            let mw := spAllocaSimdMemW sz
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                ∃ vVar,
                  let off : Int := st.spOffset + imm.toInt - localBaseOff
                  ops = [.pure (.allocaAddr 0 off) [], .isaRaw rid [vVar], .store mw 1 0] ∧
                  @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) = some vVar ∧
                  st' = { st with locMap := LocMap.shift st.locMap 2 } := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) with
                            | none => simp [hLk] at hChk
                            | some vVar =>
                                simp only [hLk, hRid] at hChk
                                split at hChk
                                · rename_i hRest
                                  rw [arm64OpsEq_iff] at hRest
                                  simp only [Option.some.injEq] at hChk
                                  exact ⟨imm, Or.inl rfl, vVar, by rw [hOp0, hRest], rfl, hChk.symm⟩
                                · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) with
                            | none => simp [hLk] at hChk
                            | some vVar =>
                                simp only [hLk, hRid] at hChk
                                split at hChk
                                · rename_i hRest
                                  rw [arm64OpsEq_iff] at hRest
                                  simp only [Option.some.injEq] at hChk
                                  exact ⟨imm, Or.inr rfl, vVar, by rw [hOp0, hRest], rfl, hChk.symm⟩
                                · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, vVar, rfl, hLk, rfl⟩
            intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
            let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            let ea := fs.ab 0 + intToBv64 off
            let env1 := Val.int .w64 ea :: env
            let sw := spAllocaScalarW sz
            let sVal : Val := .int sw ((s.readVReg128 vt).truncate sw.bits)
            let env2 := sVal :: env1
            let newBs := AtomSep.encodeSimdSizedPure sz (s.readVReg128 vt)
            have hBytesEq : mw.bytes = sz.bytes := spAllocaSimdMemW_bytes sz
            have hEnc : Val.encodeLE mw sVal = newBs := spAllocaV128ToRawId_encodeLE hRid (s.readVReg128 vt)
            simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
              arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
              arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers]
            ipm enter as [[_hCtx, hDit], hMode, hDec,
              [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWp0]
            rcases hStepP with ⟨hMatch, hSp, hTls⟩
            have hEa : ea = s.sp + imm := allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
            have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 1) env1 s :=
              @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ [Val.int .w64 ea] _ hMatch
            have hValV : envGet env1 vVar = .v128 (s.readVReg128 vt) := by
              have h1 := hMatch1 (Arm64Loc.ofVReg vt) vVar hLk
              have hBit : BitVec.ofNat 5 vt.toNat = vt := by apply BitVec.eq_of_toNat_eq; simp
              simpa [Arm64Loc.ofVReg, Arm64Loc.readLoc, _root_.Arm64.CpuState.readVReg128, hBit] using h1.symm
            have hTab : arm64RawTable rid = some (.pureDet, .ditSafe, [.int sw]) :=
              spAllocaV128ToRawId_table hRid
            have hRel : arm64RawRel cfg rid [envGet env1 vVar] [sVal] := by
              rw [hValV]
              exact spAllocaV128ToRawId_rel cfg hRid (s.readVReg128 vt)
            have hWpUnfold :
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                  [.pure (.allocaAddr 0 off) [], .isaRaw rid [vVar], .store mw 1 0] env k ⊢
                (arm64V4Arch.emitLeak lm (.memWrite ea mw) ∗
                  |==> (wpWritable arm64V4Arch.logic ea sz.bytes ∗
                    (AtomSep.ptsTo ea .full newBs -∗ k env2))) := by
              have hHead :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [.pure (.allocaAddr 0 off) [], .isaRaw rid [vVar], .store mw 1 0] env k =
                  wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [vVar]) env1
                    (fun envB => wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.store mw 1 0) envB k) := by
                simp only [wpOps, wpOp, evalCorePureOp, env1, ea, intToBv64]
              rw [hHead]
              refine AtomSep.Entails.trans
                (wpOp_isaRaw_ditSafe_elim_local lm envCtx cfg fs.ab onExit rid .pureDet (.int sw)
                  vVar env1 sVal _ hTab hRel) ?_
              simp only [wpOp, env2, env1, envGet, List.getD_cons_zero, List.getD_cons_succ,
                Val.as64, hBytesEq, hEnc, arm64V4Arch_logic_sepConj]
              exact AtomSep.Entails.rfl
            ipm have [hEmit, hBupd] consuming hWp0 by hWpUnfold
            ipm update [hWr, hWand] from hyp hBupd
            have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
              rw [hSp, beq_iff_eq]
              exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
            have hSpAligned : AtomSep.checkMemSPAligned (.strSimd sz vt addr)
                (AtomSep.MachineRegs.ofState s) = true := by
              rcases hAddr with rfl | rfl <;>
                simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
                  AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
            have hWrEval : AtomSep.evalMemWrite? pc (.strSimd sz vt addr)
                (AtomSep.MachineRegs.ofState s) = some (ea, newBs, pc + 4#64, AtomSep.MachineRegs.ofState s) := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64,
                  AtomSep.MachineRegs.readVReg128, _root_.Arm64.CpuState.readVReg128, newBs, hEa]
            have hEff : AtomSep.Effects.evalMemWriteEff? (.strSimd sz vt addr)
                (AtomSep.MachineRegs.ofState s) = some [.memWrite ea sz.bytes] := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.Effects.evalMemWriteEff?, AtomSep.evalAddrModePure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEa]
            ipm have hCred consuming hEmit by arm64_emitLeak_memWrite_weaken lm ea mw
            have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .strSimd sz vt addr) (s := s)
              (rb' := AtomSep.MachineRegs.ofState s) (newBs := newBs) (tr := tr)
              (effs := [.memWrite ea sz.bytes]) hSpAligned hWrEval hEff rfl
            let s' := arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s
            have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s' =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
              preservedMap_interp_ext_state fs0 st.savedMap s s' (fun l _ => readLoc_arm64ApplyRegs_ofState s l)
            have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s' =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
              retAddrRes_ext_state cc fs0 st.retState s s' (fun _ _ => readLoc_arm64ApplyRegs_ofState s .x30)
            have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 2) env2 s' := by
              have hEq : env2 = [sVal, Val.int .w64 ea] ++ env := rfl
              intro l v hl
              rw [readLoc_arm64ApplyRegs_ofState, hEq]
              exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ [sVal, Val.int .w64 ea] _ hMatch l v hl
            have hPost :
                ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: [.memWrite ea sz.bytes])) ∗
                  AtomSep.ptsTo ea .full newBs) ∗
                 (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                  (AtomSep.ptsTo ea .full newBs -∗ k env2))) ⊢
                (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0 (LocMap.shift st.locMap 2) st.savedMap st.retState env' tr1 s1 ∗
                  k env') := by
              ipm enter as [[hSt', hLeak', hPts'], [hPres0, hRet0, hW0]]
              ipm have hK0 consuming [hW0, hPts'] by AtomSep.sepImp_mp _ _
              ipm goal exists s'
              ipm goal exists env2
              ipm goal exists (tr ++ (.pc pc :: [.memWrite ea sz.bytes]))
              dsimp only [L1StepRel, FrameState.currentSp]
              rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                arm64L0Machine_readSp, arm64L0Machine_readTls, arm64L0Machine_readLoc,
                arm64V4Arch_tlsBase, hPresEq, hRetEq]
              ipm frame!
            have hMain := arm64_wpAtEffAt_conseq_frame
              (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea .full newBs -∗ k env2))
              AtomSep.Entails.rfl hStep hPost
            have hLenNewBs : newBs.length = sz.bytes := AtomSep.length_encodeSimdSizedPure sz _
            ipm goal apply by hMain
            cases lm <;> (dsimp only [fs0, env2] at *; rw [hBytesEq, hLenNewBs] at *; ipm frame!)
        | none =>
            have hQ128 : sz = .Q128 := by cases sz <;> simp [spAllocaV128ToRawId?] at hRid; rfl
            subst hQ128
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                ∃ vVar,
                  let off : Int := st.spOffset + imm.toInt - localBaseOff
                  ops = [.pure (.allocaAddr 0 off) [], .store .w128 0 vVar] ∧
                  @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) = some vVar ∧
                  st' = { st with locMap := LocMap.shift st.locMap 1 } := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) with
                            | none => simp [hLk] at hChk
                            | some vVar =>
                                simp only [hLk, spAllocaV128ToRawId?] at hChk
                                split at hChk
                                · rename_i hRest
                                  rw [arm64OpsEq_iff] at hRest
                                  simp only [Option.some.injEq] at hChk
                                  exact ⟨imm, Or.inl rfl, vVar, by rw [hOp0, hRest], rfl, hChk.symm⟩
                                · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) with
                            | none => simp [hLk] at hChk
                            | some vVar =>
                                simp only [hLk, spAllocaV128ToRawId?] at hChk
                                split at hChk
                                · rename_i hRest
                                  rw [arm64OpsEq_iff] at hRest
                                  simp only [Option.some.injEq] at hChk
                                  exact ⟨imm, Or.inr rfl, vVar, by rw [hOp0, hRest], rfl, hChk.symm⟩
                                · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, vVar, rfl, hLk, rfl⟩
            intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
            let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            let ea := fs.ab 0 + intToBv64 off
            let env1 := Val.int .w64 ea :: env
            simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
              arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
              arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers,
              wpOps, wpOp, evalCorePureOp, envGet, List.getD_cons_zero, Val.as64, MemW.bytes]
            ipm enter as [[_hCtx, hDit], hMode, hDec,
              [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]],
              [hEmit, hBupd]]
            ipm update [hWr, hWand] from hyp hBupd
            rcases hStepP with ⟨hMatch, hSp, hTls⟩
            have hEa : ea = s.sp + imm := allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
            have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 1) env1 s :=
              @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ [Val.int .w64 ea] _ hMatch
            have hValV : envGet env1 vVar = .v128 (s.readVReg128 vt) := by
              have h1 := hMatch1 (Arm64Loc.ofVReg vt) vVar hLk
              have hBit : BitVec.ofNat 5 vt.toNat = vt := by apply BitVec.eq_of_toNat_eq; simp
              simpa [Arm64Loc.ofVReg, Arm64Loc.readLoc, _root_.Arm64.CpuState.readVReg128, hBit] using h1.symm
            let newBs := AsmCore.leBytes128 (s.readVReg128 vt)
            have hEnc : Val.encodeLE .w128 (env1.getD vVar (Val.int .w64 0#64)) = newBs := by
              change Val.encodeLE .w128 (envGet env1 vVar) = newBs
              rw [hValV]; rfl
            have hWandCast :
                (AtomSep.ptsTo ea .full (Val.encodeLE .w128 (env1.getD vVar (Val.int .w64 0#64))) -∗ k env1) ⊢
                (AtomSep.ptsTo ea .full newBs -∗ k env1) := by
              rw [hEnc]; exact AtomSep.Entails.rfl
            ipm have hWand' consuming hWand by hWandCast
            have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
              rw [hSp, beq_iff_eq]
              exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
            have hSpAligned : AtomSep.checkMemSPAligned (.strSimd .Q128 vt addr)
                (AtomSep.MachineRegs.ofState s) = true := by
              rcases hAddr with rfl | rfl <;>
                simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
                  AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
            have hWrEval : AtomSep.evalMemWrite? pc (.strSimd .Q128 vt addr)
                (AtomSep.MachineRegs.ofState s) = some (ea, newBs, pc + 4#64, AtomSep.MachineRegs.ofState s) := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
                  AtomSep.encodeSimdSizedPure, AtomSep.MachineRegs.ofState,
                  AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readVReg128,
                  _root_.Arm64.CpuState.readVReg128, newBs, hEa]
            have hEff : AtomSep.Effects.evalMemWriteEff? (.strSimd .Q128 vt addr)
                (AtomSep.MachineRegs.ofState s) = some [.memWrite ea 16] := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.Effects.evalMemWriteEff?, AtomSep.evalAddrModePure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEa]
            ipm have hCred consuming hEmit by arm64_emitLeak_memWrite_weaken lm ea .w128
            have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .strSimd .Q128 vt addr) (s := s)
              (rb' := AtomSep.MachineRegs.ofState s) (newBs := newBs) (tr := tr)
              (effs := [.memWrite ea 16]) hSpAligned hWrEval hEff rfl
            let s' := arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s
            have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s' =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
              preservedMap_interp_ext_state fs0 st.savedMap s s' (fun l _ => readLoc_arm64ApplyRegs_ofState s l)
            have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s' =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
              retAddrRes_ext_state cc fs0 st.retState s s' (fun _ _ => readLoc_arm64ApplyRegs_ofState s .x30)
            have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 1) env1 s' := fun l v hl => by
              rw [readLoc_arm64ApplyRegs_ofState]; exact hMatch1 l v hl
            have hPost :
                ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ (.pc pc :: [.memWrite ea 16])) ∗
                  AtomSep.ptsTo ea .full newBs) ∗
                 (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                  (AtomSep.ptsTo ea .full newBs -∗ k env1))) ⊢
                (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0 (LocMap.shift st.locMap 1) st.savedMap st.retState env2 tr1 s1 ∗
                  k env2) := by
              ipm enter as [[hSt', hLeak', hPts'], [hPres0, hRet0, hW0]]
              ipm have hK0 consuming [hW0, hPts'] by AtomSep.sepImp_mp _ _
              ipm goal exists s'
              ipm goal exists env1
              ipm goal exists (tr ++ (.pc pc :: [.memWrite ea 16]))
              dsimp only [L1StepRel, FrameState.currentSp]
              rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                arm64L0Machine_readSp, arm64L0Machine_readTls, arm64L0Machine_readLoc,
                arm64V4Arch_tlsBase, hPresEq, hRetEq]
              ipm frame!
            have hMain := arm64_wpAtEffAt_conseq_frame
              (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea .full newBs -∗ k env1))
              AtomSep.Entails.rfl hStep hPost
            ipm goal apply by hMain
            cases lm <;> (dsimp only [fs0, env1, newBs, MemW.bytes] at *; ipm frame!)

private theorem arm64_wpOps_cons_local (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (op : Op) (rest : List Op) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit (op :: rest) env k =
    wpOp arm64V4Arch lm envCtx cfg ab onExit op env
      (fun env' => wpOps arm64V4Arch lm envCtx cfg ab onExit rest env' k) := rfl

private theorem arm64_wpOps_nil_local (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit [] env k = k env := rfl

private theorem arm64_wpOp_pure_nonDiv_local (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → AtomSep.SepProp)
    (hnd : match pop with | .bin op _ => op.isDiv = false | _ => True) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.pure pop args) env k =
    k (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) pop (envGetList env args) :: env) := by
  cases pop with
  | bin op w => simp only [wpOp, hnd, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

private theorem arm64_wpOp_load_local (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (mw : MemW) (addrVar : VarId) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.load mw addrVar) env k =
    let addr := (envGet env addrVar).as64
    (arm64V4Arch.emitLeak lm (.memRead addr mw) ∗
      ((∃ₛ dq : AtomSep.Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = mw.bytes⌝ ∗ AtomSep.ptsTo addr dq bs ∗
          (AtomSep.ptsTo addr dq bs -∗ k (Val.decodeLE mw bs :: env)))
       ∨ₛ
       (AtomSep.ptsToUninit addr mw.bytes ∗
          ∀ₛ bs : List (BitVec 8),
            ⌜bs.length = mw.bytes⌝ -∗ AtomSep.ptsTo addr .full bs -∗
              k (Val.decodeLE mw bs :: env)))) := rfl

private theorem arm64_wpOp_store_local (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (mw : MemW) (addrVar valVar : VarId) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit (.store mw addrVar valVar) env k =
    let addr := (envGet env addrVar).as64
    let bs := Val.encodeLE mw (envGet env valVar)
    (arm64V4Arch.emitLeak lm (.memWrite addr mw) ∗
      |==> (wpWritable arm64V4Arch.logic addr mw.bytes ∗
        (AtomSep.ptsTo addr .full bs -∗ k env))) := rfl

private theorem checkSpAllocaMem_ldpSimd_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64)
    (sz : SimdMemSize) (vt1 vt2 : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hOffMod : st.spOffset % 16 = 0)
    (hChk : checkSpAllocaMemInsn cc localBaseOff (.ldpSimd sz vt1 vt2 addr) st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc (.ldpSimd sz vt1 vt2 addr) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
        simp only [checkSpAllocaMemInsn, decide_eq_true hOffMod, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hChk
        cases hRid : spAllocaV128FromRawId? sz with
        | none =>
            have hQ128 : sz = .Q128 := by cases sz <;> simp [spAllocaV128FromRawId?] at hRid; rfl
            subst hQ128
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                let off : Int := st.spOffset + imm.toInt - localBaseOff
                let vLoc1 := Arm64Loc.ofVReg vt1
                let vLoc2 := Arm64Loc.ofVReg vt2
                ops = .pure (.allocaAddr 0 off) [] ::
                  [.load .w128 0, .pure (.const .w64 16#64) [],
                   .pure (.bin .add .w64) [2, 0], .load .w128 0] ∧
                @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap vLoc1 = false ∧
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [vLoc1] = true ∧
                @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap vLoc2 = false ∧
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [vLoc2] = true ∧
                st' = { st with locMap := (@LocMap.set Arm64Loc arm64LocDecEq
                          (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 5) vLoc1 3) vLoc2 0) } := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only [spAllocaV128FromRawId?] at hChk
                          split at hChk
                          · rename_i hCond
                            simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpEq_iff] at hCond
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              simp only [Option.some.injEq] at hChk
                              exact ⟨imm, Or.inl rfl, by rw [hCond.1.1.1.1, hRest],
                                hCond.1.1.1.2, hCond.1.1.2, hCond.1.2, hCond.2, hChk.symm⟩
                            · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only [spAllocaV128FromRawId?] at hChk
                          split at hChk
                          · rename_i hCond
                            simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpEq_iff] at hCond
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              simp only [Option.some.injEq] at hChk
                              exact ⟨imm, Or.inr rfl, by rw [hCond.1.1.1.1, hRest],
                                hCond.1.1.1.2, hCond.1.1.2, hCond.1.2, hCond.2, hChk.symm⟩
                            · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, rfl, hNS1, hRD1, hNS2, hRD2, rfl⟩
            intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
            let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
              arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
              arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers,
              wpOps, wpOp, evalCorePureOp, envGet, List.getD_cons_zero, Val.as64, MemW.bytes]
            refine arm64_wpAtEffAt_load_branch_elim ?_
            ipm enter as [[_hCtx, hDit], hMode, hDec,
              [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]],
              [hEm1, exists dq1, exists bs1, [pure hLen1, [hPts1, hW1]]]]
            rcases hStepP with ⟨hMatch, hSp, hTls⟩
            have hEa : fs.ab 0 + intToBv64 off = s.sp + imm :=
              allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
            let ea := fs.ab 0 + intToBv64 off
            let v1 := AsmCore.word128OfBytesLE bs1 0
            have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
              rw [hSp, beq_iff_eq]
              exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
            have hAddrSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
              rcases hAddr with rfl | rfl <;>
                simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                  _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
            have hEaEval : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.evalAddrModePure, AtomSep.MachineRegs.ofState,
                  AtomSep.MachineRegs.readReg64, ea, hEa]
            have hNoWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 = none := by
              rcases hAddr with rfl | rfl <;> rfl
            ipm have hCr1 consuming hEm1 by arm64_emitLeak_memRead_weaken lm ea .w128
            have hW1Step :
                (AtomSep.ptsTo ea dq1 bs1 -∗
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [.pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0]
                    (Val.decodeLE .w128 bs1 :: Val.int .w64 ea :: env) k) ⊢
                (AtomSep.ptsTo ea dq1 bs1 -∗
                  ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
                    ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                        ⌜bs2.length = 16⌝ ∗ AtomSep.ptsTo (ea + 16#64) dq2 bs2 ∗
                        (AtomSep.ptsTo (ea + 16#64) dq2 bs2 -∗
                          k (Val.v128 (AsmCore.word128OfBytesLE bs2 0) ::
                             Val.int .w64 (ea + 16#64) :: Val.int .w64 16#64 ::
                             Val.v128 v1 :: Val.int .w64 ea :: env)))
                     ∨ₛ
                     (AtomSep.ptsToUninit (ea + 16#64) 16 ∗
                        ∀ₛ bs2 : List (BitVec 8),
                          ⌜bs2.length = 16⌝ -∗ AtomSep.ptsTo (ea + 16#64) .full bs2 -∗
                            k (Val.v128 (AsmCore.word128OfBytesLE bs2 0) ::
                               Val.int .w64 (ea + 16#64) :: Val.int .w64 16#64 ::
                               Val.v128 v1 :: Val.int .w64 ea :: env))))) := by
              refine AtomSep.sepImp_mono AtomSep.Entails.rfl ?_
              simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                evalCorePureOp, envGetList, argAt, envGet, Val.decodeLE, Val.asInt, Val.as64,
                List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
                ↓reduceDIte, evalBinOp, MemW.bytes, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure]
              exact AtomSep.sepConj_mono (arm64_emitLeak_memRead_weaken lm (ea + 16#64) .w128)
                (AtomSep.Entails.refl _)
            ipm have hW1Clean consuming hW1 by hW1Step
            ipm have hPts1Ea consuming hPts1 by (AtomSep.Entails.rfl : _ ⊢ AtomSep.ptsTo ea dq1 bs1)
            ipm goal apply by arm64_wpAtEffAt_ptsTo_pair_load_or_extract_lm lm 16 (by omega)
              (ea2 := ea + 16#64)
              (K := fun bs2 => k (Val.v128 (AsmCore.word128OfBytesLE bs2 0) ::
                 Val.int .w64 (ea + 16#64) :: Val.int .w64 16#64 ::
                 Val.v128 v1 :: Val.int .w64 ea :: env)) hLen1
            ipm frame [hPts1Ea, hW1Clean]
            ipm intro [hPts1', hCr2, exists dq2, exists bs2, [pure hLen2, hPts2, hWBoth]]
            ipm have hCr32 consuming [hCr1, hCr2] by arm64_memCred_pair lm 16
            let v2 := AsmCore.word128OfBytesLE bs2 0
            let env' := Val.v128 v2 :: Val.int .w64 (ea + 16#64) :: Val.int .w64 16#64 ::
              Val.v128 v1 :: Val.int .w64 ea :: env
            let rb := AtomSep.MachineRegs.ofState s
            let rb1 := rb.writeVReg128 vt1 v1
            let rb2 := rb1.writeVReg128 vt2 v2
            let s1 := arm64ApplyRegs rb1 s
            let s2 := arm64ApplyRegs rb2 s
            have hRead1 := readLoc_applyRegs_writeVReg128_local s vt1 v1
            have hS2Eq : s2 = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeVReg128 vt2 v2) s1 := by
              simp [s2, s1, rb2, rb1, arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
            have hRead2 : ∀ l, Arm64Loc.readLoc s2 l =
                Arm64Loc.readLoc (Arm64Loc.writeLoc s1 (Arm64Loc.ofVReg vt2) (.v128 v2)) l := by
              intro l; rw [hS2Eq]; exact readLoc_applyRegs_writeVReg128_local s1 vt2 v2 l
            have hSp1 : s1.sp = s.sp := by
              have h := hRead1 .sp
              simp only [Arm64Loc.ofVReg, Arm64Loc.readLoc, Arm64Loc.writeLoc,
                Val.int.injEq, heq_eq_eq, true_and] at h
              exact h
            have hSp2 : s2.sp = s1.sp := by
              have h := hRead2 .sp
              simp only [Arm64Loc.ofVReg, Arm64Loc.readLoc, Arm64Loc.writeLoc,
                Val.int.injEq, heq_eq_eq, true_and] at h
              exact h
            have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 5) env' s := by
              have hEq : env' = ([Val.v128 v2, Val.int .w64 (ea + 16#64), Val.int .w64 16#64,
                  Val.v128 v1, Val.int .w64 ea]) ++ env := rfl
              rw [hEq]
              exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _
                [Val.v128 v2, Val.int .w64 (ea + 16#64), Val.int .w64 16#64,
                 Val.v128 v1, Val.int .w64 ea] _ hMatch
            have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 5) (Arm64Loc.ofVReg vt1) 3)
                env' s1 := by
              intro l v hlu; rw [hRead1 l]
              by_cases hld : l = Arm64Loc.ofVReg vt1
              · subst hld; rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu; cases hlu
                rw [Arm64Loc.readLoc_writeLoc_same s _ _ rfl]; rfl
              · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld] at hlu
                rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld)]; exact hMatchShift l v hlu
            have hMatch2 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (@LocMap.set Arm64Loc arm64LocDecEq
                  (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 5) (Arm64Loc.ofVReg vt1) 3)
                  (Arm64Loc.ofVReg vt2) 0) env' s2 := by
              intro l v hlu; rw [hRead2 l]
              by_cases hld : l = Arm64Loc.ofVReg vt2
              · subst hld; rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu; cases hlu
                rw [Arm64Loc.readLoc_writeLoc_same s1 _ _ rfl]; rfl
              · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld] at hlu
                rw [Arm64Loc.readLoc_writeLoc_other s1 (Ne.symm hld)]; exact hMatch1 l v hlu
            have hPres1 : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s1 =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s := by
              refine preservedMap_interp_ext_state fs0 st.savedMap s s1 fun l hl => ?_
              rw [hRead1 l]
              have hne : l ≠ Arm64Loc.ofVReg vt1 := by intro heq; subst heq; rw [hl] at hNS1; cases hNS1
              exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
            have hPres2 : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s2 =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s1 := by
              refine preservedMap_interp_ext_state fs0 st.savedMap s1 s2 fun l hl => ?_
              rw [hRead2 l]
              have hne : l ≠ Arm64Loc.ofVReg vt2 := by intro heq; subst heq; rw [hl] at hNS2; cases hNS2
              exact Arm64Loc.readLoc_writeLoc_other s1 hne.symm _
            have hRet1 : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s1 =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s := by
              refine retAddrRes_ext_state cc fs0 st.retState s s1 fun _ _ => ?_
              rw [hRead1 .x30]
              exact Arm64Loc.readLoc_writeLoc_other s (by intro h; cases h) _
            have hRet2 : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s2 =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s1 := by
              refine retAddrRes_ext_state cc fs0 st.retState s1 s2 fun _ _ => ?_
              rw [hRead2 .x30]
              exact Arm64Loc.readLoc_writeLoc_other s1 (by intro h; cases h) _
            have hStep := arm64_ldpSimd_pair_wp_2dq useTpidr lm .Q128 (onExit := onExit) (pc := pc) (ea := ea)
              (vt1 := vt1) (vt2 := vt2) (addr := addr) (s := s) (dq1 := dq1) (dq2 := dq2)
              (bs1 := bs1) (bs2 := bs2) (tr := tr) hAddrSpAl hEaEval hNoWb hLen1 hLen2
            let tr' := tr ++ [.pc pc, .memRead ea 16, .memRead (ea + 16#64) 16]
            have hPost :
                ((arm64StateOwnOpt useTpidr s2 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                  AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + 16#64) dq2 bs2) ∗
                 (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                  (AtomSep.ptsTo ea dq1 bs1 -∗ (AtomSep.ptsTo (ea + 16#64) dq2 bs2 -∗ k env')))) ⊢
                (∃ₛ s' : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0
                    (@LocMap.set Arm64Loc arm64LocDecEq
                      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 5) (Arm64Loc.ofVReg vt1) 3)
                      (Arm64Loc.ofVReg vt2) 0) st.savedMap st.retState env2 tr1 s' ∗
                  k env2) := by
              ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hW0]]
              ipm have hW2' consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
              ipm have hK0 consuming [hW2', hP2] by AtomSep.sepImp_mp _ _
              ipm goal exists s2
              ipm goal exists env'
              ipm goal exists tr'
              dsimp only [L1StepRel, FrameState.currentSp]
              rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                arm64L0Machine_readSp, arm64L0Machine_readTls, arm64L0Machine_readLoc,
                arm64V4Arch_tlsBase, hPres2, hPres1, hRet2, hRet1]
              ipm frame!
            have hMain := arm64_wpAtEffAt_conseq_frame
              (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea dq1 bs1 -∗ (AtomSep.ptsTo (ea + 16#64) dq2 bs2 -∗ k env')))
              AtomSep.Entails.rfl hStep hPost
            ipm goal apply by hMain
            dsimp only [fs0, env', v1, v2]
            ipm frame!
        | some rid =>
            let mw := spAllocaSimdMemW sz
            let step := BitVec.ofNat 64 sz.bytes
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                let off : Int := st.spOffset + imm.toInt - localBaseOff
                let vLoc1 := Arm64Loc.ofVReg vt1
                let vLoc2 := Arm64Loc.ofVReg vt2
                ops = .pure (.allocaAddr 0 off) [] ::
                  [.load mw 0, .isaRaw rid [0], .pure (.const .w64 step) [],
                   .pure (.bin .add .w64) [3, 0], .load mw 0, .isaRaw rid [0]] ∧
                @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap vLoc1 = false ∧
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [vLoc1] = true ∧
                @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap vLoc2 = false ∧
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [vLoc2] = true ∧
                st' = { st with locMap := (@LocMap.set Arm64Loc arm64LocDecEq
                          (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 7) vLoc1 4) vLoc2 0) } := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          rw [hRid] at hChk
                          dsimp only at hChk
                          split at hChk
                          · rename_i hCond
                            simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpEq_iff] at hCond
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              simp only [Option.some.injEq] at hChk
                              exact ⟨imm, Or.inl rfl, by rw [hCond.1.1.1.1, hRest],
                                hCond.1.1.1.2, hCond.1.1.2, hCond.1.2, hCond.2, hChk.symm⟩
                            · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          rw [hRid] at hChk
                          dsimp only at hChk
                          split at hChk
                          · rename_i hCond
                            simp only [Bool.and_eq_true, Bool.not_eq_true', arm64OpEq_iff] at hCond
                            split at hChk
                            · rename_i hRest
                              rw [arm64OpsEq_iff] at hRest
                              simp only [Option.some.injEq] at hChk
                              exact ⟨imm, Or.inr rfl, by rw [hCond.1.1.1.1, hRest],
                                hCond.1.1.1.2, hCond.1.1.2, hCond.1.2, hCond.2, hChk.symm⟩
                            · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, rfl, hNS1, hRD1, hNS2, hRD2, rfl⟩
            intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
            let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            have hBytesEq : mw.bytes = sz.bytes := spAllocaSimdMemW_bytes sz
            have hTab : arm64RawTable rid = some (.pureDet, .ditSafe, [.v128]) :=
              spAllocaV128FromRawId_table hRid
            let ea := fs.ab 0 + intToBv64 off
            let credMw : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits mw.bytes
            let credSz : AtomSep.SepProp := match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes
            have hCrMwToSz : credMw ⊢ credSz := by
              dsimp only [credMw, credSz]; rw [hBytesEq]; exact AtomSep.Entails.rfl
            have hHeadLoad :
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                  (.pure (.allocaAddr 0 off) [] ::
                    [.load mw 0, .isaRaw rid [0], .pure (.const .w64 step) [],
                     .pure (.bin .add .w64) [3, 0], .load mw 0, .isaRaw rid [0]]) env k =
                (arm64V4Arch.emitLeak lm (.memRead ea mw) ∗
                  ((∃ₛ dq1 : AtomSep.Dfrac, ∃ₛ bs1 : List (BitVec 8),
                      ⌜bs1.length = sz.bytes⌝ ∗ AtomSep.ptsTo ea dq1 bs1 ∗
                      (AtomSep.ptsTo ea dq1 bs1 -∗
                        wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0])
                          (Val.decodeLE mw bs1 :: Val.int .w64 ea :: env)
                          (fun envB =>
                            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                              [.pure (.const .w64 step) [], .pure (.bin .add .w64) [3, 0],
                               .load mw 0, .isaRaw rid [0]] envB k)))
                   ∨ₛ
                   (AtomSep.ptsToUninit ea sz.bytes ∗
                      ∀ₛ bs1 : List (BitVec 8),
                        ⌜bs1.length = sz.bytes⌝ -∗ AtomSep.ptsTo ea .full bs1 -∗
                          wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0])
                            (Val.decodeLE mw bs1 :: Val.int .w64 ea :: env)
                            (fun envB =>
                              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                                [.pure (.const .w64 step) [], .pure (.bin .add .w64) [3, 0],
                                 .load mw 0, .isaRaw rid [0]] envB k)))) := by
              rw [arm64_wpOps_cons_local, arm64_wpOp_pure_nonDiv_local _ _ _ _ _ _ _ _ _ trivial]
              dsimp only [evalCorePureOp]
              rw [arm64_wpOps_cons_local, arm64_wpOp_load_local]
              have hTailIso : ∀ e,
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [.isaRaw rid [0], .pure (.const .w64 step) [], .pure (.bin .add .w64) [3, 0],
                     .load mw 0, .isaRaw rid [0]] e k =
                  wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0]) e
                    (fun envB =>
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                        [.pure (.const .w64 step) [], .pure (.bin .add .w64) [3, 0],
                         .load mw 0, .isaRaw rid [0]] envB k) :=
                fun e => arm64_wpOps_cons_local ..
              simp only [envGet, List.getD_cons_zero, Val.as64, hBytesEq, hTailIso, ea, intToBv64]
            rw [hHeadLoad]
            simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
              arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
              arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers]
            refine arm64_wpAtEffAt_load_branch_elim ?_
            ipm enter as [[_hCtx, hDit], hMode, hDec,
              [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]],
              [hEm1, exists dq1, exists bs1, [pure hLen1, [hPts1, hW1]]]]
            rcases hStepP with ⟨hMatch, hSp, hTls⟩
            have hEa : ea = s.sp + imm :=
              allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
            let v1 := AtomSep.decodeSimdSizedPure sz bs1 0
            let raw1 := Val.decodeLE mw bs1
            have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
              rw [hSp, beq_iff_eq]
              exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
            have hAddrSpAl : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
              rcases hAddr with rfl | rfl <;>
                simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                  _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
            have hEaEval : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.evalAddrModePure, AtomSep.MachineRegs.ofState,
                  AtomSep.MachineRegs.readReg64, ea, hEa]
            have hNoWb : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).2 = none := by
              rcases hAddr with rfl | rfl <;> rfl
            ipm have hCr1 consuming hEm1 by arm64_emitLeak_memRead_weaken lm ea mw
            ipm have hCr1Sz consuming hCr1 by hCrMwToSz
            let envAfter1 := Val.v128 v1 :: raw1 :: Val.int .w64 ea :: env
            let env2Of := fun bs2 =>
              Val.v128 (AtomSep.decodeSimdSizedPure sz bs2 0) :: Val.decodeLE mw bs2 ::
                Val.int .w64 (ea + step) :: Val.int .w64 step :: envAfter1
            have hRel1 : arm64RawRel cfg rid [envGet (raw1 :: Val.int .w64 ea :: env) 0] [.v128 v1] :=
              spAllocaV128FromRawId_rel cfg hRid bs1
            have hW1Step :
                (AtomSep.ptsTo ea dq1 bs1 -∗
                  wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0])
                    (raw1 :: Val.int .w64 ea :: env)
                    (fun envB =>
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                        [.pure (.const .w64 step) [], .pure (.bin .add .w64) [3, 0],
                         .load mw 0, .isaRaw rid [0]] envB k)) ⊢
                (AtomSep.ptsTo ea dq1 bs1 -∗
                  (credSz ∗
                    ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                        ⌜bs2.length = sz.bytes⌝ ∗ AtomSep.ptsTo (ea + step) dq2 bs2 ∗
                        (AtomSep.ptsTo (ea + step) dq2 bs2 -∗ k (env2Of bs2)))
                     ∨ₛ
                     (AtomSep.ptsToUninit (ea + step) sz.bytes ∗
                        ∀ₛ bs2 : List (BitVec 8),
                          ⌜bs2.length = sz.bytes⌝ -∗ AtomSep.ptsTo (ea + step) .full bs2 -∗
                            k (env2Of bs2))))) := by
              refine AtomSep.sepImp_mono AtomSep.Entails.rfl ?_
              refine AtomSep.Entails.trans
                (wpOp_isaRaw_ditSafe_elim_local lm envCtx cfg fs.ab onExit rid .pureDet .v128
                  0 (raw1 :: Val.int .w64 ea :: env) (.v128 v1) _ hTab hRel1) ?_
              have hMidLoad :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [.pure (.const .w64 step) [], .pure (.bin .add .w64) [3, 0],
                     .load mw 0, .isaRaw rid [0]] envAfter1 k =
                  (arm64V4Arch.emitLeak lm (.memRead (ea + step) mw) ∗
                    ((∃ₛ dq2 : AtomSep.Dfrac, ∃ₛ bs2 : List (BitVec 8),
                        ⌜bs2.length = sz.bytes⌝ ∗ AtomSep.ptsTo (ea + step) dq2 bs2 ∗
                        (AtomSep.ptsTo (ea + step) dq2 bs2 -∗
                          wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0])
                            (Val.decodeLE mw bs2 :: Val.int .w64 (ea + step) :: Val.int .w64 step :: envAfter1) k))
                     ∨ₛ
                     (AtomSep.ptsToUninit (ea + step) sz.bytes ∗
                        ∀ₛ bs2 : List (BitVec 8),
                          ⌜bs2.length = sz.bytes⌝ -∗ AtomSep.ptsTo (ea + step) .full bs2 -∗
                            wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0])
                              (Val.decodeLE mw bs2 :: Val.int .w64 (ea + step) :: Val.int .w64 step :: envAfter1) k))) := by
                rw [arm64_wpOps_cons_local, arm64_wpOp_pure_nonDiv_local _ _ _ _ _ _ _ _ _ trivial]
                dsimp only [evalCorePureOp]
                rw [arm64_wpOps_cons_local, arm64_wpOp_pure_nonDiv_local _ _ _ _ _ _ _ _ _ rfl]
                simp only [evalCorePureOp, envGetList, argAt, envGet, envAfter1, List.map_cons, List.map_nil,
                  List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, evalBinOp]
                rw [arm64_wpOps_cons_local, arm64_wpOp_load_local]
                have hTailIso : ∀ e,
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit [.isaRaw rid [0]] e k =
                    wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0]) e k := by
                  intro e
                  rw [arm64_wpOps_cons_local]
                  simp only [arm64_wpOps_nil_local]
                simp only [envGet, List.getD_cons_zero, Val.as64, hBytesEq, hTailIso]
              rw [hMidLoad]
              refine AtomSep.sepConj_mono
                (AtomSep.Entails.trans (arm64_emitLeak_memRead_weaken lm (ea + step) mw) hCrMwToSz)
                (AtomSep.sepOr_elim
                  (AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _))
                  (AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)))
              · ipm enter as [exists dq2, exists bs2, [pure hLen2, [hPts2, hW2]]]
                ipm goal exists dq2
                ipm goal exists bs2
                have hRel2 : arm64RawRel cfg rid
                    [envGet (Val.decodeLE mw bs2 :: Val.int .w64 (ea + step) :: Val.int .w64 step :: envAfter1) 0]
                    [.v128 (AtomSep.decodeSimdSizedPure sz bs2 0)] :=
                  spAllocaV128FromRawId_rel cfg hRid bs2
                have hW2Cast :
                    (AtomSep.ptsTo (ea + step) dq2 bs2 -∗
                      wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.isaRaw rid [0])
                        (Val.decodeLE mw bs2 :: Val.int .w64 (ea + step) :: Val.int .w64 step :: envAfter1) k) ⊢
                    (AtomSep.ptsTo (ea + step) dq2 bs2 -∗ k (env2Of bs2)) :=
                  AtomSep.sepImp_mono AtomSep.Entails.rfl
                    (wpOp_isaRaw_ditSafe_elim_local lm envCtx cfg fs.ab onExit rid .pureDet .v128
                      0 _ (.v128 (AtomSep.decodeSimdSizedPure sz bs2 0)) k hTab hRel2)
                ipm have hW2' consuming hW2 by hW2Cast
                ipm frame!
              · refine AtomSep.sepConj_mono (AtomSep.Entails.refl _) ?_
                refine AtomSep.sepForall_mono fun bs2 => AtomSep.sepImp_mono AtomSep.Entails.rfl
                  (AtomSep.sepImp_mono AtomSep.Entails.rfl ?_)
                have hRel2 : arm64RawRel cfg rid
                    [envGet (Val.decodeLE mw bs2 :: Val.int .w64 (ea + step) :: Val.int .w64 step :: envAfter1) 0]
                    [.v128 (AtomSep.decodeSimdSizedPure sz bs2 0)] :=
                  spAllocaV128FromRawId_rel cfg hRid bs2
                exact wpOp_isaRaw_ditSafe_elim_local lm envCtx cfg fs.ab onExit rid .pureDet .v128
                  0 _ (.v128 (AtomSep.decodeSimdSizedPure sz bs2 0)) k hTab hRel2
            ipm have hW1Clean consuming hW1 by hW1Step
            ipm have hPts1Ea consuming hPts1 by (AtomSep.Entails.rfl : _ ⊢ AtomSep.ptsTo ea dq1 bs1)
            ipm goal apply by arm64_wpAtEffAt_ptsTo_pair_load_or_extract_lm lm sz.bytes
              (spAllocaSimdMemW_bytes_le sz)
              (ea2 := ea + step) (K := fun bs2 => k (env2Of bs2)) hLen1
            ipm frame [hPts1Ea, hW1Clean]
            ipm intro [hPts1', hCr2, exists dq2, exists bs2, [pure hLen2, hPts2, hWBoth]]
            ipm have hCrPair consuming [hCr1Sz, hCr2] by arm64_memCred_pair lm sz.bytes
            let v2 := AtomSep.decodeSimdSizedPure sz bs2 0
            let env' := env2Of bs2
            let rb := AtomSep.MachineRegs.ofState s
            let rb1 := rb.writeVReg128 vt1 v1
            let rb2 := rb1.writeVReg128 vt2 v2
            let s1 := arm64ApplyRegs rb1 s
            let s2 := arm64ApplyRegs rb2 s
            have hRead1 := readLoc_applyRegs_writeVReg128_local s vt1 v1
            have hS2Eq : s2 = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeVReg128 vt2 v2) s1 := by
              simp [s2, s1, rb2, rb1, arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
            have hRead2 : ∀ l, Arm64Loc.readLoc s2 l =
                Arm64Loc.readLoc (Arm64Loc.writeLoc s1 (Arm64Loc.ofVReg vt2) (.v128 v2)) l := by
              intro l; rw [hS2Eq]; exact readLoc_applyRegs_writeVReg128_local s1 vt2 v2 l
            have hSp1 : s1.sp = s.sp := by
              have h := hRead1 .sp
              simp only [Arm64Loc.ofVReg, Arm64Loc.readLoc, Arm64Loc.writeLoc,
                Val.int.injEq, heq_eq_eq, true_and] at h
              exact h
            have hSp2 : s2.sp = s1.sp := by
              have h := hRead2 .sp
              simp only [Arm64Loc.ofVReg, Arm64Loc.readLoc, Arm64Loc.writeLoc,
                Val.int.injEq, heq_eq_eq, true_and] at h
              exact h
            have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 7) env' s := by
              have hEq : env' = ([Val.v128 v2, Val.decodeLE mw bs2, Val.int .w64 (ea + step),
                  Val.int .w64 step, Val.v128 v1, raw1, Val.int .w64 ea]) ++ env := rfl
              rw [hEq]
              exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _
                [Val.v128 v2, Val.decodeLE mw bs2, Val.int .w64 (ea + step),
                 Val.int .w64 step, Val.v128 v1, raw1, Val.int .w64 ea] _ hMatch
            have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 7) (Arm64Loc.ofVReg vt1) 4)
                env' s1 := by
              intro l v hlu; rw [hRead1 l]
              by_cases hld : l = Arm64Loc.ofVReg vt1
              · subst hld; rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu; cases hlu
                rw [Arm64Loc.readLoc_writeLoc_same s _ _ rfl]; rfl
              · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld] at hlu
                rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld)]; exact hMatchShift l v hlu
            have hMatch2 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (@LocMap.set Arm64Loc arm64LocDecEq
                  (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 7) (Arm64Loc.ofVReg vt1) 4)
                  (Arm64Loc.ofVReg vt2) 0) env' s2 := by
              intro l v hlu; rw [hRead2 l]
              by_cases hld : l = Arm64Loc.ofVReg vt2
              · subst hld; rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu; cases hlu
                rw [Arm64Loc.readLoc_writeLoc_same s1 _ _ rfl]; rfl
              · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld] at hlu
                rw [Arm64Loc.readLoc_writeLoc_other s1 (Ne.symm hld)]; exact hMatch1 l v hlu
            have hPres1 : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s1 =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s := by
              refine preservedMap_interp_ext_state fs0 st.savedMap s s1 fun l hl => ?_
              rw [hRead1 l]
              have hne : l ≠ Arm64Loc.ofVReg vt1 := by intro heq; subst heq; rw [hl] at hNS1; cases hNS1
              exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
            have hPres2 : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s2 =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s1 := by
              refine preservedMap_interp_ext_state fs0 st.savedMap s1 s2 fun l hl => ?_
              rw [hRead2 l]
              have hne : l ≠ Arm64Loc.ofVReg vt2 := by intro heq; subst heq; rw [hl] at hNS2; cases hNS2
              exact Arm64Loc.readLoc_writeLoc_other s1 hne.symm _
            have hRet1 : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s1 =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s := by
              refine retAddrRes_ext_state cc fs0 st.retState s s1 fun _ _ => ?_
              rw [hRead1 .x30]
              exact Arm64Loc.readLoc_writeLoc_other s (by intro h; cases h) _
            have hRet2 : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s2 =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s1 := by
              refine retAddrRes_ext_state cc fs0 st.retState s1 s2 fun _ _ => ?_
              rw [hRead2 .x30]
              exact Arm64Loc.readLoc_writeLoc_other s1 (by intro h; cases h) _
            have hStep := arm64_ldpSimd_pair_wp_2dq useTpidr lm sz (onExit := onExit) (pc := pc) (ea := ea)
              (vt1 := vt1) (vt2 := vt2) (addr := addr) (s := s) (dq1 := dq1) (dq2 := dq2)
              (bs1 := bs1) (bs2 := bs2) (tr := tr) hAddrSpAl hEaEval hNoWb hLen1 hLen2
            let tr' := tr ++ [.pc pc, .memRead ea sz.bytes, .memRead (ea + step) sz.bytes]
            have hPost :
                ((arm64StateOwnOpt useTpidr s2 ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                  AtomSep.ptsTo ea dq1 bs1 ∗ AtomSep.ptsTo (ea + step) dq2 bs2) ∗
                 (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                  (AtomSep.ptsTo ea dq1 bs1 -∗ (AtomSep.ptsTo (ea + step) dq2 bs2 -∗ k env')))) ⊢
                (∃ₛ s' : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0
                    (@LocMap.set Arm64Loc arm64LocDecEq
                      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 7) (Arm64Loc.ofVReg vt1) 4)
                      (Arm64Loc.ofVReg vt2) 0) st.savedMap st.retState env2 tr1 s' ∗
                  k env2) := by
              ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hW0]]
              ipm have hW2' consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
              ipm have hK0 consuming [hW2', hP2] by AtomSep.sepImp_mp _ _
              ipm goal exists s2
              ipm goal exists env'
              ipm goal exists tr'
              dsimp only [L1StepRel, FrameState.currentSp]
              rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                arm64L0Machine_readSp, arm64L0Machine_readTls, arm64L0Machine_readLoc,
                arm64V4Arch_tlsBase, hPres2, hPres1, hRet2, hRet1]
              ipm frame!
            have hMain := arm64_wpAtEffAt_conseq_frame
              (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea dq1 bs1 -∗ (AtomSep.ptsTo (ea + step) dq2 bs2 -∗ k env')))
              AtomSep.Entails.rfl hStep hPost
            ipm goal apply by hMain
            dsimp only [fs0, env', v1, v2, step]
            ipm frame!

private theorem checkSpAllocaMem_stpSimd_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64)
    (sz : SimdMemSize) (vt1 vt2 : VReg) (addr : AddrMode)
    (st st' : Arm64StepState) (ops : List Op)
    (hOffMod : st.spOffset % 16 = 0)
    (hChk : checkSpAllocaMemInsn cc localBaseOff (.stpSimd sz vt1 vt2 addr) st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
        simp only [checkSpAllocaMemInsn, decide_eq_true hOffMod, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hChk
        cases hRid : spAllocaV128ToRawId? sz with
        | none =>
            have hQ128 : sz = .Q128 := by cases sz <;> simp [spAllocaV128ToRawId?] at hRid; rfl
            subst hQ128
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                ∃ v1Var v2Var,
                  let off : Int := st.spOffset + imm.toInt - localBaseOff
                  ops = .pure (.allocaAddr 0 off) [] ::
                    [.store .w128 0 v1Var,
                     .pure (.const .w64 16#64) [],
                     .pure (.bin .add .w64) [1, 0],
                     .store .w128 0 (v2Var + 2)] ∧
                  @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt1) = some v1Var ∧
                  @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt2) = some v2Var ∧
                  st' = { st with locMap := LocMap.shift st.locMap 3 } := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk1 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt1) with
                            | none => simp [hLk1] at hChk
                            | some v1Var =>
                                cases hLk2 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt2) with
                                | none => simp [hLk1, hLk2] at hChk
                                | some v2Var =>
                                    simp only [hLk1, hLk2, spAllocaV128ToRawId?] at hChk
                                    split at hChk
                                    · rename_i hRest
                                      rw [arm64OpsEq_iff] at hRest
                                      simp only [Option.some.injEq] at hChk
                                      exact ⟨imm, Or.inl rfl, v1Var, v2Var, by rw [hOp0, hRest], rfl, rfl, hChk.symm⟩
                                    · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk1 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt1) with
                            | none => simp [hLk1] at hChk
                            | some v1Var =>
                                cases hLk2 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt2) with
                                | none => simp [hLk1, hLk2] at hChk
                                | some v2Var =>
                                    simp only [hLk1, hLk2, spAllocaV128ToRawId?] at hChk
                                    split at hChk
                                    · rename_i hRest
                                      rw [arm64OpsEq_iff] at hRest
                                      simp only [Option.some.injEq] at hChk
                                      exact ⟨imm, Or.inr rfl, v1Var, v2Var, by rw [hOp0, hRest], rfl, rfl, hChk.symm⟩
                                    · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, v1Var, v2Var, rfl, hLk1, hLk2, rfl⟩
            intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
            let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            let ea := fs.ab 0 + intToBv64 off
            let env1 := Val.int .w64 ea :: env
            let env' := Val.int .w64 (ea + 16#64) :: Val.int .w64 16#64 :: env1
            let newBs1 := AsmCore.leBytes128 (s.readVReg128 vt1)
            let newBs2 := AsmCore.leBytes128 (s.readVReg128 vt2)
            simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
              arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
              arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers]
            ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWp]
            rcases hStepP with ⟨hMatch, hSp, hTls⟩
            have hEa : ea = s.sp + imm := allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
            have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 1) env1 s :=
              @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ [Val.int .w64 ea] _ hMatch
            have hVal1 : envGet env1 v1Var = .v128 (s.readVReg128 vt1) := by
              have h1 := hMatch1 (Arm64Loc.ofVReg vt1) v1Var hLk1
              have hBit : BitVec.ofNat 5 vt1.toNat = vt1 := by apply BitVec.eq_of_toNat_eq; simp
              simpa [Arm64Loc.ofVReg, Arm64Loc.readLoc, _root_.Arm64.CpuState.readVReg128, hBit] using h1.symm
            have hVal2 : envGet env1 v2Var = .v128 (s.readVReg128 vt2) := by
              have h1 := hMatch1 (Arm64Loc.ofVReg vt2) v2Var hLk2
              have hBit : BitVec.ofNat 5 vt2.toNat = vt2 := by apply BitVec.eq_of_toNat_eq; simp
              simpa [Arm64Loc.ofVReg, Arm64Loc.readLoc, _root_.Arm64.CpuState.readVReg128, hBit] using h1.symm
            have hWpUnfold :
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                  (.pure (.allocaAddr 0 off) [] ::
                    [.store .w128 0 v1Var, .pure (.const .w64 16#64) [],
                     .pure (.bin .add .w64) [1, 0], .store .w128 0 (v2Var + 2)]) env k ⊢
                ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
                  |==> (wpWritable arm64V4Arch.logic ea 16 ∗
                    (AtomSep.ptsTo ea .full newBs1 -∗
                      ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
                        |==> (wpWritable arm64V4Arch.logic (ea + 16#64) 16 ∗
                          (AtomSep.ptsTo (ea + 16#64) .full newBs2 -∗ k env')))))) := by
              have hV1 : env1.getD v1Var (Val.int .w64 0#64) = .v128 (s.readVReg128 vt1) := hVal1
              have hV2 : env'.getD (v2Var + 2) (Val.int .w64 0#64) = .v128 (s.readVReg128 vt2) := by
                simpa [env', envGet] using hVal2
              simp only [wpOps, wpOp, evalCorePureOp, envGet, List.getD_cons_zero, Val.as64,
                MemW.bytes, arm64V4Arch_logic_sepConj]
              change (arm64V4Arch.emitLeak lm (.memWrite ea .w128) ∗
                |==> (wpWritable arm64V4Arch.logic ea 16 ∗
                  (AtomSep.ptsTo ea .full (Val.encodeLE .w128 (env1.getD v1Var (Val.int .w64 0#64))) -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                      [.pure (.const .w64 16#64) [], .pure (.bin .add .w64) [1, 0],
                       .store .w128 0 (v2Var + 2)] env1 k))) ⊢ _
              rw [hV1]
              ipm enter as [hEm1, hBupd1]
              ipm have hCr1 consuming hEm1 by arm64_emitLeak_memWrite_weaken lm ea .w128
              have hW1Body :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [.pure (.const .w64 16#64) [], .pure (.bin .add .w64) [1, 0],
                     .store .w128 0 (v2Var + 2)] env1 k ⊢
                  ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
                    |==> (wpWritable arm64V4Arch.logic (ea + 16#64) 16 ∗
                      (AtomSep.ptsTo (ea + 16#64) .full newBs2 -∗ k env'))) := by
                simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                  evalCorePureOp, envGetList, argAt, envGet, List.map_cons, List.map_nil,
                  List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, evalBinOp,
                  Val.as64, MemW.bytes, arm64V4Arch_logic_sepConj]
                change (arm64V4Arch.emitLeak lm (.memWrite (ea + 16#64) .w128) ∗
                  |==> (wpWritable arm64V4Arch.logic (ea + 16#64) 16 ∗
                    (AtomSep.ptsTo (ea + 16#64) .full (Val.encodeLE .w128 (env'.getD (v2Var + 2) (Val.int .w64 0#64))) -∗ k env'))) ⊢ _
                rw [hV2]
                ipm enter as [hEm2, hBupd2]
                ipm have hCr2 consuming hEm2 by arm64_emitLeak_memWrite_weaken lm (ea + 16#64) .w128
                dsimp only [newBs2, Val.encodeLE, Val.as128]
                ipm frame!
              have hBupdMono := AtomSep.bupd_mono
                (AtomSep.sepConj_mono_right (wpWritable arm64V4Arch.logic ea 16)
                  (AtomSep.sepImp_mono (P1 := AtomSep.ptsTo ea .full newBs1) AtomSep.Entails.rfl hW1Body))
              ipm have hBupd1Clean consuming hBupd1 by hBupdMono
              ipm frame!
            ipm have [hCr1, hBupd1] consuming hWp by hWpUnfold
            ipm update [hWr1, hW1] from hyp hBupd1
            have hLen1 : newBs1.length = 16 := rfl
            have hLen2 : newBs2.length = 16 := rfl
            have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
              rw [hSp, beq_iff_eq]
              exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
            have hSpAligned : AtomSep.checkMemSPAligned (.stpSimd .Q128 vt1 vt2 addr)
                (AtomSep.MachineRegs.ofState s) = true := by
              rcases hAddr with rfl | rfl <;>
                simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
                  AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
            have hWrEval : AtomSep.evalMemWrite? pc (.stpSimd .Q128 vt1 vt2 addr)
                (AtomSep.MachineRegs.ofState s) =
                some (ea, newBs1 ++ newBs2, pc + 4#64, AtomSep.MachineRegs.ofState s) := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
                  AtomSep.encodeSimdSizedPure, AtomSep.MachineRegs.ofState,
                  AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.readVReg128,
                  _root_.Arm64.CpuState.readVReg128, newBs1, newBs2, hEa]
            have hEff : AtomSep.Effects.evalMemWriteEff? (.stpSimd .Q128 vt1 vt2 addr)
                (AtomSep.MachineRegs.ofState s) =
                some ([.memWrite ea 16, .memWrite (ea + 16#64) 16] : List (AsmCore.Effect RegWidth)) := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.Effects.evalMemWriteEff?, AtomSep.evalAddrModePure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEa]
            let s' := arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s
            have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s' =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
              preservedMap_interp_ext_state fs0 st.savedMap s s' (fun l _ => readLoc_arm64ApplyRegs_ofState s l)
            have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s' =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
              retAddrRes_ext_state cc fs0 st.retState s s' (fun _ _ => readLoc_arm64ApplyRegs_ofState s .x30)
            have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 3) env' s' := by
              have hEq : env' = [Val.int .w64 (ea + 16#64), Val.int .w64 16#64, Val.int .w64 ea] ++ env := rfl
              intro l v hl; rw [readLoc_arm64ApplyRegs_ofState, hEq]
              exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _
                [Val.int .w64 (ea + 16#64), Val.int .w64 16#64, Val.int .w64 ea] _ hMatch l v hl
            have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .stpSimd .Q128 vt1 vt2 addr) (s := s)
              (rb' := AtomSep.MachineRegs.ofState s) (newBs := newBs1 ++ newBs2) (tr := tr)
              (effs := [.memWrite ea 16, .memWrite (ea + 16#64) 16]) hSpAligned hWrEval hEff rfl
            have hLen32 : (newBs1 ++ newBs2).length = 32 := by simp [hLen1, hLen2]
            have hPost :
                ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea 16, .memWrite (ea + 16#64) 16]) ∗
                  AtomSep.ptsTo ea .full (newBs1 ++ newBs2)) ∗
                 (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                  (AtomSep.ptsTo ea .full newBs1 -∗ |==> (AtomSep.ptsTo (ea + 16#64) .full newBs2 -∗ k env')))) ⊢
                |==> (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0 (LocMap.shift st.locMap 3) st.savedMap st.retState env2 tr1 s1 ∗
                  k env2) := by
              ipm enter as [[hSt', hLeak', hPtsBoth], [hPres0, hRet0, hW0]]
              have hSplit : AtomSep.ptsTo ea .full (newBs1 ++ newBs2) ⊢
                  (AtomSep.ptsTo ea .full newBs1 ∗ AtomSep.ptsTo (ea + 16#64) .full newBs2) := by
                have hA := AtomSep.ptsTo_append (addr := ea) (dq := .full) (bs1 := newBs1) (bs2 := newBs2)
                  (by omega)
                rw [hLen1] at hA
                exact AtomSep.Entails.of_eq hA
              ipm have [hP1, hP2] consuming hPtsBoth by hSplit
              ipm have hW2Bupd consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
              ipm update hW2' from hyp hW2Bupd
              ipm have hK0 consuming [hW2', hP2] by AtomSep.sepImp_mp _ _
              ipm update intro
              ipm goal exists s'
              ipm goal exists env'
              ipm goal exists (tr ++ [.pc pc, .memWrite ea 16, .memWrite (ea + 16#64) 16])
              dsimp only [L1StepRel, FrameState.currentSp]
              rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                arm64L0Machine_readSp, arm64L0Machine_readTls, arm64L0Machine_readLoc,
                arm64V4Arch_tlsBase, hPresEq, hRetEq]
              ipm frame!
            ipm goal apply by arm64_wpAtEffAt_ptsToWritable_extract_n lm 16 (by omega)
              (onExit := onExit) (pc := pc) (nextPc := pc + 4#64) (ea := ea) (newBs1 := newBs1)
              (Q := AtomSep.ptsTo (ea + 16#64) .full newBs2 -∗ k env') hLen1
            ipm frame!
            ipm intro [hWr1', [hCr2, [hWr2, hWBoth]]]
            ipm have hCr32 consuming [hCr1, hCr2] by arm64_memCred_pair lm 16
            ipm have hWrBupd consuming [hWr1', hWr2] by wpWritable_pair_to_combined_local ea 16 16 (by decide)
            have hMain := arm64_wpAtEffAt_conseq_frame_bupd
              (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea .full newBs1 -∗ |==> (AtomSep.ptsTo (ea + 16#64) .full newBs2 -∗ k env')))
              AtomSep.Entails.rfl hStep hPost
            have hBupdStep :
                ((|==> wpWritable arm64V4Arch.logic ea 32) ∗
                  (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                   arm64DecodedAt pc (.stpSimd .Q128 vt1 vt2 addr) ∗
                   (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 32) ∗
                   arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                   PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                   retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                   (AtomSep.ptsTo ea .full newBs1 -∗ |==> (AtomSep.ptsTo (ea + 16#64) .full newBs2 -∗ k env')))) ⊢
                (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                  (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0 (LocMap.shift st.locMap 3) st.savedMap st.retState env2 tr1 s1 ∗
                    k env2) := by
              refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _)
                (arm64_wpAtEffAt_bupd_elim_local ?_)
              rw [hLen32] at hMain
              refine AtomSep.Entails.trans ?_ hMain
              cases lm <;> (dsimp only; sep_perm)
            ipm goal apply by hBupdStep
            cases lm <;> (dsimp only [ea, fs0, env', newBs1, newBs2] at *; ipm frame!)
        | some rid =>
            let mw := spAllocaSimdMemW sz
            let step := BitVec.ofNat 64 sz.bytes
            have hAddrInfo : ∃ imm : BitVec 64,
                (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                ∃ v1Var v2Var,
                  let off : Int := st.spOffset + imm.toInt - localBaseOff
                  ops = .pure (.allocaAddr 0 off) [] ::
                    [.isaRaw rid [v1Var],
                     .store mw 1 0,
                     .pure (.const .w64 step) [],
                     .pure (.bin .add .w64) [2, 0],
                     .isaRaw rid [v2Var + 3],
                     .store mw 1 0] ∧
                  @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt1) = some v1Var ∧
                  @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt2) = some v2Var ∧
                  st' = { st with locMap := LocMap.shift st.locMap 5 } := by
              cases addr with
              | Offset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk1 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt1) with
                            | none => simp [hLk1] at hChk
                            | some v1Var =>
                                cases hLk2 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt2) with
                                | none => simp [hLk1, hLk2] at hChk
                                | some v2Var =>
                                    simp only [hLk1, hLk2, hRid] at hChk
                                    split at hChk
                                    · rename_i hRest
                                      rw [arm64OpsEq_iff] at hRest
                                      simp only [Option.some.injEq] at hChk
                                      exact ⟨imm, Or.inl rfl, v1Var, v2Var, by rw [hOp0, hRest], rfl, rfl, hChk.symm⟩
                                    · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      cases ops with
                      | nil => simp at hChk
                      | cons op0 rest =>
                          dsimp only at hChk
                          split at hChk
                          · rename_i hOp0
                            rw [arm64OpEq_iff] at hOp0
                            cases hLk1 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt1) with
                            | none => simp [hLk1] at hChk
                            | some v1Var =>
                                cases hLk2 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt2) with
                                | none => simp [hLk1, hLk2] at hChk
                                | some v2Var =>
                                    simp only [hLk1, hLk2, hRid] at hChk
                                    split at hChk
                                    · rename_i hRest
                                      rw [arm64OpsEq_iff] at hRest
                                      simp only [Option.some.injEq] at hChk
                                      exact ⟨imm, Or.inr rfl, v1Var, v2Var, by rw [hOp0, hRest], rfl, rfl, hChk.symm⟩
                                    · cases hChk
                          · cases hChk
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrInfo with ⟨imm, hAddr, v1Var, v2Var, rfl, hLk1, hLk2, rfl⟩
            intro envCtx cfg fs onExit env tr s k hAb hEntrySpAl
            let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
            let off : Int := st.spOffset + imm.toInt - localBaseOff
            let ea := fs.ab 0 + intToBv64 off
            let sw := spAllocaScalarW sz
            let sVal1 : Val := .int sw ((s.readVReg128 vt1).truncate sw.bits)
            let sVal2 : Val := .int sw ((s.readVReg128 vt2).truncate sw.bits)
            let env1 := Val.int .w64 ea :: env
            let env2 := sVal1 :: env1
            let env4 := Val.int .w64 (ea + step) :: Val.int .w64 step :: env2
            let env' := sVal2 :: env4
            let newBs1 := AtomSep.encodeSimdSizedPure sz (s.readVReg128 vt1)
            let newBs2 := AtomSep.encodeSimdSizedPure sz (s.readVReg128 vt2)
            have hBytesEq : mw.bytes = sz.bytes := spAllocaSimdMemW_bytes sz
            have hEnc1 : Val.encodeLE mw sVal1 = newBs1 := spAllocaV128ToRawId_encodeLE hRid (s.readVReg128 vt1)
            have hEnc2 : Val.encodeLE mw sVal2 = newBs2 := spAllocaV128ToRawId_encodeLE hRid (s.readVReg128 vt2)
            have hTab : arm64RawTable rid = some (.pureDet, .ditSafe, [.int sw]) :=
              spAllocaV128ToRawId_table hRid
            simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
              arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase,
              arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_pers]
            ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWp]
            rcases hStepP with ⟨hMatch, hSp, hTls⟩
            have hEa : ea = s.sp + imm := allocaAddr0_eq_sp_add fs localBaseOff st.spOffset imm s hSp hAb
            have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 1) env1 s :=
              @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ [Val.int .w64 ea] _ hMatch
            have hVal1 : envGet env1 v1Var = .v128 (s.readVReg128 vt1) := by
              have h1 := hMatch1 (Arm64Loc.ofVReg vt1) v1Var hLk1
              have hBit : BitVec.ofNat 5 vt1.toNat = vt1 := by apply BitVec.eq_of_toNat_eq; simp
              simpa [Arm64Loc.ofVReg, Arm64Loc.readLoc, _root_.Arm64.CpuState.readVReg128, hBit] using h1.symm
            have hVal2 : envGet env1 v2Var = .v128 (s.readVReg128 vt2) := by
              have h1 := hMatch1 (Arm64Loc.ofVReg vt2) v2Var hLk2
              have hBit : BitVec.ofNat 5 vt2.toNat = vt2 := by apply BitVec.eq_of_toNat_eq; simp
              simpa [Arm64Loc.ofVReg, Arm64Loc.readLoc, _root_.Arm64.CpuState.readVReg128, hBit] using h1.symm
            have hRel1 : arm64RawRel cfg rid [envGet env1 v1Var] [sVal1] := by
              rw [hVal1]; exact spAllocaV128ToRawId_rel cfg hRid (s.readVReg128 vt1)
            have hVal2Shift : envGet env4 (v2Var + 3) = .v128 (s.readVReg128 vt2) := by
              simpa [env4, env2, envGet] using hVal2
            have hRel2 : arm64RawRel cfg rid [envGet env4 (v2Var + 3)] [sVal2] := by
              rw [hVal2Shift]; exact spAllocaV128ToRawId_rel cfg hRid (s.readVReg128 vt2)
            let credSz : AtomSep.SepProp :=
              match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits sz.bytes
            have hWpUnfold :
                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                  (.pure (.allocaAddr 0 off) [] ::
                    [.isaRaw rid [v1Var], .store mw 1 0, .pure (.const .w64 step) [],
                     .pure (.bin .add .w64) [2, 0], .isaRaw rid [v2Var + 3], .store mw 1 0]) env k ⊢
                (credSz ∗
                  |==> (wpWritable arm64V4Arch.logic ea sz.bytes ∗
                    (AtomSep.ptsTo ea .full newBs1 -∗
                      (credSz ∗
                        |==> (wpWritable arm64V4Arch.logic (ea + step) sz.bytes ∗
                          (AtomSep.ptsTo (ea + step) .full newBs2 -∗ k env')))))) := by
              rw [arm64_wpOps_cons_local, arm64_wpOp_pure_nonDiv_local _ _ _ _ _ _ _ _ _ trivial]
              dsimp only [evalCorePureOp]
              rw [arm64_wpOps_cons_local]
              refine AtomSep.Entails.trans
                (wpOp_isaRaw_ditSafe_elim_local lm envCtx cfg fs.ab onExit rid .pureDet (.int sw)
                  v1Var env1 sVal1 _ hTab hRel1) ?_
              rw [arm64_wpOps_cons_local, arm64_wpOp_store_local]
              simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.as64, hBytesEq, hEnc1]
              ipm enter as [hEm1, hBupd1]
              have hCrW1 : arm64V4Arch.emitLeak lm (.memWrite ea mw) ⊢ credSz := by
                dsimp only [credSz]; rw [← hBytesEq]; exact arm64_emitLeak_memWrite_weaken lm ea mw
              ipm have hCr1 consuming hEm1 by hCrW1
              have hW1Body :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                    [.pure (.const .w64 step) [], .pure (.bin .add .w64) [2, 0],
                     .isaRaw rid [v2Var + 3], .store mw 1 0] env2 k ⊢
                  (credSz ∗
                    |==> (wpWritable arm64V4Arch.logic (ea + step) sz.bytes ∗
                      (AtomSep.ptsTo (ea + step) .full newBs2 -∗ k env'))) := by
                rw [arm64_wpOps_cons_local, arm64_wpOp_pure_nonDiv_local _ _ _ _ _ _ _ _ _ trivial]
                dsimp only [evalCorePureOp]
                rw [arm64_wpOps_cons_local, arm64_wpOp_pure_nonDiv_local _ _ _ _ _ _ _ _ _ rfl]
                simp only [evalCorePureOp, envGetList, argAt, envGet, List.map_cons, List.map_nil,
                  List.getD_cons_zero, List.getD_cons_succ, Val.asInt, ↓reduceDIte, evalBinOp]
                rw [arm64_wpOps_cons_local]
                have hTail1 :
                    (fun envB => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit [.store mw 1 0] envB k) =
                    (fun envB => wpOp arm64V4Arch lm envCtx cfg fs.ab onExit (.store mw 1 0) envB k) := by
                  funext envB
                  rw [arm64_wpOps_cons_local]
                  simp only [arm64_wpOps_nil_local]
                rw [hTail1]
                refine AtomSep.Entails.trans
                  (wpOp_isaRaw_ditSafe_elim_local lm envCtx cfg fs.ab onExit rid .pureDet (.int sw)
                    (v2Var + 3) env4 sVal2 _ hTab hRel2) ?_
                simp only [wpOp, env', env4, envGet, List.getD_cons_zero, List.getD_cons_succ,
                  Val.as64, hBytesEq, hEnc2, arm64V4Arch_logic_sepConj]
                ipm enter as [hEm2, hBupd2]
                have hCrW2 : arm64V4Arch.emitLeak lm (.memWrite (ea + step) mw) ⊢ credSz := by
                  dsimp only [credSz]; rw [← hBytesEq]; exact arm64_emitLeak_memWrite_weaken lm (ea + step) mw
                ipm have hCr2 consuming hEm2 by hCrW2
                ipm frame!
              have hBupdMono := AtomSep.bupd_mono
                (AtomSep.sepConj_mono_right (wpWritable arm64V4Arch.logic ea sz.bytes)
                  (AtomSep.sepImp_mono (P1 := AtomSep.ptsTo ea .full newBs1) AtomSep.Entails.rfl hW1Body))
              ipm have hBupd1Clean consuming hBupd1 by hBupdMono
              ipm frame!
            ipm have [hCr1, hBupd1] consuming hWp by hWpUnfold
            ipm update [hWr1, hW1] from hyp hBupd1
            have hLen1 : newBs1.length = sz.bytes := AtomSep.length_encodeSimdSizedPure sz _
            have hLen2 : newBs2.length = sz.bytes := AtomSep.length_encodeSimdSizedPure sz _
            have hSpAl : ((s.sp &&& 0xf#64) == 0#64) = true := by
              rw [hSp, beq_iff_eq]
              exact sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hOffMod
            have hSpAligned : AtomSep.checkMemSPAligned (.stpSimd sz vt1 vt2 addr)
                (AtomSep.MachineRegs.ofState s) = true := by
              rcases hAddr with rfl | rfl <;>
                simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
                  AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
            have hWrEval : AtomSep.evalMemWrite? pc (.stpSimd sz vt1 vt2 addr)
                (AtomSep.MachineRegs.ofState s) =
                some (ea, newBs1 ++ newBs2, pc + 4#64, AtomSep.MachineRegs.ofState s) := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64,
                  AtomSep.MachineRegs.readVReg128, _root_.Arm64.CpuState.readVReg128, newBs1, newBs2, hEa]
            have hEff : AtomSep.Effects.evalMemWriteEff? (.stpSimd sz vt1 vt2 addr)
                (AtomSep.MachineRegs.ofState s) =
                some ([.memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes] : List (AsmCore.Effect RegWidth)) := by
              rcases hAddr with rfl | rfl <;>
                simp [AtomSep.Effects.evalMemWriteEff?, AtomSep.evalAddrModePure,
                  AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEa, step]
            let s' := arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s
            have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s' =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
              preservedMap_interp_ext_state fs0 st.savedMap s s' (fun l _ => readLoc_arm64ApplyRegs_ofState s l)
            have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s' =
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
              retAddrRes_ext_state cc fs0 st.retState s s' (fun _ _ => readLoc_arm64ApplyRegs_ofState s .x30)
            have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (LocMap.shift st.locMap 5) env' s' := by
              have hEq : env' = [sVal2, Val.int .w64 (ea + step), Val.int .w64 step, sVal1, Val.int .w64 ea] ++ env := rfl
              intro l v hl; rw [readLoc_arm64ApplyRegs_ofState, hEq]
              exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _
                [sVal2, Val.int .w64 (ea + step), Val.int .w64 step, sVal1, Val.int .w64 ea] _ hMatch l v hl
            have hStep := arm64_step_mem_write_wp_opt useTpidr lm (onExit := onExit) (pc := pc)
              (nextPc := pc + 4#64) (ea := ea) (insn := .stpSimd sz vt1 vt2 addr) (s := s)
              (rb' := AtomSep.MachineRegs.ofState s) (newBs := newBs1 ++ newBs2) (tr := tr)
              (effs := [.memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes]) hSpAligned hWrEval hEff rfl
            have hLenPair : (newBs1 ++ newBs2).length = sz.bytes + sz.bytes := by simp [hLen1, hLen2]
            have hPost :
                ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc, .memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes]) ∗
                  AtomSep.ptsTo ea .full (newBs1 ++ newBs2)) ∗
                 (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                  (AtomSep.ptsTo ea .full newBs1 -∗ |==> (AtomSep.ptsTo (ea + step) .full newBs2 -∗ k env')))) ⊢
                |==> (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0 (LocMap.shift st.locMap 5) st.savedMap st.retState env2 tr1 s1 ∗
                  k env2) := by
              ipm enter as [[hSt', hLeak', hPtsBoth], [hPres0, hRet0, hW0]]
              have hSplit : AtomSep.ptsTo ea .full (newBs1 ++ newBs2) ⊢
                  (AtomSep.ptsTo ea .full newBs1 ∗ AtomSep.ptsTo (ea + step) .full newBs2) := by
                have hA := AtomSep.ptsTo_append (addr := ea) (dq := .full) (bs1 := newBs1) (bs2 := newBs2)
                  (by have := spAllocaSimdMemW_bytes_le sz; omega)
                rw [hLen1] at hA
                exact AtomSep.Entails.of_eq hA
              ipm have [hP1, hP2] consuming hPtsBoth by hSplit
              ipm have hW2Bupd consuming [hW0, hP1] by AtomSep.sepImp_mp _ _
              ipm update hW2' from hyp hW2Bupd
              ipm have hK0 consuming [hW2', hP2] by AtomSep.sepImp_mp _ _
              ipm update intro
              ipm goal exists s'
              ipm goal exists env'
              ipm goal exists (tr ++ [.pc pc, .memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes])
              dsimp only [L1StepRel, FrameState.currentSp]
              rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                arm64L0Machine_readSp, arm64L0Machine_readTls, arm64L0Machine_readLoc,
                arm64V4Arch_tlsBase, hPresEq, hRetEq]
              ipm frame!
            ipm goal apply by arm64_wpAtEffAt_ptsToWritable_extract_n lm sz.bytes
              (spAllocaSimdMemW_bytes_le sz)
              (onExit := onExit) (pc := pc) (nextPc := pc + 4#64) (ea := ea) (newBs1 := newBs1)
              (Q := AtomSep.ptsTo (ea + step) .full newBs2 -∗ k env') hLen1
            ipm frame!
            ipm intro [hWr1', [hCr2, [hWr2, hWBoth]]]
            ipm have hCrPair consuming [hCr1, hCr2] by arm64_memCred_pair lm sz.bytes
            ipm have hWrBupd consuming [hWr1', hWr2] by wpWritable_pair_to_combined_local ea sz.bytes sz.bytes
              (by have := spAllocaSimdMemW_bytes_le sz; omega)
            have hMain := arm64_wpAtEffAt_conseq_frame_bupd
              (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                (AtomSep.ptsTo ea .full newBs1 -∗ |==> (AtomSep.ptsTo (ea + step) .full newBs2 -∗ k env')))
              AtomSep.Entails.rfl hStep hPost
            have hBupdStep :
                ((|==> wpWritable arm64V4Arch.logic ea (sz.bytes + sz.bytes)) ∗
                  (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                   arm64DecodedAt pc (.stpSimd sz vt1 vt2 addr) ∗
                   (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits (sz.bytes + sz.bytes)) ∗
                   arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                   PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                   retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                   (AtomSep.ptsTo ea .full newBs1 -∗ |==> (AtomSep.ptsTo (ea + step) .full newBs2 -∗ k env')))) ⊢
                (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                  (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0 (LocMap.shift st.locMap 5) st.savedMap st.retState env2 tr1 s1 ∗
                    k env2) := by
              refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _)
                (arm64_wpAtEffAt_bupd_elim_local ?_)
              rw [hLenPair] at hMain
              refine AtomSep.Entails.trans ?_ hMain
              cases lm <;> (dsimp only; sep_perm)
            ipm goal apply by hBupdStep
            cases lm <;> (dsimp only [ea, fs0, env', newBs1, newBs2, step] at *; ipm frame!)

/-- Soundness of SP-relative 1-op `allocaAddr 0` scalar memory accesses (`checkSpAllocaMemInsn`)
    for both `.erased` and `.traced` leak models under `fs.ab 0 = fs.entrySp + intToBv64 localBaseOff`
    and `fs.entrySp.toNat % 16 = 0`. -/
public theorem checkSpAllocaMemInsn_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSpAllocaMemInsn cc localBaseOff insn st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
  by_cases hOffMod : st.spOffset % 16 = 0
  · cases insn with
    | ldr w sz signed rt addr =>
        exact checkSpAllocaMem_ldr_soundOpt useTpidr lm ctx cc localBaseOff pc w sz signed rt addr
          st st' ops hOffMod hChk
    | str sz rt addr =>
        exact checkSpAllocaMem_str_soundOpt useTpidr lm ctx cc localBaseOff pc sz rt addr
          st st' ops hOffMod hChk
    | ldp w signed rt1 rt2 addr =>
        exact checkSpAllocaMem_ldp_soundOpt useTpidr lm ctx cc localBaseOff pc w signed rt1 rt2 addr
          st st' ops hOffMod hChk
    | stp w rt1 rt2 addr =>
        exact checkSpAllocaMem_stp_soundOpt useTpidr lm ctx cc localBaseOff pc w rt1 rt2 addr
          st st' ops hOffMod hChk
    | ldrSimd sz vt addr =>
        exact checkSpAllocaMem_ldrSimd_soundOpt useTpidr lm ctx cc localBaseOff pc sz vt addr
          st st' ops hOffMod hChk
    | strSimd sz vt addr =>
        exact checkSpAllocaMem_strSimd_soundOpt useTpidr lm ctx cc localBaseOff pc sz vt addr
          st st' ops hOffMod hChk
    | ldpSimd sz vt1 vt2 addr =>
        exact checkSpAllocaMem_ldpSimd_soundOpt useTpidr lm ctx cc localBaseOff pc sz vt1 vt2 addr
          st st' ops hOffMod hChk
    | stpSimd sz vt1 vt2 addr =>
        exact checkSpAllocaMem_stpSimd_soundOpt useTpidr lm ctx cc localBaseOff pc sz vt1 vt2 addr
          st st' ops hOffMod hChk
    | _ => simp [checkSpAllocaMemInsn, hOffMod] at hChk
  · simp [checkSpAllocaMemInsn, hOffMod] at hChk

/-- Soundness of 0-op frame-pointer setup `ADD X29, SP, #imm` (`checkArm64FramePtrSetup`) in both
    `.erased` and `.traced` leak models when `X29` is already saved (not `.inReg` in `st.savedMap`). -/
public theorem checkArm64FramePtrSetup_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FramePtrSetup cc insn st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  have hForm : ∃ (imm12 : BitVec 12) (shift12 : Bool),
      insn = .addSubImm .W64 .ADD (.gpr 29#5) .sp imm12 shift12 ∧
      ops = [] ∧
      @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x29 = false ∧
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x29] = true ∧
      st' = { st with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x29 } := by
    cases insn with
    | addSubImm w op rd rn imm12 shift12 =>
        cases w with
        | W32 => simp [checkArm64FramePtrSetup] at hChk
        | W64 =>
            cases op with
            | ADD =>
                cases rd with
                | gpr idx =>
                    by_cases h29 : idx = 29#5
                    · subst h29
                      cases rn with
                      | sp =>
                          simp only [checkArm64FramePtrSetup, Option.ite_none_right_eq_some,
                            Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, Option.some.injEq] at hChk
                          rcases hChk with ⟨⟨⟨hOps, hNotIn⟩, hRetD⟩, hEq⟩
                          exact ⟨imm12, shift12, rfl, hOps, hNotIn, hRetD, hEq.symm⟩
                      | _ => simp [checkArm64FramePtrSetup] at hChk
                    · have hNe : ¬ (idx = 29#5) := h29
                      cases rn <;> simp [checkArm64FramePtrSetup, hNe] at hChk
                | _ => simp [checkArm64FramePtrSetup] at hChk
            | _ => simp [checkArm64FramePtrSetup] at hChk
    | _ => simp [checkArm64FramePtrSetup] at hChk
  rcases hForm with ⟨imm12, shift12, rfl, rfl, hNotIn, hRetD, rfl⟩
  intro envCtx cfg fs onExit env tr s k
  let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase, wpOps]
  ipm enter as [[_hCtx, hDit], hMode, hDec, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hK]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  let rb' := (AtomSep.MachineRegs.ofState s).writeReg .W64 (.gpr 29#5) (s.sp + imm64)
  have hEval : AtomSep.evalPureInstr? pc (.addSubImm .W64 .ADD (.gpr 29#5) .sp imm12 shift12)
      (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb') := by
    change some (pc + 4#64,
      AtomSep.applyOptPState
        ((AtomSep.MachineRegs.ofState s).writeReg .W64 (.gpr 29#5) (s.sp + imm64)) none) =
      some (pc + 4#64, rb')
    rfl
  have hPure : AtomSep.Effects.isCtPureNoEff (.addSubImm .W64 .ADD (.gpr 29#5) .sp imm12 shift12) = true := rfl
  have hDitPres : ∀ u : _root_.Arm64.State,
      (execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp imm12 shift12) u).dit = u.dit :=
    AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl
  have hStep := arm64_step_pure_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (insn := .addSubImm .W64 .ADD (.gpr 29#5) .sp imm12 shift12) (s := s) (rb' := rb') (tr := tr)
    hEval hPure hDitPres
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  let s' := arm64ApplyRegs rb' s
  have hRead : ∀ l', Arm64Loc.readLoc s' l' =
      if l' = .x29 then .int .w64 (s.sp + imm64) else Arm64Loc.readLoc s l' :=
    fun l' => readLoc_applyRegs_writeReg_gpr s .W64 (.gpr 29#5) (s.sp + imm64) .x29 rfl l'
  have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x29) env s' := by
    intro l' v hLu
    by_cases hEq : l' = .x29
    · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
    · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hLu
      rw [hRead l']; simp only [hEq, ↓reduceIte]; exact hMatch l' v hLu
  have hSp' : s'.sp = fs.entrySp + intToBv64 st.spOffset := by
    rw [arm64ApplyRegs_sp, writeReg_ofState_sp_pres s .W64 (.gpr 29#5) (s.sp + imm64) (by intro h; cases h)]
    exact hSp
  have hPres' : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s := by
    apply preservedMap_interp_ext_state
    intro l' hIn
    have hNe : l' ≠ .x29 := by intro hEq; subst hEq; rw [hIn] at hNotIn; cases hNotIn
    rw [hRead l']; simp [hNe]
  have hRet' : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s' =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s := by
    apply retAddrRes_ext_state
    intro _ _
    rw [hRead .x30]; simp
  have hPost :
      ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
       (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗ k env)) ⊢
      (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env1 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs0
          (@LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x29) st.savedMap st.retState env1 tr1 s1 ∗
        k env1) := by
    ipm enter as [[hSt', hLeak'], [hPres0, hRet0, hK0]]
    ipm goal exists s'
    ipm goal exists env
    ipm goal exists (tr ++ [.pc pc])
    dsimp only [L1StepRel, FrameState.currentSp]
    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPres', hRet']
    ipm frame!
  have hMain := arm64_wpAtEffAt_conseq_frame
    (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗ k env)
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by hMain
  dsimp only [fs0]
  ipm frame!


/-- Soundness of 0-op frame-pointer setup `ADD X29, SP, #imm` (`checkArm64FramePtrSetup`) in both
    `.erased` and `.traced` leak models when `X29` is already saved (not `.inReg` in `st.savedMap`). -/
public theorem checkArm64FramePtrSetup_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64FramePtrSetup cc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64FramePtrSetup_soundOpt true lm ctx cc pc insn st st' ops hChk

public theorem checkSpAllocaMemInsn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff : Int) (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkSpAllocaMemInsn cc localBaseOff insn st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      fs.ab 0 = fs.entrySp + intToBv64 localBaseOff →
      fs.entrySp.toNat % 16 = 0 →
      (l1Ctx arm64L0Machine lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') :=
  checkSpAllocaMemInsn_soundOpt true lm ctx cc localBaseOff pc insn st st' ops hChk

/-- Combined soundness theorem for `checkArm64MemExtInsn`, dispatching SP-relative `allocaAddr 0`
    rules (`checkSpAllocaAddrInsn`, `checkSpAllocaMemInsn`) and general 32-bit/64-bit pair rules
    (`checkLdp64Insn`, `checkStp64Insn`, `checkLdp32PairInsn`, `checkStp32PairInsn`) in both
    `.erased` and `.traced` leak models. -/
public theorem checkArm64MemExtInsn_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (pc : BitVec 64)
    (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64MemExtInsn cc localBaseOff? insn st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      (∀ baseOff, localBaseOff? = some baseOff →
        fs.ab 0 = fs.entrySp + intToBv64 baseOff ∧ fs.entrySp.toNat % 16 = 0) →
      (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') := by
  intro envCtx cfg fs onExit env tr s k hBase
  cases localBaseOff? with
  | none =>
      simp only [checkArm64MemExtInsn] at hChk
      cases insn with
      | ldp w signed rt1 rt2 addr =>
          cases w with
          | W32 =>
              exact checkLdp32PairInsn_soundOpt useTpidr lm ctx cc pc signed rt1 rt2 addr st st' ops hChk
                envCtx cfg fs onExit env tr s k
          | W64 =>
              cases signed with
              | true => simp at hChk
              | false =>
                  exact checkLdp64Insn_soundOpt useTpidr lm ctx cc pc rt1 rt2 addr st st' ops hChk
                    envCtx cfg fs onExit env tr s k
      | stp w rt1 rt2 addr =>
          cases w with
          | W32 =>
              exact checkStp32PairInsn_soundOpt useTpidr lm ctx cc pc rt1 rt2 addr st st' ops hChk
                envCtx cfg fs onExit env tr s k
          | W64 =>
              exact checkStp64Insn_soundOpt useTpidr lm ctx cc pc rt1 rt2 addr st st' ops hChk
                envCtx cfg fs onExit env tr s k
      | addSubImm w op rd rn imm12 shift12 =>
          cases w with
          | W32 => simp at hChk
          | W64 =>
              cases op with
              | ADD =>
                  cases rd with
                  | gpr idx =>
                      by_cases h29 : idx = 29#5
                      · subst h29
                        cases rn with
                        | sp =>
                            exact checkArm64FramePtrSetup_soundOpt useTpidr lm ctx cc pc
                              (.addSubImm .W64 .ADD (.gpr 29#5) .sp imm12 shift12) st st' ops hChk
                              envCtx cfg fs onExit env tr s k
                        | _ => simp at hChk
                      · cases rn <;> simp [h29] at hChk
                  | _ => simp at hChk
              | _ => simp at hChk
      | _ => simp at hChk
  | some baseOff =>
      obtain ⟨hAb, hSpAl⟩ := hBase baseOff rfl
      simp only [checkArm64MemExtInsn] at hChk
      cases h1 : checkSpAllocaAddrInsn cc baseOff insn st ops with
      | some st1 =>
          simp only [h1, Option.some.injEq] at hChk
          subst hChk
          exact checkSpAllocaAddrInsn_soundOpt useTpidr lm ctx cc baseOff pc insn st st1 ops h1
            envCtx cfg fs onExit env tr s k hAb
      | none =>
          simp only [h1] at hChk
          cases h2 : checkSpAllocaMemInsn cc baseOff insn st ops with
          | some st2 =>
              simp only [h2, Option.some.injEq] at hChk
              subst hChk
              exact checkSpAllocaMemInsn_soundOpt useTpidr lm ctx cc baseOff pc insn st st2 ops h2
                envCtx cfg fs onExit env tr s k hAb hSpAl
          | none =>
              simp only [h2] at hChk
              cases insn with
              | ldp w signed rt1 rt2 addr =>
                  cases w with
                  | W32 =>
                      exact checkLdp32PairInsn_soundOpt useTpidr lm ctx cc pc signed rt1 rt2 addr st st' ops hChk
                        envCtx cfg fs onExit env tr s k
                  | W64 =>
                      cases signed with
                      | true => simp at hChk
                      | false =>
                          exact checkLdp64Insn_soundOpt useTpidr lm ctx cc pc rt1 rt2 addr st st' ops hChk
                            envCtx cfg fs onExit env tr s k
              | stp w rt1 rt2 addr =>
                  cases w with
                  | W32 =>
                      exact checkStp32PairInsn_soundOpt useTpidr lm ctx cc pc rt1 rt2 addr st st' ops hChk
                        envCtx cfg fs onExit env tr s k
                  | W64 =>
                      exact checkStp64Insn_soundOpt useTpidr lm ctx cc pc rt1 rt2 addr st st' ops hChk
                        envCtx cfg fs onExit env tr s k
              | _ => simp at hChk
public theorem checkArm64MemExtInsn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (pc : BitVec 64)
    (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64MemExtInsn cc localBaseOff? insn st ops = some st') :
    ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      (∀ baseOff, localBaseOff? = some baseOff →
        fs.ab 0 = fs.entrySp + intToBv64 baseOff ∧ fs.entrySp.toNat % 16 = 0) →
      (l1Ctx arm64L0Machine lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          k env') :=
  checkArm64MemExtInsn_soundOpt true lm ctx cc localBaseOff? pc insn st st' ops hChk

/-! ## 3. Callee-Saved `D8..D15` Prologue Spill & Epilogue Reload Soundness -/

public theorem fsRestoreD64_ty (fs : FrameState Arm64Loc) (loc : Arm64Loc)
    (hLocTy : loc.ty = .v128) (hTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty)
    (l : Arm64Loc) :
    ((fsRestoreD64 fs loc).savedPreserved l).ty = l.ty := by
  dsimp only [fsRestoreD64]
  split
  · next hEq => subst hEq; simpa [Val.ty] using hLocTy.symm
  · exact hTy l

public theorem fsRestoreD64_other (fs : FrameState Arm64Loc) (loc l : Arm64Loc) (hNe : l ≠ loc) :
    (fsRestoreD64 fs loc).savedPreserved l = fs.savedPreserved l := by
  simp [fsRestoreD64, hNe]

public theorem fsRestoreD64_vreg_trunc64 (fs : FrameState Arm64Loc) (loc : Arm64Loc) (n : Fin 32) :
    ((fsRestoreD64 fs loc).savedPreserved (.v n)).as128.truncate 64 =
      (fs.savedPreserved (.v n)).as128.truncate 64 := by
  dsimp only [fsRestoreD64]
  split
  · next hEq =>
      subst hEq
      simp only [Val.as128]
      bv_omega
  · rfl

private theorem decArm64Loc_eq_true (a b : Arm64Loc) :
    @decide (a = b) (arm64LocDecEq a b) = true ↔ a = b :=
  @decide_eq_true_iff (a = b) (arm64LocDecEq a b)

private theorem decArm64Loc_eq_false (a b : Arm64Loc) :
    @decide (a = b) (arm64LocDecEq a b) = false ↔ a ≠ b :=
  @decide_eq_false_iff_not (a = b) (arm64LocDecEq a b)

private theorem savedMapHasLoc_false_of_ne_all (pm : PreservedMap Arm64Loc) (loc : Arm64Loc)
    (h : savedMapHasLoc pm loc = false) :
    ∀ p ∈ pm, p.1 ≠ loc := by
  intro p hp hEq
  have hAny : pm.any (fun q => @decide (q.1 = loc) (arm64LocDecEq q.1 loc)) = true := by
    rw [List.any_eq_true]
    exact ⟨p, hp, (decArm64Loc_eq_true p.1 loc).mpr hEq⟩
  simp [savedMapHasLoc, hAny] at h

private theorem savedMapHasLoc_inReg_false (pm : PreservedMap Arm64Loc) (loc : Arm64Loc)
    (h : savedMapHasLoc pm loc = false) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm loc = false := by
  cases hIn : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm loc with
  | false => rfl
  | true =>
      simp only [PreservedMap.hasInReg, List.any_eq_true] at hIn
      rcases hIn with ⟨p, hp, hP⟩
      have hNe := savedMapHasLoc_false_of_ne_all pm loc h p hp
      cases hs : p.2 with
      | inReg =>
          rw [hs] at hP
          exact False.elim (hNe ((decArm64Loc_eq_true p.1 loc).mp hP))
      | spilled _ _ => rw [hs] at hP; cases hP

private theorem preservedMap_removeFirst_hasInReg_le (pm : PreservedMap Arm64Loc) (loc l : Arm64Loc) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq (savedMapRemoveFirst pm loc) l = true →
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true := by
  induction pm with
  | nil => intro h; cases h
  | cons p rest ih =>
      rcases p with ⟨l0, st0⟩
      simp only [savedMapRemoveFirst]
      split
      · intro h
        simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]
        exact Or.inr h
      · intro h
        simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true] at h ⊢
        rcases h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (ih h2)

private theorem preservedMap_removeFirst_inReg
    (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc) (loc : Arm64Loc) (s : _root_.Arm64.State)
    (hLu : @PreservedMap.lookup Arm64Loc arm64LocDecEq pm loc = some .inReg) :
    PreservedMap.interp (arm64L0MachineOpt true) fs pm s ⊢
      (⌜Arm64Loc.readLoc s loc = fs.savedPreserved loc⌝ ∗
        PreservedMap.interp (arm64L0MachineOpt true) fs (savedMapRemoveFirst pm loc) s) := by
  induction pm with
  | nil => simp [PreservedMap.lookup] at hLu
  | cons p rest ih =>
      rcases p with ⟨l0, st0⟩
      simp only [PreservedMap.lookup] at hLu
      by_cases hEq : l0 = loc
      · subst hEq
        simp only [↓reduceIte, Option.some.injEq] at hLu
        subst hLu
        simp only [savedMapRemoveFirst, PreservedMap.interp, PreservedMap.entryRes,
          arm64L0Machine_readLoc, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure]
        exact AtomSep.Entails.rfl
      · simp only [hEq, ↓reduceIte] at hLu
        have hDecF : @decide (l0 = loc) (arm64LocDecEq l0 loc) = false := (decArm64Loc_eq_false l0 loc).mpr hEq
        simp only [savedMapRemoveFirst, hDecF, Bool.false_eq_true, ↓reduceIte,
          PreservedMap.interp, arm64V4Arch_logic_sepConj]
        refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (ih hLu)) ?_
        sep_perm

private theorem preservedMap_insertByOrder_intro
    (order : List Arm64Loc) (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc)
    (loc : Arm64Loc) (st : SavedLocState) (s : _root_.Arm64.State) :
    (PreservedMap.entryRes (arm64L0MachineOpt true) fs loc st s ∗
      PreservedMap.interp (arm64L0MachineOpt true) fs pm s) ⊢
      PreservedMap.interp (arm64L0MachineOpt true) fs (savedMapInsertByOrder order pm loc st) s := by
  induction pm with
  | nil =>
      simp only [savedMapInsertByOrder, PreservedMap.interp, arm64V4Arch_logic_sepConj]
      exact AtomSep.Entails.rfl
  | cons p rest ih =>
      rcases p with ⟨l0, st0⟩
      simp only [savedMapInsertByOrder]
      split
      · simp only [PreservedMap.interp, arm64V4Arch_logic_sepConj]
        exact AtomSep.Entails.rfl
      · simp only [PreservedMap.interp, arm64V4Arch_logic_sepConj]
        refine AtomSep.Entails.trans (Q := PreservedMap.entryRes (arm64L0MachineOpt true) fs l0 st0 s ∗
            (PreservedMap.entryRes (arm64L0MachineOpt true) fs loc st s ∗
              PreservedMap.interp (arm64L0MachineOpt true) fs rest s)) (by sep_perm) ?_
        exact AtomSep.sepConj_mono_right _ ih

private theorem preservedMap_interp_fsRestoreD64
    (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc) (loc : Arm64Loc) (s : _root_.Arm64.State)
    (hNoLoc : savedMapHasLoc pm loc = false) :
    PreservedMap.interp (arm64L0MachineOpt true) (fsRestoreD64 fs loc) pm s =
      PreservedMap.interp (arm64L0MachineOpt true) fs pm s := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l0, st0⟩
      simp only [savedMapHasLoc, List.any_cons, Bool.or_eq_false_iff] at hNoLoc
      have hNe : l0 ≠ loc := (decArm64Loc_eq_false l0 loc).mp hNoLoc.1
      have hRest := ih hNoLoc.2
      dsimp only [PreservedMap.interp]
      rw [hRest]
      congr 1
      cases st0 with
      | inReg =>
          simp only [PreservedMap.entryRes, fsRestoreD64_other fs loc l0 hNe]
      | spilled off w =>
          simp only [PreservedMap.entryRes, fsRestoreD64_other fs loc l0 hNe]
          rfl

private theorem word64OfBytesLE_append_exact (bs1 bs2 : List (BitVec 8)) (h : bs1.length = 8) :
    AsmCore.word64OfBytesLE (bs1 ++ bs2) 0 = AsmCore.word64OfBytesLE bs1 0 ∧
    AsmCore.word64OfBytesLE (bs1 ++ bs2) 8 = AsmCore.word64OfBytesLE bs2 0 := by
  match bs1, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      exact ⟨rfl, rfl⟩

private theorem readLoc_applyRegs_writeVReg128_ite
    (s : _root_.Arm64.State) (vt : VReg) (v : BitVec 128) (l : Arm64Loc) :
    Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeVReg128 vt v) s) l =
      if l = Arm64Loc.ofVReg vt then .v128 v else Arm64Loc.readLoc s l := by
  rw [readLoc_applyRegs_writeVReg128_local]
  by_cases hEq : l = Arm64Loc.ofVReg vt
  · subst hEq
    simp only [↓reduceIte]
    exact Arm64Loc.readLoc_writeLoc_same s (Arm64Loc.ofVReg vt) (.v128 v) (by simp [Arm64Loc.ofVReg, Arm64Loc.ty, Val.ty])
  · simp only [hEq, ↓reduceIte]
    exact Arm64Loc.readLoc_writeLoc_other s (Ne.symm hEq) (.v128 v)

/-- Soundness of single-register `D8..D15` prologue spill (`checkArm64PrologueStrSimdD64Spill`):
    consumes one carved 8-byte stack slot (`wpWritable`) plus 8 bytes of `memCredits` in `.traced`
    mode, steps hardware `STR Dt, [SP, #imm]` / `[SP, #-imm]!`, removes `loc` from `savedMap`,
    updates `spOffset` on `.PreIndex`, and produces `d64SpillRes fs loc eaOff`. -/
public theorem checkArm64PrologueStrSimdD64Spill_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (loc : Arm64Loc) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64PrologueStrSimdD64Spill insn st = some (loc, eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        d64SpillRes fs loc eaOff) := by
  simp only [← arm64L0MachineOpt_true]
  have hForm : ∃ (vt : _root_.Arm64.VReg) (imm : BitVec 64) (addr : AddrMode) (isPre : Bool),
      ((isPre = true ∧ addr = .PreIndex .sp imm) ∨
        (isPre = false ∧ (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm))) ∧
      insn = .strSimd .D64 vt addr ∧
      loc = Arm64Loc.ofVReg vt ∧
      eaOff = st.spOffset + imm.toInt ∧
      (isPre = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
      @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc = some .inReg ∧
      st' = { st with
        locMap := if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap
        savedMap := savedMapRemoveFirst st.savedMap loc
        spOffset := if isPre then eaOff else st.spOffset } := by
    cases insn with
    | strSimd sz vt addr =>
        cases sz with
        | D64 =>
            dsimp only [checkArm64PrologueStrSimdD64Spill] at hChk
            cases hD : arm64IsD8To15 vt
            · simp [hD] at hChk
            · simp only [hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
              have hInner : ∀ (e0 ns : Int) (ip : Bool),
                  (if (ip && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                      !(@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt) == some .inReg) then
                    none
                  else
                    some (Arm64Loc.ofVReg vt, e0, { st with
                      locMap := if ip then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap
                      savedMap := savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt)
                      spOffset := ns })) = some (loc, eaOff, st') →
                  loc = Arm64Loc.ofVReg vt ∧ eaOff = e0 ∧
                  (ip = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                  @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap loc = some .inReg ∧
                  st' = { st with
                    locMap := if ip then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap
                    savedMap := savedMapRemoveFirst st.savedMap loc
                    spOffset := ns } := by
                intro e0 ns ip hI
                split at hI
                · cases hI
                · rename_i hCond
                  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or,
                    Bool.not_eq_false] at hCond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hI
                  rcases hI with ⟨rfl, rfl, rfl⟩
                  refine ⟨rfl, rfl, ?_, optSavedLocState_beq_inReg hCond.2, rfl⟩
                  intro hip
                  cases hSp : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp
                  · rfl
                  · exact False.elim (hCond.1 ⟨hip, hSp⟩)
              cases addr with
              | PreIndex base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ true hChk with ⟨hL, hE, hSp, hLu, hS⟩
                      exact ⟨vt, imm, .PreIndex .sp imm, true, Or.inl ⟨rfl, rfl⟩, rfl, hL, hE, hSp, hLu, by simpa [hE] using hS⟩
                  | _ => simp at hChk
              | Offset base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ false hChk with ⟨hL, hE, hSp, hLu, hS⟩
                      exact ⟨vt, imm, .Offset .sp imm, false, Or.inr ⟨rfl, Or.inl rfl⟩, rfl, hL, hE, hSp, hLu, hS⟩
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ false hChk with ⟨hL, hE, hSp, hLu, hS⟩
                      exact ⟨vt, imm, .UnscaledOffset .sp imm, false, Or.inr ⟨rfl, Or.inr rfl⟩, rfl, hL, hE, hSp, hLu, hS⟩
                  | _ => simp at hChk
              | _ => simp at hChk
        | _ => simp [checkArm64PrologueStrSimdD64Spill] at hChk
    | _ => simp [checkArm64PrologueStrSimdD64Spill] at hChk
  rcases hForm with ⟨vt, imm, addr, isPre, hAddr, rfl, rfl, rfl, hNotSpIn, hLuIn, rfl⟩
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase]
  ipm enter as [[_hCtx, hDit], hMode, hDec, hCred, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWr]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  let newSpOff : Int := if isPre then st.spOffset + imm.toInt else st.spOffset
  let fs1 : FrameState Arm64Loc := { fs with spOffset := newSpOff }
  ipm have [pure hVEq, hPresRem] consuming hPres by
    preservedMap_removeFirst_inReg fs0 st.savedMap (Arm64Loc.ofVReg vt) s hLuIn
  have hEa : s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
    rw [hSp, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
  have hSpAligned : AtomSep.checkMemSPAligned (.strSimd .D64 vt addr) (AtomSep.MachineRegs.ofState s) = true := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
        AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
  have hBit : BitVec.ofNat 5 vt.toNat = vt := by apply BitVec.eq_of_toNat_eq; simp
  have hVVal : (AtomSep.MachineRegs.ofState s).readVReg128 vt = (fs.savedPreserved (Arm64Loc.ofVReg vt)).as128 := by
    have h1 : Val.v128 (s.vregs.read vt) = fs.savedPreserved (Arm64Loc.ofVReg vt) := by
      simpa [Arm64Loc.ofVReg, Arm64Loc.readLoc, hBit, fs0] using hVEq
    rw [← h1]
    simp [AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readVReg128]
  let newBs : List (BitVec 8) := AsmCore.leBytes64 ((fs.savedPreserved (Arm64Loc.ofVReg vt)).as128.truncate 64)
  have hLenNew : newBs.length = 8 := rfl
  let rb' : AtomSep.MachineRegs :=
    if isPre then (AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)
    else AtomSep.MachineRegs.ofState s
  have hEval : AtomSep.evalMemWrite? pc (.strSimd .D64 vt addr) (AtomSep.MachineRegs.ofState s) =
      some (fs.entrySp + intToBv64 (st.spOffset + imm.toInt), newBs, pc + 4#64, rb') := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simp [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
        AtomSep.encodeSimdSizedPure, AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64,
        AtomSep.MachineRegs.readVReg128,
        show s.vregs.read vt = (fs.savedPreserved (Arm64Loc.ofVReg vt)).as128 from by simpa [AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readVReg128] using hVVal,
        hEa, newBs, rb']
  have hEff : AtomSep.Effects.evalMemWriteEff? (.strSimd .D64 vt addr) (AtomSep.MachineRegs.ofState s) =
      some [.memWrite (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) 8] := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simp [AtomSep.Effects.evalMemWriteEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEa]
  have hStep := arm64_step_mem_write_wp_opt true lm (onExit := onExit) (pc := pc)
    (nextPc := pc + 4#64) (ea := fs.entrySp + intToBv64 (st.spOffset + imm.toInt))
    (insn := .strSimd .D64 vt addr) (s := s) (rb' := rb')
    (newBs := newBs) (tr := tr) hSpAligned hEval hEff rfl
  simp only [hLenNew] at hStep
  let s' := arm64ApplyRegs rb' s
  let tr' := tr ++ (.pc pc :: [.memWrite (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) 8])
  have hReadNonSp : ∀ l, l ≠ .sp → Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
    intro l hNe
    cases isPre with
    | false => exact readLoc_arm64ApplyRegs_ofState s l
    | true => simp only [s', rb', ↓reduceIte]; rw [readLoc_applyRegs_writeSp]; simp [hNe]
  have hSp' : s'.sp = fs.entrySp + intToBv64 newSpOff := by
    cases isPre with
    | false => exact hSp
    | true =>
        have h1 := readLoc_applyRegs_writeSp s (s.sp + imm) .sp
        simp only [↓reduceIte, Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1
        exact h1.trans hEa
  have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap) env s' := by
    cases isPre with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro l v hL
        simp only [s', rb', Bool.false_eq_true, ↓reduceIte]
        rw [readLoc_arm64ApplyRegs_ofState]; exact hMatch l v hL
    | true =>
        simp only [↓reduceIte]
        intro l v hL
        by_cases hEq : l = .sp
        · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hL; cases hL
        · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hL
          rw [hReadNonSp l hEq]; exact hMatch l v hL
  have hPresEq : PreservedMap.interp (arm64L0MachineOpt true) fs1 (savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt)) s' =
      PreservedMap.interp (arm64L0MachineOpt true) fs0 (savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt)) s := by
    refine Eq.trans (preservedMap_interp_spOffset_irrel fs newSpOff _ s')
      (Eq.trans ?_ (preservedMap_interp_spOffset_irrel fs st.spOffset _ s).symm)
    apply preservedMap_interp_ext_state
    intro l hIn
    cases isPre with
    | false => exact readLoc_arm64ApplyRegs_ofState s l
    | true =>
        have hInOrig := preservedMap_removeFirst_hasInReg_le st.savedMap (Arm64Loc.ofVReg vt) l hIn
        have hNe : l ≠ .sp := by intro hEq; subst hEq; rw [hNotSpIn rfl] at hInOrig; cases hInOrig
        exact hReadNonSp l hNe
  have hRetEq : retAddrRes (arm64L0MachineOpt true) cc fs1 st.retState s' =
      retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s := by
    refine Eq.trans (retAddrRes_spOffset_irrel cc fs newSpOff st.retState s')
      (Eq.trans ?_ (retAddrRes_spOffset_irrel cc fs st.spOffset st.retState s).symm)
    exact retAddrRes_ext_state cc fs st.retState s s' (fun _ _ => hReadNonSp .x30 (by intro h; cases h))
  have hPost :
      ((arm64StateOwnOpt true s' ∗ (arm64L0MachineOpt true).leakRes lm tr' ∗
        AtomSep.ptsTo (fs.entrySp + intToBv64 (st.spOffset + imm.toInt)) .full newBs) ∗
        (PreservedMap.interp (arm64L0MachineOpt true) fs0 (savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt)) s ∗
         retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s)) ⊢
      (∃ₛ s1 : _root_.Arm64.State, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt true) lm cfg cc fs1
          (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap)
          (savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt)) st.retState env tr1 s1 ∗
        d64SpillRes fs (Arm64Loc.ofVReg vt) (st.spOffset + imm.toInt)) := by
    ipm enter as [[hSt', hLeak', hPts], [hPres0, hRet0]]
    ipm goal exists s'
    ipm goal exists tr'
    dsimp only [L1StepRel, FrameState.currentSp, d64SpillRes]
    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPresEq, hRetEq]
    ipm frame!
  have hMain := arm64_wpAtEffAt_conseq_frame
    (R := PreservedMap.interp (arm64L0MachineOpt true) fs0 (savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt)) s ∗
      retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s)
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by hMain
  cases lm <;> (dsimp only [fs0, fs1, newSpOff]; ipm frame!)

/-- Soundness of pair `D8..D15` prologue spill (`checkArm64PrologueStpSimdD64Spill`):
    consumes two carved 8-byte stack slots (`wpWritable` at `eaOff` and `eaOff + 8`) plus 16 bytes
    of `memCredits` in `.traced` mode, steps hardware `STP Dt1, Dt2, [SP, #imm]` / `[SP, #-imm]!`,
    removes both locations from `savedMap`, updates `spOffset` on `.PreIndex`, and produces
    `d64SpillRes fs l1 eaOff ∗ d64SpillRes fs l2 (eaOff + 8)`. -/
public theorem checkArm64PrologueStpSimdD64Spill_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (l1 l2 : Arm64Loc) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64PrologueStpSimdD64Spill insn st = some (l1, l2, eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        d64SpillRes fs l1 eaOff ∗ d64SpillRes fs l2 (eaOff + 8)) := by
  simp only [← arm64L0MachineOpt_true]
  have hForm : ∃ (vt1 vt2 : _root_.Arm64.VReg) (imm : BitVec 64) (addr : AddrMode) (isPre : Bool),
      ((isPre = true ∧ addr = .PreIndex .sp imm) ∨
        (isPre = false ∧ (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm))) ∧
      insn = .stpSimd .D64 vt1 vt2 addr ∧
      l1 = Arm64Loc.ofVReg vt1 ∧ l2 = Arm64Loc.ofVReg vt2 ∧
      eaOff = st.spOffset + imm.toInt ∧
      (isPre = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
      @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 = some .inReg ∧
      @PreservedMap.lookup Arm64Loc arm64LocDecEq (savedMapRemoveFirst st.savedMap l1) l2 = some .inReg ∧
      st' = { st with
        locMap := if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap
        savedMap := savedMapRemoveFirst (savedMapRemoveFirst st.savedMap l1) l2
        spOffset := if isPre then eaOff else st.spOffset } := by
    cases insn with
    | stpSimd sz vt1 vt2 addr =>
        cases sz with
        | D64 =>
            dsimp only [checkArm64PrologueStpSimdD64Spill] at hChk
            cases hBad : (decide (vt1 = vt2) || !arm64IsD8To15 vt1 || !arm64IsD8To15 vt2)
            · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hChk
              have hInner : ∀ (e0 ns : Int) (ip : Bool),
                  (if (ip && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                      !(@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt1) == some .inReg) then
                    none
                  else
                    let pm1 := savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt1)
                    if !(@PreservedMap.lookup Arm64Loc arm64LocDecEq pm1 (Arm64Loc.ofVReg vt2) == some .inReg) then none
                    else
                      some (Arm64Loc.ofVReg vt1, Arm64Loc.ofVReg vt2, e0, { st with
                        locMap := if ip then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap
                        savedMap := savedMapRemoveFirst pm1 (Arm64Loc.ofVReg vt2)
                        spOffset := ns })) = some (l1, l2, eaOff, st') →
                  l1 = Arm64Loc.ofVReg vt1 ∧ l2 = Arm64Loc.ofVReg vt2 ∧ eaOff = e0 ∧
                  (ip = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                  @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 = some .inReg ∧
                  @PreservedMap.lookup Arm64Loc arm64LocDecEq (savedMapRemoveFirst st.savedMap l1) l2 = some .inReg ∧
                  st' = { st with
                    locMap := if ip then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap
                    savedMap := savedMapRemoveFirst (savedMapRemoveFirst st.savedMap l1) l2
                    spOffset := ns } := by
                intro e0 ns ip hI
                split at hI
                · cases hI
                · rename_i hCond1
                  dsimp only at hI
                  split at hI
                  · cases hI
                  · rename_i hCond2
                    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or,
                      Bool.not_eq_false] at hCond1 hCond2
                    simp only [Option.some.injEq, Prod.mk.injEq] at hI
                    rcases hI with ⟨rfl, rfl, rfl, rfl⟩
                    refine ⟨rfl, rfl, rfl, ?_, optSavedLocState_beq_inReg hCond1.2,
                      optSavedLocState_beq_inReg hCond2, rfl⟩
                    intro hip
                    cases hSp : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp
                    · rfl
                    · exact False.elim (hCond1.1 ⟨hip, hSp⟩)
              cases addr with
              | PreIndex base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ true hChk with ⟨hL1, hL2, hE, hSp, hLu1, hLu2, hS⟩
                      exact ⟨vt1, vt2, imm, .PreIndex .sp imm, true, Or.inl ⟨rfl, rfl⟩,
                        rfl, hL1, hL2, hE, hSp, hLu1, hLu2, by simpa [hE] using hS⟩
                  | _ => simp at hChk
              | Offset base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ false hChk with ⟨hL1, hL2, hE, hSp, hLu1, hLu2, hS⟩
                      exact ⟨vt1, vt2, imm, .Offset .sp imm, false, Or.inr ⟨rfl, Or.inl rfl⟩,
                        rfl, hL1, hL2, hE, hSp, hLu1, hLu2, hS⟩
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ false hChk with ⟨hL1, hL2, hE, hSp, hLu1, hLu2, hS⟩
                      exact ⟨vt1, vt2, imm, .UnscaledOffset .sp imm, false, Or.inr ⟨rfl, Or.inr rfl⟩,
                        rfl, hL1, hL2, hE, hSp, hLu1, hLu2, hS⟩
                  | _ => simp at hChk
              | _ => simp at hChk
            · simp [hBad] at hChk
        | _ => simp [checkArm64PrologueStpSimdD64Spill] at hChk
    | _ => simp [checkArm64PrologueStpSimdD64Spill] at hChk
  rcases hForm with ⟨vt1, vt2, imm, addr, isPre, hAddr, rfl, rfl, rfl, rfl, hNotSpIn, hLu1, hLu2, rfl⟩
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase]
  ipm enter as [[_hCtx, hDit], hMode, hDec, hCred, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWr1, hWr2]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  let newSpOff : Int := if isPre then st.spOffset + imm.toInt else st.spOffset
  let fs1 : FrameState Arm64Loc := { fs with spOffset := newSpOff }
  let pm1 := savedMapRemoveFirst st.savedMap (Arm64Loc.ofVReg vt1)
  let pm2 := savedMapRemoveFirst pm1 (Arm64Loc.ofVReg vt2)
  ipm have [pure hV1Eq, hPres1] consuming hPres by
    preservedMap_removeFirst_inReg fs0 st.savedMap (Arm64Loc.ofVReg vt1) s hLu1
  ipm have [pure hV2Eq, hPres2] consuming hPres1 by
    preservedMap_removeFirst_inReg fs0 pm1 (Arm64Loc.ofVReg vt2) s hLu2
  let ea := fs.entrySp + intToBv64 (st.spOffset + imm.toInt)
  have hEa : s.sp + imm = ea := by
    dsimp only [ea]
    rw [hSp, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
  have hEa8 : fs.entrySp + intToBv64 (st.spOffset + imm.toInt + 8) = ea + 8#64 := by
    dsimp only [ea]; rw [intToBv64_add, ← BitVec.add_assoc]; rfl
  have hSpAligned : AtomSep.checkMemSPAligned (.stpSimd .D64 vt1 vt2 addr) (AtomSep.MachineRegs.ofState s) = true := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
        AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
  have hBit1 : BitVec.ofNat 5 vt1.toNat = vt1 := by apply BitVec.eq_of_toNat_eq; simp
  have hBit2 : BitVec.ofNat 5 vt2.toNat = vt2 := by apply BitVec.eq_of_toNat_eq; simp
  have hV1Val : s.vregs.read vt1 = (fs.savedPreserved (Arm64Loc.ofVReg vt1)).as128 := by
    have h1 : Val.v128 (s.vregs.read vt1) = fs.savedPreserved (Arm64Loc.ofVReg vt1) := by
      simpa [Arm64Loc.ofVReg, Arm64Loc.readLoc, hBit1, fs0] using hV1Eq
    rw [← h1]
  have hV2Val : s.vregs.read vt2 = (fs.savedPreserved (Arm64Loc.ofVReg vt2)).as128 := by
    have h1 : Val.v128 (s.vregs.read vt2) = fs.savedPreserved (Arm64Loc.ofVReg vt2) := by
      simpa [Arm64Loc.ofVReg, Arm64Loc.readLoc, hBit2, fs0] using hV2Eq
    rw [← h1]
  let newBs1 : List (BitVec 8) := AsmCore.leBytes64 ((fs.savedPreserved (Arm64Loc.ofVReg vt1)).as128.truncate 64)
  let newBs2 : List (BitVec 8) := AsmCore.leBytes64 ((fs.savedPreserved (Arm64Loc.ofVReg vt2)).as128.truncate 64)
  have hLen1 : newBs1.length = 8 := rfl
  have hLen2 : newBs2.length = 8 := rfl
  have hLen16 : (newBs1 ++ newBs2).length = 16 := rfl
  let rb' : AtomSep.MachineRegs :=
    if isPre then (AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)
    else AtomSep.MachineRegs.ofState s
  have hEval : AtomSep.evalMemWrite? pc (.stpSimd .D64 vt1 vt2 addr) (AtomSep.MachineRegs.ofState s) =
      some (ea, newBs1 ++ newBs2, pc + 4#64, rb') := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simp [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
        AtomSep.encodeSimdSizedPure, AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64,
        AtomSep.MachineRegs.readVReg128,
        hV1Val, hV2Val, hEa, newBs1, newBs2, rb']
  have hEff : AtomSep.Effects.evalMemWriteEff? (.stpSimd .D64 vt1 vt2 addr) (AtomSep.MachineRegs.ofState s) =
      some [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simp [AtomSep.Effects.evalMemWriteEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEa]
  have hStep := arm64_step_mem_write_wp_opt true lm (onExit := onExit) (pc := pc)
    (nextPc := pc + 4#64) (ea := ea) (insn := .stpSimd .D64 vt1 vt2 addr) (s := s) (rb' := rb')
    (newBs := newBs1 ++ newBs2) (tr := tr) (effs := [.memWrite ea 8, .memWrite (ea + 8#64) 8])
    hSpAligned hEval hEff rfl
  rw [hLen16] at hStep
  let s' := arm64ApplyRegs rb' s
  let tr' := tr ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]
  have hReadNonSp : ∀ l, l ≠ .sp → Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
    intro l hNe
    cases isPre with
    | false => exact readLoc_arm64ApplyRegs_ofState s l
    | true => simp only [s', rb', ↓reduceIte]; rw [readLoc_applyRegs_writeSp]; simp [hNe]
  have hSp' : s'.sp = fs.entrySp + intToBv64 newSpOff := by
    cases isPre with
    | false => exact hSp
    | true =>
        have h1 := readLoc_applyRegs_writeSp s (s.sp + imm) .sp
        simp only [↓reduceIte, Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1
        exact h1.trans hEa
  have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap) env s' := by
    cases isPre with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro l v hL
        simp only [s', rb', Bool.false_eq_true, ↓reduceIte]
        rw [readLoc_arm64ApplyRegs_ofState]; exact hMatch l v hL
    | true =>
        simp only [↓reduceIte]
        intro l v hL
        by_cases hEq : l = .sp
        · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hL; cases hL
        · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hL
          rw [hReadNonSp l hEq]; exact hMatch l v hL
  have hPresEq : PreservedMap.interp (arm64L0MachineOpt true) fs1 pm2 s' =
      PreservedMap.interp (arm64L0MachineOpt true) fs0 pm2 s := by
    refine Eq.trans (preservedMap_interp_spOffset_irrel fs newSpOff pm2 s')
      (Eq.trans ?_ (preservedMap_interp_spOffset_irrel fs st.spOffset pm2 s).symm)
    apply preservedMap_interp_ext_state
    intro l hIn
    cases isPre with
    | false => exact readLoc_arm64ApplyRegs_ofState s l
    | true =>
        have hIn1 := preservedMap_removeFirst_hasInReg_le pm1 (Arm64Loc.ofVReg vt2) l hIn
        have hIn0 := preservedMap_removeFirst_hasInReg_le st.savedMap (Arm64Loc.ofVReg vt1) l hIn1
        have hNe : l ≠ .sp := by intro hEq; subst hEq; rw [hNotSpIn rfl] at hIn0; cases hIn0
        exact hReadNonSp l hNe
  have hRetEq : retAddrRes (arm64L0MachineOpt true) cc fs1 st.retState s' =
      retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s := by
    refine Eq.trans (retAddrRes_spOffset_irrel cc fs newSpOff st.retState s')
      (Eq.trans ?_ (retAddrRes_spOffset_irrel cc fs st.spOffset st.retState s).symm)
    exact retAddrRes_ext_state cc fs st.retState s s' (fun _ _ => hReadNonSp .x30 (by intro h; cases h))
  have hWr2Eq : wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (st.spOffset + imm.toInt + 8)) 8 =
      wpWritable arm64V4Arch.logic (ea + 8#64) 8 := by rw [hEa8]
  ipm have hWr2' consuming hWr2 by AtomSep.Entails.of_eq hWr2Eq
  ipm have hWrBupd consuming [hWr1, hWr2'] by wpWritable_pair_to_combined_local ea 8 8 (by decide)
  have hPost :
      ((arm64StateOwnOpt true s' ∗ (arm64L0MachineOpt true).leakRes lm tr' ∗
        AtomSep.ptsTo ea .full (newBs1 ++ newBs2)) ∗
        (PreservedMap.interp (arm64L0MachineOpt true) fs0 pm2 s ∗
         retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s)) ⊢
      (∃ₛ s1 : _root_.Arm64.State, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt true) lm cfg cc fs1
          (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap)
          pm2 st.retState env tr1 s1 ∗
        d64SpillRes fs (Arm64Loc.ofVReg vt1) (st.spOffset + imm.toInt) ∗
        d64SpillRes fs (Arm64Loc.ofVReg vt2) (st.spOffset + imm.toInt + 8)) := by
    ipm enter as [[hSt', hLeak', hPtsBoth], [hPres0, hRet0]]
    have hSplit : AtomSep.ptsTo ea .full (newBs1 ++ newBs2) ⊢
        (AtomSep.ptsTo ea .full newBs1 ∗ AtomSep.ptsTo (ea + 8#64) .full newBs2) := by
      have hA := AtomSep.ptsTo_append (addr := ea) (dq := .full) (bs1 := newBs1) (bs2 := newBs2) (by omega)
      rw [hLen1] at hA
      exact AtomSep.Entails.of_eq hA
    ipm have [hP1, hP2] consuming hPtsBoth by hSplit
    ipm goal exists s'
    ipm goal exists tr'
    dsimp only [L1StepRel, FrameState.currentSp, d64SpillRes]
    rw [hEa8, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPresEq, hRetEq]
    ipm frame!
  have hMain := arm64_wpAtEffAt_conseq_frame
    (R := PreservedMap.interp (arm64L0MachineOpt true) fs0 pm2 s ∗
      retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s)
    AtomSep.Entails.rfl hStep hPost
  have hBupdStep :
      ((|==> wpWritable arm64V4Arch.logic ea 16) ∗
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt true).ditCtx lm ∗
         arm64DecodedAt pc (.stpSimd .D64 vt1 vt2 addr) ∗
         (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
         arm64StateOwnOpt true s ∗ (arm64L0MachineOpt true).leakRes lm tr ∗
         PreservedMap.interp (arm64L0MachineOpt true) fs0 pm2 s ∗
         retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s)) ⊢
      (arm64L0MachineOpt true).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s1 : _root_.Arm64.State, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt true) lm cfg cc fs1
            (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .sp else st.locMap)
            pm2 st.retState env tr1 s1 ∗
          d64SpillRes fs (Arm64Loc.ofVReg vt1) (st.spOffset + imm.toInt) ∗
          d64SpillRes fs (Arm64Loc.ofVReg vt2) (st.spOffset + imm.toInt + 8)) := by
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _)
      (arm64_wpAtEffAt_bupd_elim_local ?_)
    refine AtomSep.Entails.trans ?_ hMain
    cases lm <;> (dsimp only; sep_perm)
  ipm goal apply by hBupdStep
  cases lm <;> (dsimp only [fs0, fs1, newSpOff, pm1, pm2]; ipm frame!)

/-- Soundness of single-register `D8..D15` epilogue reload (`checkArm64EpilogueLdrSimdD64Reload`):
    consumes `d64SpillRes fs loc eaOff`, steps hardware `LDR Dt, [SP, #imm]` / `[SP], #imm`,
    updates `fs` via `fsRestoreD64 fs loc` (preserving low-64-bit `FsCompat`), re-inserts
    `(loc, .inReg)` into `savedMap`, kills `loc` (and `.sp` on `.PostIndex`) in `locMap`, updates
    `spOffset` on `.PostIndex`, and returns ownership of the released 8-byte stack slot. -/
public theorem checkArm64EpilogueLdrSimdD64Reload_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (loc : Arm64Loc) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64EpilogueLdrSimdD64Reload cc insn st = some (loc, eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      d64SpillRes fs loc eaOff) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = 8⌝ ∗
          L1StepRel arm64L0Machine lm cfg cc { fsRestoreD64 fs loc with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full bs) := by
  simp only [← arm64L0MachineOpt_true]
  have hForm : ∃ (vt : _root_.Arm64.VReg) (imm : BitVec 64) (addr : AddrMode) (isPost : Bool),
      ((isPost = true ∧ addr = .PostIndex .sp imm) ∨
        (isPost = false ∧ (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm))) ∧
      insn = .ldrSimd .D64 vt addr ∧
      loc = Arm64Loc.ofVReg vt ∧
      eaOff = (if isPost then st.spOffset else st.spOffset + imm.toInt) ∧
      savedMapHasLoc st.savedMap loc = false ∧
      (isPost = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [loc] = true ∧
      st' = { st with
        locMap :=
          let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap loc
          if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
        savedMap := savedMapInsertByOrder cc.preservedLocs st.savedMap loc .inReg
        spOffset := if isPost then st.spOffset + imm.toInt else st.spOffset } := by
    cases insn with
    | ldrSimd sz vt addr =>
        cases sz with
        | D64 =>
            dsimp only [checkArm64EpilogueLdrSimdD64Reload] at hChk
            cases hD : arm64IsD8To15 vt
            · simp [hD] at hChk
            · simp only [hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
              have hInner : ∀ (e0 ns : Int) (ip : Bool),
                  (if savedMapHasLoc st.savedMap (Arm64Loc.ofVReg vt) ||
                      (ip && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                      !@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt] then
                    none
                  else
                    let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap (Arm64Loc.ofVReg vt)
                    some (Arm64Loc.ofVReg vt, e0, { st with
                      locMap := if ip then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
                      savedMap := savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt) .inReg
                      spOffset := ns })) = some (loc, eaOff, st') →
                  loc = Arm64Loc.ofVReg vt ∧ eaOff = e0 ∧
                  savedMapHasLoc st.savedMap loc = false ∧
                  (ip = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                  @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [loc] = true ∧
                  st' = { st with
                    locMap :=
                      let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap loc
                      if ip then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
                    savedMap := savedMapInsertByOrder cc.preservedLocs st.savedMap loc .inReg
                    spOffset := ns } := by
                intro e0 ns ip hI
                split at hI
                · cases hI
                · rename_i hCond
                  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or,
                    Bool.not_eq_false] at hCond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hI
                  rcases hI with ⟨rfl, rfl, rfl⟩
                  refine ⟨rfl, rfl, Bool.eq_false_iff.mpr hCond.1.1, ?_, hCond.2, rfl⟩
                  intro hip
                  cases hSp : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp
                  · rfl
                  · exact False.elim (hCond.1.2 ⟨hip, hSp⟩)
              cases addr with
              | PostIndex base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ true hChk with ⟨hL, hE, hNo, hSp, hRetD, hS⟩
                      exact ⟨vt, imm, .PostIndex .sp imm, true, Or.inl ⟨rfl, rfl⟩, rfl, hL, hE, hNo, hSp, hRetD, hS⟩
                  | _ => simp at hChk
              | Offset base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ false hChk with ⟨hL, hE, hNo, hSp, hRetD, hS⟩
                      exact ⟨vt, imm, .Offset .sp imm, false, Or.inr ⟨rfl, Or.inl rfl⟩, rfl, hL, hE, hNo, hSp, hRetD, hS⟩
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ false hChk with ⟨hL, hE, hNo, hSp, hRetD, hS⟩
                      exact ⟨vt, imm, .UnscaledOffset .sp imm, false, Or.inr ⟨rfl, Or.inr rfl⟩, rfl, hL, hE, hNo, hSp, hRetD, hS⟩
                  | _ => simp at hChk
              | _ => simp at hChk
        | _ => simp [checkArm64EpilogueLdrSimdD64Reload] at hChk
    | _ => simp [checkArm64EpilogueLdrSimdD64Reload] at hChk
  rcases hForm with ⟨vt, imm, addr, isPost, hAddr, rfl, rfl, rfl, hNoLoc, hNotSpIn, _hRetD, rfl⟩
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, d64SpillRes, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase]
  ipm enter as [[_hCtx, hDit], hMode, hDec, hCred, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hPts]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  let eaOffVal : Int := if isPost then st.spOffset else st.spOffset + imm.toInt
  let newSpOff : Int := if isPost then st.spOffset + imm.toInt else st.spOffset
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  let fsR : FrameState Arm64Loc := { fsRestoreD64 fs (Arm64Loc.ofVReg vt) with spOffset := newSpOff }
  have hEaAdd : s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
    rw [hSp, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
  have hSpAligned : AtomSep.checkMemSPAligned (.ldrSimd .D64 vt addr) (AtomSep.MachineRegs.ofState s) = true := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
        AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
  have hHad : AtomSep.evalMemReadAddr? pc (.ldrSimd .D64 vt addr) (AtomSep.MachineRegs.ofState s) =
      some (fs.entrySp + intToBv64 eaOffVal, 8) := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSp, eaOffVal]
    · simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEaAdd, eaOffVal]
    · simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEaAdd, eaOffVal]
  have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldrSimd .D64 vt addr) (AtomSep.MachineRegs.ofState s) =
      some [.memRead (fs.entrySp + intToBv64 eaOffVal) 8] := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSp, eaOffVal]
    · simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEaAdd, eaOffVal]
    · simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEaAdd, eaOffVal]
  let val64 : BitVec 64 := (fs.savedPreserved (Arm64Loc.ofVReg vt)).as128.truncate 64
  let val128 : BitVec 128 := val64.zeroExtend 128
  let bs : List (BitVec 8) := AsmCore.leBytes64 val64
  have hLenBs : bs.length = 8 := rfl
  let rb0 : AtomSep.MachineRegs :=
    if isPost then (AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)
    else AtomSep.MachineRegs.ofState s
  let rb' : AtomSep.MachineRegs := rb0.writeVReg128 vt val128
  let s' := arm64ApplyRegs rb' s
  let tr' := tr ++ (.pc pc :: [.memRead (fs.entrySp + intToBv64 eaOffVal) 8])
  have hDecBs : AtomSep.decodeSimdSizedPure .D64 bs 0 = val128 := by
    simp [AtomSep.decodeSimdSizedPure, bs, val128]
  have hFin : AtomSep.evalMemReadFinish? pc (.ldrSimd .D64 vt addr) (AtomSep.MachineRegs.ofState s) bs =
      some (pc + 4#64, rb') := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · change some (pc + 4#64,
          ((AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)).writeVReg128 vt
            (AtomSep.decodeSimdSizedPure .D64 bs 0)) = some (pc + 4#64, rb')
      rw [hDecBs]; rfl
    · change some (pc + 4#64,
          (AtomSep.MachineRegs.ofState s).writeVReg128 vt
            (AtomSep.decodeSimdSizedPure .D64 bs 0)) = some (pc + 4#64, rb')
      rw [hDecBs]; rfl
    · change some (pc + 4#64,
          (AtomSep.MachineRegs.ofState s).writeVReg128 vt
            (AtomSep.decodeSimdSizedPure .D64 bs 0)) = some (pc + 4#64, rb')
      rw [hDecBs]; rfl
  have hStep := arm64_step_mem_read_wp_opt true lm (onExit := onExit) (pc := pc)
    (nextPc := pc + 4#64) (ea := fs.entrySp + intToBv64 eaOffVal)
    (insn := .ldrSimd .D64 vt addr) (s := s) (rb' := rb') (dq := .full)
    (width := 8) (bs := bs) (tr := tr) hSpAligned hHad hLenBs hFin hEff rfl rfl
  have hRead : ∀ l', Arm64Loc.readLoc s' l' =
      if l' = Arm64Loc.ofVReg vt then .v128 val128
      else if isPost && decide (l' = .sp) then .int .w64 (s.sp + imm)
      else Arm64Loc.readLoc s l' := by
    intro l'
    have hEqApply : s' = arm64ApplyRegs ((AtomSep.MachineRegs.ofState (arm64ApplyRegs rb0 s)).writeVReg128 vt val128)
        (arm64ApplyRegs rb0 s) := by
      simp [s', rb', arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
    rw [hEqApply, readLoc_applyRegs_writeVReg128_ite]
    by_cases hV : l' = Arm64Loc.ofVReg vt
    · simp [hV]
    · simp only [hV, ↓reduceIte]
      cases isPost with
      | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, rb0]
          exact readLoc_arm64ApplyRegs_ofState s l'
      | true =>
          simp only [Bool.true_and, decide_eq_true_eq, rb0, ↓reduceIte]
          exact readLoc_applyRegs_writeSp s (s.sp + imm) l'
  have hSp' : s'.sp = fs.entrySp + intToBv64 newSpOff := by
    have h1 := hRead .sp
    have hNe : (Arm64Loc.sp = Arm64Loc.ofVReg vt) = false := by simp [Arm64Loc.ofVReg]
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, Arm64Loc.readLoc] at h1
    cases isPost with
    | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, heq_eq_eq, true_and] at h1
        exact h1.trans hSp
    | true =>
        simp only [Bool.true_and, decide_true, ↓reduceIte, Val.int.injEq, heq_eq_eq, true_and] at h1
        exact h1.trans hEaAdd
  let lmOut : LocMap Arm64Loc :=
    let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap (Arm64Loc.ofVReg vt)
    if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
  have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmOut env s' := by
    intro l' v hLu
    cases isPost with
    | false =>
        simp only [lmOut, Bool.false_eq_true, ↓reduceIte] at hLu
        by_cases hEq : l' = Arm64Loc.ofVReg vt
        · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
        · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hLu
          rw [hRead l']; simp [hEq]; exact hMatch l' v hLu
    | true =>
        simp only [lmOut, ↓reduceIte] at hLu
        by_cases hSpEq : l' = .sp
        · subst hSpEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
        · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hSpEq] at hLu
          by_cases hEq : l' = Arm64Loc.ofVReg vt
          · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
          · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hLu
            rw [hRead l']; simp [hEq, hSpEq]; exact hMatch l' v hLu
  have hNotIn : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt) = false :=
    savedMapHasLoc_inReg_false st.savedMap (Arm64Loc.ofVReg vt) hNoLoc
  have hPresEq : PreservedMap.interp (arm64L0MachineOpt true) fsR st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt true) fs0 st.savedMap s := by
    refine Eq.trans (preservedMap_interp_spOffset_irrel (fsRestoreD64 fs (Arm64Loc.ofVReg vt)) newSpOff st.savedMap s')
      (Eq.trans (preservedMap_interp_fsRestoreD64 fs st.savedMap (Arm64Loc.ofVReg vt) s' hNoLoc)
        (Eq.trans ?_ (preservedMap_interp_spOffset_irrel fs st.spOffset st.savedMap s).symm))
    apply preservedMap_interp_ext_state
    intro l' hIn
    have hNe : l' ≠ Arm64Loc.ofVReg vt := by intro hEq; subst hEq; rw [hIn] at hNotIn; cases hNotIn
    rw [hRead l']; simp only [hNe, ↓reduceIte]
    cases isPost with
    | false => simp
    | true =>
        have hNeSp : l' ≠ .sp := by intro hEq; subst hEq; rw [hNotSpIn rfl] at hIn; cases hIn
        simp [hNeSp]
  have hRetEq : retAddrRes (arm64L0MachineOpt true) cc fsR st.retState s' =
      retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s := by
    cases hRs : st.retState with
    | inReg =>
        simp only [retAddrRes, fsR, fs0, fsRestoreD64, arm64L0Machine_lrLoc?, arm64L0Machine_readLoc]
        have hNeX30 : Arm64Loc.x30 ≠ Arm64Loc.ofVReg vt := by simp [Arm64Loc.ofVReg]
        have hNeSp : Arm64Loc.x30 ≠ Arm64Loc.sp := by intro h; cases h
        have hRx30 : Arm64Loc.readLoc s' .x30 = Arm64Loc.readLoc s .x30 := by
          rw [hRead .x30]; simp [hNeX30, hNeSp]
        rw [hRx30]
    | spilled off w =>
        simp [retAddrRes, fsR, fs0, fsRestoreD64]
  have hPost :
      ((arm64StateOwnOpt true s' ∗ (arm64L0MachineOpt true).leakRes lm tr' ∗
        AtomSep.ptsTo (fs.entrySp + intToBv64 eaOffVal) .full bs) ∗
       (PreservedMap.interp (arm64L0MachineOpt true) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s)) ⊢
      (∃ₛ s1 : _root_.Arm64.State, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        ∃ₛ bs1 : List (BitVec 8),
          ⌜bs1.length = 8⌝ ∗
          L1StepRel (arm64L0MachineOpt true) lm cfg cc fsR
            lmOut (savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt) .inReg)
            st.retState env tr1 s1 ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 eaOffVal) .full bs1) := by
    ipm enter as [[hSt', hLeak', hPts'], [hPres0, hRet0]]
    have hVRestored : Arm64Loc.readLoc s' (Arm64Loc.ofVReg vt) = fsR.savedPreserved (Arm64Loc.ofVReg vt) := by
      rw [hRead (Arm64Loc.ofVReg vt)]; simp [fsR, fsRestoreD64, val128, val64]
    have hIns : PreservedMap.interp (arm64L0MachineOpt true) fs0 st.savedMap s ⊢
        PreservedMap.interp (arm64L0MachineOpt true) fsR
          (savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt) .inReg) s' := by
      rw [← hPresEq]
      refine AtomSep.Entails.trans ?_
        (preservedMap_insertByOrder_intro cc.preservedLocs fsR st.savedMap (Arm64Loc.ofVReg vt) .inReg s')
      simp only [PreservedMap.entryRes, arm64L0Machine_readLoc, arm64V4Arch_logic_pure]
      exact AtomSep.pure_sepConj_intro_left hVRestored AtomSep.Entails.rfl
    ipm have hPresIns consuming hPres0 by hIns
    ipm goal exists s'
    ipm goal exists tr'
    ipm goal exists bs
    dsimp only [L1StepRel, FrameState.currentSp]
    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hRetEq]
    ipm frame!
  have hMain := arm64_wpAtEffAt_conseq_frame
    (R := PreservedMap.interp (arm64L0MachineOpt true) fs0 st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s)
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by hMain
  cases lm <;> (dsimp only [fs0, fsR, eaOffVal, newSpOff, lmOut, bs, val64]; ipm frame!)

/-- Soundness of pair `D8..D15` epilogue reload (`checkArm64EpilogueLdpSimdD64Reload`):
    consumes `d64SpillRes fs l1 eaOff ∗ d64SpillRes fs l2 (eaOff + 8)`, steps hardware
    `LDP Dt1, Dt2, [SP, #imm]` / `[SP], #imm`, updates `fs` via `fsRestoreD64 (fsRestoreD64 fs l1) l2`,
    re-inserts both locations `.inReg` into `savedMap`, kills both (and `.sp` on `.PostIndex`) in
    `locMap`, updates `spOffset` on `.PostIndex`, and returns ownership of both released 8-byte slots. -/
public theorem checkArm64EpilogueLdpSimdD64Reload_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (l1 l2 : Arm64Loc) (eaOff : Int)
    (fs : FrameState Arm64Loc) (env : List Val)
    (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (hChk : checkArm64EpilogueLdpSimdD64Reload cc insn st = some (l1, l2, eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      d64SpillRes fs l1 eaOff ∗ d64SpillRes fs l2 (eaOff + 8)) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bs1 : List (BitVec 8), ∃ₛ bs2 : List (BitVec 8),
          ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
          L1StepRel arm64L0Machine lm cfg cc
            { fsRestoreD64 (fsRestoreD64 fs l1) l2 with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) := by
  simp only [← arm64L0MachineOpt_true]
  have hForm : ∃ (vt1 vt2 : _root_.Arm64.VReg) (imm : BitVec 64) (addr : AddrMode) (isPost : Bool),
      ((isPost = true ∧ addr = .PostIndex .sp imm) ∨
        (isPost = false ∧ (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm))) ∧
      insn = .ldpSimd .D64 vt1 vt2 addr ∧
      vt1 ≠ vt2 ∧
      l1 = Arm64Loc.ofVReg vt1 ∧ l2 = Arm64Loc.ofVReg vt2 ∧
      eaOff = (if isPost then st.spOffset else st.spOffset + imm.toInt) ∧
      savedMapHasLoc st.savedMap l1 = false ∧
      savedMapHasLoc st.savedMap l2 = false ∧
      (isPost = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
      st' = { st with
        locMap :=
          let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l1
          let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
          if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp else lm2
        savedMap :=
          savedMapInsertByOrder cc.preservedLocs
            (savedMapInsertByOrder cc.preservedLocs st.savedMap l1 .inReg) l2 .inReg
        spOffset := if isPost then st.spOffset + imm.toInt else st.spOffset } := by
    cases insn with
    | ldpSimd sz vt1 vt2 addr =>
        cases sz with
        | D64 =>
            dsimp only [checkArm64EpilogueLdpSimdD64Reload] at hChk
            cases hBad : (decide (vt1 = vt2) || !arm64IsD8To15 vt1 || !arm64IsD8To15 vt2)
            · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hChk
              have hNeVt : vt1 ≠ vt2 := by
                intro hEq; subst hEq; simp at hBad
              have hInner : ∀ (e0 ns : Int) (ip : Bool),
                  (if savedMapHasLoc st.savedMap (Arm64Loc.ofVReg vt1) ||
                      savedMapHasLoc st.savedMap (Arm64Loc.ofVReg vt2) ||
                      (ip && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp) ||
                      !@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState
                        [Arm64Loc.ofVReg vt1, Arm64Loc.ofVReg vt2] then
                    none
                  else
                    let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap (Arm64Loc.ofVReg vt1)
                    let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 (Arm64Loc.ofVReg vt2)
                    some (Arm64Loc.ofVReg vt1, Arm64Loc.ofVReg vt2, e0, { st with
                      locMap := if ip then @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp else lm2
                      savedMap := savedMapInsertByOrder cc.preservedLocs
                        (savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt1) .inReg)
                        (Arm64Loc.ofVReg vt2) .inReg
                      spOffset := ns })) = some (l1, l2, eaOff, st') →
                  l1 = Arm64Loc.ofVReg vt1 ∧ l2 = Arm64Loc.ofVReg vt2 ∧ eaOff = e0 ∧
                  savedMapHasLoc st.savedMap l1 = false ∧ savedMapHasLoc st.savedMap l2 = false ∧
                  (ip = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                  st' = { st with
                    locMap :=
                      let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l1
                      let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
                      if ip then @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp else lm2
                    savedMap := savedMapInsertByOrder cc.preservedLocs
                      (savedMapInsertByOrder cc.preservedLocs st.savedMap l1 .inReg) l2 .inReg
                    spOffset := ns } := by
                intro e0 ns ip hI
                split at hI
                · cases hI
                · rename_i hCond
                  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or,
                    Bool.not_eq_false] at hCond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hI
                  rcases hI with ⟨rfl, rfl, rfl, rfl⟩
                  refine ⟨rfl, rfl, rfl, Bool.eq_false_iff.mpr hCond.1.1.1,
                    Bool.eq_false_iff.mpr hCond.1.1.2, ?_, rfl⟩
                  intro hip
                  cases hSp : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp
                  · rfl
                  · exact False.elim (hCond.1.2 ⟨hip, hSp⟩)
              cases addr with
              | PostIndex base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ true hChk with ⟨hL1, hL2, hE, hNo1, hNo2, hSp, hS⟩
                      exact ⟨vt1, vt2, imm, .PostIndex .sp imm, true, Or.inl ⟨rfl, rfl⟩,
                        rfl, hNeVt, hL1, hL2, hE, hNo1, hNo2, hSp, hS⟩
                  | _ => simp at hChk
              | Offset base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ false hChk with ⟨hL1, hL2, hE, hNo1, hNo2, hSp, hS⟩
                      exact ⟨vt1, vt2, imm, .Offset .sp imm, false, Or.inr ⟨rfl, Or.inl rfl⟩,
                        rfl, hNeVt, hL1, hL2, hE, hNo1, hNo2, hSp, hS⟩
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      rcases hInner _ _ false hChk with ⟨hL1, hL2, hE, hNo1, hNo2, hSp, hS⟩
                      exact ⟨vt1, vt2, imm, .UnscaledOffset .sp imm, false, Or.inr ⟨rfl, Or.inr rfl⟩,
                        rfl, hNeVt, hL1, hL2, hE, hNo1, hNo2, hSp, hS⟩
                  | _ => simp at hChk
              | _ => simp at hChk
            · simp [hBad] at hChk
        | _ => simp [checkArm64EpilogueLdpSimdD64Reload] at hChk
    | _ => simp [checkArm64EpilogueLdpSimdD64Reload] at hChk
  rcases hForm with ⟨vt1, vt2, imm, addr, isPost, hAddr, rfl, hNeVt, rfl, rfl, rfl, hNo1, hNo2, hNotSpIn, rfl⟩
  have hNeLoc : Arm64Loc.ofVReg vt1 ≠ Arm64Loc.ofVReg vt2 := by
    intro hEq
    apply hNeVt
    simp only [Arm64Loc.ofVReg, Arm64Loc.v.injEq, Fin.ext_iff] at hEq
    exact BitVec.eq_of_toNat_eq hEq
  simp only [l1Ctx, L1StepRel, FrameState.currentSp, d64SpillRes, arm64L0Machine_readSp, arm64L0Machine_readTls,
    arm64L0Machine_readLoc, arm64L0Machine_stateOwn, arm64V4Arch_tlsBase]
  ipm enter as [[_hCtx, hDit], hMode, hDec, hCred, [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hPts1, hPts2]
  rcases hStepP with ⟨hMatch, hSp, hTls⟩
  let eaOffVal : Int := if isPost then st.spOffset else st.spOffset + imm.toInt
  let newSpOff : Int := if isPost then st.spOffset + imm.toInt else st.spOffset
  let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
  let fsR1 : FrameState Arm64Loc := fsRestoreD64 fs (Arm64Loc.ofVReg vt1)
  let fsR2 : FrameState Arm64Loc := fsRestoreD64 fsR1 (Arm64Loc.ofVReg vt2)
  let fsR : FrameState Arm64Loc := { fsR2 with spOffset := newSpOff }
  let ea := fs.entrySp + intToBv64 eaOffVal
  have hEaAdd : s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
    rw [hSp, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
  have hEa8 : fs.entrySp + intToBv64 (eaOffVal + 8) = ea + 8#64 := by
    dsimp only [ea]; rw [intToBv64_add, ← BitVec.add_assoc]; rfl
  have hSpAligned : AtomSep.checkMemSPAligned (.ldpSimd .D64 vt1 vt2 addr) (AtomSep.MachineRegs.ofState s) = true := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simpa [AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure,
        AtomSep.checkRegSPAlignedPure, _root_.Arm64.AddrMode.baseReg,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.spAligned] using hSpAl
  have hHad : AtomSep.evalMemReadAddr? pc (.ldpSimd .D64 vt1 vt2 addr) (AtomSep.MachineRegs.ofState s) =
      some (ea, 16) := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSp, ea, eaOffVal]
    · simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEaAdd, ea, eaOffVal]
    · simp [AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEaAdd, ea, eaOffVal]
  have hEff : AtomSep.Effects.evalMemReadEff? pc (.ldpSimd .D64 vt1 vt2 addr) (AtomSep.MachineRegs.ofState s) =
      some [.memRead ea 8, .memRead (ea + 8#64) 8] := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hSp, ea, eaOffVal]
    · simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEaAdd, ea, eaOffVal]
    · simp [AtomSep.Effects.evalMemReadEff?, AtomSep.evalAddrModePure,
        AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64, hEaAdd, ea, eaOffVal]
  let val1_64 : BitVec 64 := (fs.savedPreserved (Arm64Loc.ofVReg vt1)).as128.truncate 64
  let val2_64 : BitVec 64 := (fs.savedPreserved (Arm64Loc.ofVReg vt2)).as128.truncate 64
  let val1_128 : BitVec 128 := val1_64.zeroExtend 128
  let val2_128 : BitVec 128 := val2_64.zeroExtend 128
  let bs1 : List (BitVec 8) := AsmCore.leBytes64 val1_64
  let bs2 : List (BitVec 8) := AsmCore.leBytes64 val2_64
  have hLen1 : bs1.length = 8 := rfl
  have hLen2 : bs2.length = 8 := rfl
  have hLen16 : (bs1 ++ bs2).length = 16 := rfl
  obtain ⟨hW1, hW2⟩ := word64OfBytesLE_append_exact bs1 bs2 hLen1
  have hDec1 : AtomSep.decodeSimdSizedPure .D64 (bs1 ++ bs2) 0 = val1_128 := by
    simp [AtomSep.decodeSimdSizedPure, hW1, bs1, val1_128]
  have hDec2 : AtomSep.decodeSimdSizedPure .D64 (bs1 ++ bs2) 8 = val2_128 := by
    simp [AtomSep.decodeSimdSizedPure, hW2, bs2, val2_128]
  let rb0 : AtomSep.MachineRegs :=
    if isPost then (AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)
    else AtomSep.MachineRegs.ofState s
  let rb1 : AtomSep.MachineRegs := rb0.writeVReg128 vt1 val1_128
  let rb' : AtomSep.MachineRegs := rb1.writeVReg128 vt2 val2_128
  let s' := arm64ApplyRegs rb' s
  let tr' := tr ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]
  have hFin : AtomSep.evalMemReadFinish? pc (.ldpSimd .D64 vt1 vt2 addr) (AtomSep.MachineRegs.ofState s) (bs1 ++ bs2) =
      some (pc + 4#64, rb') := by
    rcases hAddr with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · change some (pc + 4#64,
          (((AtomSep.MachineRegs.ofState s).writeReg64 .sp (s.sp + imm)).writeVReg128 vt1
              (AtomSep.decodeSimdSizedPure .D64 (bs1 ++ bs2) 0)).writeVReg128 vt2
            (AtomSep.decodeSimdSizedPure .D64 (bs1 ++ bs2) 8)) = some (pc + 4#64, rb')
      rw [hDec1, hDec2]; rfl
    · change some (pc + 4#64,
          ((AtomSep.MachineRegs.ofState s).writeVReg128 vt1
              (AtomSep.decodeSimdSizedPure .D64 (bs1 ++ bs2) 0)).writeVReg128 vt2
            (AtomSep.decodeSimdSizedPure .D64 (bs1 ++ bs2) 8)) = some (pc + 4#64, rb')
      rw [hDec1, hDec2]; rfl
    · change some (pc + 4#64,
          ((AtomSep.MachineRegs.ofState s).writeVReg128 vt1
              (AtomSep.decodeSimdSizedPure .D64 (bs1 ++ bs2) 0)).writeVReg128 vt2
            (AtomSep.decodeSimdSizedPure .D64 (bs1 ++ bs2) 8)) = some (pc + 4#64, rb')
      rw [hDec1, hDec2]; rfl
  have hStep := arm64_step_mem_read_wp_opt true lm (onExit := onExit) (pc := pc)
    (nextPc := pc + 4#64) (ea := ea) (insn := .ldpSimd .D64 vt1 vt2 addr)
    (s := s) (rb' := rb') (dq := .full) (width := 16) (bs := bs1 ++ bs2) (tr := tr)
    (effs := [.memRead ea 8, .memRead (ea + 8#64) 8]) hSpAligned hHad hLen16 hFin hEff rfl rfl
  have hJoinPts : (AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + 8#64) .full bs2) ⊢
      AtomSep.ptsTo ea .full (bs1 ++ bs2) := by
    have hA := AtomSep.ptsTo_append (addr := ea) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)
    rw [hLen1] at hA
    exact AtomSep.Entails.of_eq hA.symm
  have hPts2Eq : AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOffVal + 8)) .full bs2 =
      AtomSep.ptsTo (ea + 8#64) .full bs2 := by rw [hEa8]
  ipm have hPts2' consuming hPts2 by AtomSep.Entails.of_eq hPts2Eq
  ipm have hPtsBoth consuming [hPts1, hPts2'] by hJoinPts
  have hRead : ∀ l', Arm64Loc.readLoc s' l' =
      if l' = Arm64Loc.ofVReg vt2 then .v128 val2_128
      else if l' = Arm64Loc.ofVReg vt1 then .v128 val1_128
      else if isPost && decide (l' = .sp) then .int .w64 (s.sp + imm)
      else Arm64Loc.readLoc s l' := by
    intro l'
    have hEq2 : s' = arm64ApplyRegs ((AtomSep.MachineRegs.ofState (arm64ApplyRegs rb1 s)).writeVReg128 vt2 val2_128)
        (arm64ApplyRegs rb1 s) := by
      simp [s', rb', arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
    have hEq1 : arm64ApplyRegs rb1 s =
        arm64ApplyRegs ((AtomSep.MachineRegs.ofState (arm64ApplyRegs rb0 s)).writeVReg128 vt1 val1_128)
          (arm64ApplyRegs rb0 s) := by
      simp [rb1, arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
    rw [hEq2, readLoc_applyRegs_writeVReg128_ite]
    by_cases hV2 : l' = Arm64Loc.ofVReg vt2
    · simp [hV2]
    · simp only [hV2, ↓reduceIte]
      rw [hEq1, readLoc_applyRegs_writeVReg128_ite]
      by_cases hV1 : l' = Arm64Loc.ofVReg vt1
      · simp [hV1]
      · simp only [hV1, ↓reduceIte]
        cases isPost with
        | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, rb0]
            exact readLoc_arm64ApplyRegs_ofState s l'
        | true =>
            simp only [Bool.true_and, decide_eq_true_eq, rb0, ↓reduceIte]
            exact readLoc_applyRegs_writeSp s (s.sp + imm) l'
  have hSp' : s'.sp = fs.entrySp + intToBv64 newSpOff := by
    have h1 := hRead .sp
    have hNe1 : (Arm64Loc.sp = Arm64Loc.ofVReg vt1) = false := by simp [Arm64Loc.ofVReg]
    have hNe2 : (Arm64Loc.sp = Arm64Loc.ofVReg vt2) = false := by simp [Arm64Loc.ofVReg]
    simp only [hNe1, hNe2, Bool.false_eq_true, ↓reduceIte, Arm64Loc.readLoc] at h1
    cases isPost with
    | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, heq_eq_eq, true_and] at h1
        exact h1.trans hSp
    | true =>
        simp only [Bool.true_and, decide_true, ↓reduceIte, Val.int.injEq, heq_eq_eq, true_and] at h1
        exact h1.trans hEaAdd
  let lmOut : LocMap Arm64Loc :=
    let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap (Arm64Loc.ofVReg vt1)
    let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 (Arm64Loc.ofVReg vt2)
    if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm2 .sp else lm2
  have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmOut env s' := by
    intro l' v hLu
    cases isPost with
    | false =>
        simp only [lmOut, Bool.false_eq_true, ↓reduceIte] at hLu
        by_cases hEq2 : l' = Arm64Loc.ofVReg vt2
        · subst hEq2; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
        · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq2] at hLu
          by_cases hEq1 : l' = Arm64Loc.ofVReg vt1
          · subst hEq1; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
          · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq1] at hLu
            rw [hRead l']; simp [hEq2, hEq1]; exact hMatch l' v hLu
    | true =>
        simp only [lmOut, ↓reduceIte] at hLu
        by_cases hSpEq : l' = .sp
        · subst hSpEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
        · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hSpEq] at hLu
          by_cases hEq2 : l' = Arm64Loc.ofVReg vt2
          · subst hEq2; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
          · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq2] at hLu
            by_cases hEq1 : l' = Arm64Loc.ofVReg vt1
            · subst hEq1; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
            · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq1] at hLu
              rw [hRead l']; simp [hEq2, hEq1, hSpEq]; exact hMatch l' v hLu
  have hNotIn1 : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt1) = false :=
    savedMapHasLoc_inReg_false st.savedMap (Arm64Loc.ofVReg vt1) hNo1
  have hNotIn2 : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt2) = false :=
    savedMapHasLoc_inReg_false st.savedMap (Arm64Loc.ofVReg vt2) hNo2
  have hPresEq : PreservedMap.interp (arm64L0MachineOpt true) fsR st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt true) fs0 st.savedMap s := by
    refine Eq.trans (preservedMap_interp_spOffset_irrel fsR2 newSpOff st.savedMap s')
      (Eq.trans (preservedMap_interp_fsRestoreD64 fsR1 st.savedMap (Arm64Loc.ofVReg vt2) s' hNo2)
        (Eq.trans (preservedMap_interp_fsRestoreD64 fs st.savedMap (Arm64Loc.ofVReg vt1) s' hNo1)
          (Eq.trans ?_ (preservedMap_interp_spOffset_irrel fs st.spOffset st.savedMap s).symm)))
    apply preservedMap_interp_ext_state
    intro l' hIn
    have hNe1 : l' ≠ Arm64Loc.ofVReg vt1 := by intro hEq; subst hEq; rw [hIn] at hNotIn1; cases hNotIn1
    have hNe2 : l' ≠ Arm64Loc.ofVReg vt2 := by intro hEq; subst hEq; rw [hIn] at hNotIn2; cases hNotIn2
    rw [hRead l']; simp only [hNe2, hNe1, ↓reduceIte]
    cases isPost with
    | false => simp
    | true =>
        have hNeSp : l' ≠ .sp := by intro hEq; subst hEq; rw [hNotSpIn rfl] at hIn; cases hIn
        simp [hNeSp]
  have hRetEq : retAddrRes (arm64L0MachineOpt true) cc fsR st.retState s' =
      retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s := by
    cases hRs : st.retState with
    | inReg =>
        simp only [retAddrRes, fsR, fsR2, fsR1, fs0, fsRestoreD64, arm64L0Machine_lrLoc?, arm64L0Machine_readLoc]
        have hNe1 : Arm64Loc.x30 ≠ Arm64Loc.ofVReg vt1 := by simp [Arm64Loc.ofVReg]
        have hNe2 : Arm64Loc.x30 ≠ Arm64Loc.ofVReg vt2 := by simp [Arm64Loc.ofVReg]
        have hNeSp : Arm64Loc.x30 ≠ Arm64Loc.sp := by intro h; cases h
        have hRx30 : Arm64Loc.readLoc s' .x30 = Arm64Loc.readLoc s .x30 := by
          rw [hRead .x30]; simp [hNe1, hNe2, hNeSp]
        rw [hRx30]
    | spilled off w =>
        simp [retAddrRes, fsR, fsR2, fsR1, fs0, fsRestoreD64]
  have hPost :
      ((arm64StateOwnOpt true s' ∗ (arm64L0MachineOpt true).leakRes lm tr' ∗
        AtomSep.ptsTo ea .full (bs1 ++ bs2)) ∗
       (PreservedMap.interp (arm64L0MachineOpt true) fs0 st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s)) ⊢
      (∃ₛ s1 : _root_.Arm64.State, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
        ∃ₛ bs1' : List (BitVec 8), ∃ₛ bs2' : List (BitVec 8),
          ⌜bs1'.length = 8 ∧ bs2'.length = 8⌝ ∗
          L1StepRel (arm64L0MachineOpt true) lm cfg cc fsR
            lmOut
            (savedMapInsertByOrder cc.preservedLocs
              (savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt1) .inReg)
              (Arm64Loc.ofVReg vt2) .inReg)
            st.retState env tr1 s1 ∗
          AtomSep.ptsTo ea .full bs1' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 (eaOffVal + 8)) .full bs2') := by
    ipm enter as [[hSt', hLeak', hPtsBoth'], [hPres0, hRet0]]
    have hSplit : AtomSep.ptsTo ea .full (bs1 ++ bs2) ⊢
        (AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + 8#64) .full bs2) := by
      have hA := AtomSep.ptsTo_append (addr := ea) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)
      rw [hLen1] at hA
      exact AtomSep.Entails.of_eq hA
    ipm have [hP1, hP2] consuming hPtsBoth' by hSplit
    have hV1Restored : Arm64Loc.readLoc s' (Arm64Loc.ofVReg vt1) = fsR.savedPreserved (Arm64Loc.ofVReg vt1) := by
      rw [hRead (Arm64Loc.ofVReg vt1)]
      simp [hNeLoc, fsR, fsR2, fsR1, fsRestoreD64, val1_128, val1_64]
    have hV2Restored : Arm64Loc.readLoc s' (Arm64Loc.ofVReg vt2) = fsR.savedPreserved (Arm64Loc.ofVReg vt2) := by
      rw [hRead (Arm64Loc.ofVReg vt2)]
      simp [hNeLoc.symm, fsR, fsR2, fsR1, fsRestoreD64, val2_128, val2_64]
    have hIns : PreservedMap.interp (arm64L0MachineOpt true) fs0 st.savedMap s ⊢
        PreservedMap.interp (arm64L0MachineOpt true) fsR
          (savedMapInsertByOrder cc.preservedLocs
            (savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt1) .inReg)
            (Arm64Loc.ofVReg vt2) .inReg) s' := by
      rw [← hPresEq]
      refine AtomSep.Entails.trans ?_
        (preservedMap_insertByOrder_intro cc.preservedLocs fsR
          (savedMapInsertByOrder cc.preservedLocs st.savedMap (Arm64Loc.ofVReg vt1) .inReg)
          (Arm64Loc.ofVReg vt2) .inReg s')
      simp only [PreservedMap.entryRes, arm64L0Machine_readLoc, arm64V4Arch_logic_pure]
      refine AtomSep.pure_sepConj_intro_left hV2Restored ?_
      refine AtomSep.Entails.trans ?_
        (preservedMap_insertByOrder_intro cc.preservedLocs fsR st.savedMap (Arm64Loc.ofVReg vt1) .inReg s')
      simp only [PreservedMap.entryRes, arm64L0Machine_readLoc, arm64V4Arch_logic_pure]
      exact AtomSep.pure_sepConj_intro_left hV1Restored AtomSep.Entails.rfl
    ipm have hPresIns consuming hPres0 by hIns
    ipm goal exists s'
    ipm goal exists tr'
    ipm goal exists bs1
    ipm goal exists bs2
    dsimp only [L1StepRel, FrameState.currentSp]
    rw [hEa8, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hRetEq]
    ipm frame!
  have hMain := arm64_wpAtEffAt_conseq_frame
    (R := PreservedMap.interp (arm64L0MachineOpt true) fs0 st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt true) cc fs0 st.retState s)
    AtomSep.Entails.rfl hStep hPost
  ipm goal apply by hMain
  cases lm <;> (dsimp only [fs0, fsR, fsR2, fsR1, ea, eaOffVal, newSpOff, lmOut, bs1, bs2, val1_64, val2_64]; ipm frame!)

end

private theorem matchArm64OpsPrefix_sound :
    ∀ (expected ops rest : List Op),
      matchArm64OpsPrefix expected ops = some rest →
      ops = expected ++ rest
  | [], ops, rest, h => by simp [matchArm64OpsPrefix] at h; subst h; rfl
  | _ :: _, [], _, h => by simp [matchArm64OpsPrefix] at h
  | e :: es, o :: os, rest, h => by
      simp only [matchArm64OpsPrefix] at h
      split at h
      · rename_i hEq
        rw [arm64OpEq_iff] at hEq
        subst hEq
        have ih := matchArm64OpsPrefix_sound es os rest h
        simpa using congrArg (e :: ·) ih
      · cases h

private theorem arm64GprLoc?_inj {r1 r2 : Reg} {l : Arm64Loc}
    (h1 : arm64GprLoc? r1 = some l) (h2 : arm64GprLoc? r2 = some l) : r1 = r2 := by
  cases r1 with
  | sp | xzr => simp [arm64GprLoc?] at h1
  | gpr i1 =>
      cases r2 with
      | sp | xzr => simp [arm64GprLoc?] at h2
      | gpr i2 =>
          simp only [arm64GprLoc?] at h1 h2
          split at h1
          · split at h2
            · injection h1 with h1'
              injection h2 with h2'
              have hEq : i1.toNat = i2.toNat := by
                have hLoc := h1'.trans h2'.symm
                have := congrArg (fun x => match x with | Arm64Loc.x f => f.val | _ => 0) hLoc
                exact this
              congr 1
              exact BitVec.eq_of_toNat_eq hEq
            · cases h2
          · cases h1

private theorem arm64GprLoc?_ne_sp {r : Reg} {l : Arm64Loc}
    (h : arm64GprLoc? r = some l) : l ≠ .sp := by
  cases r with
  | sp | xzr => simp [arm64GprLoc?] at h
  | gpr idx =>
      simp only [arm64GprLoc?] at h
      split at h
      · cases h; intro hEq; cases hEq
      · cases h

private theorem arm64GprLoc?_reg_ne_sp {r : Reg} {l : Arm64Loc}
    (h : arm64GprLoc? r = some l) : r ≠ .sp := by
  intro hEq; subst hEq; simp [arm64GprLoc?] at h

/-- Core soundness helper for `checkArm64MixedStpHalf`, parameterized by `savedFirst`
    (`true`: `(rt1 = saved, rt2 = local)`; `false`: `(rt1 = local, rt2 = saved)`). -/
private theorem arm64_mixed_stp_half_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx) (localBaseOff : Int)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (rt1 rt2 : Reg) (imm : BitVec 64) (addr : AddrMode)
    (eaOff newSpOff : Int) (isPre savedFirst : Bool)
    (st st' : Arm64StepState) (savedEaOff : Int) (remOps opsRest : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hAddr : (addr = .PreIndex .sp imm ∧ newSpOff = st.spOffset + imm.toInt ∧ isPre = true) ∨
             ((addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
               newSpOff = st.spOffset ∧ isPre = false))
    (hEaOff : eaOff = st.spOffset + imm.toInt)
    (hSpOffMod : st.spOffset % 16 = 0)
    (hSpNotIn : isPre = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false)
    (hAb : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hEntrySpAl : fs.entrySp.toNat % 16 = 0)
    (hHalf : checkArm64MixedStpHalf cc localBaseOff
        (if savedFirst then rt1 else rt2) (if savedFirst then rt2 else rt1)
        (if savedFirst then eaOff else eaOff + 8)
        (if savedFirst then eaOff + 8 else eaOff)
        newSpOff isPre st remOps = some (savedEaOff, st', opsRest)) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 savedEaOff) 8 ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest env' k) := by
  let rtSaved := if savedFirst then rt1 else rt2
  let rtLocal := if savedFirst then rt2 else rt1
  let sOff := if savedFirst then eaOff else eaOff + 8
  let lOff := if savedFirst then eaOff + 8 else eaOff
  change checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal sOff lOff newSpOff isPre st remOps =
    some (savedEaOff, st', opsRest) at hHalf
  simp only [checkArm64MixedStpHalf] at hHalf
  cases hSpill : spillSingleReg cc rtSaved sOff st with
  | none => simp [hSpill] at hHalf
  | some st1 =>
      simp only [hSpill] at hHalf
      cases hLk : lookupRegOps (LocMap.shift st.locMap 1) rtLocal with
      | none => simp [hLk] at hHalf
      | some lkRes =>
          rcases lkRes with ⟨vOps, kv, vVar⟩
          simp only [hLk] at hHalf
          cases hPref : matchArm64OpsPrefix
              ([.pure (.allocaAddr 0 (lOff - localBaseOff)) []] ++ vOps ++ [.store .w64 kv vVar])
              remOps with
          | none => rw [hPref] at hHalf; cases hHalf
          | some opsRest0 =>
              rw [hPref] at hHalf
              simp only [Option.some.injEq, Prod.mk.injEq] at hHalf
              rcases hHalf with ⟨rfl, rfl, rfl⟩
              have hOpsEq := matchArm64OpsPrefix_sound _ remOps opsRest0 hPref
              have hSt1Loc : st1.locMap = st.locMap := by
                simp only [spillSingleReg] at hSpill
                cases hLoc : arm64GprLoc? rtSaved with
                | none => simp [hLoc] at hSpill
                | some loc =>
                    simp only [hLoc] at hSpill
                    split at hSpill
                    · cases hSpill; rfl
                    · split at hSpill
                      · cases hSpill; rfl
                      · cases hSpill
              simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp,
                arm64L0Machine_readTls, arm64L0Machine_readLoc, arm64L0Machine_stateOwn,
                arm64V4Arch_tlsBase]
              ipm enter as [[_hCtx, hDit], hMode, hDec, hCredSaved,
                [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hWrSaved, hWp]
              rcases hStepP with ⟨hMatch, hSp, hTls⟩
              have hSpAlBv : ((s.sp &&& 0xf#64) == 0#64) = true := by
                rw [hSp, sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hSpOffMod]; rfl
              have hSpAligned : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
                rcases hAddr with ⟨rfl, _, _⟩ | ⟨rfl | rfl, _, _⟩ <;>
                  simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                    _root_.Arm64.AddrMode.baseReg, AtomSep.MachineRegs.ofState,
                    AtomSep.MachineRegs.spAligned] using hSpAlBv
              let ea := fs.entrySp + intToBv64 eaOff
              have hEaVal : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea := by
                have hEaAdd : s.sp + imm = ea := by
                  dsimp only [ea]
                  rw [hSp, hEaOff, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
                rcases hAddr with ⟨rfl, _, _⟩ | ⟨rfl | rfl, _, _⟩ <;>
                  simp [AtomSep.evalAddrModePure, AtomSep.MachineRegs.ofState,
                    AtomSep.MachineRegs.readReg64, hEaAdd]
              have hEa8 : fs.entrySp + intToBv64 (eaOff + 8) = ea + 8#64 := by
                simp only [ea, intToBv64_add, BitVec.add_assoc]; rfl
              have hAllocaLocal : fs.ab 0 + BitVec.ofInt 64 (lOff - localBaseOff) = fs.entrySp + intToBv64 lOff := by
                change fs.ab 0 + intToBv64 (lOff - localBaseOff) = fs.entrySp + intToBv64 lOff
                rw [hAb, BitVec.add_assoc, ← intToBv64_add]
                have hInt : localBaseOff + (lOff - localBaseOff) = lOff := by omega
                rw [hInt]
              let localEa := fs.entrySp + intToBv64 lOff
              let env1 := Val.int .w64 localEa :: env
              have hMatch1 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (LocMap.shift st.locMap 1) env1 s := by
                have hEq1 : env1 = [Val.int .w64 localEa] ++ env := rfl
                rw [hEq1]
                exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ [Val.int .w64 localEa] _ hMatch
              have hWpUnfold :
                  wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env k ⊢
                  ∃ₛ pushed : List Val,
                    ⌜pushed.length = kv ∧
                      envGet (pushed ++ env1) vVar = .int .w64 ((AtomSep.MachineRegs.ofState s).readReg64 rtLocal)⌝ ∗
                    ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
                      |==> (wpWritable arm64V4Arch.logic localEa 8 ∗
                        (AtomSep.ptsTo localEa .full (AsmCore.leBytes64 ((AtomSep.MachineRegs.ofState s).readReg64 rtLocal)) -∗
                          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 (pushed ++ env1) k))) := by
                rw [hOpsEq, arm64_wpOps_append, arm64_wpOps_append, arm64_wpOps_append]
                simp only [wpOps, wpOp, evalCorePureOp, hAllocaLocal]
                refine AtomSep.Entails.trans (lookupRegOps_wp lm envCtx cfg fs.ab onExit
                  (LocMap.shift st.locMap 1) rtLocal vOps kv vVar env1 s _ hMatch1 hLk) ?_
                apply AtomSep.sepExists_elim; intro pushed
                refine AtomSep.pure_sepConj_elim_left fun ⟨hLenP, hValP⟩ => ?_
                refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ pushed)
                refine AtomSep.pure_sepConj_intro_left ⟨hLenP, hValP⟩ ?_
                have hAddrP : envGet (pushed ++ env1) kv = .int .w64 localEa := by
                  simp only [envGet, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_of_eq hLenP), hLenP, Nat.sub_self,
                    env1, List.getElem?_cons_zero, Option.getD_some]
                simp only [hAddrP, hValP, Val.as64, MemW.bytes, Val.encodeLE,
                  arm64V4Arch_logic_sepConj]
                exact AtomSep.sepConj_mono_left _ (arm64_emitLeak_memWrite8_weaken lm localEa)
              ipm have [exists pushed, [pure hPush, [hCredLocal, hBupdStore]]] consuming hWp by hWpUnfold
              clear hWpUnfold
              rcases hPush with ⟨hLenP, _hValP⟩
              ipm have hCr16 consuming [hCredSaved, hCredLocal] by arm64_memCred8_pair lm
              let env' := pushed ++ env1
              let rb := AtomSep.MachineRegs.ofState s
              let rb' := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
              let s' := arm64ApplyRegs rb' s
              let tr' := tr ++ [.pc pc, .memWrite ea 8, .memWrite (ea + 8#64) 8]
              let bs1 := AsmCore.leBytes64 (rb.readReg64 rt1)
              let bs2 := AsmCore.leBytes64 (rb.readReg64 rt2)
              let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
              let fs1 : FrameState Arm64Loc := { fs with spOffset := newSpOff }
              have hRb'Eq : rb' = if isPre then rb.writeReg64 .sp (s.sp + imm) else rb := by
                rcases hAddr with ⟨rfl, _, rfl⟩ | ⟨rfl | rfl, _, rfl⟩ <;>
                  simp [rb', rb, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
                    AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64]
              have hReadNeSp : ∀ l, l ≠ .sp → Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
                intro l hNe
                rw [show s' = arm64ApplyRegs rb' s from rfl, hRb'Eq]
                rcases hAddr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                · simp only [↓reduceIte, rb, readLoc_applyRegs_writeReg64_sp, hNe]
                · simp only [Bool.false_eq_true, ↓reduceIte, rb]
                  exact readLoc_arm64ApplyRegs_ofState s l
              have hSp' : s'.sp = fs.entrySp + intToBv64 newSpOff := by
                rw [show s' = arm64ApplyRegs rb' s from rfl, hRb'Eq]
                rcases hAddr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
                · simp only [↓reduceIte, rb, arm64ApplyRegs_sp, AtomSep.MachineRegs.writeReg64,
                    AtomSep.MachineRegs.ofState]
                  rw [hSp, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
                · simp only [Bool.false_eq_true, ↓reduceIte, rb, arm64ApplyRegs_sp,
                    AtomSep.MachineRegs.ofState]
                  exact hSp
              have hTls' : s'.tpidrEl0 = cfg.tlsBase := hTls
              have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (LocMap.shift st.locMap (1 + kv)) env' s := by
                have hEqEnv : env' = (pushed ++ [Val.int .w64 localEa]) ++ env := by
                  simp [env', env1, List.append_assoc]
                have hLenTot : (pushed ++ [Val.int .w64 localEa]).length = 1 + kv := by
                  simp only [List.length_append, List.length_cons, List.length_nil, hLenP]; omega
                rw [hEqEnv, ← hLenTot]
                exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _ _ _ hMatch
              have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st1.locMap (1 + kv)) .sp
                   else LocMap.shift st1.locMap (1 + kv)) env' s' := by
                rw [hSt1Loc]
                rcases hAddr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                · simp only [↓reduceIte]
                  intro l v hLu
                  by_cases hEq : l = .sp
                  · subst hEq; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
                  · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEq] at hLu
                    rw [hReadNeSp l hEq]; exact hMatchShift l v hLu
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  intro l v hLu
                  have hReadAll : Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
                    rw [show s' = arm64ApplyRegs rb' s from rfl, hRb'Eq]
                    simp only [Bool.false_eq_true, ↓reduceIte, rb]
                    exact readLoc_arm64ApplyRegs_ofState s l
                  rw [hReadAll]; exact hMatchShift l v hLu
              have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st.savedMap s' =
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
                (preservedMap_interp_spOffset_indep fs newSpOff st.spOffset st.savedMap s').trans <|
                  preservedMap_interp_ext_state fs0 st.savedMap s s' (fun l hIn => by
                    by_cases hEq : l = .sp
                    · subst hEq
                      rcases hAddr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                      · have hFalse := hSpNotIn rfl; rw [hIn] at hFalse; cases hFalse
                      · rw [show s' = arm64ApplyRegs rb' s from rfl, hRb'Eq]
                        simp only [Bool.false_eq_true, ↓reduceIte, rb]
                        exact readLoc_arm64ApplyRegs_ofState s .sp
                    · exact hReadNeSp l hEq)
              have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st.retState s' =
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
                (retAddrRes_spOffset_indep cc fs newSpOff st.spOffset st.retState s').trans <|
                  retAddrRes_ext_state cc fs0 st.retState s s' (fun _ _ => hReadNeSp .x30 (by intro h; cases h))
              have hStep := arm64_stp64_pair_wp_opt useTpidr lm (onExit := onExit) (pc := pc) (ea := ea)
                (rt1 := rt1) (rt2 := rt2) (addr := addr) (s := s) (tr := tr) hSpAligned hEaVal
              have hSpillPost :
                  (AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full (AsmCore.leBytes64 (rb.readReg64 rtSaved)) ∗
                   PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                   retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s) ⊢
                  (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st1.savedMap s' ∗
                   retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st1.retState s') := by
                simp only [spillSingleReg] at hSpill
                cases hLoc : arm64GprLoc? rtSaved with
                | none => simp [hLoc] at hSpill
                | some loc =>
                    simp only [hLoc] at hSpill
                    have hLocNeSp : loc ≠ .sp := arm64GprLoc?_ne_sp hLoc
                    have hNewBsEq : AsmCore.leBytes64 (rb.readReg64 rtSaved) =
                        Val.encodeLE .w64 (Arm64Loc.readLoc s' loc) := by
                      rw [hReadNeSp loc hLocNeSp, readLoc_gpr_eq_readReg64 s rtSaved loc hLoc]; rfl
                    split at hSpill
                    · rename_i hCond
                      cases hSpill
                      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCond
                      rcases hCond with ⟨⟨hNoSlot, hLocX30⟩, hRetIn⟩
                      have hRetEqIn : st.retState = .inReg := savedLocState_beq_inReg hRetIn
                      subst hLocX30
                      rw [hRetEqIn] at hRetEq ⊢
                      have hSpillRet : (retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 .inReg s ∗
                          AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full (AsmCore.leBytes64 (rb.readReg64 rtSaved))) ⊢
                          retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 (.spilled sOff .w64) s' := by
                        rw [← hRetEq, hNewBsEq]
                        exact retAddrRes_spill (arm64L0MachineOpt useTpidr) cc fs1 .x30 sOff .w64 s' hNoSlot rfl
                      ipm enter as [hPts, [hPres0, hRet0]]
                      ipm have hRetSpilled consuming [hRet0, hPts] by hSpillRet
                      rw [hPresEq]; ipm frame!
                    · split at hSpill
                      · rename_i _ hLu
                        cases hSpill
                        have hLuEq := optSavedLocState_beq_inReg hLu
                        have hSpillPm : (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                            AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full (AsmCore.leBytes64 (rb.readReg64 rtSaved))) ⊢
                            PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1
                              (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap loc
                                (.spilled sOff .w64)) s' := by
                          rw [← hPresEq, hNewBsEq]
                          exact PreservedMap.spill (arm64L0MachineOpt useTpidr) fs1 st.savedMap loc sOff .w64 s' hLuEq
                        ipm enter as [hPts, [hPres0, hRet0]]
                        ipm have hPresSpilled consuming [hPres0, hPts] by hSpillPm
                        rw [hRetEq]; ipm frame!
                      · cases hSpill
              have hPost :
                  ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                    AtomSep.ptsTo ea .full bs1 ∗ AtomSep.ptsTo (ea + 8#64) .full bs2) ∗
                   (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                    (AtomSep.ptsTo localEa .full (AsmCore.leBytes64 (rb.readReg64 rtLocal)) -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env' k))) ⊢
                  (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs1
                      (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st1.locMap (1 + kv)) .sp
                       else LocMap.shift st1.locMap (1 + kv))
                      st1.savedMap st1.retState env2 tr1 s1 ∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env2 k) := by
                cases savedFirst with
                | true =>
                    have hLocalEq : localEa = ea + 8#64 := hEa8
                    have hSavedEq : fs.entrySp + intToBv64 sOff = ea := rfl
                    simp only [hLocalEq, hSavedEq] at hSpillPost ⊢
                    ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hWLocal]]
                    ipm have hK consuming [hWLocal, hP2] by AtomSep.sepImp_mp _ _
                    ipm have [hPres1, hRet1] consuming [hP1, hPres0, hRet0] by hSpillPost
                    ipm goal exists s'
                    ipm goal exists env'
                    ipm goal exists tr'
                    dsimp only [L1StepRel, FrameState.currentSp]
                    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn]
                    ipm frame!
                | false =>
                    have hLocalEq : localEa = ea := rfl
                    have hSavedEq : fs.entrySp + intToBv64 sOff = ea + 8#64 := hEa8
                    simp only [hLocalEq, hSavedEq] at hSpillPost ⊢
                    ipm enter as [[hSt', hLeak', hP1, hP2], [hPres0, hRet0, hWLocal]]
                    ipm have hK consuming [hWLocal, hP1] by AtomSep.sepImp_mp _ _
                    ipm have [hPres1, hRet1] consuming [hP2, hPres0, hRet0] by hSpillPost
                    ipm goal exists s'
                    ipm goal exists env'
                    ipm goal exists tr'
                    dsimp only [L1StepRel, FrameState.currentSp]
                    rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                      arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn]
                    ipm frame!
              have hMain := arm64_wpAtEffAt_conseq_frame
                (R := PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                  (AtomSep.ptsTo localEa .full (AsmCore.leBytes64 (rb.readReg64 rtLocal)) -∗
                    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env' k))
                AtomSep.Entails.rfl hStep hPost
              -- Eliminate `|==> (wpWritable localEa 8 ∗ wand)` on the left of `wpAtEffAt`.
              have hElimBupd :
                  ((|==> (wpWritable arm64V4Arch.logic localEa 8 ∗
                    (AtomSep.ptsTo localEa .full (AsmCore.leBytes64 (rb.readReg64 rtLocal)) -∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env' k))) ∗
                   (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                    arm64DecodedAt pc (.stp .W64 rt1 rt2 addr) ∗
                    (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
                    arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                    wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 sOff) 8 ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s)) ⊢
                  (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                    (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs1
                        (if isPre then @LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st1.locMap (1 + kv)) .sp
                         else LocMap.shift st1.locMap (1 + kv))
                        st1.savedMap st1.retState env2 tr1 s1 ∗
                      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env2 k) := by
                refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (arm64_wpAtEffAt_bupd_elim_local ?_)
                cases savedFirst with
                | true =>
                    have hWrL : wpWritable arm64V4Arch.logic localEa 8 = wpWritable arm64V4Arch.logic (ea + 8#64) 8 := by
                      simp only [localEa, lOff, ↓reduceIte, hEa8]
                    have hWrS' : wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 sOff) 8 =
                        wpWritable arm64V4Arch.logic ea 8 := rfl
                    refine AtomSep.Entails.trans ?_ hMain
                    rw [hWrL, hWrS']
                    cases lm <;> (dsimp only [fs0, fs1, ea]; sep_perm)
                | false =>
                    have hWrL : wpWritable arm64V4Arch.logic localEa 8 = wpWritable arm64V4Arch.logic ea 8 := rfl
                    have hWrS' : wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 sOff) 8 =
                        wpWritable arm64V4Arch.logic (ea + 8#64) 8 := by
                      simp only [sOff, Bool.false_eq_true, ↓reduceIte, hEa8]
                    refine AtomSep.Entails.trans ?_ hMain
                    rw [hWrL, hWrS']
                    cases lm <;> (dsimp only [fs0, fs1, ea]; sep_perm)
              ipm goal apply by hElimBupd
              cases lm <;> (dsimp only [fs0, fs1, env', rb]; ipm frame!)

/-- Core soundness helper for `checkArm64MixedLdpHalf`, parameterized by `savedFirst`
    (`true`: `(rt1 = saved, rt2 = local)`; `false`: `(rt1 = local, rt2 = saved)`). -/
private theorem arm64_mixed_ldp_half_sound
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx) (localBaseOff : Int)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (rt1 rt2 : Reg) (imm : BitVec 64) (addr : AddrMode)
    (eaOff newSpOff : Int) (isPost savedFirst : Bool)
    (st st' : Arm64StepState) (savedEaOff : Int) (remOps opsRest : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hNe : rt1 ≠ rt2)
    (hAddr : (addr = .PostIndex .sp imm ∧ eaOff = st.spOffset ∧
                newSpOff = st.spOffset + imm.toInt ∧ isPost = true) ∨
             ((addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                eaOff = st.spOffset + imm.toInt ∧ newSpOff = st.spOffset ∧ isPost = false))
    (hSpOffMod : st.spOffset % 16 = 0)
    (hSpNotIn : isPost = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false)
    (hAb : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hEntrySpAl : fs.entrySp.toNat % 16 = 0)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty)
    (hHalf : checkArm64MixedLdpHalf cc localBaseOff
        (if savedFirst then rt1 else rt2) (if savedFirst then rt2 else rt1)
        (if savedFirst then eaOff else eaOff + 8)
        (if savedFirst then eaOff + 8 else eaOff)
        newSpOff isPost st remOps = some (savedEaOff, st', opsRest)) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bsSaved : List (BitVec 8),
          ⌜bsSaved.length = 8⌝ ∗
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 savedEaOff) .full bsSaved ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest env' k) := by
  let rtSaved := if savedFirst then rt1 else rt2
  let rtLocal := if savedFirst then rt2 else rt1
  let sOff := if savedFirst then eaOff else eaOff + 8
  let lOff := if savedFirst then eaOff + 8 else eaOff
  change checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal sOff lOff newSpOff isPost st remOps =
    some (savedEaOff, st', opsRest) at hHalf
  simp only [checkArm64MixedLdpHalf] at hHalf
  cases hLocSaved : arm64GprLoc? rtSaved with
  | none => simp [hLocSaved] at hHalf
  | some lSaved =>
      simp only [hLocSaved] at hHalf
      split at hHalf
      · cases hHalf
      · rename_i hGuard
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or,
          Bool.not_eq_true, Bool.not_eq_false] at hGuard
        rcases hGuard with ⟨hNotIn, hRetD⟩
        cases hRel : reloadSingleReg cc rtSaved sOff st with
        | none => simp [hRel] at hHalf
        | some st1 =>
            simp only [hRel] at hHalf
            cases hPref : matchArm64OpsPrefix
                [.pure (.allocaAddr 0 (lOff - localBaseOff)) [], .load .w64 0] remOps with
            | none => simp [hPref] at hHalf
            | some opsRest0 =>
                simp only [hPref] at hHalf
                let lm0 := LocMap.shift st1.locMap 2
                let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq lm0 lSaved
                let lm2 := if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
                change (match checkGprWriteUpdate cc st rtLocal lm2 0 with
                  | none => none
                  | some lm3 => some (sOff, { st1 with locMap := lm3, spOffset := newSpOff }, opsRest0)) =
                  some (savedEaOff, st', opsRest) at hHalf
                cases hUpd : checkGprWriteUpdate cc st rtLocal lm2 0 with
                | none => rw [hUpd] at hHalf; cases hHalf
                | some lm3 =>
                    rw [hUpd] at hHalf
                    simp only [Option.some.injEq, Prod.mk.injEq] at hHalf
                    rcases hHalf with ⟨rfl, rfl, rfl⟩
                    have hOpsEq := matchArm64OpsPrefix_sound _ remOps opsRest0 hPref
                    have hSt1Loc : st1.locMap = st.locMap := by
                      simp only [reloadSingleReg, hLocSaved] at hRel
                      split at hRel
                      · cases hRel; rfl
                      · split at hRel
                        · cases hRel; rfl
                        · cases hRel
                    have hRtNe : rtSaved ≠ rtLocal := by
                      cases savedFirst
                      · exact hNe.symm
                      · exact hNe
                    have hSavedNotSp : rtSaved ≠ .sp := arm64GprLoc?_reg_ne_sp hLocSaved
                    have hLSavedNeSp : lSaved ≠ .sp := arm64GprLoc?_ne_sp hLocSaved
                    have hLocalNotSp : rtLocal ≠ .sp := by
                      intro h; rw [h] at hUpd; simp [checkGprWriteUpdate] at hUpd
                    have hAllocaLocal : fs.ab 0 + BitVec.ofInt 64 (lOff - localBaseOff) = fs.entrySp + intToBv64 lOff := by
                      change fs.ab 0 + intToBv64 (lOff - localBaseOff) = fs.entrySp + intToBv64 lOff
                      rw [hAb, BitVec.add_assoc, ← intToBv64_add]
                      have hInt : localBaseOff + (lOff - localBaseOff) = lOff := by omega
                      rw [hInt]
                    let localEa := fs.entrySp + intToBv64 lOff
                    let LoadOr : AtomSep.SepProp :=
                      (∃ₛ dqLocal : AtomSep.Dfrac, ∃ₛ bsLocal : List (BitVec 8),
                          ⌜bsLocal.length = 8⌝ ∗
                          AtomSep.ptsTo localEa dqLocal bsLocal ∗
                          (AtomSep.ptsTo localEa dqLocal bsLocal -∗
                            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0
                              (Val.decodeLE .w64 bsLocal :: Val.int .w64 localEa :: env) k))
                       ∨ₛ
                       (AtomSep.ptsToUninit localEa 8 ∗
                          ∀ₛ bsLocal : List (BitVec 8),
                            ⌜bsLocal.length = 8⌝ -∗
                            AtomSep.ptsTo localEa .full bsLocal -∗
                            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0
                              (Val.decodeLE .w64 bsLocal :: Val.int .w64 localEa :: env) k)
                    have hWpUnfold :
                        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env k ⊢
                        ((match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
                          LoadOr) := by
                      rw [hOpsEq, arm64_wpOps_append]
                      simp only [wpOps, wpOp, evalCorePureOp, hAllocaLocal, envGet,
                        List.getD_cons_zero, Val.as64, MemW.bytes,
                        arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure]
                      exact AtomSep.sepConj_mono_left _ (arm64_emitLeak_memRead8_weaken lm localEa)
                    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
                      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
                        (AtomSep.sepConj_mono_right _ hWpUnfold))))) ?_
                    clear hWpUnfold
                    let P_pre : AtomSep.SepProp :=
                      l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
                      arm64ModeCtx lm ∗
                      arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗
                      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
                      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                        st.locMap st.savedMap st.retState env tr s ∗
                      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8)
                    refine AtomSep.Entails.trans
                      (Q := P_pre ∗ LoadOr)
                      (by dsimp only [P_pre, LoadOr]; sep_perm) ?_
                    dsimp only [LoadOr]
                    refine arm64_wpAtEffAt_load_uninit_elim ?_
                    dsimp only [P_pre]
                    simp only [l1Ctx, L1StepRel, FrameState.currentSp, arm64L0Machine_readSp,
                      arm64L0Machine_readTls, arm64L0Machine_readLoc, arm64L0Machine_stateOwn,
                      arm64V4Arch_tlsBase]
                    ipm enter as [[[_hCtx, hDit], hMode, hDec, hCredSaved,
                      [pure hStepP, [hSt, [hLeak, [hPres, hRet]]]], hCredLocal],
                      exists dqLocal, exists bsLocal, [pure hLenLocal, [hPtsLocal, hWLocal]]]
                    rcases hStepP with ⟨hMatch, hSp, hTls⟩
                    have hSpAlBv : ((s.sp &&& 0xf#64) == 0#64) = true := by
                      rw [hSp, sp_aligned_of_entrySp_and_off fs.entrySp st.spOffset hEntrySpAl hSpOffMod]; rfl
                    have hSpAligned : AtomSep.checkAddrSPAlignedPure (AtomSep.MachineRegs.ofState s) addr = true := by
                      rcases hAddr with ⟨rfl, _, _, _⟩ | ⟨rfl | rfl, _, _, _⟩ <;>
                        simpa [AtomSep.checkAddrSPAlignedPure, AtomSep.checkRegSPAlignedPure,
                          _root_.Arm64.AddrMode.baseReg, AtomSep.MachineRegs.ofState,
                          AtomSep.MachineRegs.spAligned] using hSpAlBv
                    let ea := fs.entrySp + intToBv64 eaOff
                    have hSpImm : s.sp + imm = fs.entrySp + intToBv64 (st.spOffset + imm.toInt) := by
                      rw [hSp, BitVec.add_assoc, intToBv64_add, intToBv64_toInt]
                    have hEaVal : (AtomSep.evalAddrModePure (AtomSep.MachineRegs.ofState s) addr).1 = ea := by
                      rcases hAddr with ⟨rfl, rfl, _, _⟩ | ⟨rfl | rfl, rfl, _, _⟩
                      · simp [ea, AtomSep.evalAddrModePure, AtomSep.MachineRegs.ofState,
                          AtomSep.MachineRegs.readReg64, hSp]
                      · simp [ea, AtomSep.evalAddrModePure, AtomSep.MachineRegs.ofState,
                          AtomSep.MachineRegs.readReg64, hSpImm]
                      · simp [ea, AtomSep.evalAddrModePure, AtomSep.MachineRegs.ofState,
                          AtomSep.MachineRegs.readReg64, hSpImm]
                    have hEa8 : fs.entrySp + intToBv64 (eaOff + 8) = ea + 8#64 := by
                      simp only [ea, intToBv64_add, BitVec.add_assoc]; rfl
                    ipm have hCr16 consuming [hCredSaved, hCredLocal] by arm64_memCred8_pair lm
                    let rb := AtomSep.MachineRegs.ofState s
                    let rb1 := AtomSep.applyAddrWritebackPure rb (AtomSep.evalAddrModePure rb addr).2
                    have hRb1Eq : rb1 = if isPost then rb.writeReg64 .sp (s.sp + imm) else rb := by
                      rcases hAddr with ⟨rfl, _, _, rfl⟩ | ⟨rfl | rfl, _, _, rfl⟩ <;>
                        simp [rb1, rb, AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
                          AtomSep.MachineRegs.ofState, AtomSep.MachineRegs.readReg64]
                    let vLocal : BitVec 64 := AsmCore.word64OfBytesLE bsLocal 0
                    let env' := Val.decodeLE .w64 bsLocal :: Val.int .w64 localEa :: env
                    let fs0 : FrameState Arm64Loc := { fs with spOffset := st.spOffset }
                    let fs1 : FrameState Arm64Loc := { fs with spOffset := newSpOff }
                    -- Common register-state properties for any loaded 64-bit saved value `vSaved`.
                    have hStateProps : ∀ (vSaved : BitVec 64),
                        let v1 := if savedFirst then vSaved else vLocal
                        let v2 := if savedFirst then vLocal else vSaved
                        let rb' := (rb1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2
                        let s' := arm64ApplyRegs rb' s
                        (Arm64Loc.readLoc s' lSaved = .int .w64 vSaved) ∧
                        (∀ l', l' ≠ .sp → l' ≠ lSaved →
                          (∀ lLoc, arm64GprLoc? rtLocal = some lLoc → l' ≠ lLoc) →
                          Arm64Loc.readLoc s' l' = Arm64Loc.readLoc s l') ∧
                        (isPost = false → ∀ l', l' ≠ lSaved →
                          (∀ lLoc, arm64GprLoc? rtLocal = some lLoc → l' ≠ lLoc) →
                          Arm64Loc.readLoc s' l' = Arm64Loc.readLoc s l') ∧
                        s'.sp = fs.entrySp + intToBv64 newSpOff ∧
                        @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                          lm3 env' s' := by
                      intro vSaved v1 v2 rb' s'
                      let s1 := arm64ApplyRegs rb1 s
                      have hS1NeSp : ∀ l', l' ≠ .sp → Arm64Loc.readLoc s1 l' = Arm64Loc.readLoc s l' := by
                        intro l' hNeSp
                        rw [show s1 = arm64ApplyRegs rb1 s from rfl, hRb1Eq]
                        rcases hAddr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
                        · simp only [↓reduceIte, rb, readLoc_applyRegs_writeReg64_sp, hNeSp]
                        · simp only [Bool.false_eq_true, ↓reduceIte, rb]
                          exact readLoc_arm64ApplyRegs_ofState s l'
                      have hS1NoPost : isPost = false → ∀ l', Arm64Loc.readLoc s1 l' = Arm64Loc.readLoc s l' := by
                        intro hF l'
                        rw [show s1 = arm64ApplyRegs rb1 s from rfl, hRb1Eq, hF]
                        simp only [Bool.false_eq_true, ↓reduceIte, rb]
                        exact readLoc_arm64ApplyRegs_ofState s l'
                      have hSp1 : s1.sp = fs.entrySp + intToBv64 newSpOff := by
                        rw [show s1 = arm64ApplyRegs rb1 s from rfl, hRb1Eq]
                        rcases hAddr with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
                        · simp only [↓reduceIte, rb, arm64ApplyRegs_sp, AtomSep.MachineRegs.writeReg64,
                            AtomSep.MachineRegs.ofState]
                          exact hSpImm
                        · simp only [Bool.false_eq_true, ↓reduceIte, rb, arm64ApplyRegs_sp,
                            AtomSep.MachineRegs.ofState]
                          exact hSp
                      let s2 := arm64ApplyRegs (rb1.writeReg .W64 rt1 v1) s
                      have hS2Eq : s2 = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s1).writeReg .W64 rt1 v1) s1 := by
                        simp only [s2, s1, arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
                      have hS'Eq : s' = arm64ApplyRegs ((AtomSep.MachineRegs.ofState s2).writeReg .W64 rt2 v2) s2 := by
                        simp only [s', s2, rb', arm64ApplyRegs_ofState, arm64ApplyRegs_arm64ApplyRegs]
                      have hRt1NotSp : rt1 ≠ .sp := by
                        cases savedFirst with
                        | false => exact hLocalNotSp
                        | true => exact hSavedNotSp
                      have hRt2NotSp : rt2 ≠ .sp := by
                        cases savedFirst with
                        | false => exact hSavedNotSp
                        | true => exact hLocalNotSp
                      have hSp' : s'.sp = fs.entrySp + intToBv64 newSpOff := by
                        rw [hS'Eq, arm64ApplyRegs_sp, writeReg_ofState_sp_pres s2 .W64 rt2 v2 hRt2NotSp,
                          hS2Eq, arm64ApplyRegs_sp, writeReg_ofState_sp_pres s1 .W64 rt1 v1 hRt1NotSp]
                        exact hSp1
                      have hReadS' : ∀ l',
                          Arm64Loc.readLoc s' l' =
                            if l' = lSaved then .int .w64 vSaved
                            else match arm64GprLoc? rtLocal with
                              | some lLoc => if l' = lLoc then .int .w64 vLocal else Arm64Loc.readLoc s1 l'
                              | none => Arm64Loc.readLoc s1 l' := by
                        intro l'
                        have hLocalNeSaved : ∀ lLoc, arm64GprLoc? rtLocal = some lLoc → lLoc ≠ lSaved := by
                          intro lLoc hLL hEq
                          subst hEq
                          exact hRtNe (arm64GprLoc?_inj hLocSaved hLL)
                        cases savedFirst with
                        | true =>
                            dsimp only [rtSaved, rtLocal] at hLocSaved hRtNe hLocalNotSp hSavedNotSp hLocalNeSaved
                            change Arm64Loc.readLoc s' l' = _
                            rw [hS'Eq]
                            cases hLocLocal : arm64GprLoc? rt2 with
                            | none =>
                                have hNoop : (AtomSep.MachineRegs.ofState s2).writeReg .W64 rt2 v2 =
                                    AtomSep.MachineRegs.ofState s2 :=
                                  writeReg_xzr_eq _ .W64 rt2 v2 hLocLocal hLocalNotSp
                                rw [hNoop, readLoc_arm64ApplyRegs_ofState, hS2Eq,
                                  readLoc_applyRegs_writeReg_gpr s1 .W64 rt1 v1 lSaved hLocSaved l']
                                simp [v1, rtLocal, hLocLocal]
                            | some lLoc =>
                                rw [readLoc_applyRegs_writeReg_gpr s2 .W64 rt2 v2 lLoc hLocLocal l',
                                  hS2Eq, readLoc_applyRegs_writeReg_gpr s1 .W64 rt1 v1 lSaved hLocSaved l']
                                by_cases hEqS : l' = lSaved
                                · subst hEqS
                                  have hNeLoc : l' ≠ lLoc := (hLocalNeSaved lLoc hLocLocal).symm
                                  simp [hNeLoc, v1]
                                · simp [hEqS, v2, rtLocal, hLocLocal]
                        | false =>
                            dsimp only [rtSaved, rtLocal] at hLocSaved hRtNe hLocalNotSp hSavedNotSp hLocalNeSaved
                            change Arm64Loc.readLoc s' l' = _
                            rw [hS'Eq, readLoc_applyRegs_writeReg_gpr s2 .W64 rt2 v2 lSaved hLocSaved l']
                            by_cases hEqS : l' = lSaved
                            · simp [hEqS, v2]
                            · simp only [hEqS, ↓reduceIte]
                              rw [hS2Eq]
                              cases hLocLocal : arm64GprLoc? rt1 with
                              | none =>
                                  have hNoop : (AtomSep.MachineRegs.ofState s1).writeReg .W64 rt1 v1 =
                                      AtomSep.MachineRegs.ofState s1 :=
                                    writeReg_xzr_eq _ .W64 rt1 v1 hLocLocal hLocalNotSp
                                  rw [hNoop, readLoc_arm64ApplyRegs_ofState]
                                  simp [rtLocal, hLocLocal]
                              | some lLoc =>
                                  rw [readLoc_applyRegs_writeReg_gpr s1 .W64 rt1 v1 lLoc hLocLocal l']
                                  simp [v1, rtLocal, hLocLocal]
                      have hReadSaved : Arm64Loc.readLoc s' lSaved = .int .w64 vSaved := by
                        rw [hReadS' lSaved]; simp
                      have hReadOtherNeSp : ∀ l', l' ≠ .sp → l' ≠ lSaved →
                          (∀ lLoc, arm64GprLoc? rtLocal = some lLoc → l' ≠ lLoc) →
                          Arm64Loc.readLoc s' l' = Arm64Loc.readLoc s l' := by
                        intro l' hNeSp hNeS hNeL
                        rw [hReadS' l']
                        simp only [hNeS, ↓reduceIte]
                        cases hLL : arm64GprLoc? rtLocal with
                        | none => exact hS1NeSp l' hNeSp
                        | some lLoc =>
                            simp only [hNeL lLoc hLL, ↓reduceIte]
                            exact hS1NeSp l' hNeSp
                      have hReadOtherNoPost : isPost = false → ∀ l', l' ≠ lSaved →
                          (∀ lLoc, arm64GprLoc? rtLocal = some lLoc → l' ≠ lLoc) →
                          Arm64Loc.readLoc s' l' = Arm64Loc.readLoc s l' := by
                        intro hF l' hNeS hNeL
                        rw [hReadS' l']
                        simp only [hNeS, ↓reduceIte]
                        cases hLL : arm64GprLoc? rtLocal with
                        | none => exact hS1NoPost hF l'
                        | some lLoc =>
                            simp only [hNeL lLoc hLL, ↓reduceIte]
                            exact hS1NoPost hF l'
                      have hMatchShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                          (LocMap.shift st.locMap 2) env' s := by
                        have hEqEnv : env' = [Val.decodeLE .w64 bsLocal, Val.int .w64 localEa] ++ env := rfl
                        rw [hEqEnv]
                        exact @LocMap.envMatches_shift _ Arm64Loc arm64LocDecEq _ _ _
                          [Val.decodeLE .w64 bsLocal, Val.int .w64 localEa] _ hMatch
                      have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                          lm3 env' s' := by
                        have hLm2Match : ∀ l' v, @LocMap.lookup Arm64Loc arm64LocDecEq lm2 l' = some v →
                            (∀ lLoc, arm64GprLoc? rtLocal = some lLoc → l' ≠ lLoc) →
                            Arm64Loc.readLoc s' l' = envGet env' v := by
                          intro l' v hLu hNeL
                          rcases hAddr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
                          · simp only [lm2, ↓reduceIte] at hLu
                            by_cases hEqSp : l' = .sp
                            · subst hEqSp; rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
                            · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEqSp] at hLu
                              by_cases hEqS : l' = lSaved
                              · subst hEqS; simp only [lm1] at hLu
                                rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
                              · simp only [lm1] at hLu
                                rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEqS] at hLu
                                simp only [lm0, hSt1Loc] at hLu
                                rw [hReadOtherNeSp l' hEqSp hEqS hNeL]
                                exact hMatchShift l' v hLu
                          · simp only [lm2, Bool.false_eq_true, ↓reduceIte] at hLu
                            by_cases hEqS : l' = lSaved
                            · subst hEqS; simp only [lm1] at hLu
                              rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hLu; cases hLu
                            · simp only [lm1] at hLu
                              rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hEqS] at hLu
                              simp only [lm0, hSt1Loc] at hLu
                              rw [hReadOtherNoPost rfl l' hEqS hNeL]
                              exact hMatchShift l' v hLu
                        cases hRtLoc : rtLocal with
                        | sp => simp [hRtLoc, checkGprWriteUpdate] at hUpd
                        | xzr =>
                            simp only [hRtLoc, checkGprWriteUpdate, Option.some.injEq] at hUpd
                            subst hUpd
                            intro l' v hLu
                            exact hLm2Match l' v hLu (by intro lLoc hLL; simp [hRtLoc, arm64GprLoc?] at hLL)
                        | gpr idx =>
                            simp only [hRtLoc, checkGprWriteUpdate] at hUpd
                            cases hLL : arm64GprLoc? (.gpr idx) with
                            | none =>
                                simp only [hLL, Option.some.injEq] at hUpd
                                subst hUpd
                                intro l' v hLu
                                exact hLm2Match l' v hLu (by intro lLoc hLL'; rw [hRtLoc, hLL] at hLL'; cases hLL')
                            | some lLoc =>
                                simp only [hLL] at hUpd
                                split at hUpd
                                · simp only [Option.some.injEq] at hUpd
                                  subst hUpd
                                  have hLocNeS : lLoc ≠ lSaved := by
                                    intro hEq; subst hEq
                                    have hLL' : arm64GprLoc? rtLocal = some lLoc := by rw [hRtLoc]; exact hLL
                                    exact hRtNe (arm64GprLoc?_inj hLocSaved hLL')
                                  intro l' v hLu
                                  by_cases hEqLoc : l' = lLoc
                                  · subst hEqLoc
                                    rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hLu
                                    injection hLu with hV; subst hV
                                    rw [hReadS' l']
                                    simp only [hLocNeS, ↓reduceIte, hRtLoc, hLL]
                                    rfl
                                  · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hEqLoc] at hLu
                                    exact hLm2Match l' v hLu (by
                                      intro lLoc' hLL'
                                      rw [hRtLoc, hLL] at hLL'
                                      cases hLL'; exact hEqLoc)
                                · cases hUpd
                      exact ⟨hReadSaved, hReadOtherNeSp, hReadOtherNoPost, hSp', hMatch'⟩
                    -- Extract `canClobberLoc` for `rtLocal` when it is a GPR.
                    have hLocalSafePres : ∀ lLoc, arm64GprLoc? rtLocal = some lLoc →
                        @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap lLoc = false := by
                      intro lLoc hLL
                      cases hRtLoc : rtLocal with
                      | sp | xzr => rw [hRtLoc] at hLL; simp [arm64GprLoc?] at hLL
                      | gpr idx =>
                          rw [hRtLoc] at hLL
                          simp only [hRtLoc, checkGprWriteUpdate, hLL] at hUpd
                          split at hUpd
                          · rename_i hClob; exact (canClobberLoc_split hClob).1
                          · cases hUpd
                    have hLocalSafeRet : ∀ lLoc, arm64GprLoc? rtLocal = some lLoc →
                        @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [lLoc] = true := by
                      intro lLoc hLL
                      cases hRtLoc : rtLocal with
                      | sp | xzr => rw [hRtLoc] at hLL; simp [arm64GprLoc?] at hLL
                      | gpr idx =>
                          rw [hRtLoc] at hLL
                          simp only [hRtLoc, checkGprWriteUpdate, hLL] at hUpd
                          split at hUpd
                          · rename_i hClob; exact (canClobberLoc_split hClob).2
                          · cases hUpd
                    -- Helper to step hardware `LDP` for any 64-bit saved value `vSaved`.
                    have hStepPair : ∀ (vSaved : BitVec 64) (R : AtomSep.SepProp),
                        let bsSaved := AsmCore.leBytes64 vSaved
                        let v1 := if savedFirst then vSaved else vLocal
                        let v2 := if savedFirst then vLocal else vSaved
                        let rb' := (rb1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2
                        let s' := arm64ApplyRegs rb' s
                        let tr' := tr ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]
                        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                          arm64DecodedAt pc (.ldp .W64 false rt1 rt2 addr) ∗
                          (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 16) ∗
                          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                          AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full bsSaved ∗
                          AtomSep.ptsTo localEa dqLocal bsLocal ∗ R) ⊢
                        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                          ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                            AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full bsSaved ∗
                            AtomSep.ptsTo localEa dqLocal bsLocal) ∗ R) := by
                      intro vSaved R bsSaved v1 v2 rb' s' tr'
                      have hLenSaved : bsSaved.length = 8 := rfl
                      have hDecSaved : AsmCore.word64OfBytesLE bsSaved 0 = vSaved := by
                        simp [bsSaved]
                      cases savedFirst with
                      | true =>
                          have hStep := arm64_ldp64_pair_wp_2dq useTpidr lm (onExit := onExit)
                            (pc := pc) (ea := ea) (rt1 := rt1) (rt2 := rt2) (addr := addr)
                            (s := s) (dq1 := .full) (dq2 := dqLocal)
                            (bs1 := bsSaved) (bs2 := bsLocal) (tr := tr)
                            hSpAligned hEaVal hLenSaved hLenLocal
                          simp only [hDecSaved] at hStep
                          have hPtsS : AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full bsSaved =
                              AtomSep.ptsTo ea .full bsSaved := rfl
                          have hPtsL : AtomSep.ptsTo localEa dqLocal bsLocal =
                              AtomSep.ptsTo (ea + 8#64) dqLocal bsLocal := by
                            simp only [localEa, lOff, ↓reduceIte, hEa8]
                          exact arm64_wpAtEffAt_conseq_frame (R := R)
                            (by rw [hPtsS, hPtsL]; cases lm <;> (dsimp only [v1, v2, rb', s', tr', rb1, rb, vLocal]; sep_perm))
                            hStep
                            (by rw [hPtsS, hPtsL]; cases lm <;> (dsimp only [v1, v2, rb', s', tr', rb1, rb, vLocal]; sep_perm))
                      | false =>
                          have hStep := arm64_ldp64_pair_wp_2dq useTpidr lm (onExit := onExit)
                            (pc := pc) (ea := ea) (rt1 := rt1) (rt2 := rt2) (addr := addr)
                            (s := s) (dq1 := dqLocal) (dq2 := .full)
                            (bs1 := bsLocal) (bs2 := bsSaved) (tr := tr)
                            hSpAligned hEaVal hLenLocal hLenSaved
                          simp only [hDecSaved] at hStep
                          have hPtsS : AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full bsSaved =
                              AtomSep.ptsTo (ea + 8#64) .full bsSaved := by
                            simp only [sOff, Bool.false_eq_true, ↓reduceIte, hEa8]
                          have hPtsL : AtomSep.ptsTo localEa dqLocal bsLocal =
                              AtomSep.ptsTo ea dqLocal bsLocal := rfl
                          exact arm64_wpAtEffAt_conseq_frame (R := R)
                            (by rw [hPtsS, hPtsL]; cases lm <;> (dsimp only [v1, v2, rb', s', tr', rb1, rb, vLocal]; sep_perm))
                            hStep
                            (by rw [hPtsS, hPtsL]; cases lm <;> (dsimp only [v1, v2, rb', s', tr', rb1, rb, vLocal]; sep_perm))
                    -- Split on whether `reloadSingleReg` reloaded `x30` (return address) or a callee-saved register.
                    simp only [reloadSingleReg, hLocSaved] at hRel
                    split at hRel
                    · rename_i hCond
                      cases hRel
                      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCond
                      rcases hCond with ⟨⟨hNoSlot, hLocX30⟩, hRetSpilled⟩
                      have hRetEqSp : st.retState = .spilled sOff .w64 :=
                        savedLocState_beq_spilled hRetSpilled
                      subst hLocX30
                      let vSaved := fs.retAddr
                      let bsSaved := AsmCore.leBytes64 vSaved
                      let v1 := if savedFirst then vSaved else vLocal
                      let v2 := if savedFirst then vLocal else vSaved
                      let rb' := (rb1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2
                      let s' := arm64ApplyRegs rb' s
                      let tr' := tr ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]
                      obtain ⟨hReadSaved, hReadOtherNeSp, hReadOtherNoPost, hSp', hMatch'⟩ := hStateProps vSaved
                      have hRetToPts : retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ⊢
                          AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full bsSaved := by
                        rw [hRetEqSp]
                        simp only [retAddrRes, hNoSlot, Bool.false_eq_true, ↓reduceIte,
                          Val.encodeLE, Val.as64, fs0, bsSaved, vSaved]
                        exact AtomSep.Entails.rfl
                      ipm have hPtsSaved consuming hRet by hRetToPts
                      have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1 st.savedMap s' =
                          PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s :=
                        (preservedMap_interp_spOffset_indep fs newSpOff st.spOffset st.savedMap s').trans <|
                          preservedMap_interp_ext_state fs0 st.savedMap s s' (fun l' hIn => by
                            have hNeX30 : l' ≠ .x30 := by
                              intro hEq; subst hEq; rw [hIn] at hNotIn; cases hNotIn
                            have hNeLoc : ∀ lLoc, arm64GprLoc? rtLocal = some lLoc → l' ≠ lLoc := by
                              intro lLoc hLL hEq; subst hEq
                              have hF := hLocalSafePres l' hLL; rw [hIn] at hF; cases hF
                            by_cases hEqSp : l' = .sp
                            · subst hEqSp
                              rcases hAddr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
                              · have hF := hSpNotIn rfl; rw [hIn] at hF; cases hF
                              · exact hReadOtherNoPost rfl .sp hNeX30 hNeLoc
                            · exact hReadOtherNeSp l' hEqSp hNeX30 hNeLoc)
                      have hPost :
                          ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                            AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full bsSaved ∗
                            AtomSep.ptsTo localEa dqLocal bsLocal) ∗
                           (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                            (AtomSep.ptsTo localEa dqLocal bsLocal -∗
                              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env' k))) ⊢
                          (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                            ∃ₛ bsS : List (BitVec 8),
                              ⌜bsS.length = 8⌝ ∗
                              L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs1 lm3 st.savedMap .inReg env2 tr1 s1 ∗
                              AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full bsS ∗
                              wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env2 k) := by
                        ipm enter as [[hSt', hLeak', hPS, hPL], [hPres0, hWL]]
                        ipm have hK consuming [hWL, hPL] by AtomSep.sepImp_mp _ _
                        ipm goal exists s'
                        ipm goal exists env'
                        ipm goal exists tr'
                        ipm goal exists bsSaved
                        dsimp only [L1StepRel, FrameState.currentSp]
                        rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                          arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn, hPresEq]
                        simp only [retAddrRes, hNoSlot, Bool.false_eq_true, ↓reduceIte,
                          arm64L0Machine_lrLoc?, arm64L0Machine_readLoc, arm64V4Arch_logic_pure]
                        ipm frame!
                      have hMain := L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr)
                        AtomSep.Entails.rfl
                        (hStepPair vSaved (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0 st.savedMap s ∗
                          (AtomSep.ptsTo localEa dqLocal bsLocal -∗
                            wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env' k)))
                        hPost
                      ipm goal apply by hMain
                      cases lm <;> (dsimp only [fs0, fs1, env']; ipm frame!)
                    · split at hRel
                      · rename_i _ hLu
                        cases hRel
                        have hLuEq := optSavedLocState_beq_spilled hLu
                        have hTyL : (fs.savedPreserved lSaved).ty = .int .w64 := by
                          rw [hSavedTy lSaved, locTy_of_arm64GprLoc? hLocSaved]
                        have hSavedInt : ∃ val : BitVec 64, fs.savedPreserved lSaved = .int .w64 val := by
                          cases hV : fs.savedPreserved lSaved with
                          | int w v =>
                              rw [hV] at hTyL
                              cases w <;> simp [Val.ty] at hTyL
                              exact ⟨v, rfl⟩
                          | v128 _ => rw [hV] at hTyL; simp [Val.ty] at hTyL
                          | bool _ => rw [hV] at hTyL; simp [Val.ty] at hTyL
                        rcases hSavedInt with ⟨vSaved, hValEq⟩
                        let bsSaved := AsmCore.leBytes64 vSaved
                        let v1 := if savedFirst then vSaved else vLocal
                        let v2 := if savedFirst then vLocal else vSaved
                        let rb' := (rb1.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2
                        let s' := arm64ApplyRegs rb' s
                        let tr' := tr ++ [.pc pc, .memRead ea 8, .memRead (ea + 8#64) 8]
                        obtain ⟨hReadSaved, hReadOtherNeSp, hReadOtherNoPost, hSp', hMatch'⟩ := hStateProps vSaved
                        have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc fs1 st.retState s' =
                            retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s :=
                          (retAddrRes_spOffset_indep cc fs newSpOff st.spOffset st.retState s').trans <|
                            retAddrRes_ext_state cc fs0 st.retState s s' (fun hC hRetIn => by
                              have hNeS : Arm64Loc.x30 ≠ lSaved := by
                                intro hEq; subst hEq; simp [retAddrDisjoint, hC, hRetIn] at hRetD
                              have hNeL : ∀ lLoc, arm64GprLoc? rtLocal = some lLoc → Arm64Loc.x30 ≠ lLoc := by
                                intro lLoc hLL hEq; subst hEq
                                have hD := hLocalSafeRet .x30 hLL
                                simp [retAddrDisjoint, hC, hRetIn] at hD
                              exact hReadOtherNeSp .x30 (by intro h; cases h) hNeS hNeL)
                        have hBorrow := preservedMap_reload_borrow useTpidr fs0 st.savedMap lSaved sOff s s'
                          hLuEq hNotIn
                          (fun l' hNeS hIn' => by
                            have hNeL : ∀ lLoc, arm64GprLoc? rtLocal = some lLoc → l' ≠ lLoc := by
                              intro lLoc hLL hEq; subst hEq
                              have hF := hLocalSafePres l' hLL; rw [hIn'] at hF; cases hF
                            by_cases hEqSp : l' = .sp
                            · subst hEqSp
                              rcases hAddr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
                              · have hF := hSpNotIn rfl; rw [hIn'] at hF; cases hF
                              · exact hReadOtherNoPost rfl .sp hNeS hNeL
                            · exact hReadOtherNeSp l' hEqSp hNeS hNeL)
                          (by rw [hValEq]; exact hReadSaved)
                        have hEncEq : Val.encodeLE .w64 (fs0.savedPreserved lSaved) = bsSaved := by
                          simp [fs0, hValEq, Val.encodeLE, Val.as64, bsSaved]
                        rw [hEncEq] at hBorrow
                        ipm have [hPres1, hPtsSaved] consuming hPres by hBorrow
                        have hPresSpIndep :
                            PreservedMap.interp (arm64L0MachineOpt useTpidr) fs1
                              (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap lSaved .inReg) s' =
                            PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0
                              (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap lSaved .inReg) s' :=
                          preservedMap_interp_spOffset_indep fs newSpOff st.spOffset _ s'
                        have hPost :
                            ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
                              AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full bsSaved ∗
                              AtomSep.ptsTo localEa dqLocal bsLocal) ∗
                             (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0
                                (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap lSaved .inReg) s' ∗
                              retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                              (AtomSep.ptsTo localEa dqLocal bsLocal -∗
                                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env' k))) ⊢
                            (∃ₛ s1 : _root_.Arm64.State, ∃ₛ env2 : List Val, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
                              ∃ₛ bsS : List (BitVec 8),
                                ⌜bsS.length = 8⌝ ∗
                                L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs1 lm3
                                  (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap lSaved .inReg)
                                  st.retState env2 tr1 s1 ∗
                                AtomSep.ptsTo (fs.entrySp + intToBv64 sOff) .full bsS ∗
                                wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env2 k) := by
                          ipm enter as [[hSt', hLeak', hPS, hPL], [hPres', hRet0, hWL]]
                          ipm have hK consuming [hWL, hPL] by AtomSep.sepImp_mp _ _
                          ipm goal exists s'
                          ipm goal exists env'
                          ipm goal exists tr'
                          ipm goal exists bsSaved
                          dsimp only [L1StepRel, FrameState.currentSp]
                          rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepConj,
                            arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64L0Machine_stateOwn,
                            hPresSpIndep, hRetEq]
                          ipm frame!
                        have hMain := L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr)
                          AtomSep.Entails.rfl
                          (hStepPair vSaved
                            (PreservedMap.interp (arm64L0MachineOpt useTpidr) fs0
                              (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap lSaved .inReg) s' ∗
                             retAddrRes (arm64L0MachineOpt useTpidr) cc fs0 st.retState s ∗
                             (AtomSep.ptsTo localEa dqLocal bsLocal -∗
                               wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest0 env' k)))
                          hPost
                        ipm goal apply by hMain
                        cases lm <;> (dsimp only [fs0, fs1, env']; ipm frame!)
                      · cases hRel

public section

/-- Soundness of mixed 64-bit `STP` (`checkArm64MixedStpSpill`) over `arm64L0MachineOpt useTpidr`:
    consumes one carved 8-byte `.saved` stack slot (`wpWritable`) plus the local-store prefix of
    `remOps` (`allocaAddr 0` + optional `const 0` for `xzr` + `store .w64`), steps hardware `STP`,
    transitions the spilled callee-saved/`x30` register to `.spilled`, and preserves the remaining
    block ops `opsRest`. -/
public theorem checkArm64MixedStpSpill_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx) (localBaseOff : Int)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (savedEaOff : Int) (remOps opsRest : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hChk : checkArm64MixedStpSpill cc localBaseOff insn st remOps = some (savedEaOff, st', opsRest))
    (hAb : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hEntrySpAl : fs.entrySp.toNat % 16 = 0) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 savedEaOff) 8 ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest env' k) := by
  unfold checkArm64MixedStpSpill at hChk
  split at hChk
  · cases hChk
  · rename_i hSpModNot
    have hSpOffMod : st.spOffset % 16 = 0 := by
      cases hD : decide (st.spOffset % 16 = 0)
      · exfalso; exact hSpModNot (by simp [hD])
      · exact of_decide_eq_true hD
    cases insn with
    | stp w rt1 rt2 addr =>
        cases w with
        | W32 => simp at hChk
        | W64 =>
            dsimp only at hChk
            have hAddrCase : ∃ (imm : BitVec 64) (eaOff newSpOff : Int) (isPre : Bool),
                ((addr = .PreIndex .sp imm ∧ newSpOff = st.spOffset + imm.toInt ∧ isPre = true) ∨
                 ((addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                   newSpOff = st.spOffset ∧ isPre = false)) ∧
                eaOff = st.spOffset + imm.toInt ∧
                (isPre = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                ((checkArm64MixedStpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPre st remOps =
                    some (savedEaOff, st', opsRest)) ∨
                 (checkArm64MixedStpHalf cc localBaseOff rt2 rt1 (eaOff + 8) eaOff newSpOff isPre st remOps =
                    some (savedEaOff, st', opsRest))) := by
              cases addr with
              | PreIndex base imm =>
                  cases base with
                  | sp =>
                      simp only [Bool.true_and] at hChk
                      split at hChk
                      · cases hChk
                      · rename_i hNotSp
                        have hSpF : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false := by
                          cases h : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp
                          · rfl
                          · exact absurd h hNotSp
                        cases h1 : checkArm64MixedStpHalf cc localBaseOff rt1 rt2
                            (st.spOffset + imm.toInt) (st.spOffset + imm.toInt + 8)
                            (st.spOffset + imm.toInt) true st remOps with
                        | some r =>
                            simp only [h1, Option.some.injEq] at hChk; subst hChk
                            exact ⟨imm, st.spOffset + imm.toInt, st.spOffset + imm.toInt, true,
                              Or.inl ⟨rfl, rfl, rfl⟩, rfl, fun _ => hSpF, Or.inl h1⟩
                        | none =>
                            simp only [h1] at hChk
                            exact ⟨imm, st.spOffset + imm.toInt, st.spOffset + imm.toInt, true,
                              Or.inl ⟨rfl, rfl, rfl⟩, rfl, fun _ => hSpF, Or.inr hChk⟩
                  | _ => simp at hChk
              | Offset base imm =>
                  cases base with
                  | sp =>
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hChk
                      cases h1 : checkArm64MixedStpHalf cc localBaseOff rt1 rt2
                          (st.spOffset + imm.toInt) (st.spOffset + imm.toInt + 8)
                          st.spOffset false st remOps with
                      | some r =>
                          simp only [h1, Option.some.injEq] at hChk; subst hChk
                          exact ⟨imm, st.spOffset + imm.toInt, st.spOffset, false,
                            Or.inr ⟨Or.inl rfl, rfl, rfl⟩, rfl, (fun h => by cases h), Or.inl h1⟩
                      | none =>
                          simp only [h1] at hChk
                          exact ⟨imm, st.spOffset + imm.toInt, st.spOffset, false,
                            Or.inr ⟨Or.inl rfl, rfl, rfl⟩, rfl, (fun h => by cases h), Or.inr hChk⟩
                  | _ => simp at hChk
              | UnscaledOffset base imm =>
                  cases base with
                  | sp =>
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hChk
                      cases h1 : checkArm64MixedStpHalf cc localBaseOff rt1 rt2
                          (st.spOffset + imm.toInt) (st.spOffset + imm.toInt + 8)
                          st.spOffset false st remOps with
                      | some r =>
                          simp only [h1, Option.some.injEq] at hChk; subst hChk
                          exact ⟨imm, st.spOffset + imm.toInt, st.spOffset, false,
                            Or.inr ⟨Or.inr rfl, rfl, rfl⟩, rfl, (fun h => by cases h), Or.inl h1⟩
                      | none =>
                          simp only [h1] at hChk
                          exact ⟨imm, st.spOffset + imm.toInt, st.spOffset, false,
                            Or.inr ⟨Or.inr rfl, rfl, rfl⟩, rfl, (fun h => by cases h), Or.inr hChk⟩
                  | _ => simp at hChk
              | _ => simp at hChk
            rcases hAddrCase with ⟨imm, eaOff, newSpOff, isPre, hAddr, hEaOff, hSpNotIn, hHalf | hHalf⟩
            · exact arm64_mixed_stp_half_sound useTpidr lm ctx cfg cc envCtx localBaseOff onExit
                pc rt1 rt2 imm addr eaOff newSpOff isPre true st st' savedEaOff remOps opsRest
                fs env tr s k hAddr hEaOff hSpOffMod hSpNotIn hAb hEntrySpAl hHalf
            · exact arm64_mixed_stp_half_sound useTpidr lm ctx cfg cc envCtx localBaseOff onExit
                pc rt1 rt2 imm addr eaOff newSpOff isPre false st st' savedEaOff remOps opsRest
                fs env tr s k hAddr hEaOff hSpOffMod hSpNotIn hAb hEntrySpAl hHalf
    | _ => simp at hChk

public theorem checkArm64MixedStpSpill_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx) (localBaseOff : Int)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (savedEaOff : Int) (remOps opsRest : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hChk : checkArm64MixedStpSpill cc localBaseOff insn st remOps = some (savedEaOff, st', opsRest))
    (hAb : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hEntrySpAl : fs.entrySp.toNat % 16 = 0) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 savedEaOff) 8 ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env k) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest env' k) :=
  checkArm64MixedStpSpill_soundOpt true lm ctx cfg cc envCtx localBaseOff onExit pc insn
    st st' savedEaOff remOps opsRest fs env tr s k hChk hAb hEntrySpAl

/-- Soundness of mixed 64-bit `LDP` (`checkArm64MixedLdpReload`) over `arm64L0MachineOpt useTpidr`:
    borrows the `.spilled` 8-byte stack slot from `PreservedMap.interp` or `retAddrRes` and consumes
    the local-load prefix of `remOps` (`allocaAddr 0` + `load .w64`), steps hardware `LDP`,
    restores the callee-saved/`x30` register to `.inReg`, binds the local destination register in
    `locMap`, returns ownership of the released `.saved` slot, and preserves `opsRest`. -/
public theorem checkArm64MixedLdpReload_soundOpt
    (useTpidr : Bool) (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx) (localBaseOff : Int)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (savedEaOff : Int) (remOps opsRest : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hChk : checkArm64MixedLdpReload cc localBaseOff insn st remOps = some (savedEaOff, st', opsRest))
    (hAb : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hEntrySpAl : fs.entrySp.toNat % 16 = 0)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) :
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env k) ⊢
    (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bsSaved : List (BitVec 8),
          ⌜bsSaved.length = 8⌝ ∗
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 savedEaOff) .full bsSaved ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest env' k) := by
  unfold checkArm64MixedLdpReload at hChk
  split at hChk
  · cases hChk
  · rename_i hSpModNot
    have hSpOffMod : st.spOffset % 16 = 0 := by
      cases hD : decide (st.spOffset % 16 = 0)
      · exfalso; exact hSpModNot (by simp [hD])
      · exact of_decide_eq_true hD
    cases insn with
    | ldp w signed rt1 rt2 addr =>
        cases w with
        | W32 => simp at hChk
        | W64 =>
            cases signed with
            | true => simp at hChk
            | false =>
                dsimp only at hChk
                split at hChk
                · cases hChk
                · rename_i hNotEq
                  have hNe : rt1 ≠ rt2 := by
                    intro hEq; exact hNotEq (decide_eq_true hEq)
                  have hAddrCase : ∃ (imm : BitVec 64) (eaOff newSpOff : Int) (isPost : Bool),
                      ((addr = .PostIndex .sp imm ∧ eaOff = st.spOffset ∧
                          newSpOff = st.spOffset + imm.toInt ∧ isPost = true) ∨
                       ((addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
                          eaOff = st.spOffset + imm.toInt ∧ newSpOff = st.spOffset ∧ isPost = false)) ∧
                      (isPost = true → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false) ∧
                      ((checkArm64MixedLdpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPost st remOps =
                          some (savedEaOff, st', opsRest)) ∨
                       (checkArm64MixedLdpHalf cc localBaseOff rt2 rt1 (eaOff + 8) eaOff newSpOff isPost st remOps =
                          some (savedEaOff, st', opsRest))) := by
                    cases addr with
                    | PostIndex base imm =>
                        cases base with
                        | sp =>
                            simp only [Bool.true_and] at hChk
                            split at hChk
                            · cases hChk
                            · rename_i hNotSp
                              have hSpF : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false := by
                                cases h : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp
                                · rfl
                                · exact absurd h hNotSp
                              cases h1 : checkArm64MixedLdpHalf cc localBaseOff rt1 rt2
                                  st.spOffset (st.spOffset + 8)
                                  (st.spOffset + imm.toInt) true st remOps with
                              | some r =>
                                  simp only [h1, Option.some.injEq] at hChk; subst hChk
                                  exact ⟨imm, st.spOffset, st.spOffset + imm.toInt, true,
                                    Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => hSpF, Or.inl h1⟩
                              | none =>
                                  simp only [h1] at hChk
                                  exact ⟨imm, st.spOffset, st.spOffset + imm.toInt, true,
                                    Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => hSpF, Or.inr hChk⟩
                        | _ => simp at hChk
                    | Offset base imm =>
                        cases base with
                        | sp =>
                            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hChk
                            cases h1 : checkArm64MixedLdpHalf cc localBaseOff rt1 rt2
                                (st.spOffset + imm.toInt) (st.spOffset + imm.toInt + 8)
                                st.spOffset false st remOps with
                            | some r =>
                                simp only [h1, Option.some.injEq] at hChk; subst hChk
                                exact ⟨imm, st.spOffset + imm.toInt, st.spOffset, false,
                                  Or.inr ⟨Or.inl rfl, rfl, rfl, rfl⟩, (fun h => by cases h), Or.inl h1⟩
                            | none =>
                                simp only [h1] at hChk
                                exact ⟨imm, st.spOffset + imm.toInt, st.spOffset, false,
                                  Or.inr ⟨Or.inl rfl, rfl, rfl, rfl⟩, (fun h => by cases h), Or.inr hChk⟩
                        | _ => simp at hChk
                    | UnscaledOffset base imm =>
                        cases base with
                        | sp =>
                            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hChk
                            cases h1 : checkArm64MixedLdpHalf cc localBaseOff rt1 rt2
                                (st.spOffset + imm.toInt) (st.spOffset + imm.toInt + 8)
                                st.spOffset false st remOps with
                            | some r =>
                                simp only [h1, Option.some.injEq] at hChk; subst hChk
                                exact ⟨imm, st.spOffset + imm.toInt, st.spOffset, false,
                                  Or.inr ⟨Or.inr rfl, rfl, rfl, rfl⟩, (fun h => by cases h), Or.inl h1⟩
                            | none =>
                                simp only [h1] at hChk
                                exact ⟨imm, st.spOffset + imm.toInt, st.spOffset, false,
                                  Or.inr ⟨Or.inr rfl, rfl, rfl, rfl⟩, (fun h => by cases h), Or.inr hChk⟩
                        | _ => simp at hChk
                    | _ => simp at hChk
                  rcases hAddrCase with ⟨imm, eaOff, newSpOff, isPost, hAddr, hSpNotIn, hHalf | hHalf⟩
                  · exact arm64_mixed_ldp_half_sound useTpidr lm ctx cfg cc envCtx localBaseOff onExit
                      pc rt1 rt2 imm addr eaOff newSpOff isPost true st st' savedEaOff remOps opsRest
                      fs env tr s k hNe hAddr hSpOffMod hSpNotIn hAb hEntrySpAl hSavedTy hHalf
                  · exact arm64_mixed_ldp_half_sound useTpidr lm ctx cfg cc envCtx localBaseOff onExit
                      pc rt1 rt2 imm addr eaOff newSpOff isPost false st st' savedEaOff remOps opsRest
                      fs env tr s k hNe hAddr hSpOffMod hSpNotIn hAb hEntrySpAl hSavedTy hHalf
    | _ => simp at hChk

public theorem checkArm64MixedLdpReload_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cfg : Arm64CallCfg)
    (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx) (localBaseOff : Int)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr)
    (st st' : Arm64StepState) (savedEaOff : Int) (remOps opsRest : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp)
    (hChk : checkArm64MixedLdpReload cc localBaseOff insn st remOps = some (savedEaOff, st', opsRest))
    (hAb : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff)
    (hEntrySpAl : fs.entrySp.toNat % 16 = 0)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      (match lm with | .erased => AtomSep.emp | .traced => AtomSep.memCredits 8) ∗
      L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env k) ⊢
    arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        ∃ₛ bsSaved : List (BitVec 8),
          ⌜bsSaved.length = 8⌝ ∗
          L1StepRel arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          AtomSep.ptsTo (fs.entrySp + intToBv64 savedEaOff) .full bsSaved ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit opsRest env' k) :=
  checkArm64MixedLdpReload_soundOpt true lm ctx cfg cc envCtx localBaseOff onExit pc insn
    st st' savedEaOff remOps opsRest fs env tr s k hChk hAb hEntrySpAl hSavedTy

end

end ProofLib.Arm64.V4
