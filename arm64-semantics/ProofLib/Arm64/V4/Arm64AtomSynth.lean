/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Core.V4.L2.Raise

import ProofLib.BV.Decode

/-!
# Placement-Generic AArch64 `CodeAtom` → V4 L1/L2 Synthesizer

Synthesizes canonical `Arm64AtomHints` and `V4Fn` (L1 and L2) certificates for a placement-generic
relocatable `CodeAtom`, reusing the `@[expose]` instruction emitters from
`Arm64Rules{Alu,Flags,Mem,MemExt,Ctrl}` so the emitted `(hints, l1Fn)` passes
`checkArm64Atom atom ccTable hints l1Fn = true` by `decide +kernel` and `l2Fn := raiseFn .erased
l1Fn l2Hints` passes `checkRaise .erased l1Fn l2Hints l2Fn = true` by `decide +kernel`.

- **Automatic CFG discovery**: walks reachable instructions from offset `0`, splits basic blocks at
  branch targets and post-branch fallthroughs, and emits `dead := true` unreachable blocks at
  configured cold offsets.
- **Exact minimal block parameters**: computes defined locations via forward intersection, then runs
  an exact backward liveness fixpoint over the synthesized SSA blocks so non-entry blocks carry only
  genuinely used registers and flags.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.V4

open _root_.Arm64
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.L2

/-! ## 1. Configuration & Location Ordering -/

/-- User configuration for synthesizing V4 L1/L2 certificates from a `CodeAtom`. -/
structure Arm64AtomSynthConfig where
  fnCc : CallConvId
  frameSize : Nat
  maxCalleeStack : Nat
  chunks : List FrameChunk
  spills : List SpillSlotDesc := []
  callees : List Arm64AtomCalleeDesc := []
  dataRefs : List Arm64DataRefDesc := []
  /-- GOT reference descriptors for standalone `.adrGotPage` / `.ld64GotLo12Nc` relocations. -/
  gotRefs : List Arm64GotRefDesc := []
  indCalls : List Arm64IndCallDesc := []
  /-- Byte offsets of cold/unreachable blocks emitted as `dead := true`, `term := .unreachable`. -/
  deadOffsets : List Nat := []
  /-- Optional extra block start offsets beyond automatically discovered branch targets. -/
  extraBlockStarts : List Nat := []
  /-- Optional per-block extra architectural locations seeded via leading demonic `.undef` ops,
      keyed by block byte offset. -/
  blockUndefLocs : List (Nat × List Arm64Loc) := []
  /-- Static-ELF TLSDESC relocation descriptors. -/
  tlsDescRefs : List Arm64TlsDescRefDesc := []
  /-- Indirect call descriptors keyed by byte offset (`off` + `stackNeed`). -/
  indCallees : List Arm64IndCallDesc := []
  /-- Computed `BR rn` jump-table hints. -/
  jumpTables : List Arm64JumpTableHint := []
  /-- Relaxable GOT pair / standalone GOT-slot descriptors (`Arm64GotPairDesc`). -/
  gotPairs : List Arm64GotPairDesc := []
  /-- Tail-call callee descriptors used when the frame has `.localAlloca` chunks. -/
  tailAllocCallees : List Arm64AtomCalleeDesc := []
  /-- Indirect call/tail-call descriptors (`Arm64IndCalleeDesc`) keyed by byte offset. -/
  indCalleesExt : List Arm64IndCalleeDesc := []
  /-- Indirect tail-call descriptors used when the frame has `.localAlloca` chunks. -/
  tailAllocIndCallees : List Arm64IndCalleeDesc := []
  /-- Fused 6-instruction relative jump-table descriptors (`Arm64JumpTableDesc`). -/
  jumpTablesExt : List Arm64JumpTableDesc := []
  deriving Repr

@[expose] section
deriving instance DecidableEq for Arm64AtomSynthConfig
end

/-- Canonical total ordering on `Arm64Loc` for deterministic block-parameter lists. -/
def arm64LocRank : Arm64Loc → Nat
  | .x n => n.val
  | .sp => 31
  | .v n => 32 + n.val
  | .flagN => 64
  | .flagZ => 65
  | .flagC => 66
  | .flagV => 67

private def insertLocSorted (l : Arm64Loc) : List Arm64Loc → List Arm64Loc
  | [] => [l]
  | x :: xs =>
      if arm64LocEq l x then x :: xs
      else if arm64LocRank l < arm64LocRank x then l :: x :: xs
      else x :: insertLocSorted l xs

private def canonLocs (ls : List Arm64Loc) : List Arm64Loc :=
  ls.foldl (fun acc l => insertLocSorted l acc) []

private def insertNatSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: xs =>
      if n == x then x :: xs
      else if n < x then n :: x :: xs
      else x :: insertNatSorted n xs

private def sortDedupNat (ns : List Nat) : List Nat :=
  ns.foldl (fun acc n => insertNatSorted n acc) []

private def allocasOfChunks : List FrameChunk → List AllocaSlot
  | [] => []
  | .localAlloca _ sz :: cs => { size := sz, align := 8 } :: allocasOfChunks cs
  | _ :: cs => allocasOfChunks cs

/-! ## 2. Single-Instruction L1 Op Emitters -/

private def finishAluGprSynth (cc : CallConv Arm64Loc) (rd : Reg) (st : Arm64StepState)
    (expOps? : Option (List Op)) : Option (List Op × Arm64StepState) :=
  if arm64IsZr rd then
    some ([], st)
  else
    match arm64GprLoc? rd, expOps? with
    | some dst, some expOps =>
        if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst &&
            @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] then
          some (expOps, { st with
            locMap := @LocMap.set Arm64Loc arm64LocDecEq
              (LocMap.shift st.locMap expOps.length) dst 0 })
        else none
    | _, _ => none

private def synthArm64IslandOp (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) : Option (List Op × Arm64StepState) :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  match arm64RawClassify insn with
  | some (r, inLocs, outLocs) =>
      if Arm64Loc.eligibleIslandLocs inLocs && Arm64Loc.eligibleIslandLocs outLocs &&
          PreservedMap.disjointInReg st.savedMap outLocs &&
          retAddrDisjoint (some .x30) cc st.retState outLocs then
        match arm64RawTable r, resolveLocs st.locMap inLocs with
        | some (_eff, timing, retTys), some argVars =>
            if outLocs.length == retTys.length then
              match lm, timing with
              | .traced, .varTime => none
              | _, _ =>
                  some ([.isaRaw r argVars], { st with locMap := LocMap.pushLocs st.locMap outLocs })
            else none
        | _, _ => none
      else none
  | none => none

/-- Synthesize canonical L1 ops matching `checkArm64AluInsn`. -/
def synthArm64AluInsn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) : Option (List Op × Arm64StepState) :=
  match insn with
  | .nop | .hint _ | .barrier _ _ => some ([], st)
  | .sysReg true 0x5e82#15 rt =>
      finishAluGprSynth cc rt st (some [.pure .tlsBase []])
  | .addSubImm w op rd rn imm12 shift12 =>
      let bop? : Option BinOp := match op with | .ADD => some .add | .SUB => some .sub | _ => none
      match bop? with
      | none => none
      | some bop =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadReg iw true rn st.locMap [] with
            | none => none
            | some (b, lhs) =>
                let imm64 : BitVec 64 :=
                  if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
                let (b, rhs) := aluEmit b (.const iw (imm64.truncate iw.bits)) []
                let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                some (aluFinishGpr w b res)
          finishAluGprSynth cc rd st exp?
  | .addSubShift w op rd rn rm sh amt =>
      let bop? : Option BinOp := match op with | .ADD => some .add | .SUB => some .sub | _ => none
      match bop? with
      | none => none
      | some bop =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadReg iw false rn st.locMap [] with
            | none => none
            | some (b, lhs) =>
                match aluReadReg iw false rm st.locMap b with
                | none => none
                | some (b, rhsRaw) =>
                    let (b, rhs) := aluApplyShift iw b rhsRaw sh amt
                    let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                    some (aluFinishGpr w b res)
          finishAluGprSynth cc rd st exp?
  | .addSubExt w op rd rn rm ext amt =>
      let bop? : Option BinOp := match op with | .ADD => some .add | .SUB => some .sub | _ => none
      let iw := arm64RegWidthToW w
      match bop? with
      | none => none
      | some bop =>
          if decide (amt < iw.bits) then
            let exp? :=
              match aluReadReg iw true rn st.locMap [] with
              | none => none
              | some (b, lhs) =>
                  match aluExtendReg iw rm ext st.locMap b with
                  | none => none
                  | some (b, extV) =>
                      let (b, rhs) := aluApplyShift iw b extV .LSL amt
                      let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                      some (aluFinishGpr w b res)
            finishAluGprSynth cc rd st exp?
          else none
  | .logicalImm w op rd rn mask =>
      match op with
      | .ANDS | .BICS => none
      | _ =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadReg iw false rn st.locMap [] with
            | none => none
            | some (b, lhs) =>
                let (b, rhs) := aluEmit b (.const iw (mask.truncate iw.bits)) []
                aluLogicalCombine w op b lhs rhs
          finishAluGprSynth cc rd st exp?
  | .logicalShift w op rd rn rm sh amt =>
      match op with
      | .ANDS | .BICS => none
      | _ =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadReg iw false rn st.locMap [] with
            | none => none
            | some (b, lhs) =>
                match aluReadReg iw false rm st.locMap b with
                | none => none
                | some (b, rhsRaw) =>
                    let (b, rhs) := aluApplyShift iw b rhsRaw sh amt
                    aluLogicalCombine w op b lhs rhs
          finishAluGprSynth cc rd st exp?
  | .dataProc2 w op rd rn rm =>
      let iw := arm64RegWidthToW w
      let bop : BinOp := match op with
        | .UDIV => .udiv
        | .SDIV => .sdiv
        | .LSLV => .shl
        | .LSRV => .lshr
        | .ASRV => .ashr
        | .RORV => .ror
      let exp? :=
        match aluReadReg iw false rn st.locMap [] with
        | none => none
        | some (b, lhs) =>
            match aluReadReg iw false rm st.locMap b with
            | none => none
            | some (b, rhs) =>
                let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                some (aluFinishGpr w b res)
      finishAluGprSynth cc rd st exp?
  | .dataProc3 w op rd rn rm ra =>
      match op with
      | .MADD | .MSUB =>
          let iw := arm64RegWidthToW w
          let bop : BinOp := match op with | .MSUB => .sub | _ => .add
          let exp? :=
            match aluReadReg iw false rn st.locMap [] with
            | none => none
            | some (b, n) =>
                match aluReadReg iw false rm st.locMap b with
                | none => none
                | some (b, m) =>
                    match aluReadReg iw false ra st.locMap b with
                    | none => none
                    | some (b, a) =>
                        let (b, prod) := aluEmit b (.bin .mul iw) [n, m]
                        let (b, res) := aluEmit b (.bin bop iw) [a, prod]
                        some (aluFinishGpr w b res)
          finishAluGprSynth cc rd st exp?
      | .SMADDL | .SMSUBL | .UMADDL | .UMSUBL =>
          match w with
          | .W64 =>
              let signed : Bool := match op with | .SMADDL | .SMSUBL => true | _ => false
              let bop : BinOp := match op with | .SMSUBL | .UMSUBL => .sub | _ => .add
              let extOp : CorePureOp := if signed then .sext .w32 .w64 else .zext .w32 .w64
              let exp? :=
                match aluReadReg .w32 false rn st.locMap [] with
                | none => none
                | some (b, n32) =>
                    match aluReadReg .w32 false rm st.locMap b with
                    | none => none
                    | some (b, m32) =>
                        let (b, n64) := aluEmit b extOp [n32]
                        let (b, m64) := aluEmit b extOp [m32]
                        match aluReadReg .w64 false ra st.locMap b with
                        | none => none
                        | some (b, a64) =>
                            let (b, prod) := aluEmit b (.bin .mul .w64) [n64, m64]
                            let (b, res) := aluEmit b (.bin bop .w64) [a64, prod]
                            some (aluFinishGpr .W64 b res)
              finishAluGprSynth cc rd st exp?
          | .W32 => none
      | .SMULH | .UMULH => synthArm64IslandOp lm cc insn st
  | .moveWide w op rd imm16 hw =>
      let iw := arm64RegWidthToW w
      let shifted64 : BitVec 64 := (imm16.zeroExtend 64) <<< hw
      let exp? :=
        match op with
        | .MOVZ =>
            let (b, res) := aluEmit [] (.const iw (shifted64.truncate iw.bits)) []
            some (aluFinishGpr w b res)
        | .MOVN =>
            let (b, res) := aluEmit [] (.const iw ((~~~shifted64).truncate iw.bits)) []
            some (aluFinishGpr w b res)
        | .MOVK =>
            if decide (hw + 16 ≤ iw.bits) then
              match aluReadReg iw false rd st.locMap [] with
              | none => none
              | some (b, base) =>
                  let (b, piece) := aluEmit b (.const iw (imm16.zeroExtend iw.bits)) []
                  let (b, res) := aluEmit b (.insertBits iw hw 16) [base, piece]
                  some (aluFinishGpr w b res)
            else none
      finishAluGprSynth cc rd st exp?
  | .bitfield w op rd rn immr imms =>
      let exp? := match op with
        | .BFM => aluBfmOps w rd rn immr imms st.locMap
        | _ => aluBitfieldOps w op rn immr imms st.locMap
      finishAluGprSynth cc rd st exp?
  | .extr w rd rn rm lsb =>
      finishAluGprSynth cc rd st (aluExtrOps w rn rm lsb st.locMap)
  | .dataProc1 w op rd rn =>
      finishAluGprSynth cc rd st (aluDataProc1Ops w op rn st.locMap)
  | .simdImmShift q op immh immb opc rn rd =>
      match simdModImmConst? q op immh immb opc rn with
      | some c =>
          let dst := Arm64Loc.ofVReg rd
          if canClobberLoc cc st dst then
            some ([.pure (.const128 c) []],
                  { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) dst 0 })
          else none
      | none => synthArm64IslandOp lm cc insn st
  | _ => synthArm64IslandOp lm cc insn st

private def finishFlagSynth (cc : CallConv Arm64Loc) (st : Arm64StepState)
    (prefixOps : List Op) (mBase : LocMap Arm64Loc) (e : FlagEmit)
    (updates : List (Arm64Loc × FlagHandle)) : Option (List Op × Arm64StepState) :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  let writtenLocs := updates.map Prod.fst
  if PreservedMap.disjointInReg st.savedMap writtenLocs &&
      retAddrDisjoint (some .x30) cc st.retState writtenLocs then
    some (prefixOps ++ e.opsRev.reverse, { st with locMap := applyFlagLocUpdates mBase e.depth updates })
  else none

/-- Synthesize canonical L1 ops matching `checkArm64FlagsInsn`. -/
def synthArm64FlagsInsn (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) : Option (List Op × Arm64StepState) :=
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
            | some (e3, updates) => finishFlagSynth cc st [] st.locMap e3 updates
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
                | some (e4, updates) => finishFlagSynth cc st [] st.locMap e4 updates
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
                  | some (e4, updates) => finishFlagSynth cc st [] st.locMap e4 updates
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
              | some (e3, updates) => finishFlagSynth cc st [] st.locMap e3 updates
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
                  | some (e4, updates) => finishFlagSynth cc st [] st.locMap e4 updates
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
                  | some (e3, updates) => finishFlagSynth cc st [] st.locMap e3 updates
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
                  finishFlagSynth cc st cOps m1 p3.1 p3.2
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
              finishFlagSynth cc st cOps m1 p3.1 p3.2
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
                  | some (e3, updates) => finishFlagSynth cc st cOps m1 e3 updates
  | .fpCondSelect ftype rm cond rn rd =>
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
                  if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst &&
                      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] then
                    some (expOps, { st with
                      locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m1 3) dst 0 })
                  else none
              | _, _ => none
  | _ => none

private structure SynthAddrRes where
  ops : List Op
  pushed : Nat
  eaVar : VarId
  wbVar? : Option VarId

private def synthAddrOps (st : Arm64StepState) (addr : AddrMode) : Option SynthAddrRes :=
  match addr with
  | .Offset base imm | .UnscaledOffset base imm =>
      match lookupRegOps st.locMap base with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps base bVar
          let basePref := bOps ++ spOps
          if imm == 0#64 then
            some { ops := basePref, pushed := kb + ks, eaVar := bVar1, wbVar? := none }
          else
            let addPref := basePref ++
              [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]]
            some { ops := addPref, pushed := kb + ks + 2, eaVar := 0, wbVar? := none }
  | .PreIndex base imm =>
      match lookupRegOps st.locMap base with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps base bVar
          let pref := bOps ++ spOps ++
            [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]]
          some { ops := pref, pushed := kb + ks + 2, eaVar := 0, wbVar? := some 0 }
  | .PostIndex base imm =>
      match lookupRegOps st.locMap base with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps base bVar
          let pref := bOps ++ spOps ++
            [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]]
          some { ops := pref, pushed := kb + ks + 2, eaVar := bVar1 + 2, wbVar? := some 0 }
  | .RegOffset base index ext amount =>
      if !(amount < 64) then none
      else
        match lookupRegOps st.locMap base, lookupRegOps st.locMap index with
        | some (bOps, kb, bVar), some (iOps, ki, iVar0) =>
            let (spOps, ks, bVar1) := baseSpOps base bVar
            let iVar := if ki == 0 then iVar0 + kb + ks else iVar0
            let (eOps, ke, eVar) := extendIdxOps iVar ext amount
            let pref := bOps ++ spOps ++ iOps ++ eOps ++
              [.pure (.bin .add .w64) [bVar1 + ki + ke, eVar]]
            some { ops := pref, pushed := kb + ks + ki + ke + 1, eaVar := 0, wbVar? := none }
        | _, _ => none

/-- Synthesize canonical L1 ops matching `checkArm64MemInsn` (excluding PC-relative `ADR`/`ADRP`). -/
def synthArm64MemInsn (cc : CallConv Arm64Loc) (insn : Instr) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match insn with
  | .ldr w sz signed rt addr =>
      match synthAddrOps st addr with
      | none => none
      | some res =>
          let extOps := loadExtOps w sz signed
          let ops := res.ops ++ [.load (arm64MemWidthToMemW sz) res.eaVar] ++ extOps
          let totalShift := res.pushed + 1 + extOps.length
          match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
              (res.wbVar?.map (· + (1 + extOps.length))) with
          | none => none
          | some (lm1, spOff1) =>
              match checkGprWriteUpdate cc st rt lm1 0 with
              | none => none
              | some lm2 => some (ops, { st with locMap := lm2, spOffset := spOff1 })
  | .str sz rt addr =>
      match synthAddrOps st addr with
      | none => none
      | some res =>
          match lookupRegOps (LocMap.shift st.locMap res.pushed) rt with
          | none => none
          | some (vOps, kv, vVar) =>
              let ti := strTruncInfo sz res.eaVar vVar kv
              let ops := res.ops ++ vOps ++ ti.1 ++
                [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
              let totalShift := res.pushed + kv + ti.2.1
              match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
                  (res.wbVar?.map (· + (kv + ti.2.1))) with
              | none => none
              | some (lm1, spOff1) => some (ops, { st with locMap := lm1, spOffset := spOff1 })
  | .ldp w signed rt1 rt2 addr =>
      if !((w == .W32 && !signed) || (w == .W64 && signed)) then none
      else
        match synthAddrOps st addr with
        | none => none
        | some res =>
            let extOp : CorePureOp := if signed then .sext .w32 .w64 else .zext .w32 .w64
            let tailOps : List Op :=
              [ .load .w64 res.eaVar,
                .pure (.trunc .w64 .w32) [0],
                .pure extOp [0],
                .pure (.const .w64 32#64) [],
                .pure (.bin .lshr .w64) [3, 0],
                .pure (.trunc .w64 .w32) [0],
                .pure extOp [0] ]
            match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + 7))
                (res.wbVar?.map (· + 7)) with
            | none => none
            | some (lm1, spOff1) =>
                match checkGprWriteUpdate cc st rt1 lm1 4 with
                | none => none
                | some lm2 =>
                    match checkGprWriteUpdate cc st rt2 lm2 0 with
                    | none => none
                    | some lm3 =>
                        some (res.ops ++ tailOps, { st with locMap := lm3, spOffset := spOff1 })
  | .stp .W32 rt1 rt2 addr =>
      match synthAddrOps st addr with
      | none => none
      | some res =>
          match lookupRegOps (LocMap.shift st.locMap res.pushed) rt1 with
          | none => none
          | some (v1Ops, k1, v1Var) =>
              match lookupRegOps (LocMap.shift st.locMap (res.pushed + k1)) rt2 with
              | none => none
              | some (v2Ops, k2, v2Var) =>
                  let v1' := v1Var + k2
                  let ea' := res.eaVar + k1 + k2
                  let packTail : List Op :=
                    [ .pure (.const .w64 0xffffffff#64) [],
                      .pure (.bin .and .w64) [v1' + 1, 0],
                      .pure (.const .w64 32#64) [],
                      .pure (.bin .shl .w64) [v2Var + 3, 0],
                      .pure (.bin .or .w64) [2, 0],
                      .store .w64 (ea' + 5) 0 ]
                  let totalShift := res.pushed + k1 + k2 + 5
                  match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
                      (res.wbVar?.map (· + (k1 + k2 + 5))) with
                  | none => none
                  | some (lm1, spOff1) =>
                      some (res.ops ++ v1Ops ++ v2Ops ++ packTail,
                            { st with locMap := lm1, spOffset := spOff1 })
  | .addSubImm .W64 op .sp .sp imm12 shift12 =>
      (checkSpAdjustInsn op imm12 shift12 st []).map fun st' => ([], st')
  | .ldxr sz acq rn rt =>
      match lookupRegOps st.locMap rn with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps rn bVar
          let alOps := natAlignAssertOps bVar1 sz
          let ka := natAlignAssertPushed sz
          let bVar2 := bVar1 + ka
          let ord : AtomOrd := if acq then .acquire else .relaxed
          let extOps := loadExtOps (ldxrRegWidth sz) sz false
          let ops := bOps ++ spOps ++ alOps ++ [.loadAtm (arm64MemWidthToMemW sz) ord bVar2] ++ extOps
          let totalShift := kb + ks + ka + 1 + extOps.length
          match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
          | none => none
          | some lm1 => some (ops, { st with locMap := lm1 })
  | .stxr sz rel rs rn rt =>
      match lookupRegOps st.locMap rn with
      | none => none
      | some (bOps, kb, bVar) =>
          let spInfo := baseSpOps rn bVar
          let alOps := natAlignAssertOps spInfo.2.2 sz
          let ka := natAlignAssertPushed sz
          let bVar2 := spInfo.2.2 + ka
          match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rt with
          | none => none
          | some (vOps, kv, vVar) =>
              let ti := strTruncInfo sz bVar2 vVar kv
              let ord : AtomOrd := if rel then .release else .relaxed
              let ops :=
                bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++
                  [ .storeExcl (arm64MemWidthToMemW sz) ord ti.2.2.2 ti.2.2.1,
                    .pure (.const .w64 0#64) [],
                    .pure (.const .w64 1#64) [],
                    .pure (.select (.int .w64)) [2, 1, 0] ]
              let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1 + 4
              match checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 with
              | some lm1 => some (ops, { st with locMap := lm1 })
              | none => none
  | .ldarStlr sz true rn rt =>
      match lookupRegOps st.locMap rn with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps rn bVar
          let alOps := natAlignAssertOps bVar1 sz
          let ka := natAlignAssertPushed sz
          let bVar2 := bVar1 + ka
          let extOps := loadExtOps (ldxrRegWidth sz) sz false
          let ops := bOps ++ spOps ++ alOps ++ [.loadAtm (arm64MemWidthToMemW sz) .acquire bVar2] ++ extOps
          let totalShift := kb + ks + ka + 1 + extOps.length
          match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
          | none => none
          | some lm1 => some (ops, { st with locMap := lm1 })
  | .ldarStlr sz false rn rt =>
      match lookupRegOps st.locMap rn with
      | none => none
      | some (bOps, kb, bVar) =>
          let spInfo := baseSpOps rn bVar
          let alOps := natAlignAssertOps spInfo.2.2 sz
          let ka := natAlignAssertPushed sz
          let bVar2 := spInfo.2.2 + ka
          match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rt with
          | none => none
          | some (vOps, kv, vVar) =>
              let ti := strTruncInfo sz bVar2 vVar kv
              let ops :=
                bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++
                  [.storeAtm (arm64MemWidthToMemW sz) .release ti.2.2.2 ti.2.2.1]
              let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1
              some (ops, { st with locMap := LocMap.shift st.locMap totalShift })
  | .cas sz acq rel rs rn rt =>
      match lookupRegOps st.locMap rn with
      | none => none
      | some (bOps, kb, bVar) =>
          let spInfo := baseSpOps rn bVar
          let alOps := natAlignAssertOps spInfo.2.2 sz
          let ka := natAlignAssertPushed sz
          let bVar2 := spInfo.2.2 + ka
          match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rs with
          | none => none
          | some (eOps, ke, eVar0) =>
              let eTi := strTruncInfo sz bVar2 eVar0 ke
              match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka + ke + eTi.2.1)) rt with
              | none => none
              | some (dOps, kd, dVar0) =>
                  let dTi := strTruncInfo sz eTi.2.2.2 dVar0 kd
                  let eVar2 := eTi.2.2.1 + kd + dTi.2.1
                  let ordSucc := acqRelToAtomOrd acq rel
                  let ordFail : AtomOrd := if acq then .acquire else .relaxed
                  let extOps := loadExtOps (ldxrRegWidth sz) sz false
                  let ops :=
                    bOps ++ spInfo.1 ++ alOps ++ eOps ++ eTi.1 ++ dOps ++ dTi.1 ++
                      [.casAtm (arm64MemWidthToMemW sz) ordSucc ordFail dTi.2.2.2 eVar2 dTi.2.2.1] ++
                      extOps
                  let totalShift := kb + spInfo.2.1 + ka + ke + eTi.2.1 + kd + dTi.2.1 + 1 + extOps.length
                  match checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 with
                  | none => none
                  | some lm1 => some (ops, { st with locMap := lm1 })
  | .atomicRmw op sz acq rel rs rn rt =>
      match lookupRegOps st.locMap rn with
      | none => none
      | some (bOps, kb, bVar) =>
          let spInfo := baseSpOps rn bVar
          let alOps := natAlignAssertOps spInfo.2.2 sz
          let ka := natAlignAssertPushed sz
          let bVar2 := spInfo.2.2 + ka
          match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + ka)) rs with
          | none => none
          | some (vOps, kv, vVar) =>
              let ti := strTruncInfo sz bVar2 vVar kv
              let clrOps : List Op :=
                if op == .CLR then [.pure (.un .not (arm64MemWidthToW sz)) [ti.2.2.1]] else []
              let kc : Nat := if op == .CLR then 1 else 0
              let vVar2 : VarId := if op == .CLR then 0 else ti.2.2.1
              let eaVar2 : VarId := ti.2.2.2 + kc
              let ord := acqRelToAtomOrd acq rel
              let extOps := loadExtOps (ldxrRegWidth sz) sz false
              let ops :=
                bOps ++ spInfo.1 ++ alOps ++ vOps ++ ti.1 ++ clrOps ++
                  [.rmwAtm (atomicOpToRmwOp op) (arm64MemWidthToMemW sz) ord eaVar2 vVar2] ++
                  extOps
              let totalShift := kb + spInfo.2.1 + ka + kv + ti.2.1 + kc + 1 + extOps.length
              match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
              | none => none
              | some lm1 => some (ops, { st with locMap := lm1 })
  | _ => none

/-- Synthesize canonical L1 ops matching `checkArm64SimdMemInsn` (`ldrSimd`/`strSimd`/`ldpSimd`/`stpSimd`). -/
def synthArm64SimdMemInsn (cc : CallConv Arm64Loc) (insn : Instr) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match insn with
  | .ldrSimd sz vt addr =>
      let mw := simdMemW sz
      match synthAddrOps st addr with
      | none => none
      | some res =>
          match v128FromRawId? sz with
          | none =>
              match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 1))
                  (res.wbVar?.map (· + 1)) with
              | none => none
              | some (lm1, spOff1) =>
                  match checkVRegWriteUpdate cc st vt lm1 0 with
                  | none => none
                  | some lm2 =>
                      some (res.ops ++ [.load mw res.eaVar], { st with locMap := lm2, spOffset := spOff1 })
          | some rid =>
              match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 2))
                  (res.wbVar?.map (· + 2)) with
              | none => none
              | some (lm1, spOff1) =>
                  match checkVRegWriteUpdate cc st vt lm1 0 with
                  | none => none
                  | some lm2 =>
                      some (res.ops ++ [.load mw res.eaVar, .isaRaw rid [0]],
                            { st with locMap := lm2, spOffset := spOff1 })
  | .strSimd sz vt addr =>
      let mw := simdMemW sz
      match synthAddrOps st addr with
      | none => none
      | some res =>
          let lm0 := st.locMap.shift res.pushed
          match @LocMap.lookup Arm64Loc arm64LocDecEq lm0 (Arm64Loc.ofVReg vt) with
          | none => none
          | some vVar =>
              match v128ToRawId? sz with
              | none =>
                  match checkAddrWbUpdate cc st addr lm0 res.wbVar? with
                  | none => none
                  | some (lm1, spOff1) =>
                      some (res.ops ++ [.store mw res.eaVar vVar],
                            { st with locMap := lm1, spOffset := spOff1 })
              | some rid =>
                  match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 1))
                      (res.wbVar?.map (· + 1)) with
                  | none => none
                  | some (lm1, spOff1) =>
                      some (res.ops ++ [.isaRaw rid [vVar], .store mw (res.eaVar + 1) 0],
                            { st with locMap := lm1, spOffset := spOff1 })
  | .ldpSimd sz vt1 vt2 addr =>
      let mw := simdMemW sz
      let step := BitVec.ofNat 64 sz.bytes
      match synthAddrOps st addr with
      | none => none
      | some res =>
          match v128FromRawId? sz with
          | none =>
              let tailOps : List Op :=
                [ .load mw res.eaVar,
                  .pure (.const .w64 step) [],
                  .pure (.bin .add .w64) [res.eaVar + 2, 0],
                  .load mw 0 ]
              match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 4))
                  (res.wbVar?.map (· + 4)) with
              | none => none
              | some (lm1, spOff1) =>
                  match checkVRegWriteUpdate cc st vt1 lm1 3 with
                  | none => none
                  | some lm2 =>
                      match checkVRegWriteUpdate cc st vt2 lm2 0 with
                      | none => none
                      | some lm3 =>
                          some (res.ops ++ tailOps, { st with locMap := lm3, spOffset := spOff1 })
          | some rid =>
              let tailOps : List Op :=
                [ .load mw res.eaVar,
                  .isaRaw rid [0],
                  .pure (.const .w64 step) [],
                  .pure (.bin .add .w64) [res.eaVar + 3, 0],
                  .load mw 0,
                  .isaRaw rid [0] ]
              match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 6))
                  (res.wbVar?.map (· + 6)) with
              | none => none
              | some (lm1, spOff1) =>
                  match checkVRegWriteUpdate cc st vt1 lm1 4 with
                  | none => none
                  | some lm2 =>
                      match checkVRegWriteUpdate cc st vt2 lm2 0 with
                      | none => none
                      | some lm3 =>
                          some (res.ops ++ tailOps, { st with locMap := lm3, spOffset := spOff1 })
  | .stpSimd sz vt1 vt2 addr =>
      let mw := simdMemW sz
      let step := BitVec.ofNat 64 sz.bytes
      match synthAddrOps st addr with
      | none => none
      | some res =>
          let lm0 := st.locMap.shift res.pushed
          match @LocMap.lookup Arm64Loc arm64LocDecEq lm0 (Arm64Loc.ofVReg vt1),
                @LocMap.lookup Arm64Loc arm64LocDecEq lm0 (Arm64Loc.ofVReg vt2) with
          | some v1Var, some v2Var =>
              match v128ToRawId? sz with
              | none =>
                  let tailOps : List Op :=
                    [ .store mw res.eaVar v1Var,
                      .pure (.const .w64 step) [],
                      .pure (.bin .add .w64) [res.eaVar + 1, 0],
                      .store mw 0 (v2Var + 2) ]
                  match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 2))
                      (res.wbVar?.map (· + 2)) with
                  | none => none
                  | some (lm1, spOff1) =>
                      some (res.ops ++ tailOps, { st with locMap := lm1, spOffset := spOff1 })
              | some rid =>
                  let tailOps : List Op :=
                    [ .isaRaw rid [v1Var],
                      .store mw (res.eaVar + 1) 0,
                      .pure (.const .w64 step) [],
                      .pure (.bin .add .w64) [res.eaVar + 2, 0],
                      .isaRaw rid [v2Var + 3],
                      .store mw 1 0 ]
                  match checkAddrWbUpdate cc st addr (st.locMap.shift (res.pushed + 4))
                      (res.wbVar?.map (· + 4)) with
                  | none => none
                  | some (lm1, spOff1) =>
                      some (res.ops ++ tailOps, { st with locMap := lm1, spOffset := spOff1 })
          | _, _ => none
  | .simdLdStMulti isLoad q size selem rn postIdx _rm vt =>
      if isLoad && q && size == 3#2 && selem == 4 && !postIdx then
        match arm64GprLoc? rn with
        | none => none
        | some rnLoc =>
            match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
            | none => none
            | some eaVar =>
                let ops : List Op :=
                  [ Op.load .w128 eaVar
                  , Op.pure (.const .w64 16#64) []
                  , Op.pure (.bin .add .w64) [eaVar + 2, 0]
                  , Op.load .w128 0
                  , Op.pure (.const .w64 32#64) []
                  , Op.pure (.bin .add .w64) [eaVar + 5, 0]
                  , Op.load .w128 0
                  , Op.pure (.const .w64 48#64) []
                  , Op.pure (.bin .add .w64) [eaVar + 8, 0]
                  , Op.load .w128 0
                  , Op.isaRaw ld4Zip1RawId [9, 3]
                  , Op.isaRaw ld4Zip2RawId [10, 4]
                  , Op.isaRaw ld4Zip1RawId [8, 2]
                  , Op.isaRaw ld4Zip2RawId [9, 3]
                  ]
                let lm0 := st.locMap.shift 14
                match checkVRegWriteUpdate cc st vt lm0 3 with
                | none => none
                | some lm1 =>
                    match checkVRegWriteUpdate cc st (vt + 1#5) lm1 2 with
                    | none => none
                    | some lm2 =>
                        match checkVRegWriteUpdate cc st (vt + 2#5) lm2 1 with
                        | none => none
                        | some lm3 =>
                            match checkVRegWriteUpdate cc st (vt + 3#5) lm3 0 with
                            | none => none
                            | some lm4 => some (ops, { st with locMap := lm4 })
      else none
  | _ => none

/-- Synthesize canonical L1 ops matching `checkArm64MemExtInsn`. -/
def synthArm64MemExtInsn (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) : Option (List Op × Arm64StepState) :=
  let spExt? : Option (List Op × Arm64StepState) :=
    match localBaseOff? with
    | none => none
    | some localBaseOff =>
        match insn with
        | .addSubImm .W64 op rd .sp imm12 shift12 =>
            match op, rd with
            | .ADD, .gpr _ | .SUB, .gpr _ | .ADD, .xzr | .SUB, .xzr =>
                let imm64 : BitVec 64 :=
                  if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
                let signedImm : Int := match op with | .SUB => -imm64.toInt | _ => imm64.toInt
                let off : Int := st.spOffset + signedImm - localBaseOff
                match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
                | none => none
                | some lm' => some ([.pure (.allocaAddr 0 off) []], { st with locMap := lm' })
            | _, _ => none
        | .ldr w sz signed rt (.Offset .sp imm)
        | .ldr w sz signed rt (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let extOps := loadExtOps w sz signed
              let ops := [.pure (.allocaAddr 0 off) [], .load (arm64MemWidthToMemW sz) 0] ++ extOps
              let totalShift := 2 + extOps.length
              match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
              | none => none
              | some lm' => some (ops, { st with locMap := lm' })
        | .str sz rt (.Offset .sp imm)
        | .str sz rt (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              match lookupRegOps (LocMap.shift st.locMap 1) rt with
              | none => none
              | some (vOps, kv, vVar) =>
                  let ti := strTruncInfo sz 0 vVar kv
                  let ops := [.pure (.allocaAddr 0 off) []] ++ vOps ++ ti.1 ++
                    [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
                  let totalShift := 1 + kv + ti.2.1
                  some (ops, { st with locMap := LocMap.shift st.locMap totalShift })
        | .ldp .W32 false rt1 rt2 (.Offset .sp imm)
        | .ldp .W32 false rt1 rt2 (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let ops : List Op :=
                [ .pure (.allocaAddr 0 off) [],
                  .load .w32 0,
                  .pure (.zext .w32 .w64) [0],
                  .pure (.const .w64 4#64) [],
                  .pure (.bin .add .w64) [3, 0],
                  .load .w32 0,
                  .pure (.zext .w32 .w64) [0] ]
              match checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 7) 4 with
              | none => none
              | some lm1 =>
                  match checkGprWriteUpdate cc st rt2 lm1 0 with
                  | none => none
                  | some lm2 => some (ops, { st with locMap := lm2 })
        | .ldp .W64 false rt1 rt2 (.Offset .sp imm)
        | .ldp .W64 false rt1 rt2 (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let ops : List Op :=
                [ .pure (.allocaAddr 0 off) [],
                  .load .w64 0,
                  .pure (.const .w64 8#64) [],
                  .pure (.bin .add .w64) [2, 0],
                  .load .w64 0 ]
              match checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 5) 3 with
              | none => none
              | some lm1 =>
                  match checkGprWriteUpdate cc st rt2 lm1 0 with
                  | none => none
                  | some lm2 => some (ops, { st with locMap := lm2 })
        | .stp .W32 rt1 rt2 (.Offset .sp imm)
        | .stp .W32 rt1 rt2 (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              match lookupReg32Op (LocMap.shift st.locMap 1) rt1 with
              | none => none
              | some v1Op =>
                  match lookupReg32Op (LocMap.shift st.locMap 2) rt2 with
                  | none => none
                  | some v2Op =>
                      let ops : List Op :=
                        [ .pure (.allocaAddr 0 off) [],
                          v1Op,
                          v2Op,
                          .store .w32 2 1,
                          .pure (.const .w64 4#64) [],
                          .pure (.bin .add .w64) [3, 0],
                          .store .w32 0 2 ]
                      some (ops, { st with locMap := LocMap.shift st.locMap 5 })
        | .stp .W64 rt1 rt2 (.Offset .sp imm)
        | .stp .W64 rt1 rt2 (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              match lookupRegOps (LocMap.shift st.locMap 1) rt1 with
              | none => none
              | some (v1Ops, k1, v1Var) =>
                  match lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                  | none => none
                  | some (v2Ops, k2, v2Var) =>
                      let ea1 := k1 + k2
                      let v1' := v1Var + k2
                      let ops : List Op :=
                        [.pure (.allocaAddr 0 off) []] ++ v1Ops ++ v2Ops ++
                        [ .store .w64 ea1 v1',
                          .pure (.const .w64 8#64) [],
                          .pure (.bin .add .w64) [ea1 + 1, 0],
                          .store .w64 0 (v2Var + 2) ]
                      let totalShift := 1 + k1 + k2 + 2
                      some (ops, { st with locMap := LocMap.shift st.locMap totalShift })
        | .ldrSimd sz vt (.Offset .sp imm)
        | .ldrSimd sz vt (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let (ops, shift) : List Op × Nat :=
                match spAllocaV128FromRawId? sz with
                | none => ([.pure (.allocaAddr 0 off) [], .load .w128 0], 2)
                | some rid =>
                    ([.pure (.allocaAddr 0 off) [], .load (spAllocaSimdMemW sz) 0, .isaRaw rid [0]], 3)
              match checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap shift) 0 with
              | none => none
              | some lm1 => some (ops, { st with locMap := lm1 })
        | .strSimd sz vt (.Offset .sp imm)
        | .strSimd sz vt (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              match @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) with
              | none => none
              | some vVar =>
                  match spAllocaV128ToRawId? sz with
                  | none =>
                      let ops : List Op := [.pure (.allocaAddr 0 off) [], .store .w128 0 vVar]
                      some (ops, { st with locMap := LocMap.shift st.locMap 1 })
                  | some rid =>
                      let ops : List Op :=
                        [ .pure (.allocaAddr 0 off) [],
                          .isaRaw rid [vVar],
                          .store (spAllocaSimdMemW sz) 1 0 ]
                      some (ops, { st with locMap := LocMap.shift st.locMap 2 })
        | .ldpSimd sz vt1 vt2 (.Offset .sp imm)
        | .ldpSimd sz vt1 vt2 (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let step := BitVec.ofNat 64 sz.bytes
              let (ops, shift, v1Idx) : List Op × Nat × VarId :=
                match spAllocaV128FromRawId? sz with
                | none =>
                    ([ .pure (.allocaAddr 0 off) [],
                       .load .w128 0,
                       .pure (.const .w64 16#64) [],
                       .pure (.bin .add .w64) [2, 0],
                       .load .w128 0 ], 5, 3)
                | some rid =>
                    let mw := spAllocaSimdMemW sz
                    ([ .pure (.allocaAddr 0 off) [],
                       .load mw 0,
                       .isaRaw rid [0],
                       .pure (.const .w64 step) [],
                       .pure (.bin .add .w64) [3, 0],
                       .load mw 0,
                       .isaRaw rid [0] ], 7, 4)
              match checkVRegWriteUpdate cc st vt1 (LocMap.shift st.locMap shift) v1Idx with
              | none => none
              | some lm1 =>
                  match checkVRegWriteUpdate cc st vt2 lm1 0 with
                  | none => none
                  | some lm2 => some (ops, { st with locMap := lm2 })
        | .stpSimd sz vt1 vt2 (.Offset .sp imm)
        | .stpSimd sz vt1 vt2 (.UnscaledOffset .sp imm) =>
            if !(decide (st.spOffset % 16 = 0)) then none
            else
              let off : Int := st.spOffset + imm.toInt - localBaseOff
              let step := BitVec.ofNat 64 sz.bytes
              let lm1 := LocMap.shift st.locMap 1
              match @LocMap.lookup Arm64Loc arm64LocDecEq lm1 (Arm64Loc.ofVReg vt1),
                    @LocMap.lookup Arm64Loc arm64LocDecEq lm1 (Arm64Loc.ofVReg vt2) with
              | some v1Var, some v2Var =>
                  match spAllocaV128ToRawId? sz with
                  | none =>
                      let ops : List Op :=
                        [ .pure (.allocaAddr 0 off) [],
                          .store .w128 0 v1Var,
                          .pure (.const .w64 16#64) [],
                          .pure (.bin .add .w64) [1, 0],
                          .store .w128 0 (v2Var + 2) ]
                      some (ops, { st with locMap := LocMap.shift st.locMap 3 })
                  | some rid =>
                      let mw := spAllocaSimdMemW sz
                      let ops : List Op :=
                        [ .pure (.allocaAddr 0 off) [],
                          .isaRaw rid [v1Var],
                          .store mw 1 0,
                          .pure (.const .w64 step) [],
                          .pure (.bin .add .w64) [2, 0],
                          .isaRaw rid [v2Var + 3],
                          .store mw 1 0 ]
                      some (ops, { st with locMap := LocMap.shift st.locMap 5 })
              | _, _ => none
        | _ => none
  match spExt? with
  | some res => some res
  | none =>
      match insn with
      | .ldp .W64 false rt1 rt2 addr =>
          match synthAddrOps st addr with
          | none => none
          | some res =>
              let tailOps : List Op :=
                [ .load .w64 res.eaVar,
                  .pure (.const .w64 8#64) [],
                  .pure (.bin .add .w64) [res.eaVar + 2, 0],
                  .load .w64 0 ]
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
                      | some lm3 =>
                          some (res.ops ++ tailOps, { st with locMap := lm3, spOffset := spOff1 })
      | .addSubImm .W64 .ADD (.gpr 29#5) .sp _ _ =>
          if localBaseOff?.isNone then
            (checkArm64FramePtrSetup cc insn st []).map fun st' => ([], st')
          else none
      | .stp .W64 rt1 rt2 addr =>
          match synthAddrOps st addr with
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
                      let tailOps : List Op :=
                        v1Ops ++ v2Ops ++
                        [ .store .w64 ea1 v1',
                          .pure (.const .w64 8#64) [],
                          .pure (.bin .add .w64) [ea1 + 1, 0],
                          .store .w64 0 (v2Var + 2) ]
                      let totalShift := res.pushed + k1 + k2 + 2
                      match checkAddrWbUpdate cc st addr (LocMap.shift st.locMap totalShift)
                          (res.wbVar?.map (· + (k1 + k2 + 2))) with
                      | none => none
                      | some (lm1, spOff1) =>
                          some (res.ops ++ tailOps, { st with locMap := lm1, spOffset := spOff1 })
      | _ => none

private def lookupLocsPrefixVars (locMap : LocMap Arm64Loc) : List Arm64Loc → List VarId
  | [] => []
  | l :: ls =>
      match arm64Lookup locMap l with
      | some v => v :: lookupLocsPrefixVars locMap ls
      | none => []

private def lookupLocsVars (locMap : LocMap Arm64Loc) : List Arm64Loc → Option (List VarId)
  | [] => some []
  | l :: ls =>
      match arm64Lookup locMap l, lookupLocsVars locMap ls with
      | some v, some vs => some (v :: vs)
      | _, _ => none

private def synthBindMissingSvcArgs (locs : List Arm64Loc) (lm : LocMap Arm64Loc) :
    List Op × LocMap Arm64Loc × Nat :=
  match locs with
  | [] => ([], lm, 0)
  | l :: ls =>
      match arm64Lookup lm l with
      | some _ => synthBindMissingSvcArgs ls lm
      | none =>
          let lm1 := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lm 1) l 0
          let (opsRest, lmEnd, nRest) := synthBindMissingSvcArgs ls lm1
          (.undef (.int .w64) :: opsRest, lmEnd, nRest + 1)

/-- Synthesize a non-exiting `SVC #0` step (`Op.syscall`): when live argument registers form a
    contiguous prefix of `x0..x5`, emits `[.syscall nrVar sysArgs]` directly; otherwise binds any
    gap registers in `x0..x5` via leading `Op.undef (.int .w64)` ops, matching `checkArm64AtomSvc`. -/
def synthArm64AtomSvc (cc : CallConv Arm64Loc) (insn : Instr) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match insn with
  | .system false 0#16 =>
      let direct? :=
        match arm64Lookup st.locMap arm64SyscallNrLoc with
        | none => none
        | some nrVar =>
            let sysArgs := lookupLocsPrefixVars st.locMap arm64SyscallArgLocs
            let hasGap := (arm64SyscallArgLocs.drop sysArgs.length).any fun l =>
              (arm64Lookup st.locMap l).isSome
            if hasGap then none
            else
              let ops : List Op := [Op.syscall nrVar sysArgs]
              match checkArm64AtomSvc cc insn st ops with
              | some (st', []) => some (ops, st')
              | _ => none
      match direct? with
      | some res => some res
      | none =>
          let (bindOps, lmBind, _nBound) := synthBindMissingSvcArgs arm64SyscallArgLocs st.locMap
          match arm64Lookup lmBind arm64SyscallNrLoc, lookupLocsVars lmBind arm64SyscallArgLocs with
          | some nrVar, some sysArgs =>
              let ops : List Op := bindOps ++ [Op.syscall nrVar sysArgs]
              match checkArm64AtomSvc cc insn st ops with
              | some (st', []) => some (ops, st')
              | _ => none
          | _, _ => none
  | _ => none

/-- Synthesize one mixed 64-bit `(saved/x30, local)` or `(local, saved/x30)` STP spill
    matching `checkArm64MixedStpSpill`. -/
def synthArm64MixedStpSpill (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int) :
    Option (List Op × Arm64StepState × List Int) :=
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
              let tryHalf (rtSaved rtLocal : Reg) (savedEaOff localEaOff : Int) :
                  Option (List Op × Arm64StepState × List Int) :=
                match spillSingleReg cc rtSaved savedEaOff st with
                | none => none
                | some st1 =>
                    match removeSlot? savedEaOff freeSlots with
                    | none => none
                    | some fs1 =>
                        match lookupRegOps (LocMap.shift st.locMap 1) rtLocal with
                        | none => none
                        | some (vOps, kv, vVar) =>
                            let ops : List Op :=
                              [.pure (.allocaAddr 0 (localEaOff - localBaseOff)) []] ++
                                vOps ++ [.store .w64 kv vVar]
                            let lm1 := LocMap.shift st1.locMap (1 + kv)
                            let lm2 :=
                              if isPre then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
                            some (ops, { st1 with locMap := lm2, spOffset := newSpOff }, fs1)
              match tryHalf rt1 rt2 eaOff (eaOff + 8) with
              | some res => some res
              | none => tryHalf rt2 rt1 (eaOff + 8) eaOff
    | _ => none

/-- Synthesize one mixed 64-bit `(saved/x30, local)` or `(local, saved/x30)` LDP reload
    matching `checkArm64MixedLdpReload`. -/
def synthArm64MixedLdpReload (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int) :
    Option (List Op × Arm64StepState × List Int) :=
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
                let tryHalf (rtSaved rtLocal : Reg) (savedEaOff localEaOff : Int) :
                    Option (List Op × Arm64StepState × List Int) :=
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
                            let ops : List Op :=
                              [.pure (.allocaAddr 0 (localEaOff - localBaseOff)) [], .load .w64 0]
                            let lm0 := LocMap.shift st1.locMap 2
                            let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq lm0 lSaved
                            let lm2 :=
                              if isPost then @LocMap.kill Arm64Loc arm64LocDecEq lm1 .sp else lm1
                            match checkGprWriteUpdate cc st rtLocal lm2 0 with
                            | none => none
                            | some lm3 =>
                                some (ops, { st1 with locMap := lm3, spOffset := newSpOff },
                                  savedEaOff :: freeSlots)
                match tryHalf rt1 rt2 eaOff (eaOff + 8) with
                | some res => some res
                | none => tryHalf rt2 rt1 (eaOff + 8) eaOff
    | _ => none

/-- Synthesize one non-relocated instruction step matching `checkArm64AtomNoRelocStep`. -/
def synthArm64AtomNoRelocStepD64 (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int) := []) :
    Option (List Op × Arm64StepState × List Int × List (Arm64Loc × Int)) :=
  -- 1. Prologue 64-bit STP spill (0 ops)
  match checkArm64PrologueStpSpill cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeSlot? eaOff freeSlots with
        | some fs1 =>
            match removeSlot? (eaOff + 8) fs1 with
            | some fs2 => some ([], st', fs2, d64Spills)
            | none => none
        | none => none
      else none
  | none =>
  -- 1b. Prologue 64-bit STR spill (0 ops)
  match checkArm64PrologueStrSpill cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeSlot? eaOff freeSlots with
        | some fs1 => some ([], st', fs1, d64Spills)
        | none => none
      else none
  | none =>
  -- 1c. Prologue D8..D15 STP spill (0 ops)
  match checkArm64PrologueStpSimdD64Spill insn st with
  | some (l1, l2, eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeSlot? eaOff freeSlots with
        | some fs1 =>
            match removeSlot? (eaOff + 8) fs1 with
            | some fs2 => some ([], st', fs2, (l1, eaOff) :: (l2, eaOff + 8) :: d64Spills)
            | none => none
        | none => none
      else none
  | none =>
  -- 1d. Prologue D8..D15 STR spill (0 ops)
  match checkArm64PrologueStrSimdD64Spill insn st with
  | some (loc, eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeSlot? eaOff freeSlots with
        | some fs1 => some ([], st', fs1, (loc, eaOff) :: d64Spills)
        | none => none
      else none
  | none =>
  -- 2. Epilogue 64-bit LDP reload (0 ops)
  match checkArm64EpilogueLdpReload cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        some ([], st', eaOff :: (eaOff + 8) :: freeSlots, d64Spills)
      else none
  | none =>
  -- 2b. Epilogue 64-bit LDR reload (0 ops)
  match checkArm64EpilogueLdrReload cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        some ([], st', eaOff :: freeSlots, d64Spills)
      else none
  | none =>
  -- 2c. Epilogue D8..D15 LDP reload (0 ops)
  match checkArm64EpilogueLdpSimdD64Reload cc insn st with
  | some (l1, l2, eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeD64Spill? l1 eaOff d64Spills with
        | some d1 =>
            match removeD64Spill? l2 (eaOff + 8) d1 with
            | some d2 => some ([], st', eaOff :: (eaOff + 8) :: freeSlots, d2)
            | none => none
        | none => none
      else none
  | none =>
  -- 2d. Epilogue D8..D15 LDR reload (0 ops)
  match checkArm64EpilogueLdrSimdD64Reload cc insn st with
  | some (loc, eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeD64Spill? loc eaOff d64Spills with
        | some d1 => some ([], st', eaOff :: freeSlots, d1)
        | none => none
      else none
  | none =>
  -- 2e. Mixed 64-bit `(saved/x30, local)` / `(local, saved/x30)` STP spill
  match localBaseOff?.bind fun localBaseOff =>
      synthArm64MixedStpSpill cc localBaseOff insn st freeSlots with
  | some (ops, st', fs) => some (ops, st', fs, d64Spills)
  | none =>
  -- 2f. Mixed 64-bit `(saved/x30, local)` / `(local, saved/x30)` LDP reload
  match localBaseOff?.bind fun localBaseOff =>
      synthArm64MixedLdpReload cc localBaseOff insn st freeSlots with
  | some (ops, st', fs) => some (ops, st', fs, d64Spills)
  | none =>
  -- 2e. Non-exiting `SVC #0` (`Op.syscall`)
  match synthArm64AtomSvc cc insn st with
  | some (ops, st') => some (ops, st', freeSlots, d64Spills)
  | none =>
  -- 3. Standard PC-irrelevant AArch64 instruction, then extended memory rules
  if insnPcIrrel insn then
    let std? :=
      match synthArm64AluInsn .erased cc insn st with
      | some res => some res
      | none =>
          match synthArm64FlagsInsn cc insn st with
          | some res => some res
          | none =>
              match synthArm64MemInsn cc insn st with
              | some res => some res
              | none => synthArm64SimdMemInsn cc insn st
    match std? with
    | some (ops, st') => some (ops, st', freeSlots, d64Spills)
    | none =>
        (synthArm64MemExtInsn cc localBaseOff? insn st).map fun (ops, st') =>
          (ops, st', freeSlots, d64Spills)
  else none

/-- 5-argument compatibility wrapper around `synthArm64AtomNoRelocStepD64` with `d64Spills = []`. -/
def synthArm64AtomNoRelocStep (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int) :
    Option (List Op × Arm64StepState × List Int) :=
  (synthArm64AtomNoRelocStepD64 cc localBaseOff? insn st freeSlots []).map fun (ops, st', fs', _) =>
    (ops, st', fs')

/-- Synthesize trailing `Op.isaRaw 0x118 [srcVar]` ops matching `checkPreserveLow64Ops`
    for live caller `v8..v15` registers listed in `desc.preserveDRegs`. -/
private def synthPreserveLow64Ops (preLocMap : LocMap Arm64Loc) :
    Nat → LocMap Arm64Loc → List Nat → Option (List Op × LocMap Arm64Loc)
  | _, curLocMap, [] => some ([], curLocMap)
  | shift, curLocMap, k :: ks =>
      if hk : 8 ≤ k ∧ k ≤ 15 then
        let loc : Arm64Loc := .v ⟨k, by omega⟩
        match arm64Lookup preLocMap loc with
        | none => synthPreserveLow64Ops preLocMap shift curLocMap ks
        | some var0 =>
            let op := Op.isaRaw 0x118 [var0 + shift]
            let curLocMap' :=
              @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift curLocMap 1) loc 0
            match synthPreserveLow64Ops preLocMap (shift + 1) curLocMap' ks with
            | none => none
            | some (restOps, finalLocMap) => some (op :: restOps, finalLocMap)
      else none

/-- Synthesize a relocated `.call26` `BL` step (plus any trailing `0x118` low-64-bit
    `d8..d15` preservation ops) matching `checkArm64AtomCall26Ops`. -/
def synthArm64AtomCall26 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      match cfg.callees.find? fun c => (c.target == r.target) && (c.addend == r.addend) with
      | none => none
      | some desc =>
          match ccTable.lookup desc.ccId with
          | none => none
          | some calleeCc =>
              match lookupLocsVars st.locMap calleeCc.argLocs with
              | none => none
              | some argVars =>
                  let op := Op.call desc.sym desc.ccId argVars
                  let w0 := word32OfBytesLE atom.bytes off
                  if (r.kind == .call26) &&
                     decide (r.offset = off) &&
                     ((w0 &&& 0xfc000000#32) == 0x94000000#32) &&
                     !calleeCc.callerReturnSlot &&
                     decide (calleeCc.stackAlign = 16) &&
                     decide (st.spOffset = -(cfg.frameSize : Int)) &&
                     decide (desc.stackNeed ≤ cfg.maxCalleeStack) &&
                     (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                     !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                     @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                       st.retState [Arm64Loc.x30] &&
                     arm64SavedOkAcrossFnSpecCallD64 st.savedMap &&
                     arm64V8To15Tracked st.savedMap then
                    let baseLocMap := arm64AtomCallNextLocMap st.locMap calleeCc
                    match synthPreserveLow64Ops st.locMap calleeCc.retLocs.length baseLocMap
                        desc.preserveDRegs with
                    | none => none
                    | some (presOps, finalLocMap) =>
                        some (op :: presOps, { st with locMap := finalLocMap })
                  else none

/-- Synthesize an unrelocated self-recursive `BL 0x0` step matching `checkArm64AtomSelfCall`. -/
def synthArm64AtomSelfCall (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (cfg : Arm64AtomSynthConfig) (off : Nat) (disp : BitVec 64)
    (st : Arm64StepState) : Option (List Op × Arm64StepState) :=
  if !decide ((BitVec.ofNat 64 off + disp).toNat = 0) then none
  else
    match cfg.callees.find? fun c => (c.target == .atom atom.id 0) && (c.addend == 0) with
    | none => none
    | some desc =>
        match ccTable.lookup desc.ccId with
        | none => none
        | some calleeCc =>
            match lookupLocsVars st.locMap calleeCc.argLocs with
            | none => none
            | some argVars =>
                let op := Op.call desc.sym desc.ccId argVars
                if !calleeCc.callerReturnSlot &&
                   decide (calleeCc.stackAlign = 16) &&
                   decide (st.spOffset = -(cfg.frameSize : Int)) &&
                   decide (desc.stackNeed ≤ cfg.maxCalleeStack) &&
                   (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                   !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                   @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                     st.retState [Arm64Loc.x30] &&
                   arm64SavedOkAcrossFnSpecCallD64 st.savedMap &&
                   arm64V8To15Tracked st.savedMap then
                  some ([op], { st with locMap := arm64AtomCallNextLocMap st.locMap calleeCc })
                else none

/-- Synthesize a standalone single-instruction relocation (`.adrpHi21`, `.addLo12`, `.ldst64Lo12`,
    or `.ldst32Lo12`) matching `checkArm64AtomStandaloneReloc`. -/
def synthArm64AtomStandaloneReloc (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (r : RelocSite) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match cfg.dataRefs.find? fun d => (d.target == r.target) && (d.addend == r.addend) with
  | none => none
  | some desc => standaloneRelocOps? atom cc off r desc.sym desc.symAddend st

/-- Synthesize a fused `.adrpHi21` + `.addLo12` PC-relative address pair matching
    `checkArm64AtomAdrpAdd`. -/
def synthArm64AtomAdrpAdd (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relaxableAdrpAddAt atom off with
  | none => none
  | some (rdBits, r1) =>
      match cfg.dataRefs.find? fun d => (d.target == r1.target) && (d.addend == r1.addend) with
      | none => none
      | some desc =>
          let rd := Reg.fromZRBits (rdBits.setWidth 5)
          match arm64GprLoc? rd with
          | none => none
          | some loc =>
              if canClobberLoc cc st loc then
                some ([.pure (.symAddr desc.sym desc.symAddend) []],
                      { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (st.locMap.shift 1) loc 0 })
              else none

/-- Synthesize a fused `.adrGotPage` + `.ld64GotLo12Nc` GOT pair matching
    `checkArm64AtomGotPair`. -/
def synthArm64AtomGotPair (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relaxableGotPairAt atom off with
  | none => none
  | some (rdBits, r1) =>
      match cfg.gotPairs.find? fun g => (g.target == r1.target) && (g.addend == r1.addend) with
      | none => none
      | some desc =>
          let rd := Reg.fromZRBits (rdBits.setWidth 5)
          match arm64GprLoc? rd with
          | none => none
          | some loc =>
              if canClobberLoc cc st loc then
                some ([.pure (.symAddr desc.sym desc.symAddend) [], .load .w64 0],
                      { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (st.locMap.shift 2) loc 0 })
              else none

/-- Synthesize a static-ELF 4-instruction TLSDESC sequence matching `checkArm64AtomTlsDesc`. -/
def synthArm64AtomTlsDesc (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match tlsDescSeqAt atom off with
  | none => none
  | some r0 =>
      match cfg.tlsDescRefs.find? fun d => (d.target == r0.target) && (d.addend == r0.addend) with
      | none => none
      | some desc =>
          if canClobberLoc cc st Arm64Loc.x0 then
            some ([.pure (.symAddr desc.sym desc.symAddend) []],
                  { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (st.locMap.shift 1) Arm64Loc.x0 0 })
          else none

/-- Synthesize a standalone `.adrpHi21` (against `cfg.dataRefs`) or `.adrGotPage` (against
    `cfg.gotPairs`) matching `checkArm64AtomSingleAdrp`. -/
def synthArm64AtomSingleAdrp (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let w0 := word32OfBytesLE atom.bytes off
      if isStandaloneRelocOffset atom off &&
         ((w0 &&& 0x9f000000#32) == 0x90000000#32) then
        let symInfo? : Option (SymId × Int) :=
          if r.kind == .adrpHi21 then
            (cfg.dataRefs.find? fun d => (d.target == r.target) && (d.addend == r.addend)).map fun d =>
              (d.sym, d.symAddend)
          else if r.kind == .adrGotPage then
            (cfg.gotPairs.find? fun g => (g.target == r.target) && (g.addend == r.addend)).map fun g =>
              (g.sym, g.symAddend)
          else none
        match symInfo? with
        | none => none
        | some (sym, symAddend) =>
            let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
            match arm64GprLoc? rd with
            | none => none
            | some loc =>
                if canClobberLoc cc st loc then
                  let ops : List Op :=
                    [ .pure (.symAddr sym symAddend) [],
                      .pure (.const .w64 0xfffffffffffff000#64) [],
                      .pure (.bin .and .w64) [1, 0] ]
                  some (ops, { st with
                    locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) loc 0 })
                else none
      else none

/-- Synthesize a standalone `.addLo12` instruction matching `checkArm64AtomSingleAddLo12`. -/
def synthArm64AtomSingleAddLo12 (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let w0 := word32OfBytesLE atom.bytes off
      if (r.kind == .addLo12) &&
         isStandaloneRelocOffset atom off &&
         ((w0 &&& 0xffc00000#32) == 0x91000000#32) then
        let rd := Reg.fromSPBits (w0.extractLsb' 0 5)
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        match arm64GprLoc? rd, arm64GprLoc? rn with
        | some rdLoc, some rnLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                if canClobberLoc cc st rdLoc then
                  match cfg.dataRefs.find? fun d => (d.target == r.target) && (d.addend == r.addend) with
                  | none => none
                  | some desc =>
                      let ops : List Op :=
                        [ .pure (.symAddr desc.sym desc.symAddend) [],
                          .pure (.const .w64 0xfff#64) [],
                          .pure (.bin .and .w64) [1, 0],
                          .pure (.bin .add .w64) [rnVar + 3, 0] ]
                      some (ops, { st with
                        locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 4) rdLoc 0 })
                else none
        | _, _ => none
      else none

/-- Synthesize a standalone `.ldst{8,16,32,64,128}Lo12` GPR or 128-bit SIMD load/store
    instruction matching `checkArm64AtomLdstLo12`. -/
def synthArm64AtomLdstLo12 (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      match AtomSep.lo12RelocScale? r.kind with
      | none => none
      | some scale =>
          if !(decide (scale ≤ 4)) || !isStandaloneRelocOffset atom off then none
          else
            match cfg.dataRefs.find? fun d => (d.target == r.target) && (d.addend == r.addend) with
            | none => none
            | some desc =>
                let w0 := word32OfBytesLE atom.bytes off
                match AtomSep.decodeLo12MemWord? scale w0 0#64 with
                | some (.ldr rw sz signed rt (.Offset rn _)) =>
                    match arm64GprLoc? rn with
                    | none => none
                    | some rnLoc =>
                        match arm64Lookup st.locMap rnLoc with
                        | none => none
                        | some rnVar =>
                            let mw := arm64MemWidthToMemW sz
                            let extOps := loadExtOps rw sz signed
                            let ops : List Op :=
                              [ .pure (.symAddr desc.sym desc.symAddend) [],
                                .pure (.const .w64 0xfff#64) [],
                                .pure (.bin .and .w64) [1, 0],
                                .pure (.bin .add .w64) [rnVar + 3, 0],
                                .load mw 0 ] ++ extOps
                            let totalShift := 5 + extOps.length
                            match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap totalShift) 0 with
                            | none => none
                            | some lm' => some (ops, { st with locMap := lm' })
                | some (.str sz rt (.Offset rn _)) =>
                    match arm64GprLoc? rn with
                    | none => none
                    | some rnLoc =>
                        match arm64Lookup st.locMap rnLoc with
                        | none => none
                        | some rnVar =>
                            let eaOps : List Op :=
                              [ .pure (.symAddr desc.sym desc.symAddend) [],
                                .pure (.const .w64 0xfff#64) [],
                                .pure (.bin .and .w64) [1, 0],
                                .pure (.bin .add .w64) [rnVar + 3, 0] ]
                            let mw := arm64MemWidthToMemW sz
                            let iw := arm64MemWidthToW sz
                            match rt with
                            | .xzr =>
                                some (eaOps ++ [.pure (.const iw 0) [], .store mw 1 0],
                                  { st with locMap := LocMap.shift st.locMap 5 })
                            | .gpr _ =>
                                match arm64GprLoc? rt with
                                | none => none
                                | some rtLoc =>
                                    match arm64Lookup st.locMap rtLoc with
                                    | none => none
                                    | some rtVar =>
                                        match sz with
                                        | .X64 =>
                                            some (eaOps ++ [.store .w64 0 (rtVar + 4)],
                                              { st with locMap := LocMap.shift st.locMap 4 })
                                        | .B8 | .H16 | .W32 =>
                                            some (eaOps ++ [.pure (.trunc .w64 iw) [rtVar + 4], .store mw 1 0],
                                              { st with locMap := LocMap.shift st.locMap 5 })
                            | .sp => none
                | some (.ldrSimd .Q128 vt (.Offset rn _)) =>
                    match arm64GprLoc? rn with
                    | none => none
                    | some rnLoc =>
                        match arm64Lookup st.locMap rnLoc with
                        | none => none
                        | some rnVar =>
                            let ops : List Op :=
                              [ .pure (.symAddr desc.sym desc.symAddend) [],
                                .pure (.const .w64 0xfff#64) [],
                                .pure (.bin .and .w64) [1, 0],
                                .pure (.bin .add .w64) [rnVar + 3, 0],
                                .load .w128 0 ]
                            match checkVRegWriteUpdate cc st vt (LocMap.shift st.locMap 5) 0 with
                            | none => none
                            | some lm' => some (ops, { st with locMap := lm' })
                | some (.strSimd .Q128 vt (.Offset rn _)) =>
                    match arm64GprLoc? rn with
                    | none => none
                    | some rnLoc =>
                        match arm64Lookup st.locMap rnLoc with
                        | none => none
                        | some rnVar =>
                            match arm64Lookup st.locMap (Arm64Loc.ofVReg vt) with
                            | none => none
                            | some vtVar =>
                                let ops : List Op :=
                                  [ .pure (.symAddr desc.sym desc.symAddend) [],
                                    .pure (.const .w64 0xfff#64) [],
                                    .pure (.bin .and .w64) [1, 0],
                                    .pure (.bin .add .w64) [rnVar + 3, 0],
                                    .store .w128 0 (vtVar + 4) ]
                                some (ops, { st with locMap := LocMap.shift st.locMap 4 })
                | _ => none

/-- Synthesize a standalone `.ldst{8,16,32,64,128}Lo12` or `.ld64GotLo12Nc` GPR/SIMD load/store
    matching `checkArm64AtomLdstLo12Ext`. -/
def synthArm64AtomLdstLo12Ext (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let w0 := word32OfBytesLE atom.bytes off
      if isLdstLo12RelocKind r.kind && isStandaloneRelocOffset atom off then
        let symInfo? : Option (SymId × Int) :=
          if r.kind == .ld64GotLo12Nc then
            (cfg.gotPairs.find? fun g => (g.target == r.target) && (g.addend == r.addend)).map fun g =>
              (g.sym, g.symAddend)
          else
            (cfg.dataRefs.find? fun d => (d.target == r.target) && (d.addend == r.addend)).map fun d =>
              (d.sym, d.symAddend)
        match symInfo?, ldstLo12DecodeTemplate r.kind w0 0#64 with
        | some (sym, symAddend), some tmpl =>
            let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
            match arm64GprLoc? rn with
            | none => none
            | some rnLoc =>
                match arm64Lookup st.locMap rnLoc with
                | none => none
                | some rnVar =>
                    match ldstLo12TailCheck cc st tmpl with
                    | none => none
                    | some (tailOps, st') =>
                        let ops : List Op :=
                          [ .pure (.symAddr sym symAddend) [],
                            .pure (.const .w64 0xfff#64) [],
                            .pure (.bin .and .w64) [1, 0],
                            .pure (.bin .add .w64) [rnVar + 3, 0] ] ++ tailOps
                        some (ops, st')
        | _, _ => none
      else none

/-- Synthesize a standalone `.adrGotPage` instruction matching `checkArm64AtomAdrpGot`. -/
def synthArm64AtomAdrpGot (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let w0 := word32OfBytesLE atom.bytes off
      if (r.kind == .adrGotPage) &&
         isStandaloneRelocOffset atom off &&
         ((w0 &&& 0x9f000000#32) == 0x90000000#32) then
        match cfg.gotRefs.find? fun d => d.target == r.target with
        | none => none
        | some desc =>
            let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
            match arm64GprLoc? rd with
            | none => none
            | some loc =>
                if canClobberLoc cc st loc then
                  some ([.pure (.symAddr desc.pageSym 0) []],
                    { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc 0 })
                else none
      else none

/-- Synthesize a standalone `.ld64GotLo12Nc` instruction matching `checkArm64AtomGotLdr`. -/
def synthArm64AtomGotLdr (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let w0 := word32OfBytesLE atom.bytes off
      if (r.kind == .ld64GotLo12Nc) &&
         isStandaloneRelocOffset atom off &&
         ((w0 &&& 0xffc00000#32) == 0xf9400000#32) then
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
        match arm64GprLoc? rn, arm64GprLoc? rt with
        | some rnLoc, some rtLoc =>
            match arm64Lookup st.locMap rnLoc with
            | none => none
            | some rnVar =>
                if canClobberLoc cc st rtLoc then
                  match cfg.gotRefs.find? fun d => d.target == r.target with
                  | none => none
                  | some desc =>
                      let ops : List Op :=
                        [ .pure (.symAddr desc.pageSym 0) [],
                          .pure (.cmp .eq .w64) [rnVar + 1, 0],
                          .assert 0,
                          .pure (.symAddr desc.targetSym 0) [] ]
                      some (ops, { st with
                        locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) rtLoc 0 })
                else none
        | _, _ => none
      else none

/-- Synthesize a relocated `.jump26` tail-call `B` terminator matching `checkArm64AtomTailJump26`. -/
def synthArm64AtomTailJump26 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (cfg : Arm64AtomSynthConfig) (off : Nat) (st : Arm64StepState) :
    Option (SymId × CallConvId × List VarId) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r =>
      let pool :=
        if hasLocalAllocaChunk cfg.chunks && !cfg.tailAllocCallees.isEmpty then cfg.tailAllocCallees
        else cfg.callees
      match pool.find? fun c => (c.target == r.target) && (c.addend == r.addend) with
      | none => none
      | some desc =>
          match ccTable.lookup desc.ccId with
          | none => none
          | some calleeCc =>
              match lookupLocsVars st.locMap calleeCc.argLocs with
              | none => none
              | some argVars =>
                  let w0 := word32OfBytesLE atom.bytes off
                  if (r.kind == .jump26) &&
                     decide (r.offset = off) &&
                     ((w0 &&& 0xfc000000#32) == 0x14000000#32) &&
                     !cc.callerReturnSlot &&
                     !calleeCc.callerReturnSlot &&
                     decide (calleeCc.stackAlign = 16) &&
                     decide (st.spOffset = 0) &&
                     decide (desc.stackNeed ≤ cfg.frameSize + cfg.maxCalleeStack) &&
                     (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                     SavedLocState.beq st.retState .inReg &&
                     arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                     arm64LocListEq calleeCc.retLocs cc.retLocs then
                    some (desc.sym, desc.ccId, argVars)
                  else none

/-- Synthesize a non-relocated `BLR rn` indirect call step matching `checkArm64AtomBlr`. -/
def synthArm64AtomBlr (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (cfg : Arm64AtomSynthConfig) (off : Nat) (insn : Instr)
    (st : Arm64StepState) : Option (List Op × Arm64StepState) :=
  match insn with
  | .blr rn =>
      match arm64GprLoc? rn with
      | none => none
      | some fnLoc =>
          match arm64Lookup st.locMap fnLoc with
          | none => none
          | some fnPtrVar =>
              match cfg.indCalls.find? fun c => (c.offset == off) && !c.isTail with
              | some desc =>
                  match ccTable.lookup desc.ccId with
                  | none => none
                  | some calleeCc =>
                      match lookupLocsVars st.locMap calleeCc.argLocs with
                      | none => none
                      | some argVars =>
                          if !calleeCc.callerReturnSlot &&
                             decide (calleeCc.stackAlign = 16) &&
                             decide (st.spOffset = -(cfg.frameSize : Int)) &&
                             (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
                             !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                             @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                               st.retState [Arm64Loc.x30] &&
                             arm64SavedOkAcrossFnSpecCallD64 st.savedMap &&
                             arm64V8To15Tracked st.savedMap then
                            some ([.callInd fnPtrVar desc.ccId argVars],
                                  { st with locMap := arm64AtomCallNextLocMap st.locMap calleeCc })
                          else none
              | none =>
                  match cfg.indCallees.find? fun c => c.off == off with
                  | none =>
                      match cfg.indCalleesExt.find? fun c => c.off == off with
                      | none => none
                      | some desc =>
                          if !(decide (desc.stackNeed ≤ cfg.maxCalleeStack)) then none
                          else
                            match ccTable.lookup desc.ccId with
                            | none => none
                            | some calleeCc =>
                                match lookupLocsVars st.locMap calleeCc.argLocs with
                                | none => none
                                | some argVars =>
                                    if !calleeCc.callerReturnSlot &&
                                       decide (calleeCc.stackAlign = 16) &&
                                       decide (st.spOffset = -(cfg.frameSize : Int)) &&
                                       (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
                                       !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                                       @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                                         st.retState [Arm64Loc.x30] &&
                                       arm64SavedOkAcrossFnSpecCallD64 st.savedMap then
                                      some ([.callInd fnPtrVar desc.ccId argVars],
                                            { st with locMap := arm64AtomCallNextLocMap st.locMap calleeCc })
                                    else none
                  | some desc =>
                      match ccTable.lookup desc.ccId with
                      | none => none
                      | some calleeCc =>
                          match lookupLocsVars st.locMap calleeCc.argLocs with
                          | none => none
                          | some argVars =>
                              if !calleeCc.callerReturnSlot &&
                                 decide (calleeCc.stackAlign = 16) &&
                                 decide (st.spOffset = -(cfg.frameSize : Int)) &&
                                 decide (desc.stackNeed ≤ cfg.maxCalleeStack) &&
                                 (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                                 !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                                 @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                                   st.retState [Arm64Loc.x30] &&
                                 arm64SavedOkAcrossFnSpecCallD64 st.savedMap then
                                some ([.callInd fnPtrVar desc.ccId argVars],
                                      { st with locMap := arm64AtomCallNextLocMap st.locMap calleeCc })
                              else none
  | _ => none

/-- Synthesize a non-relocated `BR rn` indirect tail-call terminator matching
    `checkArm64AtomTailBr`. -/
def synthArm64AtomTailBr (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (cfg : Arm64AtomSynthConfig) (off : Nat) (insn : Instr)
    (st : Arm64StepState) : Option (VarId × CallConvId × List VarId) :=
  match insn with
  | .br rn =>
      match arm64GprLoc? rn with
      | none => none
      | some fnLoc =>
          match arm64Lookup st.locMap fnLoc with
          | none => none
          | some fnPtrVar =>
              match cfg.indCalls.find? fun c => (c.offset == off) && c.isTail with
              | some desc =>
                  match ccTable.lookup desc.ccId with
                  | none => none
                  | some calleeCc =>
                      match lookupLocsVars st.locMap calleeCc.argLocs with
                      | none => none
                      | some argVars =>
                          if !(cfg.chunks.any fun | .localAlloca _ _ => true | _ => false) &&
                             !cc.callerReturnSlot &&
                             !calleeCc.callerReturnSlot &&
                             decide (calleeCc.stackAlign = 16) &&
                             decide (st.spOffset = 0) &&
                             (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
                             SavedLocState.beq st.retState .inReg &&
                             arm64SavedMapEq st.savedMap
                               (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                             arm64LocListEq calleeCc.retLocs cc.retLocs then
                            some (fnPtrVar, desc.ccId, argVars)
                          else none
              | none =>
                  match cfg.indCallees.find? fun c => c.off == off with
                  | none =>
                      let hasAlloc := hasLocalAllocaChunk cfg.chunks
                      let pool := if hasAlloc then cfg.tailAllocIndCallees else cfg.indCalleesExt
                      match pool.find? fun c => c.off == off with
                      | none => none
                      | some desc =>
                          if !(decide (desc.stackNeed ≤ cfg.frameSize + cfg.maxCalleeStack)) then none
                          else
                            match ccTable.lookup desc.ccId with
                            | none => none
                            | some calleeCc =>
                                match lookupLocsVars st.locMap calleeCc.argLocs with
                                | none => none
                                | some argVars =>
                                    if (hasAlloc || !(cfg.chunks.any fun | .localAlloca _ _ => true | _ => false)) &&
                                       !cc.callerReturnSlot &&
                                       !calleeCc.callerReturnSlot &&
                                       decide (calleeCc.stackAlign = 16) &&
                                       decide (st.spOffset = 0) &&
                                       (callConvToCallSig? calleeCc 0 desc.flavor).isSome &&
                                       SavedLocState.beq st.retState .inReg &&
                                       arm64SavedMapEq st.savedMap
                                         (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                                       arm64LocListEq calleeCc.retLocs cc.retLocs then
                                      some (fnPtrVar, desc.ccId, argVars)
                                    else none
                  | some desc =>
                      match ccTable.lookup desc.ccId with
                      | none => none
                      | some calleeCc =>
                          match lookupLocsVars st.locMap calleeCc.argLocs with
                          | none => none
                          | some argVars =>
                              if !(cfg.chunks.any fun | .localAlloca _ _ => true | _ => false) &&
                                 !cc.callerReturnSlot &&
                                 !calleeCc.callerReturnSlot &&
                                 decide (calleeCc.stackAlign = 16) &&
                                 decide (st.spOffset = 0) &&
                                 decide (desc.stackNeed ≤ cfg.frameSize + cfg.maxCalleeStack) &&
                                 (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                                 SavedLocState.beq st.retState .inReg &&
                                 arm64SavedMapEq st.savedMap
                                   (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                                 arm64LocListEq calleeCc.retLocs cc.retLocs then
                                some (fnPtrVar, desc.ccId, argVars)
                              else none
  | _ => none

/-- Synthesize a non-relocated intra-atom `ADR rd, #offset` matching `checkArm64AtomSelfAdr`. -/
def synthArm64AtomSelfAdr (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (off : Nat) (insn : Instr) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match insn with
  | .adr false rd offset =>
      match cfg.dataRefs.find? fun d => (d.target == .atom atom.id 0) && (d.addend == d.symAddend) with
      | none => none
      | some desc =>
          match arm64GprLoc? rd with
          | none => none
          | some loc =>
              if canClobberLoc cc st loc then
                let symAddend : Int := ((BitVec.ofNat 64 off + offset).toNat : Int)
                some ([.pure (.symAddr desc.sym symAddend) []],
                      { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (st.locMap.shift 1) loc 0 })
              else none
  | _ => none

/-! ## 3. Automatic CFG Discovery & Two-Pass Exact-Liveness Synthesis -/

private def isTermInsn : Instr → Bool
  | .b _ | .bCond _ _ | .cbz _ _ _ _ | .tbz _ _ _ _ _ | .ret _
  | .br _ | .system true _ | .udf _ => true
  | _ => false

private def branchTargetOff (curOff : Nat) (offset : BitVec 64) : Nat :=
  (BitVec.ofNat 64 curOff + offset).toNat

private structure DecodedJumpTable where
  desc : Arm64JumpTableDesc
  tblLoc : Arm64Loc
  idxLoc : Arm64Loc
  offLoc : Arm64Loc
  anchorLoc : Arm64Loc
  tgtLoc : Arm64Loc
  anchorOff : BitVec 64
  shiftAmt : Nat

private def decodeJumpTableAt (atom : CodeAtom) (cfg : Arm64AtomSynthConfig) (off : Nat) :
    Option DecodedJumpTable :=
  match cfg.jumpTablesExt.find? fun jt => jt.off == off with
  | none => none
  | some d =>
      match relaxableAdrpAddAt atom off with
      | none => none
      | some (tblRdBits, r1) =>
          match cfg.dataRefs.find? fun dr =>
              (dr.sym == d.tblSym) && (dr.symAddend == d.tblAddend) &&
              (dr.target == r1.target) && (dr.addend == r1.addend) with
          | none => none
          | some _ =>
              if !(decide (off % 4 = 0 ∧ off + 24 ≤ atom.bytes.length)) then none
              else if (relocSiteAt atom.relocs (off + 8)).isSome ||
                      (relocSiteAt atom.relocs (off + 12)).isSome ||
                      (relocSiteAt atom.relocs (off + 16)).isSome ||
                      (relocSiteAt atom.relocs (off + 20)).isSome then none
              else
                let xTbl := Reg.fromZRBits (tblRdBits.setWidth 5)
                let w2 := word32OfBytesLE atom.bytes (off + 8)
                let w3 := word32OfBytesLE atom.bytes (off + 12)
                let w4 := word32OfBytesLE atom.bytes (off + 16)
                let w5 := word32OfBytesLE atom.bytes (off + 20)
                match _root_.Arm64.decode w2, _root_.Arm64.decode w3,
                      _root_.Arm64.decode w4, _root_.Arm64.decode w5 with
                | some (.ldr .W32 .H16 false rtOff (.RegOffset baseTbl idxReg extIdx 1)),
                  some (.adr false xAnchor adrImm),
                  some (.addSubExt .W64 .ADD xTgt rnAdd rmAdd .SXTH shiftAmt),
                  some (.br brRn) =>
                    match arm64GprLoc? xTbl, arm64GprLoc? idxReg, arm64GprLoc? rtOff,
                          arm64GprLoc? xAnchor, arm64GprLoc? xTgt with
                    | some tblLoc, some idxLoc, some offLoc, some anchorLoc, some tgtLoc =>
                        if (extIdx == .UXTW || extIdx == .UXTX) &&
                           (baseTbl == xTbl) &&
                           (idxReg != xTbl) &&
                           (xAnchor != rtOff) &&
                           (rnAdd == xAnchor) &&
                           (rmAdd == rtOff) &&
                           (brRn == xTgt) &&
                           decide (shiftAmt < 64) &&
                           decide (d.entries.length < 2 ^ 30) then
                          some {
                            desc := d
                            tblLoc := tblLoc
                            idxLoc := idxLoc
                            offLoc := offLoc
                            anchorLoc := anchorLoc
                            tgtLoc := tgtLoc
                            anchorOff := BitVec.ofNat 64 (off + 12) + adrImm
                            shiftAmt := shiftAmt
                          }
                        else none
                    | _, _, _, _, _ => none
                | _, _, _, _ => none

private def jumpTableArmOffsets (jt : DecodedJumpTable) : List Nat :=
  jt.desc.entries.map fun e => (jt.anchorOff + ((e.signExtend 64 : BitVec 64) <<< jt.shiftAmt)).toNat

private def discoverBlockStartsFrom (atom : CodeAtom) (cfg : Arm64AtomSynthConfig)
    (entryOff : Nat) (stopOffsets : List Nat) :
    Except String (List Nat) := do
  let mut visited : List Nat := []
  let mut starts : List Nat := [entryOff] ++ cfg.extraBlockStarts
  let mut work : List Nat := [entryOff]
  let maxSteps := atom.bytes.length + 64
  for _ in List.range maxSteps do
    match work with
    | [] => break
    | off :: rest =>
        work := rest
        if cfg.deadOffsets.contains off || stopOffsets.contains off then
          starts := insertNatSorted off starts
        else if visited.contains off then
          pure ()
        else
          if off % 4 != 0 || off + 4 > atom.bytes.length then
            throw s!"discoverBlockStarts: out-of-bounds offset 0x{Nat.toDigits 16 off |> String.ofList}"
          visited := off :: visited
          match relocSiteAt atom.relocs off with
          | some r =>
              if r.kind == .jump26 then
                pure ()
              else if r.kind == .adrpHi21 && cfg.jumpTablesExt.any (fun jt => jt.off == off) then
                match decodeJumpTableAt atom cfg off with
                | some jt =>
                    for tgt in jumpTableArmOffsets jt do
                      starts := insertNatSorted tgt starts
                      work := tgt :: work
                | none =>
                    throw s!"discoverBlockStarts: jump table decode failed at offset {off}"
              else if (relaxableAdrpAddAt atom off).isSome || (relaxableGotPairAt atom off).isSome then
                work := (off + 8) :: work
              else if (tlsDescSeqAt atom off).isSome then
                work := (off + 16) :: work
              else
                work := (off + 4) :: work
          | none =>
              let w := word32OfBytesLE atom.bytes off
              match _root_.Arm64.decode w with
              | none =>
                  throw s!"discoverBlockStarts: undecodable word at offset {off}"
              | some insn =>
                  match insn with
                  | .b offset =>
                      let tgt := branchTargetOff off offset
                      starts := insertNatSorted tgt starts
                      work := tgt :: work
                  | .bCond _ offset | .cbz _ _ _ offset | .tbz _ _ _ _ offset =>
                      let tgt := branchTargetOff off offset
                      let fall := off + 4
                      starts := insertNatSorted tgt (insertNatSorted fall starts)
                      work := tgt :: fall :: work
                  | .ret _ | .system true _ | .udf _ => pure ()
                  | .br _ =>
                      match cfg.jumpTables.find? fun jt => jt.off == off with
                      | none => pure ()
                      | some jt =>
                          for aOff in jt.armOffsets do
                            starts := insertNatSorted aOff starts
                            work := aOff :: work
                          match jt.defOffset? with
                          | some dOff =>
                              starts := insertNatSorted dOff starts
                              work := dOff :: work
                          | none => pure ()
                  | _ =>
                      work := (off + 4) :: work
  return sortDedupNat starts

private structure RawBlock where
  off : Nat
  insnsLen : Nat
  dead : Bool
  stop : Bool := false
  deriving Repr, Inhabited

private def buildRawBlocksFrom (atom : CodeAtom) (cfg : Arm64AtomSynthConfig)
    (starts : List Nat) (stopOffsets : List Nat) :
    Except String (List RawBlock) := do
  let mut out : List RawBlock := []
  for off in starts do
    if cfg.deadOffsets.contains off then
      out := out ++ [{ off := off, insnsLen := 0, dead := true, stop := false }]
    else if stopOffsets.contains off then
      out := out ++ [{ off := off, insnsLen := 0, dead := false, stop := true }]
    else
      let mut cur := off
      let mut count := 0
      let maxLen := atom.bytes.length / 4 + 1
      for _ in List.range maxLen do
        count := count + 1
        match relocSiteAt atom.relocs cur with
        | some r =>
            if r.kind == .jump26 then
              break
            else if r.kind == .adrpHi21 && cfg.jumpTablesExt.any (fun jt => jt.off == cur) then
              count := count + 5
              break
            else if (relaxableAdrpAddAt atom cur).isSome || (relaxableGotPairAt atom cur).isSome then
              count := count + 1
              let next := cur + 8
              if starts.contains next then
                break
              cur := next
            else if (tlsDescSeqAt atom cur).isSome then
              count := count + 3
              let next := cur + 16
              if starts.contains next then
                break
              cur := next
            else
              let next := cur + 4
              if starts.contains next then
                break
              cur := next
        | none =>
            let w := word32OfBytesLE atom.bytes cur
            match _root_.Arm64.decode w with
            | none => throw s!"buildRawBlocks: undecodable word at offset {cur}"
            | some insn =>
                if isTermInsn insn then
                  break
                let next := cur + 4
                if starts.contains next then
                  break
                cur := next
      out := out ++ [{ off := off, insnsLen := count, dead := false, stop := false }]
  return out

private structure EntryState where
  locs : List Arm64Loc
  spOff : Int
  saved : PreservedMap Arm64Loc
  retState : SavedLocState
  freeSlots : List Int
  d64Spills : List (Arm64Loc × Int) := []

private instance : Inhabited EntryState where
  default := { locs := [], spOff := 0, saved := [], retState := .inReg, freeSlots := [], d64Spills := [] }

private def findBlockIdx? (raws : List RawBlock) (off : Nat) : Option BlockId :=
  let rec go (i : Nat) : List RawBlock → Option BlockId
    | [] => none
    | rb :: rest => if rb.off == off then some i else go (i + 1) rest
  go 0 raws

private def opPushes (ccTable : CallConvTable Arm64Loc) : Op → Nat
  | .pure _ _ | .undef _ | .load _ _ | .loadAtm _ _ _ | .rmwAtm _ _ _ _ _
  | .casAtm _ _ _ _ _ _ | .storeExcl _ _ _ _ | .syscall _ _ => 1
  | .assert _ | .store _ _ _ | .storeAtm _ _ _ _ => 0
  | .call _ ccId _ | .callInd _ ccId _ =>
      ((ccTable.lookup ccId).map (·.retLocs.length)).getD 0
  | .isaRaw r _ => ((arm64RawTable r).map (·.2.2.length)).getD 0

private def opUsedVars : Op → List VarId
  | .pure _ args => args
  | .undef _ => []
  | .assert c => [c]
  | .load _ a | .loadAtm _ _ a => [a]
  | .store _ a v | .storeAtm _ _ a v | .rmwAtm _ _ _ a v | .storeExcl _ _ a v => [a, v]
  | .casAtm _ _ _ a e d => [a, e, d]
  | .call _ _ args => args
  | .callInd t _ args => t :: args
  | .syscall nr args => nr :: args
  | .isaRaw _ args => args

private def initVarToLoc? (locs : List Arm64Loc) (idx : Nat) : Option Arm64Loc :=
  locs.reverse[idx]?

private structure SimBlockResult where
  undefLocs : List Arm64Loc := []
  ops : List Op
  endLocMap : LocMap Arm64Loc
  endState : Arm64StepState
  endFreeSlots : List Int
  endD64Spills : List (Arm64Loc × Int) := []
  edge1? : Option (BlockId × LocMap Arm64Loc × Arm64StepState × List Int × List (Arm64Loc × Int))
  edge2? : Option (BlockId × LocMap Arm64Loc × Arm64StepState × List Int × List (Arm64Loc × Int))
  condVar? : Option VarId
  isRet : Bool
  isUnreachable : Bool := false
  tailCall? : Option (SymId × CallConvId × List VarId) := none
  tailCallInd? : Option (VarId × CallConvId × List VarId) := none
  switchData? : Option (VarId ×
    List (BlockId × LocMap Arm64Loc × Arm64StepState × List Int × List (Arm64Loc × Int)) ×
    Option (BlockId × LocMap Arm64Loc × Arm64StepState × List Int × List (Arm64Loc × Int))) := none

private def applyBlockUndefLocs (cc : CallConv Arm64Loc) (cfg : Arm64AtomSynthConfig)
    (off : Nat) (st0 : Arm64StepState) : List Arm64Loc × List Op × Arm64StepState :=
  let requested := ((cfg.blockUndefLocs.find? (·.1 == off)).map Prod.snd).getD []
  requested.foldl (fun (accLocs, accOps, st) l =>
    if (@LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l).isNone && canClobberLoc cc st l then
      let st' := { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) l 0 }
      (accLocs ++ [l], accOps ++ [.undef (Arm64Loc.ty l)], st')
    else
      (accLocs, accOps, st)) ([], [], st0)

private def simBlockFull (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (cfg : Arm64AtomSynthConfig) (raws : List RawBlock)
    (rb : RawBlock) (st0 : Arm64StepState) (fs0 : List Int)
    (d640 : List (Arm64Loc × Int) := []) : Except String SimBlockResult := do
  let localBaseOff? := some (frameChunksLocalBaseOff cfg.frameSize cfg.chunks)
  let (undefLocs, initOps, stInit) := applyBlockUndefLocs cc cfg rb.off st0
  let mut st := stInit
  let mut fs := fs0
  let mut d64 := d640
  let mut ops : List Op := initOps
  let mut curOff := rb.off
  let mut rem := rb.insnsLen
  for _ in List.range rb.insnsLen do
    if rem == 0 then
      break
    let isLast := rem == 1
    match relocSiteAt atom.relocs curOff with
    | some r =>
        if r.kind == .jump26 then
          if !isLast then
            throw s!"simBlock: non-terminal jump26 at offset {curOff}"
          match synthArm64AtomTailJump26 atom ccTable cc cfg curOff st with
          | none => throw s!"simBlock: jump26 tail call failed at offset {curOff}"
          | some tc =>
              return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                       endD64Spills := d64,
                       edge1? := none, edge2? := none, condVar? := none, isRet := false,
                       tailCall? := some tc }
        else if r.kind == .adrpHi21 && cfg.jumpTablesExt.any (fun jt => jt.off == curOff) then
          if rem != 6 then
            throw s!"simBlock: jump table at offset {curOff} expected 6 remaining insns (got {rem})"
          match decodeJumpTableAt atom cfg curOff with
          | none => throw s!"simBlock: jump table decode failed at offset {curOff}"
          | some jt =>
              let clobLocs := [jt.tblLoc, jt.offLoc, jt.anchorLoc, jt.tgtLoc]
              if !(canClobberLoc cc st jt.tblLoc && canClobberLoc cc st jt.offLoc &&
                   canClobberLoc cc st jt.anchorLoc && canClobberLoc cc st jt.tgtLoc) then
                throw s!"simBlock: jump table scratch register preserved at offset {curOff}"
              match arm64Lookup st.locMap jt.idxLoc with
              | none => throw s!"simBlock: jump table index register missing at offset {curOff}"
              | some scrut =>
                  let postLocMap := st.locMap.filter fun p =>
                    !(clobLocs.any fun cl => arm64LocEq p.1 cl)
                  let mut swEdges : List (BlockId × LocMap Arm64Loc × Arm64StepState × List Int × List (Arm64Loc × Int)) := []
                  for tgtOff in jumpTableArmOffsets jt do
                    match findBlockIdx? raws tgtOff with
                    | none => throw s!"simBlock: missing jump table arm block at offset {tgtOff}"
                    | some tgtBlk => swEdges := swEdges ++ [(tgtBlk, postLocMap, st, fs, d64)]
                  return { undefLocs, ops, endLocMap := postLocMap, endState := st, endFreeSlots := fs,
                           endD64Spills := d64,
                           edge1? := none, edge2? := none, condVar? := none, isRet := false,
                           switchData? := some (scrut, swEdges, none) }
        else if r.kind == .adrpHi21 && (relaxableAdrpAddAt atom curOff).isSome then
          if rem < 2 then
            throw s!"simBlock: truncated adrpHi21 pair at offset {curOff}"
          match synthArm64AtomAdrpAdd atom cc cfg curOff st with
          | none => throw s!"simBlock: adrpHi21+addLo12 failed at offset {curOff}"
          | some (aOps, st') =>
              ops := ops ++ aOps
              st := st'
              curOff := curOff + 8
              rem := rem - 2
              if rem == 0 then
                match findBlockIdx? raws curOff with
                | none => throw s!"simBlock: missing fallthrough block at offset {curOff}"
                | some fallBlk =>
                    return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                             endD64Spills := d64,
                             edge1? := some (fallBlk, st.locMap, st, fs, d64), edge2? := none,
                             condVar? := none, isRet := false }
        else if (relaxableGotPairAt atom curOff).isSome then
          if rem < 2 then
            throw s!"simBlock: truncated GOT pair at offset {curOff}"
          match synthArm64AtomGotPair atom cc cfg curOff st with
          | none => throw s!"simBlock: GOT pair failed at offset {curOff}"
          | some (gOps, st') =>
              ops := ops ++ gOps
              st := st'
              curOff := curOff + 8
              rem := rem - 2
              if rem == 0 then
                match findBlockIdx? raws curOff with
                | none => throw s!"simBlock: missing fallthrough block at offset {curOff}"
                | some fallBlk =>
                    return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                             endD64Spills := d64,
                             edge1? := some (fallBlk, st.locMap, st, fs, d64), edge2? := none,
                             condVar? := none, isRet := false }
        else if (tlsDescSeqAt atom curOff).isSome then
          if rem < 4 then
            throw s!"simBlock: truncated TLSDESC sequence at offset {curOff}"
          match synthArm64AtomTlsDesc atom cc cfg curOff st with
          | none => throw s!"simBlock: TLSDESC sequence failed at offset {curOff}"
          | some (tOps, st') =>
              ops := ops ++ tOps
              st := st'
              curOff := curOff + 16
              rem := rem - 4
              if rem == 0 then
                match findBlockIdx? raws curOff with
                | none => throw s!"simBlock: missing fallthrough block at offset {curOff}"
                | some fallBlk =>
                    return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                             endD64Spills := d64,
                             edge1? := some (fallBlk, st.locMap, st, fs, d64), edge2? := none,
                             condVar? := none, isRet := false }
        else
          let step? : Option (List Op × Arm64StepState) :=
            if r.kind == .adrpHi21 then
              synthArm64AtomSingleAdrp atom cc cfg curOff st
            else if r.kind == .addLo12 then
              match synthArm64AtomSingleAddLo12 atom cc cfg curOff st with
              | some res => some res
              | none => synthArm64AtomStandaloneReloc atom cc cfg curOff r st
            else if r.kind == .adrGotPage then
              match synthArm64AtomAdrpGot atom cc cfg curOff st with
              | some res => some res
              | none => synthArm64AtomSingleAdrp atom cc cfg curOff st
            else if r.kind == .ld64GotLo12Nc then
              match synthArm64AtomGotLdr atom cc cfg curOff st with
              | some res => some res
              | none => synthArm64AtomLdstLo12Ext atom cc cfg curOff st
            else if isLdstLo12RelocKind r.kind then
              match synthArm64AtomLdstLo12 atom cc cfg curOff st with
              | some res => some res
              | none =>
                  match synthArm64AtomLdstLo12Ext atom cc cfg curOff st with
                  | some res => some res
                  | none => synthArm64AtomStandaloneReloc atom cc cfg curOff r st
            else
              synthArm64AtomCall26 atom ccTable cc cfg curOff st
          match step? with
          | none => throw s!"simBlock: relocated step ({repr r.kind}) failed at offset {curOff}"
          | some (cOps, st') =>
              ops := ops ++ cOps
              st := st'
              curOff := curOff + 4
              rem := rem - 1
              if rem == 0 then
                match findBlockIdx? raws curOff with
                | none => throw s!"simBlock: missing fallthrough block at offset {curOff}"
                | some fallBlk =>
                    return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                             endD64Spills := d64,
                             edge1? := some (fallBlk, st.locMap, st, fs, d64), edge2? := none,
                             condVar? := none, isRet := false }
    | none =>
        let w := word32OfBytesLE atom.bytes curOff
        match _root_.Arm64.decode w with
        | none => throw s!"simBlock: undecodable word at offset {curOff}"
        | some insn =>
            if isLast && isTermInsn insn then
              match insn with
              | .b offset =>
                  let tgtOff := branchTargetOff curOff offset
                  match findBlockIdx? raws tgtOff with
                  | none => throw s!"simBlock: missing B target at offset {tgtOff}"
                  | some tgtBlk =>
                      return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                               endD64Spills := d64,
                               edge1? := some (tgtBlk, st.locMap, st, fs, d64), edge2? := none,
                               condVar? := none, isRet := false }
              | .bCond cond offset =>
                  match arm64CondOps cond st.locMap with
                  | none => throw s!"simBlock: bCond flags missing at offset {curOff}"
                  | some (cOps, condVar) =>
                      let shifted := LocMap.shift st.locMap cOps.length
                      let tgtOff := branchTargetOff curOff offset
                      let fallOff := curOff + 4
                      match findBlockIdx? raws tgtOff, findBlockIdx? raws fallOff with
                      | some tBlk, some eBlk =>
                          return { undefLocs, ops := ops ++ cOps, endLocMap := shifted, endState := st,
                                   endFreeSlots := fs, endD64Spills := d64,
                                   edge1? := some (tBlk, shifted, st, fs, d64),
                                   edge2? := some (eBlk, shifted, st, fs, d64),
                                   condVar? := some condVar, isRet := false }
                      | _, _ => throw s!"simBlock: missing bCond target at offset {curOff}"
              | .cbz w isNz rt offset =>
                  match arm64CbzOps w isNz rt st.locMap with
                  | none => throw s!"simBlock: cbz reg missing at offset {curOff}"
                  | some (cOps, condVar) =>
                      let shifted := LocMap.shift st.locMap cOps.length
                      let tgtOff := branchTargetOff curOff offset
                      let fallOff := curOff + 4
                      match findBlockIdx? raws tgtOff, findBlockIdx? raws fallOff with
                      | some tBlk, some eBlk =>
                          return { undefLocs, ops := ops ++ cOps, endLocMap := shifted, endState := st,
                                   endFreeSlots := fs, endD64Spills := d64,
                                   edge1? := some (tBlk, shifted, st, fs, d64),
                                   edge2? := some (eBlk, shifted, st, fs, d64),
                                   condVar? := some condVar, isRet := false }
                      | _, _ => throw s!"simBlock: missing cbz target at offset {curOff}"
              | .tbz _ isNz rt bitPos offset =>
                  match arm64TbzOps isNz rt bitPos st.locMap with
                  | none => throw s!"simBlock: tbz reg missing at offset {curOff}"
                  | some (cOps, condVar) =>
                      let shifted := LocMap.shift st.locMap cOps.length
                      let tgtOff := branchTargetOff curOff offset
                      let fallOff := curOff + 4
                      match findBlockIdx? raws tgtOff, findBlockIdx? raws fallOff with
                      | some tBlk, some eBlk =>
                          return { undefLocs, ops := ops ++ cOps, endLocMap := shifted, endState := st,
                                   endFreeSlots := fs, endD64Spills := d64,
                                   edge1? := some (tBlk, shifted, st, fs, d64),
                                   edge2? := some (eBlk, shifted, st, fs, d64),
                                   condVar? := some condVar, isRet := false }
                      | _, _ => throw s!"simBlock: missing tbz target at offset {curOff}"
              | .ret _ =>
                  return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                           endD64Spills := d64,
                           edge1? := none, edge2? := none, condVar? := none, isRet := true }
              | .br rn =>
                  match cfg.jumpTables.find? fun jt => jt.off == curOff with
                  | some jt =>
                      let swOps? : Option (List Op × VarId × Nat) :=
                        if jt.isStride then
                          let anchor := Arm64SwitchAddr.sym jt.selfSym (Int.ofNat (jt.armOffsets.headD 0))
                          arm64SwitchStrideOps anchor jt.shift rn jt.scrutLoc st.locMap
                        else
                          let armAddrs := jt.armOffsets.map fun aOff => Arm64SwitchAddr.sym jt.selfSym (Int.ofNat aOff)
                          let defAddr? := jt.defOffset?.map fun dOff => Arm64SwitchAddr.sym jt.selfSym (Int.ofNat dOff)
                          arm64SwitchTableOps armAddrs defAddr? rn jt.scrutLoc st.locMap
                      match swOps? with
                      | none => throw s!"simBlock: jump-table switch ops failed at offset {curOff}"
                      | some (swOps, scrutVar, pushed) =>
                          let shifted := LocMap.shift st.locMap pushed
                          let mut armEdges : List (BlockId × LocMap Arm64Loc × Arm64StepState × List Int × List (Arm64Loc × Int)) := []
                          for aOff in jt.armOffsets do
                            match findBlockIdx? raws aOff with
                            | none => throw s!"simBlock: missing switch arm block at offset {aOff}"
                            | some aBlk => armEdges := armEdges ++ [(aBlk, shifted, st, fs, d64)]
                          let defEdge? ←
                            match jt.defOffset? with
                            | none => pure none
                            | some dOff =>
                                match findBlockIdx? raws dOff with
                                | none => throw s!"simBlock: missing switch default block at offset {dOff}"
                                | some dBlk => pure (some (dBlk, shifted, st, fs, d64))
                          return { undefLocs, ops := ops ++ swOps, endLocMap := shifted, endState := st,
                                   endFreeSlots := fs, endD64Spills := d64, edge1? := none, edge2? := none,
                                   condVar? := none, isRet := false,
                                   switchData? := some (scrutVar, armEdges, defEdge?) }
                  | none =>
                      match synthArm64AtomTailBr ccTable cc cfg curOff insn st with
                      | none => throw s!"simBlock: br indirect tail call failed at offset {curOff}"
                      | some tci =>
                          return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                                   endD64Spills := d64,
                                   edge1? := none, edge2? := none, condVar? := none, isRet := false,
                                   tailCallInd? := some tci }
              | .system true _ | .udf _ =>
                  return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                           endD64Spills := d64,
                           edge1? := none, edge2? := none, condVar? := none, isRet := false,
                           isUnreachable := true }
              | _ => throw s!"simBlock: unexpected terminator at offset {curOff}"
            else
              match insn with
              | .bl disp =>
                  match synthArm64AtomSelfCall atom ccTable cc cfg curOff disp st with
                  | none => throw s!"simBlock: self-recursive bl failed at offset {curOff}"
                  | some (cOps, st') =>
                      ops := ops ++ cOps
                      st := st'
                      curOff := curOff + 4
                      rem := rem - 1
                      if rem == 0 then
                        match findBlockIdx? raws curOff with
                        | none => throw s!"simBlock: missing fallthrough block at offset {curOff}"
                        | some fallBlk =>
                            return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                                     endD64Spills := d64,
                                     edge1? := some (fallBlk, st.locMap, st, fs, d64), edge2? := none,
                                     condVar? := none, isRet := false }
              | .blr _ =>
                  match synthArm64AtomBlr ccTable cc cfg curOff insn st with
                  | none => throw s!"simBlock: blr indirect call failed at offset {curOff}"
                  | some (iOps, st') =>
                      ops := ops ++ iOps
                      st := st'
                      curOff := curOff + 4
                      rem := rem - 1
                      if rem == 0 then
                        match findBlockIdx? raws curOff with
                        | none => throw s!"simBlock: missing fallthrough block at offset {curOff}"
                        | some fallBlk =>
                            return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                                     endD64Spills := d64,
                                     edge1? := some (fallBlk, st.locMap, st, fs, d64), edge2? := none,
                                     condVar? := none, isRet := false }
              | _ =>
                  let stepRes? : Option (List Op × Arm64StepState × List Int × List (Arm64Loc × Int)) :=
                    match synthArm64AtomSelfAdr atom cc cfg curOff insn st with
                    | some (aOps, st') => some (aOps, st', fs, d64)
                    | none =>
                        match checkArm64AtomStpD64Spill insn st fs with
                        | some (st', fs') => some ([], st', fs', d64)
                        | none =>
                            match checkArm64AtomLdpD64Reload insn st fs with
                            | some (st', fs') => some ([], st', fs', d64)
                            | none =>
                                synthArm64AtomNoRelocStepD64 cc localBaseOff? insn st fs d64
                  match stepRes? with
                  | none => throw s!"simBlock: unsupported instruction at offset {curOff}: {repr insn}"
                  | some (iOps, st', fs', d64') =>
                      ops := ops ++ iOps
                      st := st'
                      fs := fs'
                      d64 := d64'
                      curOff := curOff + 4
                      rem := rem - 1
                      if rem == 0 then
                        match findBlockIdx? raws curOff with
                        | none => throw s!"simBlock: missing fallthrough block at offset {curOff}"
                        | some fallBlk =>
                            return { undefLocs, ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                                     endD64Spills := d64,
                                     edge1? := some (fallBlk, st.locMap, st, fs, d64), edge2? := none,
                                     condVar? := none, isRet := false }
  throw s!"simBlock: empty live block at offset {rb.off}"

private def emitFnFromEntries (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (cfg : Arm64AtomSynthConfig) (raws : List RawBlock)
    (entries : Array EntryState) (entryIdx : BlockId := 0)
    (stopLocs? : Option (List Arm64Loc) := none) :
    Except String (Arm64AtomHints × V4Fn) := do
  let mut hintBlocks : List Arm64AtomBlockHint := []
  let mut v4Blocks : List V4Block := []
  for i in List.range raws.length do
    let rb := raws[i]!
    let es := entries[i]!
    if rb.dead then
      hintBlocks := hintBlocks ++ [{
        off := rb.off
        insnsLen := 0
        entryLocs := []
        spOff := es.spOff
        saved := es.saved
        retState := es.retState
        freeSlots := es.freeSlots
        dead := true
        stop := false
      }]
      v4Blocks := v4Blocks ++ [{ params := [], ops := [], term := .unreachable }]
    else if rb.stop then
      let entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq es.locs
      let retLocs := stopLocs?.getD es.locs
      let retVars ← match lookupLocsVars entryLocs retLocs with
        | some vs => pure vs
        | none => throw s!"emitFn: missing stop-block return loc at block {i} (offset {rb.off})"
      hintBlocks := hintBlocks ++ [{
        off := rb.off
        insnsLen := 0
        entryLocs := entryLocs
        spOff := es.spOff
        saved := es.saved
        retState := es.retState
        freeSlots := es.freeSlots
        dead := false
        stop := true
      }]
      v4Blocks := v4Blocks ++ [{
        params := es.locs.map Arm64Loc.ty
        ops := []
        term := .ret retVars
      }]
    else
      let entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq es.locs
      let st0 : Arm64StepState :=
        { locMap := entryLocs
          spOffset := es.spOff
          savedMap := es.saved
          retState := es.retState
          spills := cfg.spills }
      let res ← simBlockFull atom ccTable cc cfg raws rb st0 es.freeSlots es.d64Spills
      let term : Term ←
        if res.isRet then
          match lookupLocsVars res.endLocMap cc.retLocs with
          | none => throw s!"emitFn: missing return register at block {i} (offset {rb.off})"
          | some retVars => pure (.ret retVars)
        else if res.isUnreachable then
          pure .unreachable
        else
          match res.tailCall?, res.tailCallInd? with
          | some (sym, ccId, argVars), _ => pure (.tailCall sym ccId argVars)
          | none, some (fnPtrVar, ccId, argVars) => pure (.tailCallInd fnPtrVar ccId argVars)
          | none, none =>
              match res.switchData? with
              | some (scrutVar, armEdges, defEdge?) =>
                  let mut arms : List (BlockId × List VarId) := []
                  for (aBlk, aLm, _, _, _) in armEdges do
                    let aEs := entries[aBlk]!
                    match lookupLocsVars aLm aEs.locs with
                    | some aArgs => arms := arms ++ [(aBlk, aArgs)]
                    | none => throw s!"emitFn: missing switch arm arg at block {i} (offset {rb.off})"
                  let defTgt? ←
                    match defEdge? with
                    | none => pure none
                    | some (dBlk, dLm, _, _, _) =>
                        let dEs := entries[dBlk]!
                        match lookupLocsVars dLm dEs.locs with
                        | some dArgs => pure (some (dBlk, dArgs))
                        | none => throw s!"emitFn: missing switch default arg at block {i} (offset {rb.off})"
                  pure (.switch scrutVar arms defTgt?)
              | none =>
                  match res.condVar?, res.edge1?, res.edge2? with
                  | some condVar, some (tBlk, tLm, _, _, _), some (eBlk, eLm, _, _, _) =>
                      let tEs := entries[tBlk]!
                      let eEs := entries[eBlk]!
                      match lookupLocsVars tLm tEs.locs, lookupLocsVars eLm eEs.locs with
                      | some tArgs, some eArgs => pure (.condBr condVar tBlk tArgs eBlk eArgs)
                      | _, _ => throw s!"emitFn: missing condBr target arg at block {i} (offset {rb.off})"
                  | none, some (tgtBlk, lm, _, _, _), none =>
                      let tgtEs := entries[tgtBlk]!
                      match lookupLocsVars lm tgtEs.locs with
                      | some args => pure (.br tgtBlk args)
                      | none => throw s!"emitFn: missing br target arg at block {i} (offset {rb.off})"
                  | _, _, _ => throw s!"emitFn: malformed edges at block {i} (offset {rb.off})"
      hintBlocks := hintBlocks ++ [{
        off := rb.off
        insnsLen := rb.insnsLen
        entryLocs := entryLocs
        spOff := es.spOff
        saved := es.saved
        retState := es.retState
        freeSlots := es.freeSlots
        dead := false
        stop := false
        undefLocs := res.undefLocs
        d64Spills := es.d64Spills
      }]
      v4Blocks := v4Blocks ++ [{
        params := es.locs.map Arm64Loc.ty
        ops := res.ops
        term := term
      }]
  let resolvedJumpTablesExt : List Arm64JumpTableDesc :=
    cfg.jumpTablesExt.map fun d =>
      match decodeJumpTableAt atom cfg d.off with
      | some jt =>
          match (jumpTableArmOffsets jt).mapM (findBlockIdx? raws) with
          | some armBlks => { d with arms := armBlks }
          | none => d
      | none => d
  let hints : Arm64AtomHints :=
    { frameSize := cfg.frameSize
      maxCalleeStack := cfg.maxCalleeStack
      chunks := cfg.chunks
      spills := cfg.spills
      callees := cfg.callees
      dataRefs := cfg.dataRefs
      gotRefs := cfg.gotRefs
      indCalls := cfg.indCalls
      blocks := hintBlocks
      indCallees := cfg.indCallees
      jumpTables := cfg.jumpTables
      gotPairs := cfg.gotPairs
      tlsDescRefs := cfg.tlsDescRefs
      tailAllocCallees := cfg.tailAllocCallees
      indCalleesExt := cfg.indCalleesExt
      tailAllocIndCallees := cfg.tailAllocIndCallees
      jumpTablesExt := resolvedJumpTablesExt }
  let fn : V4Fn :=
    { cc := cfg.fnCc
      entry := entryIdx
      allocas := allocasOfChunks cfg.chunks
      blocks := v4Blocks }
  return (hints, fn)

private def pruneEntryLocsByLiveness (ccTable : CallConvTable Arm64Loc)
    (raws : List RawBlock) (entries : Array EntryState) (fn : V4Fn)
    (entryIdx : BlockId := 0) : Array EntryState := Id.run do
  let n := raws.length
  let mut live : Array (List Arm64Loc) := Array.replicate n []
  let mut depEdges : Array (List (BlockId × Arm64Loc × Arm64Loc)) := Array.replicate n []
  -- Direct uses in each block + pass-through dependency edges
  for i in List.range n do
    let rb := raws[i]!
    let es := entries[i]!
    let blk := fn.blocks[i]!
    if i == entryIdx then
      live := live.set! i es.locs
    else if rb.dead then
      live := live.set! i []
    else
      let mut used : List Arm64Loc := []
      let mut depth := 0
      for op in blk.ops do
        for v in opUsedVars op do
          if v ≥ depth then
            match initVarToLoc? es.locs (v - depth) with
            | some loc => used := insertLocSorted loc used
            | none => pure ()
        depth := depth + opPushes ccTable op
      let addDirectVar (u : List Arm64Loc) (v : VarId) : List Arm64Loc :=
        if v ≥ depth then
          match initVarToLoc? es.locs (v - depth) with
          | some loc => insertLocSorted loc u
          | none => u
        else u
      let mut edges : List (BlockId × Arm64Loc × Arm64Loc) := []
      let addBranchArgs (tgt : BlockId) (args : List VarId)
          (ed : List (BlockId × Arm64Loc × Arm64Loc)) : List (BlockId × Arm64Loc × Arm64Loc) :=
        let tgtLocs := entries[tgt]!.locs
        (args.zip tgtLocs).foldl (fun acc (v, tgtLoc) =>
          if v ≥ depth then
            match initVarToLoc? es.locs (v - depth) with
            | some srcLoc => (tgt, tgtLoc, srcLoc) :: acc
            | none => acc
          else acc) ed
      match blk.term with
      | .ret retVars =>
          for v in retVars do
            used := addDirectVar used v
      | .tailCall _ _ argVars =>
          for v in argVars do
            used := addDirectVar used v
      | .tailCallInd fnPtrVar _ argVars =>
          used := addDirectVar used fnPtrVar
          for v in argVars do
            used := addDirectVar used v
      | .br tgt args =>
          edges := addBranchArgs tgt args edges
      | .condBr condVar tBlk tArgs eBlk eArgs =>
          used := addDirectVar used condVar
          edges := addBranchArgs tBlk tArgs edges
          edges := addBranchArgs eBlk eArgs edges
      | .switch scrut arms defTgt =>
          used := addDirectVar used scrut
          for (tgt, args) in arms do
            edges := addBranchArgs tgt args edges
          match defTgt with
          | some (dBlk, dArgs) => edges := addBranchArgs dBlk dArgs edges
          | none => pure ()
      | _ => pure ()
      live := live.set! i used
      depEdges := depEdges.set! i edges
  -- Backward liveness fixpoint
  for _ in List.range (n * 40 + 16) do
    let mut changed := false
    for i in List.range n do
      if i != entryIdx && !(raws[i]!).dead then
        let mut cur := live[i]!
        for (tgt, tgtLoc, srcLoc) in depEdges[i]! do
          if (live[tgt]!).any (arm64LocEq tgtLoc) then
            if !(cur.any (arm64LocEq srcLoc)) then
              cur := insertLocSorted srcLoc cur
              changed := true
        if changed then
          live := live.set! i cur
    if !changed then break
  let mut pruned := entries
  for i in List.range n do
    let es := entries[i]!
    pruned := pruned.set! i { es with locs := live[i]! }
  return pruned

private def synthArm64AtomCore (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cfg : Arm64AtomSynthConfig)
    (entryOff : Nat) (entryLocs? : Option (List Arm64Loc))
    (entrySpOff : Int) (entrySaved? : Option (PreservedMap Arm64Loc))
    (entryRetState : SavedLocState) (entryFreeSlots? : Option (List Int))
    (stopOffsets : List Nat) (stopLocs? : Option (List Arm64Loc)) :
    Except String (Arm64AtomHints × V4Fn) := do
  let cc ← match ccTable.lookup cfg.fnCc with
    | some cc => pure cc
    | none => throw s!"synthArm64Atom: unknown call convention {cfg.fnCc}"
  let starts ← discoverBlockStartsFrom atom cfg entryOff stopOffsets
  let raws ← buildRawBlocksFrom atom cfg starts stopOffsets
  let entryIdx ← match findBlockIdx? raws entryOff with
    | some idx => pure idx
    | none => throw s!"synthArm64Atom: missing entry block at offset {entryOff}"
  let n := raws.length
  let initFreeSlots := entryFreeSlots?.getD (frameChunksInitSlots (-(cfg.frameSize : Int)) cfg.chunks)
  let initSaved := entrySaved?.getD (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc)
  let initLocs := entryLocs?.getD cc.argLocs
  let mut entries? : Array (Option EntryState) := Array.replicate n none
  entries? := entries?.set! entryIdx (some {
    locs := initLocs
    spOff := entrySpOff
    saved := initSaved
    retState := entryRetState
    freeSlots := initFreeSlots
  })
  let mut work : List BlockId := [entryIdx]
  let maxIters := n * 64 + 64
  for _ in List.range maxIters do
    match work with
    | [] => break
    | b :: rest =>
        work := rest
        let rb := raws[b]!
        if rb.dead || rb.stop then
          pure ()
        else
          match entries?[b]! with
          | none => pure ()
          | some es =>
              let st0 : Arm64StepState :=
                { locMap := @LocMap.ofParams Arm64Loc arm64LocDecEq es.locs
                  spOffset := es.spOff
                  savedMap := es.saved
                  retState := es.retState
                  spills := cfg.spills }
              let res ← simBlockFull atom ccTable cc cfg raws rb st0 es.freeSlots es.d64Spills
              let processEdge (edge? : Option (BlockId × LocMap Arm64Loc × Arm64StepState × List Int × List (Arm64Loc × Int)))
                  (ent : Array (Option EntryState)) (wk : List BlockId) :
                  Except String (Array (Option EntryState) × List BlockId) := do
                match edge? with
                | none => return (ent, wk)
                | some (tgt, lm, stEnd, fsEnd, d64End) =>
                    let tgtRb := raws[tgt]!
                    let outLocs := if tgtRb.dead then [] else canonLocs (lm.map Prod.fst)
                    match ent[tgt]! with
                    | none =>
                        let newEs : EntryState :=
                          { locs := outLocs
                            spOff := stEnd.spOffset
                            saved := stEnd.savedMap
                            retState := stEnd.retState
                            freeSlots := fsEnd
                            d64Spills := d64End }
                        let wk' := if tgtRb.dead || tgtRb.stop then wk else tgt :: wk
                        return (ent.set! tgt (some newEs), wk')
                    | some curEs =>
                        if curEs.spOff != stEnd.spOffset ||
                           !arm64SavedMapEq curEs.saved stEnd.savedMap ||
                           !SavedLocState.beq curEs.retState stEnd.retState ||
                           !permSlots curEs.freeSlots fsEnd ||
                           !permD64Spills curEs.d64Spills d64End then
                          throw s!"synthArm64Atom: mismatched stack/saved state at block {tgt} (offset {tgtRb.off})"
                        if tgtRb.dead then
                          return (ent, wk)
                        else
                          let inter := curEs.locs.filter fun l => outLocs.any (arm64LocEq l)
                          if inter.length < curEs.locs.length then
                            let wk' := if tgtRb.stop then wk else tgt :: wk
                            return (ent.set! tgt (some { curEs with locs := inter }), wk')
                          else
                            return (ent, wk)
              let (e1, w1) ← processEdge res.edge1? entries? work
              let (e2, w2) ← processEdge res.edge2? e1 w1
              let mut eCur := e2
              let mut wCur := w2
              match res.switchData? with
              | none => pure ()
              | some (_, armEdges, defEdge?) =>
                  for armEdge in armEdges do
                    let (en, wn) ← processEdge (some armEdge) eCur wCur
                    eCur := en
                    wCur := wn
                  let (en, wn) ← processEdge defEdge? eCur wCur
                  eCur := en
                  wCur := wn
              entries? := eCur
              work := wCur
  let mut fullEntries : Array EntryState := #[]
  for i in List.range n do
    match entries?[i]! with
    | some es => fullEntries := fullEntries.push es
    | none => throw s!"synthArm64Atom: unreachable block {i} at offset {raws[i]!.off}"
  -- Pass 1: emit with full defined locs
  let (_hints1, fn1Full) ← emitFnFromEntries atom ccTable cc cfg raws fullEntries entryIdx stopLocs?
  -- Pass 2: prune non-entry block params via exact backward liveness
  let prunedEntries := pruneEntryLocsByLiveness ccTable raws fullEntries fn1Full entryIdx
  emitFnFromEntries atom ccTable cc cfg raws prunedEntries entryIdx stopLocs?

/-- Synthesize `(Arm64AtomHints, l1Fn)` for `atom` under `ccTable` and `cfg`. -/
def synthArm64Atom (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cfg : Arm64AtomSynthConfig) : Except String (Arm64AtomHints × V4Fn) := do
  let (hints, fn1) ← synthArm64AtomCore atom ccTable cfg 0 none 0 none .inReg none [] none
  if !checkArm64Atom atom ccTable hints fn1 then
    throw "synthArm64Atom: synthesized (hints, fn1) failed checkArm64Atom self-check"
  return (hints, fn1)

/-- Synthesize `(hints, l1Fn, l2Fn)` and self-check both Cert 1 (`checkArm64Atom`) and Cert 2
    (`checkRaise`). -/
def synthArm64AtomL2 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cfg : Arm64AtomSynthConfig) (l2Hints : L2Hints := L2Hints.default) :
    Except String (Arm64AtomHints × V4Fn × V4Fn) := do
  let (hints, l1Fn) ← synthArm64Atom atom ccTable cfg
  let l2Fn := raiseFn .erased l1Fn l2Hints
  if !checkRaise .erased l1Fn l2Hints l2Fn then
    throw "synthArm64AtomL2: synthesized l2Fn failed checkRaise self-check"
  return (hints, l1Fn, l2Fn)

/-- Synthesize `(Arm64AtomHints, l1Fn)` for a mid-atom segment starting at `entryOff` and
    optionally terminating at `stopOffsets`, self-checked with `checkArm64AtomSegment`. -/
def synthArm64AtomSegment (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cfg : Arm64AtomSynthConfig)
    (entryOff : Nat := 0)
    (entryLocs? : Option (List Arm64Loc) := none)
    (entrySpOff : Int := 0)
    (entrySaved? : Option (PreservedMap Arm64Loc) := none)
    (entryRetState : SavedLocState := .inReg)
    (entryFreeSlots? : Option (List Int) := none)
    (stopOffsets : List Nat := [])
    (stopLocs? : Option (List Arm64Loc) := none) :
    Except String (Arm64AtomHints × V4Fn) := do
  let (hints, fn1) ← synthArm64AtomCore atom ccTable cfg
    entryOff entryLocs? entrySpOff entrySaved? entryRetState entryFreeSlots? stopOffsets stopLocs?
  if !checkArm64AtomSegment atom ccTable hints fn1 then
    throw "synthArm64AtomSegment: synthesized (hints, fn1) failed checkArm64AtomSegment self-check"
  return (hints, fn1)

/-- Synthesize `(hints, l1Fn, l2Fn)` for a mid-atom segment and self-check both Cert 1
    (`checkArm64AtomSegment`) and Cert 2 (`checkRaise`). -/
def synthArm64AtomSegmentL2 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cfg : Arm64AtomSynthConfig)
    (entryOff : Nat := 0)
    (entryLocs? : Option (List Arm64Loc) := none)
    (entrySpOff : Int := 0)
    (entrySaved? : Option (PreservedMap Arm64Loc) := none)
    (entryRetState : SavedLocState := .inReg)
    (entryFreeSlots? : Option (List Int) := none)
    (stopOffsets : List Nat := [])
    (stopLocs? : Option (List Arm64Loc) := none)
    (l2Hints : L2Hints := L2Hints.default) :
    Except String (Arm64AtomHints × V4Fn × V4Fn) := do
  let (hints, l1Fn) ← synthArm64AtomSegment atom ccTable cfg
    entryOff entryLocs? entrySpOff entrySaved? entryRetState entryFreeSlots? stopOffsets stopLocs?
  let l2Fn := raiseFn .erased l1Fn l2Hints
  if !checkRaise .erased l1Fn l2Hints l2Fn then
    throw "synthArm64AtomSegmentL2: synthesized l2Fn failed checkRaise self-check"
  return (hints, l1Fn, l2Fn)

end ProofLib.Arm64.V4
