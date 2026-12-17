/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomCps
public import ProofLib.Core.V4.L2.Raise

import ProofLib.Arm64.V4.Arm64AtomSynth
import ProofLib.BV.Decode

/-!
# Placement-Generic CPS / EH / Landing-Pad `CodeAtom` → V4 L1/L2 Synthesizer

Synthesizes canonical `CpsAtomHints` and `V4Fn` (L1 and L2) certificates for a placement-generic
relocatable `CodeAtom` targeting `ProofLib.Arm64.V4.checkCpsAtom` and
`ProofLib.V4.L2.checkRaise`:

- **Automatic frame-state capture**: populates `spOff`, `saved`, `retState`, and `freeSlots` in
  emitted `CpsNoreturnDesc` and `CpsInvokeDesc` records directly from the simulated
  `Arm64StepState` at each call offset.
- **CPS / EH instruction support**: extends `synthArm64AtomNoRelocStep` and
  `synthArm64AtomCall26` with 32-bit `BFXIL` (`synthArm64BfxilInsn`), fused relaxable `ADRP+ADD`
  symbol relocations (`synthCpsAdrpAdd`), noreturn CPS `.call26` terminators (`Term.tailCall`),
  dual-exit invoke `.call26` terminators (`Op.call` + `Term.condBr 2 lpBlk lpArgs normBlk normArgs`),
  and arbitrary non-zero landing-pad entry offsets (`entryOff`, `entryArgLocs?`, `entrySaved?`).
- **Two-pass exact-liveness synthesis**: discovers reachable CFG blocks, computes forward
  defined-location intersections, prunes non-entry block parameters via an exact backward liveness
  fixpoint, and self-checks both `checkCpsAtom` and `checkRaise .erased`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.V4

open _root_.Arm64
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.L2

/-! ## 1. Configuration & Result Structures -/

/-- Lightweight user specification for a noreturn CPS `.call26` terminator (`Term.tailCall`) at
    `off`. Frame state (`spOff`, `saved`, `retState`, `freeSlots`) is synthesized automatically. -/
structure CpsNoreturnSpec where
  off : Nat
  sym : SymId
  target : TargetRef
  addend : Int := 0
  ccId : CallConvId
  argLocs : List Arm64Loc
  deriving Repr

/-- Lightweight user specification for a dual-exit invoke `.call26` terminator (`Op.call` +
    `Term.condBr 2 lpBlk lpArgs normBlk normArgs`) at `off` returning normally to `off + 4` or
    unwinding to `lpOff`. Frame state (`spOff`, `saved`, `retState`, `freeSlots`) is synthesized
    automatically. -/
structure CpsInvokeSpec where
  off : Nat
  lpOff : Nat
  sym : SymId
  target : TargetRef
  addend : Int := 0
  ccId : CallConvId
  argLocs : List Arm64Loc
  deriving Repr

/-- User configuration for synthesizing CPS / EH / landing-pad V4 L1/L2 certificates from a
    `CodeAtom`. -/
structure CpsAtomSynthConfig where
  fnCc : CallConvId
  entryOff : Nat := 0
  entryArgLocs? : Option (List Arm64Loc) := none
  entrySaved? : Option (PreservedMap Arm64Loc) := none
  frameSize : Nat := 0
  maxCalleeStack : Nat := 0
  chunks : List FrameChunk := []
  spills : List SpillSlotDesc := []
  callees : List Arm64AtomCalleeDesc := []
  adrpSyms : List CpsAdrpSymDesc := []
  cpsCalls : List CpsNoreturnSpec := []
  invokes : List CpsInvokeSpec := []
  /-- Byte offsets of cold/unreachable blocks emitted as `dead := true`, `term := .unreachable`. -/
  deadOffsets : List Nat := []
  /-- Optional extra block start offsets beyond automatically discovered branch/invoke targets. -/
  extraBlockStarts : List Nat := []
  deriving Repr

/-- Bundled result of L1 + L2 synthesis for a CPS / EH `CodeAtom`. -/
structure CpsAtomSynthResult where
  hints : CpsAtomHints
  l1Fn : V4Fn
  l2Hints : L2Hints
  l2Fn : V4Fn
  deriving Repr

@[expose] section
deriving instance DecidableEq for CpsNoreturnSpec, CpsInvokeSpec, CpsAtomSynthConfig, CpsAtomSynthResult
end

instance : Inhabited CpsAtomSynthResult where
  default :=
    { hints :=
        { entryArgLocs := []
          entrySaved := []
          frameSize := 0
          maxCalleeStack := 0
          chunks := []
          blocks := [] }
      l1Fn := { cc := 0, entry := 0, allocas := [], blocks := [] }
      l2Hints := L2Hints.default
      l2Fn := { cc := 0, entry := 0, allocas := [], blocks := [] } }

private def CpsAtomSynthConfig.toArm64SynthConfig (cfg : CpsAtomSynthConfig) :
    Arm64AtomSynthConfig where
  fnCc := cfg.fnCc
  frameSize := cfg.frameSize
  maxCalleeStack := cfg.maxCalleeStack
  chunks := cfg.chunks
  spills := cfg.spills
  callees := cfg.callees
  dataRefs := []
  deadOffsets := cfg.deadOffsets
  extraBlockStarts := cfg.extraBlockStarts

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

private def lookupLocsVars (locMap : LocMap Arm64Loc) : List Arm64Loc → Option (List VarId)
  | [] => some []
  | l :: ls =>
      match arm64Lookup locMap l, lookupLocsVars locMap ls with
      | some v, some vs => some (v :: vs)
      | _, _ => none

/-! ## 2. CPS / EH Instruction & Call-Site Synthesizers -/

/-- Synthesize 3 pure ops (`insertBits`, `trunc`, `zext`) for 32-bit
    `BFXIL Wd, Wn, #0, #(imms+1)` (`.bitfield .W32 .BFM rd rn 0 imms`, `imms < 32`), matching
    `checkArm64BfxilInsn`. -/
def synthArm64BfxilInsn (cc : CallConv Arm64Loc) (insn : Instr)
    (st : Arm64StepState) : Option (List Op × Arm64StepState) :=
  match insn with
  | .bitfield .W32 .BFM rd rn 0 imms =>
      if decide (imms < 32) then
        match arm64GprLoc? rd, arm64GprLoc? rn with
        | some rdLoc, some rnLoc =>
            match arm64Lookup st.locMap rdLoc, arm64Lookup st.locMap rnLoc with
            | some rdVar, some rnVar =>
                let ops : List Op :=
                  [ .pure (.insertBits .w64 0 (imms + 1)) [rdVar, rnVar]
                  , .pure (.trunc .w64 .w32) [0]
                  , .pure (.zext .w32 .w64) [0] ]
                match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 0 with
                | some lm' => some (ops, { st with locMap := lm' })
                | none => none
            | _, _ => none
        | _, _ => none
      else none
  | _ => none

/-- Synthesize one non-relocated instruction step matching `checkCpsNoRelocStep`: delegates to
    `synthArm64AtomNoRelocStep` and falls back to `synthArm64BfxilInsn`. -/
def synthCpsNoRelocStep (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int) :
    Option (List Op × Arm64StepState × List Int) :=
  match synthArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots with
  | some res => some res
  | none =>
      (synthArm64BfxilInsn cc insn st).map fun (ops, st') => (ops, st', freeSlots)

/-- Synthesize a fused relaxable `ADRP+ADD` symbol relocation pair at `(atom, curOff)` against
    `adrpSyms`, matching `checkCpsAdrpAdd` (emitting `[.pure (.symAddr d.sym d.addend) []]`). -/
def synthCpsAdrpAdd (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (adrpSyms : List CpsAdrpSymDesc) (curOff : Nat) (st : Arm64StepState) :
    Option (List Op × Arm64StepState) :=
  match relaxableAdrpAddAt atom curOff with
  | none => none
  | some (rdBits, r1) =>
      match adrpSyms.find? fun d =>
          (d.off == curOff) && (d.target == r1.target) && (d.addend == r1.addend) with
      | none => none
      | some d =>
          let rd := Reg.fromZRBits (rdBits.setWidth 5)
          match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
          | some lm' =>
              some ([.pure (.symAddr d.sym d.addend) []], { st with locMap := lm' })
          | none => none

/-- Synthesize argument variables and the full `CpsNoreturnDesc` (capturing `spOff`, `saved`,
    `retState`, and `freeSlots` from the simulated state) for a noreturn CPS `.call26` site,
    matching `checkCpsNoreturnCall26`. -/
def synthCpsNoreturnCall26 (atom : CodeAtom) (spec : CpsNoreturnSpec)
    (curOff : Nat) (st : Arm64StepState) (freeSlots : List Int) :
    Except String (List VarId × CpsNoreturnDesc) := do
  let r ← match relocSiteAt atom.relocs curOff with
    | some r => pure r
    | none => throw s!"synthCpsNoreturnCall26: missing relocation at offset {curOff}"
  let w0 := Arm64.word32OfBytesLE atom.bytes curOff
  if !(spec.off == curOff && spec.target == r.target && spec.addend == r.addend) then
    throw s!"synthCpsNoreturnCall26: relocation mismatch at offset {curOff}"
  if !(r.kind == .call26 && decide (r.offset = curOff) && !isInRelaxablePair atom curOff &&
       ((w0 &&& 0xfc000000#32) == 0x94000000#32)) then
    throw s!"synthCpsNoreturnCall26: expected standalone .call26 BL at offset {curOff}"
  if !(decide (st.spOffset % 16 = 0)) then
    throw s!"synthCpsNoreturnCall26: unaligned spOffset ({st.spOffset}) at offset {curOff}"
  if !cpsSavedMapWellFormed st.savedMap then
    throw s!"synthCpsNoreturnCall26: savedMap not well-formed at offset {curOff}"
  if spec.argLocs.any (fun l => arm64LocEq l Arm64Loc.x30 || arm64LocEq l Arm64Loc.x16) then
    throw s!"synthCpsNoreturnCall26: argLocs cannot contain x30 or x16 at offset {curOff}"
  let argVars ← match lookupLocsVars st.locMap spec.argLocs with
    | some vs => pure vs
    | none => throw s!"synthCpsNoreturnCall26: undefined argument location at offset {curOff}"
  let desc : CpsNoreturnDesc :=
    { off := spec.off
      sym := spec.sym
      target := spec.target
      addend := spec.addend
      ccId := spec.ccId
      argLocs := spec.argLocs
      spOff := st.spOffset
      saved := st.savedMap
      retState := st.retState
      freeSlots := freeSlots }
  return (argVars, desc)

/-- Synthesize the `Op.call`, landing-pad `LocMap`, normal-return `LocMap`, and full
    `CpsInvokeDesc` (capturing `spOff`, `saved`, `retState`, and `freeSlots` from the simulated
    state) for a dual-exit invoke `.call26` site, matching `checkCpsInvokeCall26`. -/
def synthCpsInvokeCall26 (atom : CodeAtom) (inv : CpsInvokeSpec)
    (curOff : Nat) (st : Arm64StepState) (freeSlots : List Int) :
    Except String (Op × LocMap Arm64Loc × LocMap Arm64Loc × CpsInvokeDesc) := do
  let r ← match relocSiteAt atom.relocs curOff with
    | some r => pure r
    | none => throw s!"synthCpsInvokeCall26: missing relocation at offset {curOff}"
  let w0 := Arm64.word32OfBytesLE atom.bytes curOff
  if !(inv.off == curOff && inv.target == r.target && inv.addend == r.addend) then
    throw s!"synthCpsInvokeCall26: relocation mismatch at offset {curOff}"
  if !(r.kind == .call26 && decide (r.offset = curOff) && !isInRelaxablePair atom curOff &&
       ((w0 &&& 0xfc000000#32) == 0x94000000#32)) then
    throw s!"synthCpsInvokeCall26: expected standalone .call26 BL at offset {curOff}"
  if !(decide (st.spOffset % 16 = 0)) then
    throw s!"synthCpsInvokeCall26: unaligned spOffset ({st.spOffset}) at offset {curOff}"
  let retSpilled : Bool := match st.retState with | .spilled _ _ => true | .inReg => false
  if !retSpilled then
    throw s!"synthCpsInvokeCall26: x30 must be spilled across invoke at offset {curOff}"
  if !cpsSavedMapWellFormed st.savedMap then
    throw s!"synthCpsInvokeCall26: savedMap not well-formed at offset {curOff}"
  if !arm64V8To15InReg st.savedMap then
    throw s!"synthCpsInvokeCall26: v8..v15 must remain in-register across invoke at offset {curOff}"
  if inv.argLocs.any (fun l => arm64LocEq l Arm64Loc.x30 || arm64LocEq l Arm64Loc.x16) then
    throw s!"synthCpsInvokeCall26: argLocs cannot contain x30 or x16 at offset {curOff}"
  let argVars ← match lookupLocsVars st.locMap inv.argLocs with
    | some vs => pure vs
    | none => throw s!"synthCpsInvokeCall26: undefined argument location at offset {curOff}"
  let surv := LocMap.shift (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3
  let normLm : LocMap Arm64Loc :=
    (Arm64Loc.x0, 1) :: surv.filter (fun p => !arm64LocEq p.1 Arm64Loc.x0)
  let lpLm : LocMap Arm64Loc :=
    (Arm64Loc.x1, 0) :: (Arm64Loc.x0, 1) ::
      surv.filter (fun p => !arm64LocEq p.1 Arm64Loc.x0 && !arm64LocEq p.1 Arm64Loc.x1)
  let desc : CpsInvokeDesc :=
    { off := inv.off
      lpOff := inv.lpOff
      sym := inv.sym
      target := inv.target
      addend := inv.addend
      ccId := inv.ccId
      argLocs := inv.argLocs
      spOff := st.spOffset
      saved := st.savedMap
      retState := st.retState
      freeSlots := freeSlots }
  return (.call inv.sym inv.ccId argVars, lpLm, normLm, desc)

/-! ## 3. Automatic CFG Discovery & Two-Pass Exact-Liveness Synthesis -/

private def isTermInsn : Instr → Bool
  | .b _ | .bCond _ _ | .cbz _ _ _ _ | .tbz _ _ _ _ _ | .ret _ => true
  | _ => false

private def branchTargetOff (curOff : Nat) (offset : BitVec 64) : Nat :=
  (BitVec.ofNat 64 curOff + offset).toNat

private def discoverCpsBlockStarts (atom : CodeAtom) (cfg : CpsAtomSynthConfig) :
    Except String (List Nat) := do
  let invokeSeeds : List Nat := cfg.invokes.flatMap fun inv => [inv.off + 4, inv.lpOff]
  let mut visited : List Nat := []
  let mut starts : List Nat := [cfg.entryOff] ++ cfg.extraBlockStarts ++ cfg.deadOffsets ++ invokeSeeds
  let mut work : List Nat := [cfg.entryOff]
  let maxSteps := atom.bytes.length + 64
  for _ in List.range maxSteps do
    match work with
    | [] => break
    | off :: rest =>
        work := rest
        if cfg.deadOffsets.contains off then
          starts := insertNatSorted off starts
        else if visited.contains off then
          pure ()
        else
          if off % 4 != 0 || off + 4 > atom.bytes.length then
            throw s!"discoverCpsBlockStarts: out-of-bounds offset 0x{Nat.toDigits 16 off |> String.ofList}"
          visited := off :: visited
          if cfg.cpsCalls.any (·.off == off) then
            pure ()
          else
            match cfg.invokes.find? (·.off == off) with
            | some inv =>
                let fall := off + 4
                starts := insertNatSorted inv.lpOff (insertNatSorted fall starts)
                work := inv.lpOff :: fall :: work
            | none =>
                if (relaxableAdrpAddAt atom off).isSome then
                  work := (off + 8) :: work
                else
                  match relocSiteAt atom.relocs off with
                  | some _ =>
                      work := (off + 4) :: work
                  | none =>
                      let w := word32OfBytesLE atom.bytes off
                      match _root_.Arm64.decode w with
                      | none =>
                          throw s!"discoverCpsBlockStarts: undecodable word at offset {off}"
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
                          | .ret _ => pure ()
                          | _ =>
                              work := (off + 4) :: work
  return sortDedupNat starts

private structure CpsRawBlock where
  off : Nat
  insnsLen : Nat
  dead : Bool
  deriving Repr, Inhabited

private def buildCpsRawBlocks (atom : CodeAtom) (cfg : CpsAtomSynthConfig) (starts : List Nat) :
    Except String (List CpsRawBlock) := do
  let mut out : List CpsRawBlock := []
  for off in starts do
    if cfg.deadOffsets.contains off then
      out := out ++ [{ off := off, insnsLen := 0, dead := true }]
    else
      let mut cur := off
      let mut count := 0
      let maxLen := atom.bytes.length / 4 + 1
      for _ in List.range maxLen do
        if cur % 4 != 0 || cur + 4 > atom.bytes.length then
          throw s!"buildCpsRawBlocks: out-of-bounds offset {cur} in block starting at {off}"
        count := count + 1
        if cfg.cpsCalls.any (·.off == cur) then
          break
        else if cfg.invokes.any (·.off == cur) then
          break
        else if (relaxableAdrpAddAt atom cur).isSome then
          count := count + 1
          let next := cur + 8
          if starts.contains next then
            break
          cur := next
        else
          match relocSiteAt atom.relocs cur with
          | some _ =>
              let next := cur + 4
              if starts.contains next then
                break
              cur := next
          | none =>
              let w := word32OfBytesLE atom.bytes cur
              match _root_.Arm64.decode w with
              | none => throw s!"buildCpsRawBlocks: undecodable word at offset {cur}"
              | some insn =>
                  if isTermInsn insn then
                    break
                  let next := cur + 4
                  if starts.contains next then
                    break
                  cur := next
      out := out ++ [{ off := off, insnsLen := count, dead := false }]
  return out

private structure CpsEntryState where
  locs : List Arm64Loc
  spOff : Int
  saved : PreservedMap Arm64Loc
  retState : SavedLocState
  freeSlots : List Int

private instance : Inhabited CpsEntryState where
  default := { locs := [], spOff := 0, saved := [], retState := .inReg, freeSlots := [] }

private def findCpsBlockIdx? (raws : List CpsRawBlock) (off : Nat) : Option BlockId :=
  let rec go (i : Nat) : List CpsRawBlock → Option BlockId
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

private structure CpsSimBlockResult where
  ops : List Op
  endLocMap : LocMap Arm64Loc
  endState : Arm64StepState
  endFreeSlots : List Int
  edge1? : Option (BlockId × LocMap Arm64Loc × Arm64StepState × List Int)
  edge2? : Option (BlockId × LocMap Arm64Loc × Arm64StepState × List Int)
  condVar? : Option VarId
  isRet : Bool
  cpsCall? : Option (SymId × CallConvId × List VarId × CpsNoreturnDesc) := none
  invokeDesc? : Option CpsInvokeDesc := none

private def simCpsBlockFull (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (cfg : CpsAtomSynthConfig) (raws : List CpsRawBlock)
    (rb : CpsRawBlock) (st0 : Arm64StepState) (fs0 : List Int) : Except String CpsSimBlockResult := do
  let localBaseOff? := some (frameChunksLocalBaseOff cfg.frameSize cfg.chunks)
  let arm64Cfg := cfg.toArm64SynthConfig
  let mut st := st0
  let mut fs := fs0
  let mut ops : List Op := []
  let mut curOff := rb.off
  let mut rem := rb.insnsLen
  for _ in List.range rb.insnsLen do
    if rem == 0 then
      break
    let isLast := rem == 1
    match cfg.cpsCalls.find? (·.off == curOff) with
    | some spec =>
        if !isLast then
          throw s!"simCpsBlockFull: non-terminal CPS call at offset {curOff}"
        let (argVars, desc) ← synthCpsNoreturnCall26 atom spec curOff st fs
        return { ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                 edge1? := none, edge2? := none, condVar? := none, isRet := false,
                 cpsCall? := some (spec.sym, spec.ccId, argVars, desc) }
    | none =>
        match cfg.invokes.find? (·.off == curOff) with
        | some inv =>
            if !isLast then
              throw s!"simCpsBlockFull: non-terminal invoke call at offset {curOff}"
            let (callOp, lpLm, normLm, desc) ← synthCpsInvokeCall26 atom inv curOff st fs
            match findCpsBlockIdx? raws inv.lpOff, findCpsBlockIdx? raws (curOff + 4) with
            | some lpBlk, some normBlk =>
                return { ops := ops ++ [callOp], endLocMap := normLm, endState := st,
                         endFreeSlots := fs,
                         edge1? := some (lpBlk, lpLm, st, fs),
                         edge2? := some (normBlk, normLm, st, fs),
                         condVar? := some 2, isRet := false,
                         invokeDesc? := some desc }
            | _, _ =>
                throw s!"simCpsBlockFull: missing invoke target block at offset {curOff} (lp={inv.lpOff}, norm={curOff + 4})"
        | none =>
            if (relaxableAdrpAddAt atom curOff).isSome then
              if rem < 2 then
                throw s!"simCpsBlockFull: truncated ADRP+ADD pair at offset {curOff}"
              match synthCpsAdrpAdd atom cc cfg.adrpSyms curOff st with
              | none => throw s!"simCpsBlockFull: ADRP+ADD failed at offset {curOff} (check cfg.adrpSyms)"
              | some (aOps, st') =>
                  ops := ops ++ aOps
                  st := st'
                  curOff := curOff + 8
                  rem := rem - 2
                  if rem == 0 then
                    match findCpsBlockIdx? raws curOff with
                    | none => throw s!"simCpsBlockFull: missing fallthrough block at offset {curOff}"
                    | some fallBlk =>
                        return { ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                                 edge1? := some (fallBlk, st.locMap, st, fs), edge2? := none,
                                 condVar? := none, isRet := false }
            else
              match relocSiteAt atom.relocs curOff with
              | some _ =>
                  if isInRelaxablePair atom curOff then
                    throw s!"simCpsBlockFull: unexpected relaxable relocation pair at offset {curOff}"
                  match synthArm64AtomCall26 atom ccTable cc arm64Cfg curOff st with
                  | none => throw s!"simCpsBlockFull: normal call26 failed at offset {curOff}"
                  | some (cOps, st') =>
                      ops := ops ++ cOps
                      st := st'
                      curOff := curOff + 4
                      rem := rem - 1
                      if rem == 0 then
                        match findCpsBlockIdx? raws curOff with
                        | none => throw s!"simCpsBlockFull: missing fallthrough block at offset {curOff}"
                        | some fallBlk =>
                            return { ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                                     edge1? := some (fallBlk, st.locMap, st, fs), edge2? := none,
                                     condVar? := none, isRet := false }
              | none =>
                  let w := word32OfBytesLE atom.bytes curOff
                  match _root_.Arm64.decode w with
                  | none => throw s!"simCpsBlockFull: undecodable word at offset {curOff}"
                  | some insn =>
                      if !cpsSvcWordOk w insn then
                        throw s!"simCpsBlockFull: non-canonical SVC encoding at offset {curOff}"
                      if isLast && isTermInsn insn then
                        match insn with
                        | .b offset =>
                            let tgtOff := branchTargetOff curOff offset
                            match findCpsBlockIdx? raws tgtOff with
                            | none => throw s!"simCpsBlockFull: missing B target at offset {tgtOff}"
                            | some tgtBlk =>
                                return { ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                                         edge1? := some (tgtBlk, st.locMap, st, fs), edge2? := none,
                                         condVar? := none, isRet := false }
                        | .bCond cond offset =>
                            match arm64CondOps cond st.locMap with
                            | none => throw s!"simCpsBlockFull: bCond flags missing at offset {curOff}"
                            | some (cOps, condVar) =>
                                let shifted := LocMap.shift st.locMap cOps.length
                                let tgtOff := branchTargetOff curOff offset
                                let fallOff := curOff + 4
                                match findCpsBlockIdx? raws tgtOff, findCpsBlockIdx? raws fallOff with
                                | some tBlk, some eBlk =>
                                    return { ops := ops ++ cOps, endLocMap := shifted, endState := st,
                                             endFreeSlots := fs,
                                             edge1? := some (tBlk, shifted, st, fs),
                                             edge2? := some (eBlk, shifted, st, fs),
                                             condVar? := some condVar, isRet := false }
                                | _, _ => throw s!"simCpsBlockFull: missing bCond target at offset {curOff}"
                        | .cbz w isNz rt offset =>
                            match arm64CbzOps w isNz rt st.locMap with
                            | none => throw s!"simCpsBlockFull: cbz reg missing at offset {curOff}"
                            | some (cOps, condVar) =>
                                let shifted := LocMap.shift st.locMap cOps.length
                                let tgtOff := branchTargetOff curOff offset
                                let fallOff := curOff + 4
                                match findCpsBlockIdx? raws tgtOff, findCpsBlockIdx? raws fallOff with
                                | some tBlk, some eBlk =>
                                    return { ops := ops ++ cOps, endLocMap := shifted, endState := st,
                                             endFreeSlots := fs,
                                             edge1? := some (tBlk, shifted, st, fs),
                                             edge2? := some (eBlk, shifted, st, fs),
                                             condVar? := some condVar, isRet := false }
                                | _, _ => throw s!"simCpsBlockFull: missing cbz target at offset {curOff}"
                        | .tbz _ isNz rt bitPos offset =>
                            match arm64TbzOps isNz rt bitPos st.locMap with
                            | none => throw s!"simCpsBlockFull: tbz reg missing at offset {curOff}"
                            | some (cOps, condVar) =>
                                let shifted := LocMap.shift st.locMap cOps.length
                                let tgtOff := branchTargetOff curOff offset
                                let fallOff := curOff + 4
                                match findCpsBlockIdx? raws tgtOff, findCpsBlockIdx? raws fallOff with
                                | some tBlk, some eBlk =>
                                    return { ops := ops ++ cOps, endLocMap := shifted, endState := st,
                                             endFreeSlots := fs,
                                             edge1? := some (tBlk, shifted, st, fs),
                                             edge2? := some (eBlk, shifted, st, fs),
                                             condVar? := some condVar, isRet := false }
                                | _, _ => throw s!"simCpsBlockFull: missing tbz target at offset {curOff}"
                        | .ret _ =>
                            return { ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                                     edge1? := none, edge2? := none, condVar? := none, isRet := true }
                        | _ => throw s!"simCpsBlockFull: unexpected terminator at offset {curOff}"
                      else
                        match synthCpsNoRelocStep cc localBaseOff? insn st fs with
                        | none =>
                            throw s!"simCpsBlockFull: unsupported instruction at offset {curOff}: {repr insn}"
                        | some (iOps, st', fs') =>
                            ops := ops ++ iOps
                            st := st'
                            fs := fs'
                            curOff := curOff + 4
                            rem := rem - 1
                            if rem == 0 then
                              match findCpsBlockIdx? raws curOff with
                              | none => throw s!"simCpsBlockFull: missing fallthrough block at offset {curOff}"
                              | some fallBlk =>
                                  return { ops, endLocMap := st.locMap, endState := st, endFreeSlots := fs,
                                           edge1? := some (fallBlk, st.locMap, st, fs), edge2? := none,
                                           condVar? := none, isRet := false }
  throw s!"simCpsBlockFull: empty live block at offset {rb.off}"

private def emitCpsFnFromEntries (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (cfg : CpsAtomSynthConfig)
    (entryId : BlockId) (entryArgLocs : List Arm64Loc) (entrySaved : PreservedMap Arm64Loc)
    (raws : List CpsRawBlock) (entries : Array CpsEntryState) :
    Except String (CpsAtomHints × V4Fn × Array Bool) := do
  let mut hintBlocks : List Arm64AtomBlockHint := []
  let mut v4Blocks : List V4Block := []
  let mut cpsCalls : List CpsNoreturnDesc := []
  let mut invokes : List CpsInvokeDesc := []
  let mut invokeBlocks : Array Bool := Array.replicate raws.length false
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
      }]
      v4Blocks := v4Blocks ++ [{ params := [], ops := [], term := .unreachable }]
    else
      let entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq es.locs
      let st0 : Arm64StepState :=
        { locMap := entryLocs
          spOffset := es.spOff
          savedMap := es.saved
          retState := es.retState
          spills := cfg.spills }
      let res ← simCpsBlockFull atom ccTable cc cfg raws rb st0 es.freeSlots
      if let some (_, _, _, desc) := res.cpsCall? then
        cpsCalls := cpsCalls ++ [desc]
      if let some desc := res.invokeDesc? then
        invokes := invokes ++ [desc]
        invokeBlocks := invokeBlocks.set! i true
      let term : Term ←
        if res.isRet then
          match lookupLocsVars res.endLocMap cc.retLocs with
          | none => throw s!"emitCpsFn: missing return register at block {i} (offset {rb.off})"
          | some retVars => pure (.ret retVars)
        else
          match res.cpsCall? with
          | some (sym, ccId, argVars, _) => pure (.tailCall sym ccId argVars)
          | none =>
              match res.condVar?, res.edge1?, res.edge2? with
              | some condVar, some (tBlk, tLm, _, _), some (eBlk, eLm, _, _) =>
                  let tEs := entries[tBlk]!
                  let eEs := entries[eBlk]!
                  match lookupLocsVars tLm tEs.locs, lookupLocsVars eLm eEs.locs with
                  | some tArgs, some eArgs => pure (.condBr condVar tBlk tArgs eBlk eArgs)
                  | _, _ => throw s!"emitCpsFn: missing condBr target arg at block {i} (offset {rb.off})"
              | none, some (tgtBlk, lm, _, _), none =>
                  let tgtEs := entries[tgtBlk]!
                  match lookupLocsVars lm tgtEs.locs with
                  | some args => pure (.br tgtBlk args)
                  | none => throw s!"emitCpsFn: missing br target arg at block {i} (offset {rb.off})"
              | _, _, _ => throw s!"emitCpsFn: malformed edges at block {i} (offset {rb.off})"
      hintBlocks := hintBlocks ++ [{
        off := rb.off
        insnsLen := rb.insnsLen
        entryLocs := entryLocs
        spOff := es.spOff
        saved := es.saved
        retState := es.retState
        freeSlots := es.freeSlots
        dead := false
      }]
      v4Blocks := v4Blocks ++ [{
        params := es.locs.map Arm64Loc.ty
        ops := res.ops
        term := term
      }]
  let hints : CpsAtomHints :=
    { entryOff := cfg.entryOff
      entryArgLocs := entryArgLocs
      entrySpOff := 0
      entrySaved := entrySaved
      entryRetState := .inReg
      frameSize := cfg.frameSize
      maxCalleeStack := cfg.maxCalleeStack
      chunks := cfg.chunks
      spills := cfg.spills
      callees := cfg.callees
      adrpSyms := cfg.adrpSyms
      cpsCalls := cpsCalls
      invokes := invokes
      blocks := hintBlocks }
  let fn : V4Fn :=
    { cc := cfg.fnCc
      entry := entryId
      allocas := allocasOfChunks cfg.chunks
      blocks := v4Blocks }
  return (hints, fn, invokeBlocks)

private def pruneCpsEntryLocsByLiveness (ccTable : CallConvTable Arm64Loc)
    (entryId : BlockId) (entryArgLocs : List Arm64Loc) (raws : List CpsRawBlock)
    (entries : Array CpsEntryState) (fn : V4Fn) (invokeBlocks : Array Bool) :
    Array CpsEntryState := Id.run do
  let n := raws.length
  let mut live : Array (List Arm64Loc) := Array.replicate n []
  let mut depEdges : Array (List (BlockId × Arm64Loc × Arm64Loc)) := Array.replicate n []
  for i in List.range n do
    let rb := raws[i]!
    let es := entries[i]!
    let blk := fn.blocks[i]!
    if i == entryId then
      live := live.set! entryId entryArgLocs
    else if rb.dead then
      live := live.set! i []
    else
      let mut used : List Arm64Loc := []
      let mut depth := 0
      let nOps := blk.ops.length
      let isInvBlk := invokeBlocks[i]!
      let mut idx := 0
      for op in blk.ops do
        for v in opUsedVars op do
          if v ≥ depth then
            match initVarToLoc? es.locs (v - depth) with
            | some loc => used := insertLocSorted loc used
            | none => pure ()
        let pushed :=
          if isInvBlk && idx + 1 == nOps then 3
          else opPushes ccTable op
        depth := depth + pushed
        idx := idx + 1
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
      | .br tgt args =>
          edges := addBranchArgs tgt args edges
      | .condBr condVar tBlk tArgs eBlk eArgs =>
          used := addDirectVar used condVar
          edges := addBranchArgs tBlk tArgs edges
          edges := addBranchArgs eBlk eArgs edges
      | _ => pure ()
      live := live.set! i used
      depEdges := depEdges.set! i edges
  for _ in List.range (n * 40 + 16) do
    let mut changed := false
    for i in List.range n do
      if i != entryId && !(raws[i]!).dead then
        let mut cur := live[i]!
        let mut blockChanged := false
        for (tgt, tgtLoc, srcLoc) in depEdges[i]! do
          if (live[tgt]!).any (arm64LocEq tgtLoc) then
            if !(cur.any (arm64LocEq srcLoc)) then
              cur := insertLocSorted srcLoc cur
              blockChanged := true
              changed := true
        if blockChanged then
          live := live.set! i cur
    if !changed then break
  let mut pruned := entries
  for i in List.range n do
    let es := entries[i]!
    pruned := pruned.set! i { es with locs := live[i]! }
  return pruned

/-! ## 4. Top-Level Synthesis Entrypoints -/

/-- Synthesize `(CpsAtomHints, l1Fn)` for `atom` under `ccTable` and `cfg`, self-checking
    `checkCpsAtom atom ccTable cc hints l1Fn = true`. -/
def synthCpsAtom (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cfg : CpsAtomSynthConfig) : Except String (CpsAtomHints × V4Fn) := do
  let cc ← match ccTable.lookup cfg.fnCc with
    | some cc => pure cc
    | none => throw s!"synthCpsAtom: unknown call convention {cfg.fnCc}"
  if cfg.deadOffsets.contains cfg.entryOff then
    throw s!"synthCpsAtom: entryOff ({cfg.entryOff}) cannot appear in deadOffsets"
  let entryArgLocs := cfg.entryArgLocs?.getD cc.argLocs
  let entrySaved := cfg.entrySaved?.getD (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc)
  let starts ← discoverCpsBlockStarts atom cfg
  let raws ← buildCpsRawBlocks atom cfg starts
  let entryId ← match findCpsBlockIdx? raws cfg.entryOff with
    | some id => pure id
    | none => throw s!"synthCpsAtom: missing entry block at offset {cfg.entryOff}"
  let n := raws.length
  let initFreeSlots := frameChunksInitSlots (-(cfg.frameSize : Int)) cfg.chunks
  let mut entries? : Array (Option CpsEntryState) := Array.replicate n none
  entries? := entries?.set! entryId (some {
    locs := entryArgLocs
    spOff := 0
    saved := entrySaved
    retState := .inReg
    freeSlots := initFreeSlots
  })
  let mut work : List BlockId := [entryId]
  let maxIters := n * 64 + 64
  for _ in List.range maxIters do
    match work with
    | [] => break
    | b :: rest =>
        work := rest
        let rb := raws[b]!
        if rb.dead then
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
              let res ← simCpsBlockFull atom ccTable cc cfg raws rb st0 es.freeSlots
              let processEdge (edge? : Option (BlockId × LocMap Arm64Loc × Arm64StepState × List Int))
                  (ent : Array (Option CpsEntryState)) (wk : List BlockId) :
                  Except String (Array (Option CpsEntryState) × List BlockId) := do
                match edge? with
                | none => return (ent, wk)
                | some (tgt, lm, stEnd, fsEnd) =>
                    let tgtRb := raws[tgt]!
                    let outLocs := if tgtRb.dead then [] else canonLocs (lm.map Prod.fst)
                    match ent[tgt]! with
                    | none =>
                        let newEs : CpsEntryState :=
                          { locs := outLocs
                            spOff := stEnd.spOffset
                            saved := stEnd.savedMap
                            retState := stEnd.retState
                            freeSlots := fsEnd }
                        return (ent.set! tgt (some newEs), if tgtRb.dead then wk else tgt :: wk)
                    | some curEs =>
                        if curEs.spOff != stEnd.spOffset ||
                           !arm64SavedMapEq curEs.saved stEnd.savedMap ||
                           !SavedLocState.beq curEs.retState stEnd.retState ||
                           !permSlots curEs.freeSlots fsEnd then
                          throw s!"synthCpsAtom: mismatched stack/saved state at block {tgt} (offset {tgtRb.off})"
                        if tgtRb.dead then
                          return (ent, wk)
                        else
                          let inter := curEs.locs.filter fun l => outLocs.any (arm64LocEq l)
                          if inter.length < curEs.locs.length then
                            return (ent.set! tgt (some { curEs with locs := inter }), tgt :: wk)
                          else
                            return (ent, wk)
              let (e1, w1) ← processEdge res.edge1? entries? work
              let (e2, w2) ← processEdge res.edge2? e1 w1
              entries? := e2
              work := w2
  let mut fullEntries : Array CpsEntryState := #[]
  for i in List.range n do
    match entries?[i]! with
    | some es => fullEntries := fullEntries.push es
    | none =>
        if (raws[i]!).dead then
          fullEntries := fullEntries.push
            { locs := []
              spOff := 0
              saved := entrySaved
              retState := .inReg
              freeSlots := initFreeSlots }
        else
          throw s!"synthCpsAtom: unreachable live block {i} at offset {raws[i]!.off}"
  -- Pass 1: emit with full defined locations
  let (_hints1, fn1Full, invBlks1) ←
    emitCpsFnFromEntries atom ccTable cc cfg entryId entryArgLocs entrySaved raws fullEntries
  -- Pass 2: prune non-entry block parameters via exact backward liveness
  let prunedEntries :=
    pruneCpsEntryLocsByLiveness ccTable entryId entryArgLocs raws fullEntries fn1Full invBlks1
  let (hints, fn1, _invBlks2) ←
    emitCpsFnFromEntries atom ccTable cc cfg entryId entryArgLocs entrySaved raws prunedEntries
  if !checkCpsAtom atom ccTable cc hints fn1 then
    throw "synthCpsAtom: synthesized (hints, fn1) failed checkCpsAtom self-check"
  return (hints, fn1)

/-- Synthesize `(hints, l1Fn, l2Fn)` and self-check both Cert 1 (`checkCpsAtom`) and Cert 2
    (`checkRaise .erased`). -/
def synthCpsAtomL2 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cfg : CpsAtomSynthConfig) (l2Hints : L2Hints := L2Hints.default) :
    Except String (CpsAtomHints × V4Fn × V4Fn) := do
  let (hints, l1Fn) ← synthCpsAtom atom ccTable cfg
  let l2Fn := raiseFn .erased l1Fn l2Hints
  if !checkRaise .erased l1Fn l2Hints l2Fn then
    throw "synthCpsAtomL2: synthesized l2Fn failed checkRaise self-check"
  return (hints, l1Fn, l2Fn)

/-- Synthesize a bundled `CpsAtomSynthResult` (`hints`, `l1Fn`, `l2Hints`, `l2Fn`) and self-check
    both Cert 1 (`checkCpsAtom`) and Cert 2 (`checkRaise .erased`). -/
def synthCpsAtomL2Result (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cfg : CpsAtomSynthConfig) (l2Hints : L2Hints := L2Hints.default) :
    Except String CpsAtomSynthResult := do
  let (hints, l1Fn, l2Fn) ← synthCpsAtomL2 atom ccTable cfg l2Hints
  return { hints, l1Fn, l2Hints, l2Fn }

/-- Panicking convenience wrapper around `synthCpsAtomL2Result` for `#eval` certificate generation. -/
def synthCpsAtomL2! (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cfg : CpsAtomSynthConfig) (l2Hints : L2Hints := L2Hints.default) : CpsAtomSynthResult :=
  match synthCpsAtomL2Result atom ccTable cfg l2Hints with
  | .ok res => res
  | .error msg => panic! s!"synthCpsAtomL2!: {msg}"

end ProofLib.Arm64.V4
