/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V4.Arm64Rules
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.BV.Bitfield
import ProofLib.BV.Decode
import ProofLib.BV.MemEval
import ProofLib.Core.ObjUnit
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Refinement
import ProofLib.Effects.Hoare
import ProofLib.IPM
import ProofLib.Logic.ABI
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 CPS / EH / Unwind-Frame `CodeAtom` Bridge (`Arm64AtomCps`)

Zero-TCB placement-generic `CodeAtom` bridge layered strictly on top of `ProofLib.Arm64.V4.*`
and `ProofLib.Core.V4.*`. Extends `Arm64AtomBridge` with:
1. Arbitrary entry offset (`entryOff`) and initial `Arm64StepState` (landing pads),
2. `BFXIL` 32-bit bitfield insertion (`checkArm64BfxilInsn` via `CorePureOp.insertBits`),
3. Fused relaxable `ADRP+ADD` symbol relocations (`step_atom_adrpAdd`, handling `NOP+ADR`),
4. Noreturn CPS `.call26` terminators (`Term.tailCall`) exposing `savedSpilledRes`,
   `retStateMemRes`, `freeSlotsRes`, and `savedInRegMatches` for unwind-frame proofs,
5. Dual-exit invoke `.call26` terminators (`[.call]` + `Term.condBr`) exposing saved frame
   slots across calls that either return normally to `off + 4` or unwind to `lpOff` with
   `(x0, x1)` and `CalleeSavedPreservedFor .sysv`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.V4

open AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1
open _root_.Arm64 (Instr Reg RegWidth BitfieldOp)

/-! ## Hints & Exposed Frame-Resource Predicates -/

/-- Metadata describing one fused relaxable `ADRP+ADD` relocation pair at `off`. -/
structure CpsAdrpSymDesc where
  off : Nat
  sym : SymId
  target : TargetRef
  addend : Int := 0
  deriving Repr

/-- Metadata describing one noreturn CPS `.call26` terminator (`Term.tailCall`) at `off`. -/
structure CpsNoreturnDesc where
  off : Nat
  sym : SymId
  target : TargetRef
  addend : Int := 0
  ccId : CallConvId
  argLocs : List Arm64Loc
  spOff : Int
  saved : PreservedMap Arm64Loc
  retState : SavedLocState
  freeSlots : List Int
  deriving Repr

/-- Metadata describing one dual-exit invoke `.call26` terminator (`[.call]` + `Term.condBr`)
    at `off` that either returns normally to `off + 4` or lands at `lpOff` with `(x0, x1)`. -/
structure CpsInvokeDesc where
  off : Nat
  lpOff : Nat
  sym : SymId
  target : TargetRef
  addend : Int := 0
  ccId : CallConvId
  argLocs : List Arm64Loc
  spOff : Int
  saved : PreservedMap Arm64Loc
  retState : SavedLocState
  freeSlots : List Int
  deriving Repr

/-- Whole-atom Cert 1 verification hints for `checkCpsAtom`. -/
structure CpsAtomHints where
  entryOff : Nat := 0
  entryArgLocs : List Arm64Loc
  entrySpOff : Int := 0
  entrySaved : PreservedMap Arm64Loc
  entryRetState : SavedLocState := .inReg
  frameSize : Nat
  maxCalleeStack : Nat
  chunks : List FrameChunk
  spills : List SpillSlotDesc := []
  callees : List Arm64AtomCalleeDesc := []
  adrpSyms : List CpsAdrpSymDesc := []
  cpsCalls : List CpsNoreturnDesc := []
  invokes : List CpsInvokeDesc := []
  blocks : List Arm64AtomBlockHint
  deriving Repr

@[expose] section
deriving instance DecidableEq for CpsAdrpSymDesc, CpsNoreturnDesc, CpsInvokeDesc, CpsAtomHints
end

/-- Project `CpsAtomHints` to `Arm64AtomHints` for reusing `checkArm64AtomCall26`. -/
@[expose] def CpsAtomHints.toArm64Hints (h : CpsAtomHints) : Arm64AtomHints where
  frameSize := h.frameSize
  maxCalleeStack := h.maxCalleeStack
  chunks := h.chunks
  spills := h.spills
  callees := h.callees
  blocks := h.blocks

/-- Spilled stack-slot ownership for all `.spilled` entries of `pm`, relative to `rb0`. -/
@[expose] def savedSpilledRes (rb0 : MachineRegs) : PreservedMap Arm64Loc → SepProp
  | [] => emp
  | (_, .inReg) :: rest => savedSpilledRes rb0 rest
  | (l, .spilled off w) :: rest =>
      ptsTo (rb0.sp + intToBv64 off) .full (Val.encodeLE w (Arm64Loc.readMachineRegs rb0 l)) ∗
        savedSpilledRes rb0 rest

/-- Pure preservation invariant for all `.inReg` entries of `pm` (`x19..x29` full 64-bit,
    `v8..v15` low 64-bit `d8..d15`). -/
@[expose] def savedInRegMatches (rb0 rbCur : MachineRegs) : PreservedMap Arm64Loc → Prop
  | [] => True
  | (l, .inReg) :: rest =>
      (match l with
       | .v n =>
           (rbCur.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
             (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64
       | _ => Arm64Loc.readMachineRegs rbCur l = Arm64Loc.readMachineRegs rb0 l) ∧
        savedInRegMatches rb0 rbCur rest
  | (_, .spilled _ _) :: rest => savedInRegMatches rb0 rbCur rest

/-- Return-address stack-slot ownership when `x30` is spilled (`emp` when still `.inReg`). -/
@[expose] def retStateMemRes (rb0 : MachineRegs) : SavedLocState → SepProp
  | .inReg => emp
  | .spilled off w =>
      ptsTo (rb0.sp + intToBv64 off) .full (Val.encodeLE w (.int .w64 rb0.x30))

/-- True iff every `.spilled` entry in `pm` is in `x19..x29` and every `.inReg` entry is in
    `x19..x29` or `v8..v15`. -/
@[expose] def cpsSavedMapWellFormed (pm : PreservedMap Arm64Loc) : Bool :=
  pm.all fun (l, st) =>
    match st with
    | .spilled _ _ => arm64GprCalleeSaved.any fun pl => arm64LocEq pl l
    | .inReg =>
        match l with
        | .x n => decide (19 ≤ n.val ∧ n.val ≤ 29)
        | .v n => decide (8 ≤ n.val ∧ n.val ≤ 15)
        | _ => false

/-- Soundness obligation for a noreturn CPS `.call26` site (`d ∈ hints.cpsCalls`):
    receives the caller's exposed frame resources (`savedSpilledRes`, `retStateMemRes`,
    `freeSlotsRes`, `frameChunksPadRes`, `StackBelow`) plus the V4 callee precondition and
    tail-continuation wand, and transfers directly into `finalPost`. -/
@[expose] def CpsNoreturnCallOk (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp)
    (hints : CpsAtomHints) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (rb0 : MachineRegs) (cap : Nat)
    (tailPost : List Val → SepProp) (finalPost : BitVec 64 → SepProp)
    (d : CpsNoreturnDesc) : Prop :=
  ∀ (spec : V4CallSpec SepProp) (rbCall : MachineRegs),
    arm64V4Arch.hasCall envCtx d.sym d.ccId spec →
    rbCall.x30 = pl.atomAddr atom.id + BitVec.ofNat 64 (d.off + 4) →
    rbCall.sp = rb0.sp + intToBv64 d.spOff →
    hints.frameSize ≤ rb0.sp.toNat →
    savedInRegMatches rb0 rbCall d.saved →
    let argVals := d.argLocs.map (Arm64Loc.readMachineRegs rbCall)
    Reaches onExit (pl.resolveTarget d.target d.addend)
      (ctx ∗ regsOwn rbCall ∗ tpidrOwn .discarded cfg.tlsBase ∗
       savedSpilledRes rb0 d.saved ∗ retStateMemRes rb0 d.retState ∗
       freeSlotsRes rb0.sp d.freeSlots ∗
       frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
       StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
       spec.pre argVals ∗
       (∀ₛ rets, spec.post argVals rets -∗ tailPost rets))
      finalPost

/-- Soundness obligation for a dual-exit invoke `.call26` site (`d ∈ hints.invokes`):
    exposes the caller's saved frame across the call so the callee may either return normally
    to `base + d.off + 4` (`isUnwind = false`) or unwind to landing pad `base + d.lpOff`
    (`isUnwind = true`) with `(x0, x1)` and `CalleeSavedPreservedFor .sysv`. -/
@[expose] def CpsInvokeCallOk (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp)
    (hints : CpsAtomHints) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (rb0 : MachineRegs) (cap : Nat)
    (d : CpsInvokeDesc) : Prop :=
  ∀ (spec : V4CallSpec SepProp) (rbCall : MachineRegs),
    arm64V4Arch.hasCall envCtx d.sym d.ccId spec →
    rbCall.x30 = pl.atomAddr atom.id + BitVec.ofNat 64 (d.off + 4) →
    rbCall.sp = rb0.sp + intToBv64 d.spOff →
    hints.frameSize ≤ rb0.sp.toNat →
    savedInRegMatches rb0 rbCall d.saved →
    let argVals := d.argLocs.map (Arm64Loc.readMachineRegs rbCall)
    Reaches onExit (pl.resolveTarget d.target d.addend)
      (ctx ∗ regsOwn rbCall ∗ tpidrOwn .discarded cfg.tlsBase ∗
       savedSpilledRes rb0 d.saved ∗ retStateMemRes rb0 d.retState ∗
       freeSlotsRes rb0.sp d.freeSlots ∗
       frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
       StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
       spec.pre argVals)
      (fun pc' =>
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreservedFor .sysv rbCall rb' ∧ rb'.sp = rbCall.sp⌝ ∗
          regsOwn rb' ∗ tpidrOwn .discarded cfg.tlsBase ∗
          savedSpilledRes rb0 d.saved ∗ retStateMemRes rb0 d.retState ∗
          freeSlotsRes rb0.sp d.freeSlots ∗
          frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          ((⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (d.off + 4)⌝ ∗
             spec.post argVals [.bool false, .int .w64 rb'.x0, .int .w64 rb'.x1]) ∨ₛ
           (⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 d.lpOff⌝ ∗
             spec.post argVals [.bool true, .int .w64 rb'.x0, .int .w64 rb'.x1])))

/-! ## Kernel-Reducible Checkers (`decide +kernel`) -/

/-- Decidable checker for 32-bit `BFXIL Wd, Wn, #0, #(imms+1)` (`.bitfield .W32 .BFM rd rn 0 imms`,
    `imms < 32`) lowering to 3 pure ops (`insertBits`, `trunc`, `zext`). -/
@[expose] def checkArm64BfxilInsn (cc : CallConv Arm64Loc) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) : Option Arm64StepState :=
  match insn with
  | .bitfield .W32 .BFM rd rn 0 imms =>
      if decide (imms < 32) then
        match arm64GprLoc? rd, arm64GprLoc? rn with
        | some rdLoc, some rnLoc =>
            match arm64Lookup st.locMap rdLoc, arm64Lookup st.locMap rnLoc with
            | some rdVar, some rnVar =>
                let expected : List Op :=
                  [ .pure (.insertBits .w64 0 (imms + 1)) [rdVar, rnVar]
                  , .pure (.trunc .w64 .w32) [0]
                  , .pure (.zext .w32 .w64) [0] ]
                if arm64OpsEq ops expected then
                  match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 0 with
                  | some lm' => some { st with locMap := lm' }
                  | none => none
                else none
            | _, _ => none
        | _, _ => none
      else none
  | _ => none

/-- Prefix split for `checkArm64BfxilInsn` (exact 3-op prefix). -/
@[expose] def findArm64BfxilSplit (cc : CallConv Arm64Loc) (insn : Instr)
    (st : Arm64StepState) (ops : List Op) : Option (Arm64StepState × List Op × List Op) :=
  match ops with
  | o1 :: o2 :: o3 :: rest =>
      match checkArm64BfxilInsn cc insn st [o1, o2, o3] with
      | some st' => some (st', [o1, o2, o3], rest)
      | none => none
  | _ => none

/-- Check one non-relocated instruction: `checkArm64AtomNoRelocStep` plus `BFXIL`. -/
@[expose] def checkCpsNoRelocStep (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op) :
    Option (Arm64StepState × List Int × List Op) :=
  match checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots remOps with
  | some res => some res
  | none =>
      match findArm64BfxilSplit cc insn st remOps with
      | some (st', _, ops2) => some (st', freeSlots, ops2)
      | none => none

/-- Check a fused relaxable `ADRP+ADD` pair at `(atom, curOff)` against `hints.adrpSyms`,
    consuming a single leading `.pure (.symAddr sym addend) []` op. -/
@[expose] def checkCpsAdrpAdd (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : CpsAtomHints) (curOff : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match relaxableAdrpAddAt atom curOff, remOps with
  | some (rdBits, r1), .pure (.symAddr sym addend) [] :: restOps =>
      match hints.adrpSyms.find? fun d =>
          (d.off == curOff) && (d.sym == sym) &&
          (d.target == r1.target) && (d.addend == r1.addend) && (d.addend == addend) with
      | none => none
      | some _ =>
          let rd := Reg.fromZRBits (rdBits.setWidth 5)
          match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
          | some lm' => some ({ st with locMap := lm' }, restOps)
          | none => none
  | _, _ => none

/-- Check a noreturn CPS `.call26` terminator (`remOps = []`, `term = .tailCall sym ccId argVars`)
    at `(atom, curOff)` against `hints.cpsCalls`. -/
@[expose] def checkCpsNoreturnCall26 (atom : CodeAtom) (hints : CpsAtomHints)
    (curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (remOps : List Op) (term : Term) : Bool :=
  match remOps, term with
  | [], .tailCall sym ccId argVars =>
      match relocSiteAt atom.relocs curOff with
      | none => false
      | some r =>
          match hints.cpsCalls.find? fun d =>
              (d.off == curOff) && (d.sym == sym) && (d.ccId == ccId) &&
              (d.target == r.target) && (d.addend == r.addend) with
          | none => false
          | some d =>
              let w0 := Arm64.word32OfBytesLE atom.bytes curOff
              (r.kind == .call26) &&
              decide (r.offset = curOff) &&
              !isInRelaxablePair atom curOff &&
              ((w0 &&& 0xfc000000#32) == 0x94000000#32) &&
              decide (st.spOffset = d.spOff) &&
              decide (d.spOff % 16 = 0) &&
              arm64SavedMapEq st.savedMap d.saved &&
              SavedLocState.beq st.retState d.retState &&
              permSlots freeSlots d.freeSlots &&
              cpsSavedMapWellFormed st.savedMap &&
              !(d.argLocs.any fun l => arm64LocEq l Arm64Loc.x30 || arm64LocEq l Arm64Loc.x16) &&
              checkLocsVars st.locMap d.argLocs argVars
  | _, _ => false

/-- Check a dual-exit invoke `.call26` terminator (`remOps = [.call sym ccId argVars]`,
    `term = .condBr 2 lpBlk lpArgs normBlk normArgs`) at `(atom, curOff)` against `hints.invokes`. -/
@[expose] def checkCpsInvokeCall26 (atom : CodeAtom) (hints : CpsAtomHints)
    (curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (remOps : List Op) (term : Term) : Bool :=
  match remOps, term with
  | [.call sym ccId argVars], .condBr 2 lpBlk lpArgs normBlk normArgs =>
      match relocSiteAt atom.relocs curOff with
      | none => false
      | some r =>
          match hints.invokes.find? fun d =>
              (d.off == curOff) && (d.sym == sym) && (d.ccId == ccId) &&
              (d.target == r.target) && (d.addend == r.addend) with
          | none => false
          | some d =>
              match hints.blocks[normBlk]?, hints.blocks[lpBlk]? with
              | some bhNorm, some bhLp =>
                  let w0 := Arm64.word32OfBytesLE atom.bytes curOff
                  let surv := LocMap.shift
                    (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3
                  let normLm : LocMap Arm64Loc :=
                    (Arm64Loc.x0, 1) :: surv.filter (fun p => !arm64LocEq p.1 Arm64Loc.x0)
                  let lpLm : LocMap Arm64Loc :=
                    (Arm64Loc.x1, 0) :: (Arm64Loc.x0, 1) ::
                      surv.filter (fun p => !arm64LocEq p.1 Arm64Loc.x0 && !arm64LocEq p.1 Arm64Loc.x1)
                  let retSpilled : Bool :=
                    match st.retState with | .spilled _ _ => true | .inReg => false
                  (r.kind == .call26) &&
                  decide (r.offset = curOff) &&
                  !isInRelaxablePair atom curOff &&
                  ((w0 &&& 0xfc000000#32) == 0x94000000#32) &&
                  decide (st.spOffset = d.spOff) &&
                  decide (d.spOff % 16 = 0) &&
                  arm64SavedMapEq st.savedMap d.saved &&
                  SavedLocState.beq st.retState d.retState &&
                  permSlots freeSlots d.freeSlots &&
                  retSpilled &&
                  cpsSavedMapWellFormed st.savedMap &&
                  arm64V8To15InReg st.savedMap &&
                  !(d.argLocs.any fun l => arm64LocEq l Arm64Loc.x30 || arm64LocEq l Arm64Loc.x16) &&
                  checkLocsVars st.locMap d.argLocs argVars &&
                  (bhNorm.off == curOff + 4) &&
                  decide (st.spOffset = bhNorm.spOff) &&
                  arm64SavedMapEq st.savedMap bhNorm.saved &&
                  SavedLocState.beq st.retState bhNorm.retState &&
                  permSlots freeSlots bhNorm.freeSlots &&
                  checkTargetArgs normLm bhNorm.entryLocs normArgs &&
                  (bhLp.off == d.lpOff) &&
                  decide (st.spOffset = bhLp.spOff) &&
                  arm64SavedMapEq st.savedMap bhLp.saved &&
                  SavedLocState.beq st.retState bhLp.retState &&
                  permSlots freeSlots bhLp.freeSlots &&
                  checkTargetArgs lpLm bhLp.entryLocs lpArgs
              | _, _ => false
  | _, _ => false

/-- Helper checking that any decoded `.system false 0#16` instruction matches `svc0InstrWord`. -/
@[expose] def cpsSvcWordOk (w : BitVec 32) (insn : Instr) : Bool :=
  match insn with
  | .system false 0#16 => w == svc0InstrWord
  | _ => true

/-- Check a single block's instruction stream from `curOff` for `count` 4-byte instructions. -/
@[expose] def checkCpsBlockInsns (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : CpsAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) (term : Term) :
    Nat → Nat → Arm64StepState → List Int → List Op → Bool
  | 0, curOff, st, freeSlots, remOps =>
      let entryLocs : BlockId → LocMap Arm64Loc := fun id =>
        match hints.blocks[id]? with | some b => b.entryLocs | none => []
      let blkSpOff : BlockId → Int := fun id =>
        match hints.blocks[id]? with | some b => b.spOff | none => 0
      let blkSaved : BlockId → PreservedMap Arm64Loc := fun id =>
        match hints.blocks[id]? with | some b => b.saved | none => []
      let blkRet : BlockId → SavedLocState := fun id =>
        match hints.blocks[id]? with | some b => b.retState | none => .inReg
      checkArm64Fallthrough mcfg0 entryLocs blkSpOff blkSaved blkRet
        (BitVec.ofNat 64 curOff) st remOps term &&
      checkTermFreeSlots hints.blocks initFreeSlots freeSlots term
  | 1, curOff, st, freeSlots, remOps =>
      if checkCpsNoreturnCall26 atom hints curOff st freeSlots remOps term then
        true
      else if checkCpsInvokeCall26 atom hints curOff st freeSlots remOps term then
        true
      else if decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) then
        match relocSiteAt atom.relocs curOff with
        | some _ =>
            match remOps with
            | op :: ops2 =>
                if !isInRelaxablePair atom curOff then
                  match checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints curOff st op with
                  | some st' =>
                      checkCpsBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                        0 (curOff + 4) st' freeSlots ops2
                  | none => false
                else false
            | [] => false
        | none =>
            let w := Arm64.word32OfBytesLE atom.bytes curOff
            match Arm64.decode w with
            | none => false
            | some insn =>
                if cpsSvcWordOk w insn then
                  let entryLocs : BlockId → LocMap Arm64Loc := fun id =>
                    match hints.blocks[id]? with | some b => b.entryLocs | none => []
                  let blkSpOff : BlockId → Int := fun id =>
                    match hints.blocks[id]? with | some b => b.spOff | none => 0
                  let blkSaved : BlockId → PreservedMap Arm64Loc := fun id =>
                    match hints.blocks[id]? with | some b => b.saved | none => []
                  let blkRet : BlockId → SavedLocState := fun id =>
                    match hints.blocks[id]? with | some b => b.retState | none => .inReg
                  if checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRet
                      (BitVec.ofNat 64 curOff) insn st remOps term &&
                     checkTermFreeSlots hints.blocks initFreeSlots freeSlots term then
                    true
                  else
                    let localBaseOff? : Option Int :=
                      some (frameChunksLocalBaseOff hints.frameSize hints.chunks)
                    match checkCpsNoRelocStep cc localBaseOff? insn st freeSlots remOps with
                    | some (st', freeSlots', ops2) =>
                        checkCpsBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                          0 (curOff + 4) st' freeSlots' ops2
                    | none => false
                else false
      else false
  | n + 2, curOff, st, freeSlots, remOps =>
      match checkCpsAdrpAdd atom cc hints curOff st remOps with
      | some (st', ops2) =>
          checkCpsBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
            n (curOff + 8) st' freeSlots ops2
      | none =>
          if decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) then
            match relocSiteAt atom.relocs curOff with
            | some _ =>
                match remOps with
                | op :: ops2 =>
                    if !isInRelaxablePair atom curOff then
                      match checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints curOff st op with
                      | some st' =>
                          checkCpsBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                            (n + 1) (curOff + 4) st' freeSlots ops2
                      | none => false
                    else false
                | [] => false
            | none =>
                let w := Arm64.word32OfBytesLE atom.bytes curOff
                match Arm64.decode w with
                | none => false
                | some insn =>
                    if cpsSvcWordOk w insn then
                      let localBaseOff? : Option Int :=
                        some (frameChunksLocalBaseOff hints.frameSize hints.chunks)
                      match checkCpsNoRelocStep cc localBaseOff? insn st freeSlots remOps with
                      | some (st', freeSlots', ops2) =>
                          checkCpsBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                            (n + 1) (curOff + 4) st' freeSlots' ops2
                      | none => false
                    else false
          else false

/-- Check one block `(blkHint, blk)` against `atom`. -/
@[expose] def checkCpsBlock (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : CpsAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) (h : Arm64AtomBlockHint) (blk : V4Block) : Bool :=
  if h.dead then
    blk.ops.isEmpty && (match blk.term with | .unreachable => true | _ => false)
  else
    let st0 : Arm64StepState :=
      { locMap := h.entryLocs
        spOffset := h.spOff
        savedMap := h.saved
        retState := h.retState
        spills := hints.spills }
    checkCpsBlockInsns atom ccTable cc hints mcfg0 initFreeSlots blk.term
      h.insnsLen h.off st0 h.freeSlots blk.ops

/-- Zip-check all blocks `(hints.blocks[i], fn.blocks[i])`. -/
@[expose] def checkCpsBlocksAux (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : CpsAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) : List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
      checkCpsBlock atom ccTable cc hints mcfg0 initFreeSlots h b &&
      checkCpsBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs
  | _, _ => false

/-- Header portion of `checkCpsAtom` (everything except `checkCpsBlocksAux`). -/
@[expose] def checkCpsAtomHeader (atom : CodeAtom) (_ccTable : CallConvTable Arm64Loc)
    (_cc : CallConv Arm64Loc) (hints : CpsAtomHints) (fn : V4Fn) : Bool :=
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  let entryLm := @LocMap.ofParams Arm64Loc arm64LocDecEq hints.entryArgLocs
  let entrySavedOk :=
    hints.entrySaved.all fun (l, st) =>
      match st with
      | .inReg => arm64SavedOkAcrossFnSpecCall [(l, .inReg)]
      | .spilled _ _ => false
  let entryRetOk :=
    match hints.entryRetState with | .inReg => true | .spilled _ _ => false
  decide (Nat.max atom.align 4 % 4 = 0) &&
  decide (hints.frameSize % 16 = 0) &&
  decide (hints.entrySpOff = 0) &&
  decide (frameChunksBytes hints.chunks = hints.frameSize) &&
  checkFrameChunksAllocasAux 0 hints.chunks fn.allocas &&
  checkSpillDescs hints.frameSize hints.chunks hints.spills &&
  arm64LocsNodup hints.entryArgLocs &&
  entrySavedOk &&
  entryRetOk &&
  (match hints.blocks[fn.entry]? with
   | some bh0 =>
       !bh0.dead &&
       (bh0.off == hints.entryOff) &&
       decide (bh0.spOff = hints.entrySpOff) &&
       arm64LocMapEq bh0.entryLocs entryLm &&
       arm64SavedMapEq bh0.saved hints.entrySaved &&
       SavedLocState.beq bh0.retState hints.entryRetState &&
       permSlots bh0.freeSlots initFreeSlots
   | none => false)

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for CPS / EH / landing-pad `CodeAtom`s. -/
@[expose] def checkCpsAtom (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : CpsAtomHints) (fn : V4Fn) : Bool :=
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
  checkCpsAtomHeader atom ccTable cc hints fn &&
  checkCpsBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hints.blocks fn.blocks

/-- Compose adjacent block-slice Cert 1 checks for `checkCpsBlocksAux`. -/
theorem checkCpsBlocksAux_append (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : CpsAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int)
    (hs1 hs2 : List Arm64AtomBlockHint) (bs1 bs2 : List V4Block)
    (h1 : checkCpsBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs1 bs1 = true)
    (h2 : checkCpsBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs2 bs2 = true) :
    checkCpsBlocksAux atom ccTable cc hints mcfg0 initFreeSlots (hs1 ++ hs2) (bs1 ++ bs2) = true := by
  induction hs1 generalizing bs1 with
  | nil => cases bs1 with | nil => exact h2 | cons _ _ => simp [checkCpsBlocksAux] at h1
  | cons h hs ih => cases bs1 with
    | nil => simp [checkCpsBlocksAux] at h1
    | cons b bs =>
        simp only [List.cons_append, checkCpsBlocksAux, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, ih bs h1.2⟩

/-- Assemble whole-atom `checkCpsAtom` from `checkCpsAtomHeader` and sharded
    `checkCpsBlocksAux`. -/
theorem checkCpsAtom_of_header_and_blocks (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : CpsAtomHints) (fn : V4Fn)
    (hHdr : checkCpsAtomHeader atom ccTable cc hints fn = true)
    (hBlks : checkCpsBlocksAux atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
      hints.blocks fn.blocks = true) :
    checkCpsAtom atom ccTable cc hints fn = true := by
  unfold checkCpsAtom
  exact (Bool.and_eq_true _ _).mpr ⟨hHdr, hBlks⟩

/-! ## Standalone `.call26` CPS / Veneer Stepping Theorem -/

private theorem decode_absLongThunkLdrX16 :
    Arm64.decode absLongThunkLdrX16 = some (.ldrLit .W64 false (.gpr 16#5) 8#64) := by
  decide

private theorem decode_absLongThunkBrX16 :
    Arm64.decode absLongThunkBrX16 = some (.br (.gpr 16#5)) := by
  decide

/-- Step a `.call26` relocated `BL` instruction at `(atom, off)` together with any range-extension
    linker veneer (`AtomVeneersLoaded`), transferring control directly to
    `pl.resolveTarget r.target r.addend` with `x30 := base + off + 4` and arbitrary `x16'`. -/
theorem step_atom_call26_cps {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hnotPair : isInRelaxablePair atom off = false)
    (hkind : r.kind = .call26)
    (hoffEq : r.offset = off)
    (hndef : pl.isUndefWeakTarget r.target = false)
    (hw0 : (Arm64.word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hcont : ∀ x16' : BitVec 64,
      Reaches onExit (pl.resolveTarget r.target r.addend)
        (ctx ∗ regsOwn { rb with x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
                                 x16 := x16' } ∗ R)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have hmem : r ∈ atom.relocs := (relocSiteAt_some hrel).1
  have hword : ctx ⊢ ∃ₛ wElf,
      ⌜SingleRelocProp atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (Arm64.word32OfBytesLE atom.bytes off) wElf r ∧
       (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (AsmCore.leBytes32 wElf) :=
    Entails.trans hcode (codeAtomLoaded_word_singleReloc_of_notInPair hrel hnotPair halign)
  refine Reaches.conseq
    (P' := ∃ₛ wElf,
      ⌜SingleRelocProp atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (Arm64.word32OfBytesLE atom.bytes off) wElf r ∧
       (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (AsmCore.leBytes32 wElf) ∗
      ctx ∗ regsOwn rb ∗ R)
    ?_ (fun _ => Entails.refl _)
    (Reaches.exists_left fun wElf => Reaches.pure_left fun hPair => ?_)
  · ipm enter as [pers hC, [hRb, hR]]
    ipm have ⟨wElf, [pure hPair, hCode]⟩ borrowing hC by hword
    ipm goal exists wElf
    ipm goal split
    · ipm goal pure; exact hPair
    · ipm frame!
  · obtain ⟨hprop, hpcAl⟩ := hPair
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
    let dest := pl.callTargetAddend atom.id off r.target r.addend
    have hprop' : Arm64.Obj.BranchInRange pc dest ∧
        wElf = Arm64.Obj.branchWord (Arm64.word32OfBytesLE atom.bytes off) pc dest := by
      have hsr := (singleRelocRealizesWord_iff atom.id pl pc off
        (Arm64.word32OfBytesLE atom.bytes off) wElf r).mpr hprop
      simp only [singleRelocRealizesWord, hkind, hndef, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, beq_iff_eq] at hsr
      exact ⟨(branchInRangeBV_iff pc dest).mp hsr.1, hsr.2⟩
    obtain ⟨hrange, rfl⟩ := hprop'
    obtain ⟨inst, hdec, heval⟩ := decode_branchWord_bl_eval rb hw0 hrange
    have hstep1 := Reaches.step_evalPureInstr (onExit := onExit) hpcAl hdec heval
    refine Reaches.bind_at (nextPc := dest) (Q := ctx ∗ regsOwn { rb with x30 := pc + 4#64 } ∗ R) ?_ ?_
    · refine Reaches.conseq (by sep_perm) (fun _ => by sep_perm) (Reaches.frame (ctx ∗ R) hstep1)
    · cases hv : pl.veneerAt atom.id off with
      | none =>
          have hdest : dest = pl.resolveTarget r.target r.addend := by
            simp [dest, hv]
          rw [hdest]
          have hrb : { rb with x30 := pc + 4#64, x16 := rb.x16 } = { rb with x30 := pc + 4#64 } := by
            cases rb; rfl
          simpa [hrb] using hcont rb.x16
      | some v =>
          have hdest : dest = v := by
            simp [dest, hv]
          rw [hdest]
          have hv' : pl.veneerAt atom.id r.offset = some v := hoffEq ▸ hv
          have hvLoaded : ctx ⊢ ⌜v.toNat % 4 = 0⌝ ∗
              VeneerLoaded v (pl.resolveTarget r.target r.addend) :=
            Entails.trans hven (AtomVeneersLoaded.get hmem (Or.inl hkind) hv')
          refine Reaches.conseq
            (P' := ⌜v.toNat % 4 = 0⌝ ∗
              ∃ₛ slice : List (BitVec 8),
                ⌜veneerRealizesSlice v (pl.resolveTarget r.target r.addend) slice = true⌝ ∗
                codeAt v slice ∗ ctx ∗ regsOwn { rb with x30 := pc + 4#64 } ∗ R)
            ?_ (fun _ => Entails.refl _)
            (Reaches.pure_left fun hvAl =>
              Reaches.exists_left fun slice =>
                Reaches.pure_left fun hvReal => ?_)
          · ipm enter as [pers hC, [hRb, hR]]
            ipm have [pure hvAl, hVen] borrowing hC by hvLoaded
            ipm ctx unfold [VeneerLoaded]
            ipm have ⟨sl, [pure hvReal, hCode]⟩ from hyp hVen
            ipm goal split; · ipm goal pure; exact hvAl
            ipm goal exists sl
            ipm goal split; · ipm goal pure; exact hvReal
            ipm frame!
          · let tgt := pl.resolveTarget r.target r.addend
            rcases veneerRealizesSlice_sound hvReal with ⟨_, rfl⟩ | ⟨hbr, rfl⟩
            · have hsplit : codeAt v (absLongThunkBytes tgt) =
                  (codeAt v (AsmCore.leBytes32 absLongThunkLdrX16) ∗
                   codeAt (v + 4#64) (AsmCore.leBytes32 absLongThunkBrX16) ∗
                   codeAt (v + 8#64) (AsmCore.leBytes64 tgt)) := by
                unfold absLongThunkBytes
                have hLen32a : (AsmCore.leBytes32 absLongThunkLdrX16).length = 4 := rfl
                have hLen32b : (AsmCore.leBytes32 absLongThunkBrX16).length = 4 := rfl
                have hLen64 : (AsmCore.leBytes64 tgt).length = 8 := by simp [AsmCore.leBytes64]
                rw [codeAt_append (by simp [hLen32a, hLen32b, hLen64]),
                    codeAt_append (by simp [hLen32a, hLen32b])]
                simp only [hLen32a, hLen32b, List.length_append]
                exact Entails.antisymm (by sep_perm) (by sep_perm)
              have hstepLdr : Reaches onExit v
                  (codeAt v (AsmCore.leBytes32 absLongThunkLdrX16) ∗
                   regsOwn { rb with x30 := pc + 4#64 } ∗
                   ptsTo (v + 8#64) .discarded (AsmCore.leBytes64 tgt))
                  (fun pc' => ⌜pc' = v + 4#64⌝ ∗
                    regsOwn { rb with x30 := pc + 4#64, x16 := tgt } ∗
                    ptsTo (v + 8#64) .discarded (AsmCore.leBytes64 tgt)) := by
                refine Reaches.step_mem_read hvAl decode_absLongThunkLdrX16 ?_
                intro s hrun hpcS hrbS hcanR _ hread8
                have hLen64 : (AsmCore.leBytes64 tgt).length = 8 := by simp [AsmCore.leBytes64]
                have hcanR8 : s.mem.canRead (v + 8#64) 8 = true := by simpa [hLen64] using hcanR
                have hreadSized : s.mem.readSized .X64 false (v + 8#64) = tgt := by
                  rw [AtomSep.mem_readSized_zero s.mem (v + 8#64) (AsmCore.leBytes64 tgt) hread8
                    .X64 false (by simp [hLen64])]
                  simp [AtomSep.decodeMemSizedPure, AtomSep.Pure.word64OfBytesLE_leBytes64]
                have h16 : (16#5 == 31#5) = false := rfl
                dsimp only
                simp only [Arm64.execInstPure, Arm64.execLdrLit, hpcS, hcanR8, hreadSized,
                  Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.CpuState.advancePC,
                  Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, h16]
                refine ⟨hrun, trivial, ?_, trivial, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
                have hWr := MachineRegs.ofState_writeReg64 s (.gpr 16#5) tgt
                change MachineRegs.ofState (s.writeReg64 (.gpr 16#5) tgt) = _
                rw [hWr, hrbS]
                simp only [MachineRegs.writeReg64, MachineRegs.writeGpr]
                rfl
              have hstepBr : Reaches onExit (v + 4#64)
                  (codeAt (v + 4#64) (AsmCore.leBytes32 absLongThunkBrX16) ∗
                   regsOwn { rb with x30 := pc + 4#64, x16 := tgt })
                  (fun pc' => ⌜pc' = tgt⌝ ∗
                    regsOwn { rb with x30 := pc + 4#64, x16 := tgt }) := by
                have hv4Al : (v + 4#64).toNat % 4 = 0 := by
                  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
                refine Reaches.step_pure_instr hv4Al decode_absLongThunkBrX16 ?_
                intro s hrun _hpcS hrbS
                have hX16 : s.readReg64 (.gpr 16#5) = tgt := by
                  rw [← MachineRegs.readReg64_ofState, hrbS]
                  rfl
                simp only [Arm64.execInstPure, hX16]
                exact ⟨hrun, rfl, hrbS, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              refine Reaches.conseq (by rw [hsplit]; exact Entails.refl _) (fun _ => Entails.refl _) ?_
              refine Reaches.conseq ?_ (fun _ => Entails.refl _)
                (Reaches.bupd_elim (P :=
                  codeAt v (AsmCore.leBytes32 absLongThunkLdrX16) ∗
                  regsOwn { rb with x30 := pc + 4#64 } ∗
                  ptsTo (v + 8#64) .discarded (AsmCore.leBytes64 tgt) ∗
                  codeAt (v + 4#64) (AsmCore.leBytes32 absLongThunkBrX16) ∗ ctx ∗ R) ?_)
              · ipm enter as [[h1, [h2, h3]], [hC, [hRb, hR]]]
                ipm update h3p consuming h3 by codeAt_to_ptsTo_discarded (v + 8#64) (AsmCore.leBytes64 tgt)
                ipm frame!
              · refine Reaches.bind_at (nextPc := v + 4#64)
                  (Q := codeAt (v + 4#64) (AsmCore.leBytes32 absLongThunkBrX16) ∗
                    regsOwn { rb with x30 := pc + 4#64, x16 := tgt } ∗
                    ptsTo (v + 8#64) .discarded (AsmCore.leBytes64 tgt) ∗ ctx ∗ R) ?_ ?_
                · refine Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
                    (Reaches.frame
                      (codeAt (v + 4#64) (AsmCore.leBytes32 absLongThunkBrX16) ∗ ctx ∗ R)
                      hstepLdr)
                · refine Reaches.bind_at (nextPc := tgt)
                    (Q := regsOwn { rb with x30 := pc + 4#64, x16 := tgt } ∗
                      ptsTo (v + 8#64) .discarded (AsmCore.leBytes64 tgt) ∗ ctx ∗ R) ?_ ?_
                  · refine Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
                      (Reaches.frame
                        (ptsTo (v + 8#64) .discarded (AsmCore.leBytes64 tgt) ∗ ctx ∗ R)
                        hstepBr)
                  · refine Reaches.conseq ?_ (fun _ => Entails.refl _) (hcont tgt)
                    ipm enter as [hRb, [_, [hC, hR]]]
                    ipm frame!
            · obtain ⟨instB, hdecB, hevalB⟩ :=
                decode_branchWord_b_eval (w := 0x14000000#32) { rb with x30 := pc + 4#64 } (by decide) hbr
              have hstepB := Reaches.step_evalPureInstr (onExit := onExit) hvAl hdecB hevalB
              refine Reaches.bind_at (nextPc := tgt)
                (Q := ctx ∗ regsOwn { rb with x30 := pc + 4#64 } ∗ R) ?_ ?_
              · refine Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
                  (Reaches.frame (ctx ∗ R) hstepB)
              · have hrb : { rb with x30 := pc + 4#64, x16 := rb.x16 } =
                    { rb with x30 := pc + 4#64 } := by
                  cases rb; rfl
                simpa [hrb] using hcont rb.x16

/-! ## Private Bridge Lemmas -/

private def CpsFsCompat (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) : Prop :=
  fs.entrySp = rb0.sp ∧
  fs.retAddr = rb0.x30 ∧
  fs.ab = ab ∧
  (∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) ∧
  (∀ l ∈ arm64GprCalleeSaved, fs.savedPreserved l = Arm64Loc.readMachineRegs rb0 l) ∧
  (fs.savedPreserved .sp = Arm64Loc.readMachineRegs rb0 .sp) ∧
  (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
    (fs.savedPreserved (.v n)).as128.truncate 64 =
      (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)

private def cpsFsUpdateV8To15 (fs : FrameState Arm64Loc) (rb : MachineRegs) :
    FrameState Arm64Loc :=
  { fs with
    savedPreserved := fun l =>
      match l with
      | .v n =>
          if 8 ≤ n.val ∧ n.val ≤ 15 then Arm64Loc.readMachineRegs rb (.v n) else fs.savedPreserved l
      | _ => fs.savedPreserved l }

private theorem cpsFsCompat_entry (rb0 : MachineRegs) (ab : AllocaId → BitVec 64) :
    CpsFsCompat rb0 ab
      { entrySp := rb0.sp
        spOffset := 0
        ab := ab
        retAddr := rb0.x30
        savedPreserved := Arm64Loc.readMachineRegs rb0 } := by
  refine ⟨rfl, rfl, rfl, fun l => Arm64Loc.readMachineRegs_ty rb0 l,
    fun _ _ => rfl, rfl, fun n _ _ => ?_⟩
  simp [Arm64Loc.readMachineRegs, Val.as128]

private theorem cps_reaches_to_wpAtEff {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp}
    (h : Reaches onExit pc P Q) :
    (effErased ∗ P) ⊢ WpAtEff (fun out _ => onExit out) pc Q :=
  wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp h)

private theorem cps_wpAtEff_to_reaches {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp}
    (h : (effErased ∗ P) ⊢ WpAtEff (fun out _ => onExit out) pc Q) :
    Reaches onExit pc P Q :=
  reaches_iff_reachesEff_erased.mpr (reachesEff_of_wpAtEff h)

private theorem cps_wpAtEff_bupd_post
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {Q : BitVec 64 → SepProp} :
    WpAtEff onExit pc (fun pc' => |==> Q pc') ⊢ WpAtEff onExit pc Q := by
  unfold WpAtEff
  ipm enter as hWp
  ipm intro hK
  ipm goal apply hyp hWp
  ipm intro pc'
  ipm intro hQ
  ipm update hQ' from hyp hQ
  ipm have hE from hyp hK with [val pc', hyp hQ']
  ipm goal exact hE

private theorem cps_removeSlot?_sound (sp : BitVec 64) :
    ∀ {off : Int} {slots slots' : List Int},
      removeSlot? off slots = some slots' →
      freeSlotsRes sp slots = (ptsToUninit (sp + intToBv64 off) 8 ∗ freeSlotsRes sp slots') := by
  intro off slots
  induction slots with
  | nil => intro _ h; simp [removeSlot?] at h
  | cons x xs ih =>
      intro slots' h
      simp only [removeSlot?] at h
      split at h
      · rename_i hEq
        have hEq' : x = off := beq_iff_eq.mp hEq
        cases h; subst hEq'; rfl
      · cases hRec : removeSlot? off xs with
        | none => rw [hRec] at h; simp at h
        | some xs' =>
            rw [hRec] at h; simp at h; subst h
            simp only [freeSlotsRes, ih hRec]
            exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem cps_permSlots_sound (sp : BitVec 64) :
    ∀ {xs ys : List Int}, permSlots xs ys = true → freeSlotsRes sp xs = freeSlotsRes sp ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons _ _ => simp [permSlots] at h
  | cons x xs ih =>
      intro ys h
      simp only [permSlots] at h
      cases hRem : removeSlot? x ys with
      | none => rw [hRem] at h; simp at h
      | some ys' =>
          rw [hRem] at h
          rw [cps_removeSlot?_sound sp hRem]
          simp only [freeSlotsRes, ih h]

private theorem cps_frameChunks_split (entrySp : BitVec 64) (frameSize : Nat)
    (chunks : List FrameChunk) (allocas : List AllocaSlot)
    (hBytes : frameChunksBytes chunks = frameSize)
    (hAlloc : checkFrameChunksAllocasAux 0 chunks allocas = true)
    (hFrameLe : frameSize ≤ entrySp.toNat) :
    ptsToUninit (entrySp - BitVec.ofNat 64 frameSize) frameSize ⊢
      allocaRes allocas (frameChunksAb entrySp frameSize chunks) ∗
      frameChunksPadRes entrySp (-(frameSize : Int)) chunks ∗
      freeSlotsRes entrySp (frameChunksInitSlots (-(frameSize : Int)) chunks) := by
  have hMain : ∀ (idx : Nat) (curOff : Int) (cs : List FrameChunk) (als : List AllocaSlot),
      checkFrameChunksAllocasAux idx cs als = true →
      (∀ k, idx ≤ k →
        frameChunkAllocaOffAux (-(frameSize : Int)) k chunks =
          frameChunkAllocaOffAux curOff k cs) →
      (entrySp + intToBv64 curOff).toNat + frameChunksBytes cs ≤ 2 ^ 64 →
      ptsToUninit (entrySp + intToBv64 curOff) (frameChunksBytes cs) ⊢
        allocaResAux idx als (frameChunksAb entrySp frameSize chunks) ∗
        frameChunksPadRes entrySp curOff cs ∗
        freeSlotsRes entrySp (frameChunksInitSlots curOff cs) := by
    intro idx curOff cs
    induction cs generalizing idx curOff with
    | nil =>
        intro als hChk _ _
        cases als with
        | nil =>
            simp only [frameChunksBytes, allocaResAux, frameChunksPadRes, frameChunksInitSlots,
              freeSlotsRes, ptsToUninit_zero]
            sep_perm
        | cons _ _ => simp [checkFrameChunksAllocasAux] at hChk
    | cons c cs ih =>
        intro als hChk hAbEq hBound
        cases c with
        | saved =>
            simp only [frameChunksBytes, FrameChunk.bytes] at hBound ⊢
            have hSub : 8 + frameChunksBytes cs ≤ 2 ^ 64 := by omega
            have hSplit := ptsToUninit_split (entrySp + intToBv64 curOff) 8 (frameChunksBytes cs) hSub
            have hAddr : (entrySp + intToBv64 curOff) + BitVec.ofNat 64 8 =
                entrySp + intToBv64 (curOff + 8) := by
              rw [BitVec.add_assoc]; congr 1
              simp [intToBv64, BitVec.ofInt_add]
            have hNextBound : (entrySp + intToBv64 (curOff + 8)).toNat + frameChunksBytes cs ≤ 2 ^ 64 := by
              rw [← hAddr]; bv_omega
            have hRec := ih idx (curOff + 8) als hChk
              (fun k hk => by
                have := hAbEq k hk
                simpa [frameChunkAllocaOffAux, FrameChunk.bytes] using this)
              hNextBound
            rw [hSplit, hAddr]
            simp only [frameChunksPadRes, FrameChunk.bytes, frameChunksInitSlots, freeSlotsRes]
            ipm enter as [h8, hRest]
            ipm have [hAl, [hPad, hFree]] consuming hRest by hRec
            ipm frame!
        | pad sz =>
            simp only [frameChunksBytes, FrameChunk.bytes] at hBound ⊢
            have hSub : sz + frameChunksBytes cs ≤ 2 ^ 64 := by omega
            have hSplit := ptsToUninit_split (entrySp + intToBv64 curOff) sz (frameChunksBytes cs) hSub
            have hAddr : (entrySp + intToBv64 curOff) + BitVec.ofNat 64 sz =
                entrySp + intToBv64 (curOff + (sz : Int)) := by
              rw [BitVec.add_assoc]; congr 1
              simp [intToBv64, BitVec.ofInt_add]
            have hNextBound : (entrySp + intToBv64 (curOff + (sz : Int))).toNat +
                frameChunksBytes cs ≤ 2 ^ 64 := by
              rw [← hAddr]; bv_omega
            have hRec := ih idx (curOff + (sz : Int)) als hChk
              (fun k hk => by
                have := hAbEq k hk
                simpa [frameChunkAllocaOffAux, FrameChunk.bytes] using this)
              hNextBound
            rw [hSplit, hAddr]
            simp only [frameChunksPadRes, frameChunksInitSlots]
            ipm enter as [hP, hRest]
            ipm have [hAl, [hPad, hFree]] consuming hRest by hRec
            ipm frame!
        | localAlloca slot sz =>
            cases als with
            | nil => simp [checkFrameChunksAllocasAux] at hChk
            | cons a al =>
                simp only [checkFrameChunksAllocasAux, Bool.and_eq_true, beq_iff_eq] at hChk
                obtain ⟨⟨hSlot, hSz⟩, hChkRest⟩ := hChk
                subst hSz; cases hSlot.symm
                simp only [frameChunksBytes, FrameChunk.bytes] at hBound ⊢
                have hSub : a.size + frameChunksBytes cs ≤ 2 ^ 64 := by omega
                have hSplit := ptsToUninit_split (entrySp + intToBv64 curOff) a.size (frameChunksBytes cs) hSub
                have hAddr : (entrySp + intToBv64 curOff) + BitVec.ofNat 64 a.size =
                    entrySp + intToBv64 (curOff + (a.size : Int)) := by
                  rw [BitVec.add_assoc]; congr 1
                  simp [intToBv64, BitVec.ofInt_add]
                have hNextBound : (entrySp + intToBv64 (curOff + (a.size : Int))).toNat +
                    frameChunksBytes cs ≤ 2 ^ 64 := by
                  rw [← hAddr]; bv_omega
                have hAbIdx : frameChunksAb entrySp frameSize chunks idx =
                    entrySp + intToBv64 curOff := by
                  unfold frameChunksAb
                  rw [hAbEq idx (Nat.le_refl idx)]
                  simp [frameChunkAllocaOffAux]
                have hRec := ih (idx + 1) (curOff + (a.size : Int)) al hChkRest
                  (fun k hk => by
                    have hNe : (idx == k) = false := beq_false_of_ne (by omega)
                    have := hAbEq k (by omega)
                    simpa [frameChunkAllocaOffAux, hNe] using this)
                  hNextBound
                rw [hSplit, hAddr]
                simp only [allocaResAux, frameChunksPadRes, FrameChunk.bytes, frameChunksInitSlots]
                rw [hAbIdx]
                have hSlotBound : (entrySp + intToBv64 curOff).toNat + a.size ≤ 2 ^ 64 := by omega
                ipm enter as [hA, hRest]
                ipm have [hAl, [hPad, hFree]] consuming hRest by hRec
                ipm goal split left [hA, hAl]
                · ipm goal split; · ipm goal pure; exact hSlotBound
                  ipm frame!
                · ipm frame!
  have hStart : entrySp - BitVec.ofNat 64 frameSize =
      entrySp + intToBv64 (-(frameSize : Int)) := by
    simp [intToBv64, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  have hStartBound : (entrySp + intToBv64 (-(frameSize : Int))).toNat +
      frameChunksBytes chunks ≤ 2 ^ 64 := by
    rw [← hStart, hBytes]; bv_omega
  have hRes := hMain 0 (-(frameSize : Int)) chunks allocas hAlloc (fun _ _ => rfl) hStartBound
  rw [← hStart, hBytes] at hRes
  exact hRes

private theorem cps_frameChunks_merge (entrySp : BitVec 64) (frameSize : Nat)
    (chunks : List FrameChunk) (allocas : List AllocaSlot)
    (hBytes : frameChunksBytes chunks = frameSize)
    (hAlloc : checkFrameChunksAllocasAux 0 chunks allocas = true)
    (hFrameLe : frameSize ≤ entrySp.toNat) :
    (allocaRes allocas (frameChunksAb entrySp frameSize chunks) ∗
     frameChunksPadRes entrySp (-(frameSize : Int)) chunks ∗
     freeSlotsRes entrySp (frameChunksInitSlots (-(frameSize : Int)) chunks)) ⊢
      ptsToUninit (entrySp - BitVec.ofNat 64 frameSize) frameSize := by
  have hMain : ∀ (idx : Nat) (curOff : Int) (cs : List FrameChunk) (als : List AllocaSlot),
      checkFrameChunksAllocasAux idx cs als = true →
      (∀ k, idx ≤ k →
        frameChunkAllocaOffAux (-(frameSize : Int)) k chunks =
          frameChunkAllocaOffAux curOff k cs) →
      (entrySp + intToBv64 curOff).toNat + frameChunksBytes cs ≤ 2 ^ 64 →
      (allocaResAux idx als (frameChunksAb entrySp frameSize chunks) ∗
       frameChunksPadRes entrySp curOff cs ∗
       freeSlotsRes entrySp (frameChunksInitSlots curOff cs)) ⊢
        ptsToUninit (entrySp + intToBv64 curOff) (frameChunksBytes cs) := by
    intro idx curOff cs
    induction cs generalizing idx curOff with
    | nil =>
        intro als hChk _ _
        cases als with
        | nil =>
            simp only [frameChunksBytes, allocaResAux, frameChunksPadRes, frameChunksInitSlots,
              freeSlotsRes, ptsToUninit_zero]
            sep_perm
        | cons _ _ => simp [checkFrameChunksAllocasAux] at hChk
    | cons c cs ih =>
        intro als hChk hAbEq hBound
        cases c with
        | saved =>
            simp only [frameChunksBytes, FrameChunk.bytes] at hBound ⊢
            have hSub : 8 + frameChunksBytes cs ≤ 2 ^ 64 := by omega
            have hSplit := ptsToUninit_split (entrySp + intToBv64 curOff) 8 (frameChunksBytes cs) hSub
            have hAddr : (entrySp + intToBv64 curOff) + BitVec.ofNat 64 8 =
                entrySp + intToBv64 (curOff + 8) := by
              rw [BitVec.add_assoc]; congr 1
              simp [intToBv64, BitVec.ofInt_add]
            have hNextBound : (entrySp + intToBv64 (curOff + 8)).toNat + frameChunksBytes cs ≤ 2 ^ 64 := by
              rw [← hAddr]; bv_omega
            have hRec := ih idx (curOff + 8) als hChk
              (fun k hk => by
                have := hAbEq k hk
                simpa [frameChunkAllocaOffAux, FrameChunk.bytes] using this)
              hNextBound
            rw [hSplit, hAddr]
            simp only [frameChunksPadRes, FrameChunk.bytes, frameChunksInitSlots, freeSlotsRes]
            ipm enter as [hAl, [hPad, [h8, hFree]]]
            ipm have hRest consuming [hAl, hPad, hFree] by hRec
            ipm frame!
        | pad sz =>
            simp only [frameChunksBytes, FrameChunk.bytes] at hBound ⊢
            have hSub : sz + frameChunksBytes cs ≤ 2 ^ 64 := by omega
            have hSplit := ptsToUninit_split (entrySp + intToBv64 curOff) sz (frameChunksBytes cs) hSub
            have hAddr : (entrySp + intToBv64 curOff) + BitVec.ofNat 64 sz =
                entrySp + intToBv64 (curOff + (sz : Int)) := by
              rw [BitVec.add_assoc]; congr 1
              simp [intToBv64, BitVec.ofInt_add]
            have hNextBound : (entrySp + intToBv64 (curOff + (sz : Int))).toNat +
                frameChunksBytes cs ≤ 2 ^ 64 := by
              rw [← hAddr]; bv_omega
            have hRec := ih idx (curOff + (sz : Int)) als hChk
              (fun k hk => by
                have := hAbEq k hk
                simpa [frameChunkAllocaOffAux, FrameChunk.bytes] using this)
              hNextBound
            rw [hSplit, hAddr]
            simp only [frameChunksPadRes, frameChunksInitSlots]
            ipm enter as [hAl, [[hP, hPad], hFree]]
            ipm have hRest consuming [hAl, hPad, hFree] by hRec
            ipm frame!
        | localAlloca slot sz =>
            cases als with
            | nil => simp [checkFrameChunksAllocasAux] at hChk
            | cons a al =>
                simp only [checkFrameChunksAllocasAux, Bool.and_eq_true, beq_iff_eq] at hChk
                obtain ⟨⟨hSlot, hSz⟩, hChkRest⟩ := hChk
                subst hSz; cases hSlot.symm
                simp only [frameChunksBytes, FrameChunk.bytes] at hBound ⊢
                have hSub : a.size + frameChunksBytes cs ≤ 2 ^ 64 := by omega
                have hSplit := ptsToUninit_split (entrySp + intToBv64 curOff) a.size (frameChunksBytes cs) hSub
                have hAddr : (entrySp + intToBv64 curOff) + BitVec.ofNat 64 a.size =
                    entrySp + intToBv64 (curOff + (a.size : Int)) := by
                  rw [BitVec.add_assoc]; congr 1
                  simp [intToBv64, BitVec.ofInt_add]
                have hNextBound : (entrySp + intToBv64 (curOff + (a.size : Int))).toNat +
                    frameChunksBytes cs ≤ 2 ^ 64 := by
                  rw [← hAddr]; bv_omega
                have hAbIdx : frameChunksAb entrySp frameSize chunks idx =
                    entrySp + intToBv64 curOff := by
                  unfold frameChunksAb
                  rw [hAbEq idx (Nat.le_refl idx)]
                  simp [frameChunkAllocaOffAux]
                have hRec := ih (idx + 1) (curOff + (a.size : Int)) al hChkRest
                  (fun k hk => by
                    have hNe : (idx == k) = false := beq_false_of_ne (by omega)
                    have := hAbEq k (by omega)
                    simpa [frameChunkAllocaOffAux, hNe] using this)
                  hNextBound
                rw [hSplit, hAddr]
                simp only [allocaResAux, frameChunksPadRes, FrameChunk.bytes, frameChunksInitSlots]
                rw [hAbIdx]
                ipm enter as [[pure _, [hA, hAl]], [hPad, hFree]]
                ipm have hRest consuming [hAl, hPad, hFree] by hRec
                ipm frame!
  have hStart : entrySp - BitVec.ofNat 64 frameSize =
      entrySp + intToBv64 (-(frameSize : Int)) := by
    simp [intToBv64, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  have hStartBound : (entrySp + intToBv64 (-(frameSize : Int))).toNat +
      frameChunksBytes chunks ≤ 2 ^ 64 := by
    rw [← hStart, hBytes]; bv_omega
  have hRes := hMain 0 (-(frameSize : Int)) chunks allocas hAlloc (fun _ _ => rfl) hStartBound
  rw [← hStart, hBytes] at hRes
  exact hRes

private theorem cps_bfm32_zero_eq_insertBits (dst src : BitVec 64) (imms : Nat) (hs : imms < 32) :
    AsmCore.evalBitfield .W32 .BFM dst src 0 imms =
      ((bvInsertBits 0 (imms + 1) dst src).truncate 32).zeroExtend 64 := by
  have hge := AtomSep.BV.evalBitfield_W32_BFM_ge dst src 0 imms (2 ^ (imms + 1) - 1)
    (Nat.zero_le _) hs rfl
  rw [hge]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hi32 : i < 32
  · simp only [hi, hi32, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.ushiftRight_zero]
    rw [bvInsertBits_getLsbD 0 (imms + 1) dst src hi]
    have hMask : (BitVec.ofNat 32 (2 ^ (imms + 1) - 1)).getLsbD i = decide (i < imms + 1) := by
      rw [BitVec.getLsbD_ofNat]
      simp only [hi32, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
    rw [hMask]
    by_cases hlt : i < imms + 1 <;> simp [hlt, hi32]
  · simp [hi32]

private theorem cps_preservedMap_interp_of_readEq (fs : FrameState Arm64Loc)
    (s1 s2 : _root_.Arm64.State) :
    ∀ (pm : PreservedMap Arm64Loc),
      (∀ l, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
        Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l) →
      PreservedMap.interp arm64L0Machine fs pm s2 = PreservedMap.interp arm64L0Machine fs pm s1
  | [], _ => rfl
  | (l, st) :: rest, hEq => by
      have hRest : PreservedMap.interp arm64L0Machine fs rest s2 =
          PreservedMap.interp arm64L0Machine fs rest s1 :=
        cps_preservedMap_interp_of_readEq fs s1 s2 rest fun l' hl' =>
          hEq l' (by
            unfold PreservedMap.hasInReg at hl' ⊢
            simp only [List.any_cons, Bool.or_eq_true]
            exact Or.inr hl')
      cases st with
      | spilled off w =>
          dsimp only [PreservedMap.interp, PreservedMap.entryRes]
          rw [hRest]
      | inReg =>
          have hL : Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l :=
            hEq l (by simp [PreservedMap.hasInReg])
          change (PreservedMap.entryRes arm64L0Machine fs l .inReg s2 ∗
              PreservedMap.interp arm64L0Machine fs rest s2) =
            (PreservedMap.entryRes arm64L0Machine fs l .inReg s1 ∗
              PreservedMap.interp arm64L0Machine fs rest s1)
          rw [hRest]
          simp only [PreservedMap.entryRes, arm64L0Machine, hL]

private theorem cps_readMachineRegs_writeReg64_gpr (rb : MachineRegs)
    (idx : BitVec 5) (hIdxLt : idx.toNat < 31) (v : BitVec 64) :
    Arm64Loc.readMachineRegs (rb.writeReg64 (.gpr idx) v) (.x ⟨idx.toNat, hIdxLt⟩) = .int .w64 v ∧
    ∀ l : Arm64Loc, l ≠ .x ⟨idx.toNat, hIdxLt⟩ →
      Arm64Loc.readMachineRegs (rb.writeReg64 (.gpr idx) v) l = Arm64Loc.readMachineRegs rb l := by
  let s : _root_.Arm64.State := rb.applyToState default
  have hOf : MachineRegs.ofState s = rb := MachineRegs.ofState_applyToState rb default
  have hNe31 : (idx == 31#5) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h; subst h; simp at hIdxLt
  have hWrite : rb.writeReg64 (.gpr idx) v =
      MachineRegs.ofState (Arm64Loc.writeLoc s (.x ⟨idx.toNat, hIdxLt⟩) (.int .w64 v)) := by
    rw [← hOf, ← MachineRegs.ofState_writeReg64]
    congr 1
    simp [Arm64Loc.writeLoc, Val.as64, Arm64.CpuState.writeReg64, hNe31]
  rw [hWrite, Arm64Loc.readMachineRegs_ofState]
  refine ⟨Arm64Loc.readLoc_writeLoc_same s _ _ rfl, fun l hNe => ?_⟩
  rw [Arm64Loc.readMachineRegs_ofState, Arm64Loc.readLoc_writeLoc_other s hNe.symm,
    ← Arm64Loc.readMachineRegs_ofState, hOf]

private theorem cps_readMachineRegs_writeReg_gpr (rb : MachineRegs) (w : RegWidth)
    (idx : BitVec 5) (hIdxLt : idx.toNat < 31) (rawVal : BitVec 64) :
    let v64 : BitVec 64 := match w with | .W64 => rawVal | .W32 => (rawVal.truncate 32).zeroExtend 64
    (Arm64Loc.readMachineRegs (rb.writeReg w (.gpr idx) rawVal) (.x ⟨idx.toNat, hIdxLt⟩) = .int .w64 v64) ∧
    (∀ l : Arm64Loc, l ≠ .x ⟨idx.toNat, hIdxLt⟩ →
      Arm64Loc.readMachineRegs (rb.writeReg w (.gpr idx) rawVal) l = Arm64Loc.readMachineRegs rb l) := by
  have h32 : ∀ v : BitVec 64,
      rb.writeReg .W32 (.gpr idx) v = rb.writeReg64 (.gpr idx) ((v.truncate 32).zeroExtend 64) := by
    intro v
    simp only [MachineRegs.writeReg, BitVec.truncate, BitVec.zeroExtend]
  cases w with
  | W64 => exact cps_readMachineRegs_writeReg64_gpr rb idx hIdxLt rawVal
  | W32 =>
      rw [h32 rawVal]
      exact cps_readMachineRegs_writeReg64_gpr rb idx hIdxLt ((rawVal.truncate 32).zeroExtend 64)

private theorem cps_checkGprWriteUpdate_sound
    (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc) (st : Arm64StepState)
    (w : RegWidth) (rt : Reg) (lmCur lm' : LocMap Arm64Loc) (valVar : VarId)
    (env' : List Val) (s1 : _root_.Arm64.State) (rawVal : BitVec 64)
    (hUpd : checkGprWriteUpdate cc st rt lmCur valVar = some lm')
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmCur env' s1)
    (hVal : envGet env' valVar =
      .int .w64 (match w with | .W64 => rawVal | .W32 => (rawVal.truncate 32).zeroExtend 64)) :
    let s' := arm64ApplyRegs ((MachineRegs.ofState s1).writeReg w rt rawVal) s1
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' env' s' ∧
    s'.sp = s1.sp ∧
    s'.tpidrEl0 = s1.tpidrEl0 ∧
    PreservedMap.interp arm64L0Machine fs st.savedMap s' =
      PreservedMap.interp arm64L0Machine fs st.savedMap s1 ∧
    retAddrRes arm64L0Machine cc fs st.retState s' =
      retAddrRes arm64L0Machine cc fs st.retState s1 := by
  unfold checkGprWriteUpdate at hUpd
  cases rt with
  | sp => simp at hUpd
  | xzr =>
      simp only [Option.some.injEq] at hUpd; subst hUpd
      have hWrite : (MachineRegs.ofState s1).writeReg w .xzr rawVal = MachineRegs.ofState s1 := by
        cases w <;> simp [MachineRegs.writeReg, MachineRegs.writeReg64]
      have hEq : arm64ApplyRegs ((MachineRegs.ofState s1).writeReg w .xzr rawVal) s1 = s1 := by
        rw [hWrite]; exact MachineRegs.applyToState_ofState s1
      refine ⟨by rw [hEq]; exact hMatch, by rw [hEq], by rw [hEq], by rw [hEq], by rw [hEq]⟩
  | gpr idx =>
      dsimp only at hUpd
      cases hLoc : arm64GprLoc? (.gpr idx) with
      | none =>
          rw [hLoc] at hUpd; dsimp only at hUpd
          simp only [Option.some.injEq] at hUpd; subst hUpd
          have h31 : idx = 31#5 := by
            unfold arm64GprLoc? at hLoc; dsimp only at hLoc
            split at hLoc
            · simp at hLoc
            · bv_omega
          subst h31
          have hWrite : (MachineRegs.ofState s1).writeReg w (.gpr 31#5) rawVal =
              MachineRegs.ofState s1 := by
            cases w <;> simp [MachineRegs.writeReg, MachineRegs.writeReg64,
              MachineRegs.writeGpr]
          have hEq : arm64ApplyRegs ((MachineRegs.ofState s1).writeReg w (.gpr 31#5) rawVal) s1 = s1 := by
            rw [hWrite]; exact MachineRegs.applyToState_ofState s1
          refine ⟨by rw [hEq]; exact hMatch, by rw [hEq], by rw [hEq], by rw [hEq], by rw [hEq]⟩
      | some loc =>
          rw [hLoc] at hUpd; dsimp only at hUpd
          split at hUpd
          · rename_i hClob
            simp only [Option.some.injEq] at hUpd; subst hUpd
            have hIdxLt : idx.toNat < 31 := by
              unfold arm64GprLoc? at hLoc; dsimp only at hLoc
              split at hLoc <;> simp_all
            have hLocEq : loc = .x ⟨idx.toNat, hIdxLt⟩ := by
              unfold arm64GprLoc? at hLoc; simp [hIdxLt] at hLoc; exact hLoc.symm
            subst hLocEq
            obtain ⟨hSelf, hOther⟩ :=
              cps_readMachineRegs_writeReg_gpr (MachineRegs.ofState s1) w idx hIdxLt rawVal
            have hReadSelf : Arm64Loc.readLoc
                (arm64ApplyRegs ((MachineRegs.ofState s1).writeReg w (.gpr idx) rawVal) s1)
                (.x ⟨idx.toNat, hIdxLt⟩) = envGet env' valVar := by
              rw [arm64ApplyRegs_readLoc, hSelf, ← hVal]
            have hReadOther : ∀ l : Arm64Loc, l ≠ .x ⟨idx.toNat, hIdxLt⟩ →
                Arm64Loc.readLoc
                  (arm64ApplyRegs ((MachineRegs.ofState s1).writeReg w (.gpr idx) rawVal) s1) l =
                Arm64Loc.readLoc s1 l := by
              intro l hNe
              rw [arm64ApplyRegs_readLoc, hOther l hNe, Arm64Loc.readMachineRegs_ofState]
            unfold canClobberLoc at hClob
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hClob
            obtain ⟨hNotInReg, hRetDisj⟩ := hClob
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro l v hLookup
              by_cases hEq : l = .x ⟨idx.toNat, hIdxLt⟩
              · subst hEq
                rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hLookup
                cases hLookup; exact hReadSelf
              · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hEq] at hLookup
                rw [hReadOther l hEq]; exact hMatch l v hLookup
            · have hSp := hReadOther .sp (by simp)
              simpa [Arm64Loc.readLoc] using hSp
            · simp [arm64ApplyRegs_tpidr]
            · refine cps_preservedMap_interp_of_readEq fs s1 _ st.savedMap fun l hl => ?_
              have hNe : l ≠ .x ⟨idx.toNat, hIdxLt⟩ := by
                intro hEq; subst hEq; rw [hNotInReg] at hl; simp at hl
              exact hReadOther l hNe
            · unfold retAddrRes
              split
              · rfl
              · rename_i hNotCaller
                have hCcF : cc.callerReturnSlot = false := Bool.eq_false_iff.mpr hNotCaller
                cases hRs : st.retState with
                | spilled _ _ => rfl
                | inReg =>
                    rw [hRs] at hRetDisj
                    have hNe30 : Arm64Loc.x30 ≠ .x ⟨idx.toNat, hIdxLt⟩ := by
                      intro hEq
                      rw [← hEq] at hRetDisj
                      simp [retAddrDisjoint, hCcF] at hRetDisj
                    have hX30 := hReadOther .x30 hNe30
                    simp only [arm64L0Machine, hX30]
          · simp at hUpd

private theorem cps_readLoc_gpr_as64 (s : _root_.Arm64.State) (r : Reg) (loc : Arm64Loc)
    (hLoc : arm64GprLoc? r = some loc) :
    (Arm64Loc.readLoc s loc).as64 = (MachineRegs.ofState s).readReg64 r := by
  cases r with
  | sp | xzr => simp [arm64GprLoc?] at hLoc
  | gpr i =>
      unfold arm64GprLoc? at hLoc
      dsimp only at hLoc
      split at hLoc
      · rename_i hLt
        cases hLoc
        have hNe31 : (i == 31#5) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h; subst h; simp at hLt
        rw [MachineRegs.readReg64_ofState]
        simp [Arm64Loc.readLoc, Arm64.CpuState.readReg64, Val.as64, hNe31]
      · simp at hLoc

private theorem checkArm64BfxilInsn_sound (ctx : SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64BfxilInsn cc insn st ops = some st') :
    Arm64InsnSimOk .erased ctx cc pc (pc + 4#64) insn st st' ops := by
  unfold checkArm64BfxilInsn at hChk
  split at hChk
  · rename_i rd rn imms
    split at hChk
    ·   rename_i hLt
        have hImms : imms < 32 := of_decide_eq_true hLt
        cases hRdLoc : arm64GprLoc? rd with
        | none => rw [hRdLoc] at hChk; simp at hChk
        | some rdLoc =>
            cases hRnLoc : arm64GprLoc? rn with
            | none => rw [hRdLoc, hRnLoc] at hChk; simp at hChk
            | some rnLoc =>
                rw [hRdLoc, hRnLoc] at hChk
                dsimp only at hChk
                cases hRdV : arm64Lookup st.locMap rdLoc with
                | none => rw [hRdV] at hChk; simp at hChk
                | some rdVar =>
                    cases hRnV : arm64Lookup st.locMap rnLoc with
                    | none => rw [hRdV, hRnV] at hChk; simp at hChk
                    | some rnVar =>
                        rw [hRdV, hRnV] at hChk
                        dsimp only at hChk
                        split at hChk
                        · rename_i hOpsEq
                          cases hUpd : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 0 with
                          | none => rw [hUpd] at hChk; simp at hChk
                          | some lm' =>
                              rw [hUpd] at hChk; simp at hChk; subst hChk
                              have hOps : ops =
                                  [ .pure (.insertBits .w64 0 (imms + 1)) [rdVar, rnVar]
                                  , .pure (.trunc .w64 .w32) [0]
                                  , .pure (.zext .w32 .w64) [0] ] :=
                                (arm64OpsEq_iff _ _).mp hOpsEq
                              subst hOps
                              intro envCtx cfg fs onExit env tr s k
                              ipm enter as [_, [pers hMode, [pers hDec, [hStep, hWp]]]]
                              ipm ctx unfold [L1StepRel]
                              ipm have [pure hPure, [hS, [hLeak, [hPm, hRet]]]] from hyp hStep
                              obtain ⟨hMatch, hSp, hTls⟩ := hPure
                              have hRdVal : envGet env rdVar = Arm64Loc.readLoc s rdLoc :=
                                (hMatch rdLoc rdVar hRdV).symm
                              have hRnVal : envGet env rnVar = Arm64Loc.readLoc s rnLoc :=
                                (hMatch rnLoc rnVar hRnV).symm
                              have hRd64 : (envGet env rdVar).as64 = (MachineRegs.ofState s).readReg64 rd := by
                                rw [hRdVal]; exact cps_readLoc_gpr_as64 s rd rdLoc hRdLoc
                              have hRn64 : (envGet env rnVar).as64 = (MachineRegs.ofState s).readReg64 rn := by
                                rw [hRnVal]; exact cps_readLoc_gpr_as64 s rn rnLoc hRnLoc
                              let d64 : BitVec 64 := (MachineRegs.ofState s).readReg64 rd
                              let n64 : BitVec 64 := (MachineRegs.ofState s).readReg64 rn
                              let ins64 : BitVec 64 := bvInsertBits 0 (imms + 1) d64 n64
                              let ins32 : BitVec 32 := ins64.truncate 32
                              let res64 : BitVec 64 := AsmCore.evalBitfield .W32 .BFM d64 n64 0 imms
                              let rb' : MachineRegs := (MachineRegs.ofState s).writeReg .W32 rd res64
                              have hResEq : res64 = ins32.zeroExtend 64 :=
                                cps_bfm32_zero_eq_insertBits d64 n64 imms hImms
                              have hBfEq : AsmCore.evalBitfield .W32 .BFM
                                  ((d64.truncate 32).zeroExtend 64) ((n64.truncate 32).zeroExtend 64) 0 imms =
                                  res64 := by
                                rw [cps_bfm32_zero_eq_insertBits _ _ imms hImms, hResEq]
                                apply BitVec.eq_of_getLsbD_eq
                                intro i hi
                                simp only [ins32, ins64, bvInsertBits, BitVec.truncate,
                                  BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
                                  BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
                                  Nat.sub_zero]
                                by_cases h32 : i < 32
                                · have h64 : i < 64 := Nat.lt_trans h32 (by decide)
                                  simp [h32, h64]
                                · simp [h32]
                              have heval : evalPureInstr? pc (.bitfield .W32 .BFM rd rn 0 imms)
                                  (MachineRegs.ofState s) = some (pc + 4#64, rb') := by
                                have hR32d : (MachineRegs.ofState s).readReg .W32 rd =
                                    (d64.truncate 32).zeroExtend 64 := by
                                  simp [MachineRegs.readReg, MachineRegs.readReg32, d64,
                                    BitVec.truncate, BitVec.zeroExtend]
                                have hR32n : (MachineRegs.ofState s).readReg .W32 rn =
                                    (n64.truncate 32).zeroExtend 64 := by
                                  simp [MachineRegs.readReg, MachineRegs.readReg32, n64,
                                    BitVec.truncate, BitVec.zeroExtend]
                                unfold evalPureInstr? evalBitfieldPure; dsimp only
                                rw [hR32d, hR32n, hBfEq]
                              have hStepPure := arm64_step_pure_erased_wp (onExit := onExit)
                                (tr := tr) heval (by rfl) (fun st => by
                                  cases rd <;> simp [Arm64.execInstPure, Arm64.CpuState.advancePC,
                                    Arm64.CpuState.writeReg, 
                                    Arm64.CpuState.writeReg64])
                              let env' : List Val :=
                                .int .w64 res64 :: .int .w32 ins32 :: .int .w64 ins64 :: env
                              have hWpEval : wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit
                                  [ .pure (.insertBits .w64 0 (imms + 1)) [rdVar, rnVar]
                                  , .pure (.trunc .w64 .w32) [0]
                                  , .pure (.zext .w32 .w64) [0] ] env k = k env' := by
                                have hRdInt : (envGet env rdVar).asInt .w64 = d64 := by
                                  dsimp only [d64]; rw [← hRd64]
                                  cases envGet env rdVar with
                                  | int w _ => cases w <;> rfl
                                  | _ => rfl
                                have hRnInt : (envGet env rnVar).asInt .w64 = n64 := by
                                  dsimp only [n64]; rw [← hRn64]
                                  cases envGet env rnVar with
                                  | int w _ => cases w <;> rfl
                                  | _ => rfl
                                simp only [wpOps, wpOp, 
                                  evalCorePureOp, envGetList, argAt, List.map,
                                  List.getD_cons_zero, List.getD_cons_succ, hRdInt, hRnInt]
                                simp only [Val.asInt, ↓reduceDIte,
                                  W.bits, ins64, ins32, ← hResEq, env']
                              have hShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc
                                  arm64LocDecEq Arm64Loc.readLoc (LocMap.shift st.locMap 3) env' s := by
                                intro l v hMem
                                rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hMem
                                cases h0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                                | none => simp [h0] at hMem
                                | some v0 =>
                                    simp only [h0, Option.map_some, Option.some.injEq] at hMem
                                    subst hMem
                                    have hGet : envGet env' (v0 + 3) = envGet env v0 := rfl
                                    rw [hGet]
                                    exact hMatch l v0 h0
                              have hResTrunc : (res64.truncate 32).zeroExtend 64 = res64 := by
                                rw [hResEq]; bv_omega
                              obtain ⟨hMatch', hSp', hTls', hPm', hRet'⟩ :=
                                cps_checkGprWriteUpdate_sound cc { fs with spOffset := st.spOffset } st .W32 rd
                                  (LocMap.shift st.locMap 3) lm' 0 env' s res64 hUpd hShift
                                  (by simp [env', envGet, hResTrunc])
                              have hMono : (arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
                                  (arm64StateOwn (arm64ApplyRegs rb' s) ∗
                                   arm64L0Machine.leakRes .erased (tr ++ [.pc pc])) ∗
                                  (PreservedMap.interp arm64L0Machine { fs with spOffset := st.spOffset } st.savedMap s ∗
                                   retAddrRes arm64L0Machine cc { fs with spOffset := st.spOffset } st.retState s ∗
                                   k env')) ⊢
                                arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
                                  (∃ₛ s' : _root_.Arm64.State, ∃ₛ env1 : List Val,
                                    ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                    L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
                                      lm' st.savedMap st.retState env1 tr' s' ∗ k env1) := by
                                refine Entails.trans (wpAtEff_frame _) (wpAtEff_mono fun pc' => ?_)
                                ipm enter as [[pure hPc, [hS', hLeak']], [hPm0, [hRet0, hK]]]
                                ipm goal split; · ipm goal pure; exact hPc
                                ipm goal exists (arm64ApplyRegs rb' s), env', (tr ++ [.pc pc])
                                ipm goal split left [hS', hLeak', hPm0, hRet0]
                                · dsimp only [L1StepRel]
                                  ipm goal split
                                  · ipm goal pure
                                    refine ⟨hMatch', ?_, ?_⟩
                                    · simpa [arm64L0Machine, rb', hSp'] using hSp
                                    · simpa [arm64L0Machine, rb', hTls'] using hTls
                                  · have hPmEq : PreservedMap.interp arm64L0Machine
                                        { fs with spOffset := st.spOffset } st.savedMap (arm64ApplyRegs rb' s) =
                                        PreservedMap.interp arm64L0Machine
                                          { fs with spOffset := st.spOffset } st.savedMap s := hPm'
                                    have hRetEq : retAddrRes arm64L0Machine cc
                                        { fs with spOffset := st.spOffset } st.retState (arm64ApplyRegs rb' s) =
                                        retAddrRes arm64L0Machine cc
                                          { fs with spOffset := st.spOffset } st.retState s := hRet'
                                    rw [hPmEq, hRetEq]
                                    dsimp only [arm64L0Machine]
                                    ipm frame!
                                · ipm frame!
                              have hStep' : (arm64ModeCtx .erased ∗
                                  arm64DecodedAt pc (.bitfield .W32 .BFM rd rn 0 imms) ∗
                                  arm64StateOwn s ∗ arm64L0Machine.leakRes .erased tr) ⊢
                                  arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
                                    (arm64StateOwn (arm64ApplyRegs rb' s) ∗
                                     arm64L0Machine.leakRes .erased (tr ++ [.pc pc])) := by
                                refine Entails.trans ?_ hStepPure
                                simp only [arm64L0Machine_ditCtx_erased]; sep_perm
                              rw [hWpEval]
                              ipm have hRun consuming [hMode, hDec, hS, hLeak] by hStep'
                              ipm goal apply by hMono
                              ipm frame!
                        · simp at hChk
    · simp at hChk
  · simp at hChk

/-! ## Saved-Map, Compatibility, and Base-Shift Lemmas -/

private theorem cps_arm64LocEq_iff (a b : Arm64Loc) : arm64LocEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [arm64LocEq, arm64LocIdx, Fin.ext_iff] <;> omega

private theorem cps_savedLocState_beq_iff (a b : SavedLocState) :
    SavedLocState.beq a b = true ↔ a = b := by
  cases a with
  | inReg => cases b <;> simp [SavedLocState.beq]
  | spilled o1 w1 =>
      cases b with
      | inReg => simp [SavedLocState.beq]
      | spilled o2 w2 =>
          cases w1 <;> cases w2 <;> simp [SavedLocState.beq, memWEq]

private theorem cps_xMemGpr (n : Fin 31) (hLo : 19 ≤ n.val) (hHi : n.val ≤ 29) :
    Arm64Loc.x n ∈ arm64GprCalleeSaved := by
  rcases n with ⟨v, hv⟩
  dsimp only at hLo hHi
  simp only [arm64GprCalleeSaved, List.mem_cons, List.not_mem_nil, or_false,
    Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23,
    Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28,
    Arm64Loc.x29, Arm64Loc.x.injEq, Fin.mk.injEq]
  omega

private theorem cps_arm64LocMapEq_sound :
    ∀ {xs ys : LocMap Arm64Loc}, arm64LocMapEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (l1, v1) :: xs, (l2, v2) :: ys, h => by
      simp only [arm64LocMapEq, Bool.and_eq_true, beq_iff_eq, cps_arm64LocEq_iff] at h
      obtain ⟨⟨rfl, rfl⟩, hRest⟩ := h
      rw [cps_arm64LocMapEq_sound hRest]
  | [], _ :: _, h => by simp [arm64LocMapEq] at h
  | _ :: _, [], h => by simp [arm64LocMapEq] at h

private theorem cps_arm64SavedMapEq_sound :
    ∀ {xs ys : PreservedMap Arm64Loc}, arm64SavedMapEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (l1, s1) :: xs, (l2, s2) :: ys, h => by
      simp only [arm64SavedMapEq, Bool.and_eq_true, cps_arm64LocEq_iff,
        cps_savedLocState_beq_iff] at h
      obtain ⟨⟨rfl, rfl⟩, hRest⟩ := h
      rw [cps_arm64SavedMapEq_sound hRest]
  | [], _ :: _, h => by simp [arm64SavedMapEq] at h
  | _ :: _, [], h => by simp [arm64SavedMapEq] at h

private theorem cps_checkLocsVars_sound {lm : LocMap Arm64Loc} {env : List Val}
    {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s) :
    ∀ {locs : List Arm64Loc} {vars : List VarId},
      checkLocsVars lm locs vars = true →
      envGetList env vars = locs.map (Arm64Loc.readLoc s)
  | [], [], _ => rfl
  | l :: ls, v :: vs, h => by
      simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hLu, hRest⟩ := h
      simp only [envGetList, List.map, List.cons.injEq]
      exact ⟨(hMatch l v hLu).symm, cps_checkLocsVars_sound hMatch hRest⟩
  | [], _ :: _, h => by simp [checkLocsVars] at h
  | _ :: _, [], h => by simp [checkLocsVars] at h

private theorem cps_checkTargetArgs_sound {lm tgtLocs : LocMap Arm64Loc}
    {argVars : List VarId} {env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s)
    (hChk : checkTargetArgs lm tgtLocs argVars = true) :
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      tgtLocs (envGetList env argVars).reverse s := by
  intro l idx hLu
  have hMem : (l, idx) ∈ tgtLocs := by
    clear hChk
    induction tgtLocs with
    | nil => simp [LocMap.lookup] at hLu
    | cons p ps ih =>
        obtain ⟨l', v'⟩ := p
        simp only [LocMap.lookup] at hLu
        split at hLu
        · rename_i hEq; cases hLu; subst hEq; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hLu)
  unfold checkTargetArgs at hChk
  have hAll := List.all_eq_true.mp hChk (l, idx) hMem
  dsimp only at hAll
  cases hAt : argVars.reverse[idx]? with
  | none => rw [hAt] at hAll; simp at hAll
  | some v =>
      rw [hAt] at hAll
      have hLm : @LocMap.lookup Arm64Loc arm64LocDecEq lm l = some v := beq_iff_eq.mp hAll
      have hRev : (envGetList env argVars).reverse[idx]? = some (envGet env v) := by
        simp [envGetList, ← List.map_reverse, List.getElem?_map, hAt]
      simp only [envGet, List.getD, hRev, Option.getD_some]
      exact hMatch l v hLm

private theorem cps_arm64LocsNodup_sound :
    ∀ {ls : List Arm64Loc}, arm64LocsNodup ls = true → ls.Nodup
  | [], _ => List.nodup_nil
  | l :: ls, h => by
      simp only [arm64LocsNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.mpr ⟨?_, cps_arm64LocsNodup_sound h.2⟩
      intro hMem
      have hAny : ls.any (fun x => arm64LocIdx x == arm64LocIdx l) = true :=
        List.any_eq_true.mpr ⟨l, hMem, by simp⟩
      rw [h.1] at hAny; cases hAny

private theorem cps_savedSplit (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) (s : _root_.Arm64.State)
    (hCompat : CpsFsCompat rb0 ab fs) :
    ∀ {pm : PreservedMap Arm64Loc},
      cpsSavedMapWellFormed pm = true →
      PreservedMap.interp arm64L0Machine fs pm s ⊢
        (⌜savedInRegMatches rb0 (MachineRegs.ofState s) pm⌝ ∗ savedSpilledRes rb0 pm)
  | [], _ => by
      simp only [PreservedMap.interp, savedInRegMatches, savedSpilledRes]
      ipm enter as _
      ipm goal split; · ipm goal pure; trivial
      ipm frame!
  | (l, st) :: rest, hWf => by
      simp only [cpsSavedMapWellFormed, List.all_cons, Bool.and_eq_true] at hWf
      obtain ⟨hEntry, hRestWf⟩ := hWf
      have ih := cps_savedSplit rb0 ab fs s hCompat hRestWf
      obtain ⟨hSp0, _, _, _, hGpr0, _, hV0⟩ := hCompat
      cases st with
      | spilled off w =>
          have hMemGpr : l ∈ arm64GprCalleeSaved := by
            obtain ⟨pl, hPlMem, hPlEq⟩ := List.any_eq_true.mp hEntry
            rw [(cps_arm64LocEq_iff pl l).mp hPlEq] at hPlMem
            exact hPlMem
          have hSavedEq : fs.savedPreserved l = Arm64Loc.readMachineRegs rb0 l := hGpr0 l hMemGpr
          dsimp only [PreservedMap.interp, PreservedMap.entryRes, arm64L0Machine,
            savedInRegMatches, savedSpilledRes]
          rw [hSp0, hSavedEq]
          ipm enter as [hPts, hRest]
          ipm have [pure hInReg, hSpilled] consuming hRest by ih
          ipm goal split; · ipm goal pure; exact hInReg
          ipm frame!
      | inReg =>
          dsimp only [PreservedMap.interp, PreservedMap.entryRes, arm64L0Machine,
            savedInRegMatches, savedSpilledRes]
          ipm enter as [pure hEqL, hRest]
          ipm have [pure hInReg, hSpilled] consuming hRest by ih
          ipm goal split
          · ipm goal pure
            refine ⟨?_, hInReg⟩
            cases l with
            | x n =>
                have hRange : 19 ≤ n.val ∧ n.val ≤ 29 := of_decide_eq_true hEntry
                have hMem := cps_xMemGpr n hRange.1 hRange.2
                dsimp only
                rw [Arm64Loc.readMachineRegs_ofState, hEqL, hGpr0 _ hMem]
            | v n =>
                have hRange : 8 ≤ n.val ∧ n.val ≤ 15 := of_decide_eq_true hEntry
                have hReadV : (Arm64Loc.readLoc s (.v n)).as128 =
                    (MachineRegs.ofState s).readVReg128 (BitVec.ofNat 5 n.val) := by
                  simp [Arm64Loc.readLoc, Val.as128, MachineRegs.readVReg128_ofState,
                    Arm64.CpuState.readVReg128]
                dsimp only
                rw [← hReadV, hEqL]
                exact hV0 n hRange.1 hRange.2
            | sp | flagN | flagZ | flagC | flagV => simp at hEntry
          · ipm frame!

private theorem cps_retAddrSplit (cc : CallConv Arm64Loc) (rb0 : MachineRegs)
    (fs : FrameState Arm64Loc) (retState : SavedLocState) (s : _root_.Arm64.State)
    (hCc : cc.callerReturnSlot = false) (hSp0 : fs.entrySp = rb0.sp) (hRet0 : fs.retAddr = rb0.x30) :
    retAddrRes arm64L0Machine cc fs retState s ⊢ retStateMemRes rb0 retState := by
  unfold retAddrRes
  simp only [hCc, Bool.false_eq_true, ↓reduceIte]
  cases retState with
  | inReg =>
      simp only [retStateMemRes]
      ipm enter as _; ipm frame!
  | spilled off w =>
      simp only [retStateMemRes, hSp0, hRet0]
      exact Entails.refl _

private theorem cps_retAddrRes_spilled_eq (cc : CallConv Arm64Loc) (rb0 : MachineRegs)
    (fs : FrameState Arm64Loc) (off : Int) (w : MemW) (s : _root_.Arm64.State)
    (hCc : cc.callerReturnSlot = false) (hSp0 : fs.entrySp = rb0.sp) (hRet0 : fs.retAddr = rb0.x30) :
    retAddrRes arm64L0Machine cc fs (.spilled off w) s = retStateMemRes rb0 (.spilled off w) := by
  unfold retAddrRes
  simp only [hCc, Bool.false_eq_true, ↓reduceIte, retStateMemRes, hSp0, hRet0]
  rfl

private theorem cps_calleeSaved_gpr_eq {flavor : AbiFlavor} {rb1 rb2 : MachineRegs}
    (hPres : CalleeSavedPreservedFor flavor rb1 rb2) :
    ∀ l ∈ arm64GprCalleeSaved, Arm64Loc.readMachineRegs rb2 l = Arm64Loc.readMachineRegs rb1 l := by
  have hSys := hPres.toSysv
  obtain ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, _⟩ := hSys
  intro l hMem
  simp only [arm64GprCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, 
      
      hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29]

private theorem cps_calleeSaved_d8To15_eq {flavor : AbiFlavor} {rb1 rb2 : MachineRegs}
    (hPres : CalleeSavedPreservedFor flavor rb1 rb2) (n : Fin 32)
    (hLo : 8 ≤ n.val) (hHi : n.val ≤ 15) :
    (rb2.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
      (rb1.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
  have hSys := hPres.toSysv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hSys
  rcases n with ⟨v, hv⟩
  dsimp only at hLo hHi
  have hCase : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
  rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hd8
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hd9
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hd10
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hd11
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hd12
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hd13
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hd14
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hd15

private theorem cpsFsCompat_updateV8To15 {rb0 rb1 rb2 : MachineRegs}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc} {flavor : AbiFlavor}
    {pm : PreservedMap Arm64Loc}
    (hCompat : CpsFsCompat rb0 ab fs)
    (hPres : CalleeSavedPreservedFor flavor rb1 rb2)
    (_hV8 : arm64V8To15InReg pm = true)
    (hInReg : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      (rb1.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64) :
    CpsFsCompat rb0 ab (cpsFsUpdateV8To15 fs rb2) := by
  obtain ⟨hSp0, hRet0, hAb0, hTy0, hGpr0, hSpSaved0, _⟩ := hCompat
  refine ⟨hSp0, hRet0, hAb0, ?_, ?_, ?_, ?_⟩
  · intro l
    cases l with
    | v n =>
        dsimp only [cpsFsUpdateV8To15]
        split
        · exact Arm64Loc.readMachineRegs_ty rb2 (.v n)
        · exact hTy0 (.v n)
    | x _ | sp | flagN | flagZ | flagC | flagV => exact hTy0 _
  · intro l hMem
    cases l with
    | x _ => exact hGpr0 _ hMem
    | _ =>
        simp [arm64GprCalleeSaved, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22,
          Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28,
          Arm64Loc.x29] at hMem
  · exact hSpSaved0
  · intro n hLo hHi
    have hCond : 8 ≤ n.val ∧ n.val ≤ 15 := ⟨hLo, hHi⟩
    simp only [cpsFsUpdateV8To15, hCond, and_self, ↓reduceIte, Arm64Loc.readMachineRegs, Val.as128]
    rw [cps_calleeSaved_d8To15_eq hPres n hLo hHi, hInReg n hLo hHi]

private theorem cps_v8To15_of_savedInRegMatches {rb0 rb1 : MachineRegs}
    {pm : PreservedMap Arm64Loc}
    (hV8 : arm64V8To15InReg pm = true)
    (hInReg : savedInRegMatches rb0 rb1 pm) :
    ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      (rb1.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
  have hMem : ∀ vl ∈ [Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11,
      Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15],
      (vl, SavedLocState.inReg) ∈ pm := by
    intro vl hVl
    have hAny := List.all_eq_true.mp hV8 vl hVl
    obtain ⟨⟨l, st⟩, hPairMem, hEq⟩ := List.any_eq_true.mp hAny
    simp only [Bool.and_eq_true, cps_arm64LocEq_iff, cps_savedLocState_beq_iff] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact hPairMem
  have hOfMem : ∀ {pm' : PreservedMap Arm64Loc} {n : Fin 32},
      savedInRegMatches rb0 rb1 pm' → (Arm64Loc.v n, .inReg) ∈ pm' →
      (rb1.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
    intro pm' n hM hIn
    induction pm' with
    | nil => cases hIn
    | cons p ps ih =>
        obtain ⟨l, st⟩ := p
        rcases List.mem_cons.mp hIn with hHead | hTail
        · cases hHead; exact hM.1
        · cases st with
          | inReg => exact ih hM.2 hTail
          | spilled _ _ => exact ih hM hTail
  intro n hLo hHi
  rcases n with ⟨v, hv⟩
  dsimp only at hLo hHi
  have hCase : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
  rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hOfMem hInReg (hMem .v8 (by simp))
  · exact hOfMem hInReg (hMem .v9 (by simp))
  · exact hOfMem hInReg (hMem .v10 (by simp))
  · exact hOfMem hInReg (hMem .v11 (by simp))
  · exact hOfMem hInReg (hMem .v12 (by simp))
  · exact hOfMem hInReg (hMem .v13 (by simp))
  · exact hOfMem hInReg (hMem .v14 (by simp))
  · exact hOfMem hInReg (hMem .v15 (by simp))

private theorem cps_savedCombine (rb0 rb1 rb2 : MachineRegs)
    (ab : AllocaId → BitVec 64) (fs : FrameState Arm64Loc) (s1 : _root_.Arm64.State)
    (flavor : AbiFlavor) (hCompat : CpsFsCompat rb0 ab fs)
    (hPres : CalleeSavedPreservedFor flavor rb1 rb2) :
    ∀ {pm : PreservedMap Arm64Loc},
      cpsSavedMapWellFormed pm = true →
      savedInRegMatches rb0 rb1 pm →
      savedSpilledRes rb0 pm ⊢
        PreservedMap.interp arm64L0Machine (cpsFsUpdateV8To15 fs rb2) pm (arm64ApplyRegs rb2 s1)
  | [], _, _ => by
      simp only [savedSpilledRes, PreservedMap.interp]
      exact Entails.refl _
  | (l, st) :: rest, hWf, hInReg => by
      simp only [cpsSavedMapWellFormed, List.all_cons, Bool.and_eq_true] at hWf
      obtain ⟨hEntry, hRestWf⟩ := hWf
      have ⟨hSp0, _, _, _, hGpr0, _, _⟩ := hCompat
      cases st with
      | spilled off w =>
          have hMemGpr : l ∈ arm64GprCalleeSaved := by
            obtain ⟨pl, hPlMem, hPlEq⟩ := List.any_eq_true.mp hEntry
            rw [(cps_arm64LocEq_iff pl l).mp hPlEq] at hPlMem
            exact hPlMem
          have hSavedEq : (cpsFsUpdateV8To15 fs rb2).savedPreserved l =
              Arm64Loc.readMachineRegs rb0 l := by
            cases l with
            | x _ => exact hGpr0 _ hMemGpr
            | _ =>
                simp [arm64GprCalleeSaved, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22,
                  Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27,
                  Arm64Loc.x28, Arm64Loc.x29] at hMemGpr
          change (ptsTo (rb0.sp + intToBv64 off) .full (Val.encodeLE w (Arm64Loc.readMachineRegs rb0 l)) ∗
              savedSpilledRes rb0 rest) ⊢
            (PreservedMap.entryRes arm64L0Machine (cpsFsUpdateV8To15 fs rb2) l (.spilled off w)
                (arm64ApplyRegs rb2 s1) ∗
              PreservedMap.interp arm64L0Machine (cpsFsUpdateV8To15 fs rb2) rest
                (arm64ApplyRegs rb2 s1))
          have hEntryEq : PreservedMap.entryRes arm64L0Machine (cpsFsUpdateV8To15 fs rb2) l
              (.spilled off w) (arm64ApplyRegs rb2 s1) =
              ptsTo (rb0.sp + intToBv64 off) .full (Val.encodeLE w (Arm64Loc.readMachineRegs rb0 l)) := by
            simp only [PreservedMap.entryRes, hSavedEq,
              show (cpsFsUpdateV8To15 fs rb2).entrySp = rb0.sp from hSp0]
            rfl
          rw [hEntryEq]
          exact sepConj_mono (Entails.refl _)
            (cps_savedCombine rb0 rb1 rb2 ab fs s1 flavor hCompat hPres hRestWf hInReg)
      | inReg =>
          have ih := cps_savedCombine rb0 rb1 rb2 ab fs s1 flavor hCompat hPres hRestWf hInReg.2
          change savedSpilledRes rb0 rest ⊢
            (PreservedMap.entryRes arm64L0Machine (cpsFsUpdateV8To15 fs rb2) l .inReg
                (arm64ApplyRegs rb2 s1) ∗
              PreservedMap.interp arm64L0Machine (cpsFsUpdateV8To15 fs rb2) rest
                (arm64ApplyRegs rb2 s1))
          dsimp only [PreservedMap.entryRes, arm64L0Machine]
          ipm enter as hSpilled
          ipm goal split
          · ipm goal pure
            rw [arm64ApplyRegs_readLoc]
            cases l with
            | x n =>
                have hRange : 19 ≤ n.val ∧ n.val ≤ 29 := of_decide_eq_true hEntry
                have hMem := cps_xMemGpr n hRange.1 hRange.2
                dsimp only [cpsFsUpdateV8To15]
                rw [hGpr0 _ hMem, cps_calleeSaved_gpr_eq hPres _ hMem]
                exact hInReg.1
            | v n =>
                have hRange : 8 ≤ n.val ∧ n.val ≤ 15 := of_decide_eq_true hEntry
                simp only [cpsFsUpdateV8To15, hRange, and_self, ↓reduceIte]
            | sp | flagN | flagZ | flagC | flagV => simp at hEntry
          · ipm goal apply by ih
            ipm frame!

private theorem cps_preservedMap_across_call (fs : FrameState Arm64Loc)
    (s1 : _root_.Arm64.State) (rb2 : MachineRegs) (flavor : AbiFlavor)
    (hPres : CalleeSavedPreservedFor flavor (MachineRegs.ofState s1) rb2) :
    ∀ {pm : PreservedMap Arm64Loc},
      arm64SavedOkAcrossFnSpecCall pm = true →
      PreservedMap.interp arm64L0Machine fs pm s1 ⊢
        PreservedMap.interp arm64L0Machine (cpsFsUpdateV8To15 fs rb2) pm (arm64ApplyRegs rb2 s1)
  | [], _ => Entails.refl _
  | (l, st) :: rest, hOk => by
      simp only [arm64SavedOkAcrossFnSpecCall, List.all_cons, Bool.and_eq_true] at hOk
      obtain ⟨hEntry, hRestOk⟩ := hOk
      have ih := cps_preservedMap_across_call fs s1 rb2 flavor hPres hRestOk
      cases st with
      | spilled off w =>
          have hSavedEq : (cpsFsUpdateV8To15 fs rb2).savedPreserved l = fs.savedPreserved l := by
            cases l with
            | v n =>
                have hNot : ¬(8 ≤ n.val ∧ n.val ≤ 15) := by
                  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hEntry
                  exact hEntry
                simp [cpsFsUpdateV8To15, hNot]
            | _ => rfl
          change (PreservedMap.entryRes arm64L0Machine fs l (.spilled off w) s1 ∗
              PreservedMap.interp arm64L0Machine fs rest s1) ⊢
            (PreservedMap.entryRes arm64L0Machine (cpsFsUpdateV8To15 fs rb2) l (.spilled off w)
                (arm64ApplyRegs rb2 s1) ∗
              PreservedMap.interp arm64L0Machine (cpsFsUpdateV8To15 fs rb2) rest
                (arm64ApplyRegs rb2 s1))
          have hEntryEq : PreservedMap.entryRes arm64L0Machine (cpsFsUpdateV8To15 fs rb2) l
              (.spilled off w) (arm64ApplyRegs rb2 s1) =
              PreservedMap.entryRes arm64L0Machine fs l (.spilled off w) s1 := by
            simp only [PreservedMap.entryRes, hSavedEq]
            rfl
          rw [hEntryEq]
          exact sepConj_mono (Entails.refl _) ih
      | inReg =>
          change (PreservedMap.entryRes arm64L0Machine fs l .inReg s1 ∗
              PreservedMap.interp arm64L0Machine fs rest s1) ⊢
            (PreservedMap.entryRes arm64L0Machine (cpsFsUpdateV8To15 fs rb2) l .inReg
                (arm64ApplyRegs rb2 s1) ∗
              PreservedMap.interp arm64L0Machine (cpsFsUpdateV8To15 fs rb2) rest
                (arm64ApplyRegs rb2 s1))
          dsimp only [PreservedMap.entryRes, arm64L0Machine]
          ipm enter as [pure hEq, hRest]
          ipm goal split
          · ipm goal pure
            rw [arm64ApplyRegs_readLoc]
            cases l with
            | x n =>
                have hRange : 19 ≤ n.val ∧ n.val ≤ 29 := of_decide_eq_true hEntry
                have hMem := cps_xMemGpr n hRange.1 hRange.2
                dsimp only [cpsFsUpdateV8To15]
                rw [cps_calleeSaved_gpr_eq hPres _ hMem, Arm64Loc.readMachineRegs_ofState]
                exact hEq
            | v n =>
                have hRange : 8 ≤ n.val ∧ n.val ≤ 15 := of_decide_eq_true hEntry
                simp only [cpsFsUpdateV8To15, hRange, and_self, ↓reduceIte]
            | sp | flagN | flagZ | flagC | flagV => simp at hEntry
          · ipm goal apply by ih
            ipm frame!

private theorem cps_v8To15_of_preservedMap (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) (s1 : _root_.Arm64.State)
    (hCompat : CpsFsCompat rb0 ab fs) {pm : PreservedMap Arm64Loc}
    (hV8 : arm64V8To15InReg pm = true) :
    PreservedMap.interp arm64L0Machine fs pm s1 ⊢
      (⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
        ((MachineRegs.ofState s1).readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
          (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64⌝ ∗
       PreservedMap.interp arm64L0Machine fs pm s1) := by
  have hOfMem : ∀ {pm' : PreservedMap Arm64Loc} {n : Fin 32},
      8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ pm' →
      PreservedMap.interp arm64L0Machine fs pm' s1 ⊢
        (⌜((MachineRegs.ofState s1).readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
            (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64⌝ ∗
         PreservedMap.interp arm64L0Machine fs pm' s1) := by
    intro pm' n hLo hHi hIn
    induction pm' with
    | nil => cases hIn
    | cons p ps ih =>
        obtain ⟨l, st⟩ := p
        rcases List.mem_cons.mp hIn with hHead | hTail
        · cases hHead
          dsimp only [PreservedMap.interp, PreservedMap.entryRes, arm64L0Machine]
          ipm enter as [pure hEq, hRest]
          ipm goal split
          · ipm goal pure
            have hReadV : (Arm64Loc.readLoc s1 (.v n)).as128 =
                (MachineRegs.ofState s1).readVReg128 (BitVec.ofNat 5 n.val) := by
              simp [Arm64Loc.readLoc, Val.as128, MachineRegs.readVReg128_ofState,
                Arm64.CpuState.readVReg128]
            rw [← hReadV, hEq]
            exact hCompat.2.2.2.2.2.2 n hLo hHi
          · ipm goal split; · ipm goal pure; exact hEq
            ipm frame!
        · dsimp only [PreservedMap.interp]
          ipm enter as [hE, hRest]
          ipm have [pure hEqV, hRest'] consuming hRest by ih hTail
          ipm goal split; · ipm goal pure; exact hEqV
          ipm frame!
  have hMem : ∀ vl ∈ [Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11,
      Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15],
      (vl, SavedLocState.inReg) ∈ pm := by
    intro vl hVl
    have hAny := List.all_eq_true.mp hV8 vl hVl
    obtain ⟨⟨l, st⟩, hPairMem, hEq⟩ := List.any_eq_true.mp hAny
    simp only [Bool.and_eq_true, cps_arm64LocEq_iff, cps_savedLocState_beq_iff] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact hPairMem
  ipm enter as hPm
  ipm have [pure h8, hPm] consuming hPm by hOfMem (n := ⟨8, by omega⟩) (by decide) (by decide) (hMem .v8 (by simp))
  ipm have [pure h9, hPm] consuming hPm by hOfMem (n := ⟨9, by omega⟩) (by decide) (by decide) (hMem .v9 (by simp))
  ipm have [pure h10, hPm] consuming hPm by hOfMem (n := ⟨10, by omega⟩) (by decide) (by decide) (hMem .v10 (by simp))
  ipm have [pure h11, hPm] consuming hPm by hOfMem (n := ⟨11, by omega⟩) (by decide) (by decide) (hMem .v11 (by simp))
  ipm have [pure h12, hPm] consuming hPm by hOfMem (n := ⟨12, by omega⟩) (by decide) (by decide) (hMem .v12 (by simp))
  ipm have [pure h13, hPm] consuming hPm by hOfMem (n := ⟨13, by omega⟩) (by decide) (by decide) (hMem .v13 (by simp))
  ipm have [pure h14, hPm] consuming hPm by hOfMem (n := ⟨14, by omega⟩) (by decide) (by decide) (hMem .v14 (by simp))
  ipm have [pure h15, hPm] consuming hPm by hOfMem (n := ⟨15, by omega⟩) (by decide) (by decide) (hMem .v15 (by simp))
  ipm goal split
  · ipm goal pure
    intro n hLo hHi
    rcases n with ⟨v, hv⟩
    dsimp only at hLo hHi
    have hCase : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
    rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · ipm frame!

private theorem cps_calleeSavedPreserved_of_fsCompat {rb0 : MachineRegs}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc} {cc : CallConv Arm64Loc}
    {s' : _root_.Arm64.State}
    (hCompat : CpsFsCompat rb0 ab fs)
    (hPresCC : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hSaved : PreservedMatch Arm64Loc.readLoc .sp cc fs.savedPreserved s')
    (hSp : s'.sp = fs.entrySp) :
    CalleeSavedPreserved rb0 (MachineRegs.ofState s') := by
  obtain ⟨hSp0, _, _, _, hGpr0, _, hV0⟩ := hCompat
  have hX : ∀ (n : Fin 31), 19 ≤ n.val → n.val ≤ 29 →
      Arm64Loc.readMachineRegs (MachineRegs.ofState s') (.x n) = Arm64Loc.readMachineRegs rb0 (.x n) := by
    intro n hLo hHi
    have hMemAapcs : Arm64Loc.x n ∈ Arm64Loc.aapcs64Preserved := by
      rcases n with ⟨v, hv⟩
      dsimp only at hLo hHi
      simp only [Arm64Loc.aapcs64Preserved, List.mem_cons, List.not_mem_nil, or_false,
        Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22, Arm64Loc.x23,
        Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27, Arm64Loc.x28,
        Arm64Loc.x29, Arm64Loc.x.injEq, Fin.mk.injEq]
      omega
    have hMemGpr := cps_xMemGpr n hLo hHi
    rw [Arm64Loc.readMachineRegs_ofState, hSaved _ (hPresCC _ hMemAapcs) (by simp), hGpr0 _ hMemGpr]
  have hD : ∀ (n : Fin 32), 8 ≤ n.val → n.val ≤ 15 →
      ((MachineRegs.ofState s').readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (rb0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
    intro n hLo hHi
    have hMemAapcs : Arm64Loc.v n ∈ Arm64Loc.aapcs64Preserved := by
      rcases n with ⟨v, hv⟩
      dsimp only at hLo hHi
      simp only [Arm64Loc.aapcs64Preserved, List.mem_cons, List.not_mem_nil, or_false,
        Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11, Arm64Loc.v12,
        Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15, Arm64Loc.v.injEq, Fin.mk.injEq]
      omega
    have hEq := hSaved _ (hPresCC _ hMemAapcs) (by simp)
    have hReadV : (Arm64Loc.readLoc s' (.v n)).as128 =
        (MachineRegs.ofState s').readVReg128 (BitVec.ofNat 5 n.val) := by
      simp [Arm64Loc.readLoc, Val.as128, MachineRegs.readVReg128_ofState,
        Arm64.CpuState.readVReg128]
    rw [← hReadV, hEq]
    exact hV0 n hLo hHi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨19, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨20, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨21, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨22, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨23, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨24, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨25, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨26, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨27, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨28, by omega⟩ (by decide) (by decide)
  · simpa [Arm64Loc.readMachineRegs, MachineRegs.readGpr] using hX ⟨29, by omega⟩ (by decide) (by decide)
  · simpa [MachineRegs.ofState, hSp0] using hSp
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hD ⟨8, by omega⟩ (by decide) (by decide)
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hD ⟨9, by omega⟩ (by decide) (by decide)
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hD ⟨10, by omega⟩ (by decide) (by decide)
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hD ⟨11, by omega⟩ (by decide) (by decide)
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hD ⟨12, by omega⟩ (by decide) (by decide)
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hD ⟨13, by omega⟩ (by decide) (by decide)
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hD ⟨14, by omega⟩ (by decide) (by decide)
  · simpa [MachineRegs.readVReg128, SimdRegs.read, BitVec.truncate] using hD ⟨15, by omega⟩ (by decide) (by decide)

private theorem cps_envMatches_surviving {lm : LocMap Arm64Loc} {env : List Val}
    {s1 : _root_.Arm64.State} {rb2 : MachineRegs} {flavor : AbiFlavor} {pushed : List Val}
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s1)
    (hPres : CalleeSavedPreservedFor flavor (MachineRegs.ofState s1) rb2) :
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift (lm.filter fun p => arm64AtomCallSurvivingLoc p.1) pushed.length)
      (pushed ++ env) (arm64ApplyRegs rb2 s1) := by
  intro l v hLu
  rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hLu
  cases hFilt : @LocMap.lookup Arm64Loc arm64LocDecEq
      (lm.filter fun p => arm64AtomCallSurvivingLoc p.1) l with
  | none => simp [hFilt] at hLu
  | some v0 =>
      simp only [hFilt, Option.map_some, Option.some.injEq] at hLu
      subst hLu
      have hBoth : arm64AtomCallSurvivingLoc l = true ∧
          @LocMap.lookup Arm64Loc arm64LocDecEq lm l = some v0 := by
        clear hMatch
        induction lm with
        | nil => simp [LocMap.lookup] at hFilt
        | cons p ps ih =>
            obtain ⟨l', v'⟩ := p
            simp only [List.filter_cons] at hFilt
            by_cases hSurv : arm64AtomCallSurvivingLoc l' = true
            · simp only [hSurv, ↓reduceIte, LocMap.lookup] at hFilt ⊢
              split at hFilt
              · rename_i hEq; cases hFilt; subst hEq; exact ⟨hSurv, by simp⟩
              · rename_i hNe; simp only [hNe, ↓reduceIte]; exact ih hFilt
            · simp only [Bool.eq_false_iff.mpr hSurv, Bool.false_eq_true, ↓reduceIte] at hFilt
              obtain ⟨hSurvL, hLuPs⟩ := ih hFilt
              have hNe : l' ≠ l := by intro hEq; subst hEq; exact hSurv hSurvL
              exact ⟨hSurvL, by simp [LocMap.lookup, hNe, hLuPs]⟩
      obtain ⟨hSurv, hLu0⟩ := hBoth
      have hGet : envGet (pushed ++ env) (v0 + pushed.length) = envGet env v0 := by
        simp [envGet, List.getD, List.getElem?_append_right]
      rw [hGet, arm64ApplyRegs_readLoc, ← hMatch l v0 hLu0, ← Arm64Loc.readMachineRegs_ofState]
      cases l with
      | sp =>
          simp [Arm64Loc.readMachineRegs, (hPres.toSysv).sp_eq]
      | x n =>
          have hMem : Arm64Loc.x n ∈ arm64GprCalleeSaved := by
            simp only [arm64AtomCallSurvivingLoc, Bool.or_eq_true, cps_arm64LocEq_iff,
              reduceCtorEq, false_or] at hSurv
            obtain ⟨pl, hPlMem, hPlEq⟩ := List.any_eq_true.mp hSurv
            rw [(cps_arm64LocEq_iff pl (.x n)).mp hPlEq] at hPlMem
            exact hPlMem
          exact cps_calleeSaved_gpr_eq hPres _ hMem
      | _ =>
          simp only [arm64AtomCallSurvivingLoc, Bool.or_eq_true, cps_arm64LocEq_iff,
            reduceCtorEq, false_or] at hSurv
          obtain ⟨pl, hPlMem, hPlEq⟩ := List.any_eq_true.mp hSurv
          have hEq := (cps_arm64LocEq_iff pl _).mp hPlEq
          subst hEq
          simp [arm64GprCalleeSaved, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21, Arm64Loc.x22,
            Arm64Loc.x23, Arm64Loc.x24, Arm64Loc.x25, Arm64Loc.x26, Arm64Loc.x27,
            Arm64Loc.x28, Arm64Loc.x29] at hPlMem

private theorem cps_checkArm64Insn_pcIrrel (cc : CallConv Arm64Loc) (pc1 pc2 : BitVec 64)
    (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hIrrel : insnPcIrrel insn = true) :
    checkArm64Insn .erased cc pc1 insn st ops = checkArm64Insn .erased cc pc2 insn st ops := by
  have hMem : checkArm64MemInsn .erased cc pc1 insn st ops =
      checkArm64MemInsn .erased cc pc2 insn st ops := by
    unfold checkArm64MemInsn
    split <;> first | rfl | (simp [insnPcIrrel] at hIrrel)
  simp only [checkArm64Insn, hMem]

private theorem cps_findArm64InsnSplit_pcIrrel (cc : CallConv Arm64Loc) (pc1 pc2 : BitVec 64)
    (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hIrrel : insnPcIrrel insn = true) :
    findArm64InsnSplit .erased cc pc1 insn st ops =
      findArm64InsnSplit .erased cc pc2 insn st ops := by
  have hAux : ∀ revPref rem,
      findArm64InsnSplitAux .erased cc pc1 insn st revPref rem =
        findArm64InsnSplitAux .erased cc pc2 insn st revPref rem := by
    intro revPref rem
    induction rem generalizing revPref with
    | nil =>
        simp only [findArm64InsnSplitAux, cps_checkArm64Insn_pcIrrel cc pc1 pc2 insn st _ hIrrel]
    | cons op more ih =>
        simp only [findArm64InsnSplitAux, cps_checkArm64Insn_pcIrrel cc pc1 pc2 insn st _ hIrrel]
        cases checkArm64Insn .erased cc pc2 insn st revPref.reverse with
        | some _ => rfl
        | none => exact ih (op :: revPref)
  exact hAux [] ops

private theorem cps_findArm64StxrInsnSplit_sound (cc : CallConv Arm64Loc)
    (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64StxrInsnSplit cc insn st ops = some (st', ops1, ops2)) :
    checkArm64StxrInsn .erased cc insn st ops1 = some st' ∧ ops1 ++ ops2 = ops := by
  have hAux : ∀ revPref rem,
      findArm64StxrInsnSplitAux cc insn st revPref rem = some (st', ops1, ops2) →
      checkArm64StxrInsn .erased cc insn st ops1 = some st' ∧
      ops1 ++ ops2 = revPref.reverse ++ rem := by
    intro revPref rem
    induction rem generalizing revPref with
    | nil =>
        intro hA
        simp only [findArm64StxrInsnSplitAux] at hA
        cases hC : checkArm64StxrInsn .erased cc insn st revPref.reverse with
        | none => rw [hC] at hA; simp at hA
        | some st0 =>
            rw [hC] at hA; simp only [Option.some.injEq, Prod.mk.injEq] at hA
            rcases hA with ⟨rfl, rfl, rfl⟩
            exact ⟨hC, rfl⟩
    | cons op more ih =>
        intro hA
        simp only [findArm64StxrInsnSplitAux] at hA
        cases hC : checkArm64StxrInsn .erased cc insn st revPref.reverse with
        | some st0 =>
            rw [hC] at hA; simp only [Option.some.injEq, Prod.mk.injEq] at hA
            rcases hA with ⟨rfl, rfl, rfl⟩
            exact ⟨hC, rfl⟩
        | none =>
            rw [hC] at hA
            obtain ⟨h1, h2⟩ := ih (op :: revPref) hA
            exact ⟨h1, by simpa [List.reverse_cons, List.append_assoc] using h2⟩
  unfold findArm64StxrInsnSplit at h
  cases insn <;> simp at h
  exact hAux [] ops h

private theorem cps_findArm64MemExtInsnSplit_sound (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState)
    (ops ops1 ops2 : List Op)
    (h : findArm64MemExtInsnSplit cc localBaseOff? insn st ops = some (st', ops1, ops2)) :
    checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧ ops1 ++ ops2 = ops := by
  have hAux : ∀ revPref rem,
      findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref rem = some (st', ops1, ops2) →
      checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧
      ops1 ++ ops2 = revPref.reverse ++ rem := by
    intro revPref rem
    induction rem generalizing revPref with
    | nil =>
        intro hA
        simp only [findArm64MemExtInsnSplitAux] at hA
        cases hC : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
        | none => rw [hC] at hA; simp at hA
        | some s0 =>
            rw [hC] at hA; simp only [Option.some.injEq, Prod.mk.injEq] at hA
            obtain ⟨rfl, rfl, rfl⟩ := hA
            exact ⟨hC, by simp⟩
    | cons op more ih =>
        intro hA
        simp only [findArm64MemExtInsnSplitAux] at hA
        cases hC : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
        | some s0 =>
            rw [hC] at hA; simp only [Option.some.injEq, Prod.mk.injEq] at hA
            obtain ⟨rfl, rfl, rfl⟩ := hA
            exact ⟨hC, rfl⟩
        | none =>
            rw [hC] at hA
            obtain ⟨h1, h2⟩ := ih (op :: revPref) hA
            exact ⟨h1, by simpa [List.reverse_cons, List.append_assoc] using h2⟩
  simpa using hAux [] ops h

private theorem cps_checkBranchTarget_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (entryLocs : BlockId → LocMap Arm64Loc)
    (blkSpOff : BlockId → Int) (blkSaved : BlockId → PreservedMap Arm64Loc)
    (blkRetState : BlockId → SavedLocState) (locMap : LocMap Arm64Loc)
    (st : Arm64StepState) (expectedOff : BitVec 64) (tgt : BlockId) (argVars : List VarId)
    (h : checkBranchTarget (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      locMap st expectedOff tgt argVars = true) :
    checkBranchTarget (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      locMap st (base + expectedOff) tgt argVars = true := by
  simp only [checkBranchTarget, mcfgOfBase, List.getElem?_map] at h ⊢
  cases hB : blocks[tgt]? with
  | none => simp [hB] at h
  | some bh =>
      simp only [Option.map_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hB] at h ⊢
      obtain ⟨⟨⟨⟨hAddr, hSp⟩, hSav⟩, hRet⟩, hArgs⟩ := h
      refine ⟨⟨⟨⟨?_, hSp⟩, hSav⟩, hRet⟩, hArgs⟩
      have hAddr' : BitVec.ofNat 64 bh.off = expectedOff := by simpa using hAddr
      rw [hAddr']

private theorem cps_checkArm64Fallthrough_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (entryLocs : BlockId → LocMap Arm64Loc)
    (blkSpOff : BlockId → Int) (blkSaved : BlockId → PreservedMap Arm64Loc)
    (blkRetState : BlockId → SavedLocState) (nextOff : BitVec 64)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Fallthrough (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved
      blkRetState nextOff st ops term = true) :
    checkArm64Fallthrough (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved
      blkRetState (base + nextOff) st ops term = true := by
  unfold checkArm64Fallthrough at h ⊢
  cases ops with
  | cons _ _ => exact h
  | nil =>
      cases term with
      | br tgt argVars => exact cps_checkBranchTarget_shiftBase base entry blocks _ _ _ _ _ _ _ _ _ h
      | _ => exact h

private theorem cps_checkArm64Term_shiftBase (base : BitVec 64) (cc : CallConv Arm64Loc)
    (entry : BlockId) (blocks : List Arm64AtomBlockHint) (entryLocs : BlockId → LocMap Arm64Loc)
    (blkSpOff : BlockId → Int) (blkSaved : BlockId → PreservedMap Arm64Loc)
    (blkRetState : BlockId → SavedLocState) (offBv : BitVec 64) (st : Arm64StepState)
    (insn : Instr) (ops : List Op) (term : Term)
    (h : checkArm64Term cc (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved
      blkRetState offBv insn st ops term = true) :
    checkArm64Term cc (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved
      blkRetState (base + offBv) insn st ops term = true := by
  revert h
  unfold checkArm64Term
  split
  · intro h; exact h
  · rename_i offset tgt argVars
    intro h; rw [BitVec.add_assoc]
    exact cps_checkBranchTarget_shiftBase base entry blocks _ _ _ _ _ _ (offBv + offset) _ _ h
  · rename_i cond offset condVar thenBlk thenArgs elseBlk elseArgs
    intro h
    cases hOp : arm64CondOps cond st.locMap with
    | none => rw [hOp] at h; cases h
    | some p =>
        rw [hOp] at h
        simp only [Bool.and_eq_true] at h ⊢
        refine ⟨⟨h.1.1, ?_⟩, ?_⟩
        · rw [BitVec.add_assoc]
          exact cps_checkBranchTarget_shiftBase base entry blocks _ _ _ _ _ _ (offBv + offset) _ _ h.1.2
        · rw [BitVec.add_assoc]
          exact cps_checkBranchTarget_shiftBase base entry blocks _ _ _ _ _ _ (offBv + 4#64) _ _ h.2
  · rename_i w isNonZero rt offset condVar thenBlk thenArgs elseBlk elseArgs
    intro h
    cases hOp : arm64CbzOps w isNonZero rt st.locMap with
    | none => rw [hOp] at h; cases h
    | some p =>
        rw [hOp] at h
        simp only [Bool.and_eq_true] at h ⊢
        refine ⟨⟨h.1.1, ?_⟩, ?_⟩
        · rw [BitVec.add_assoc]
          exact cps_checkBranchTarget_shiftBase base entry blocks _ _ _ _ _ _ (offBv + offset) _ _ h.1.2
        · rw [BitVec.add_assoc]
          exact cps_checkBranchTarget_shiftBase base entry blocks _ _ _ _ _ _ (offBv + 4#64) _ _ h.2
  · rename_i w isNonZero rt bitPos offset condVar thenBlk thenArgs elseBlk elseArgs
    intro h
    cases hOp : arm64TbzOps isNonZero rt bitPos st.locMap with
    | none => rw [hOp] at h; cases h
    | some p =>
        rw [hOp] at h
        simp only [Bool.and_eq_true] at h ⊢
        refine ⟨⟨h.1.1, ?_⟩, ?_⟩
        · rw [BitVec.add_assoc]
          exact cps_checkBranchTarget_shiftBase base entry blocks _ _ _ _ _ _ (offBv + offset) _ _ h.1.2
        · rw [BitVec.add_assoc]
          exact cps_checkBranchTarget_shiftBase base entry blocks _ _ _ _ _ _ (offBv + 4#64) _ _ h.2
  · intro h; exact h
  · intro h; exact h
  · intro h; cases h

/-! ## Per-Construct Step Lemmas -/

private theorem cps_envMatches_pushLocs {s : _root_.Arm64.State} :
    ∀ (locs : List Arm64Loc) (lm : LocMap Arm64Loc) (env : List Val),
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s →
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (@LocMap.pushLocs Arm64Loc arm64LocDecEq lm locs)
        ((locs.map (Arm64Loc.readLoc s)).reverse ++ env) s := by
  intro locs
  have hAux : ∀ (ls : List Arm64Loc) (acc : LocMap Arm64Loc) (env : List Val),
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc acc env s →
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (@LocMap.pushLocsAux Arm64Loc arm64LocDecEq ls acc)
        ((ls.map (Arm64Loc.readLoc s)).reverse ++ env) s := by
    intro ls
    induction ls with
    | nil => intro acc env h; simpa [LocMap.pushLocsAux] using h
    | cons l rest ih =>
        intro acc env h
        have hStep : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift acc 1) l 0)
            (Arm64Loc.readLoc s l :: env) s := by
          intro l' v hLu
          by_cases hEq : l' = l
          · subst hEq
            rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hLu
            cases hLu; rfl
          · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hEq,
              @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hLu
            cases h0 : @LocMap.lookup Arm64Loc arm64LocDecEq acc l' with
            | none => simp [h0] at hLu
            | some v0 =>
                simp only [h0, Option.map_some, Option.some.injEq] at hLu
                subst hLu
                exact h l' v0 h0
        have hRec := ih _ _ hStep
        simpa [LocMap.pushLocsAux, List.reverse_cons, List.append_assoc] using hRec
  exact hAux locs

private theorem cps_codeAtomLoaded_arm64DecodedAt {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {insn : Instr}
    (hoffAl : off % 4 = 0) (hoffBnd : off + 4 ≤ atom.bytes.length)
    (hNoRel : relocSiteAt atom.relocs off = none)
    (hAlign : Nat.max atom.align 4 % 4 = 0)
    (hDec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some insn)
    (hSvc : insn = .system false 0#16 → Arm64.word32OfBytesLE atom.bytes off = svc0InstrWord) :
    CodeAtomLoaded atom pl ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn := by
  refine Entails.trans (codeAtomLoaded_word_noReloc hoffAl hoffBnd hNoRel hAlign) ?_
  unfold arm64DecodedAt
  ipm enter as [pure hPcAl, hCode]
  ipm goal exists (Arm64.word32OfBytesLE atom.bytes off)
  ipm goal split
  · ipm goal pure
    exact ⟨hPcAl, hDec, hSvc⟩
  · ipm frame!

private theorem cps_spAlign16_of_offset {entrySp sp : BitVec 64} {spOff : Int}
    (hEntryAl : entrySp.toNat % 16 = 0) (hOffAl : spOff % 16 = 0)
    (hSp : sp = entrySp + intToBv64 spOff) :
    (sp &&& 0xf#64) == 0#64 := by
  have hMod : sp.toNat % 16 = 0 := by
    rw [hSp, BitVec.toNat_add]
    have hInt : (intToBv64 spOff).toNat % 16 = 0 := by
      unfold intToBv64
      rw [BitVec.toNat_ofInt]
      omega
    omega
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h15 : (0xf#64 : BitVec 64).toNat = 15 := rfl
  rw [h15, Nat.and_two_pow_sub_one_eq_mod sp.toNat 4]
  simpa using hMod

private theorem cps_readLocs_with_x30_x16 {rb : MachineRegs} {x30' x16' : BitVec 64} :
    ∀ {locs : List Arm64Loc},
      (locs.any fun l => arm64LocEq l Arm64Loc.x30 || arm64LocEq l Arm64Loc.x16) = false →
      locs.map (Arm64Loc.readMachineRegs { rb with x30 := x30', x16 := x16' }) =
        locs.map (Arm64Loc.readMachineRegs rb)
  | [], _ => rfl
  | l :: ls, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      obtain ⟨⟨hNe30, hNe16⟩, hRest⟩ := h
      simp only [List.map, List.cons.injEq]
      refine ⟨?_, cps_readLocs_with_x30_x16 hRest⟩
      have hNe30' : l ≠ Arm64Loc.x30 := by intro hE; rw [hE] at hNe30; simp [arm64LocEq] at hNe30
      have hNe16' : l ≠ Arm64Loc.x16 := by intro hE; rw [hE] at hNe16; simp [arm64LocEq] at hNe16
      cases l with
      | x n =>
          rcases n with ⟨v, hv⟩
          have hv30 : v ≠ 30 := by
            intro hV; subst hV; exact hNe30' rfl
          have hv16 : v ≠ 16 := by
            intro hV; subst hV; exact hNe16' rfl
          simp only [Arm64Loc.readMachineRegs, MachineRegs.readGpr]
          have hCase : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨
            v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨
            v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23 ∨ v = 24 ∨
            v = 25 ∨ v = 26 ∨ v = 27 ∨ v = 28 ∨ v = 29 := by omega
          rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      | v _ | sp | flagN | flagZ | flagC | flagV => rfl

private theorem cps_savedInRegMatches_with_x30_x16 {rb0 rb : MachineRegs} {x30' x16' : BitVec 64} :
    ∀ {pm : PreservedMap Arm64Loc},
      cpsSavedMapWellFormed pm = true →
      savedInRegMatches rb0 rb pm →
      savedInRegMatches rb0 { rb with x30 := x30', x16 := x16' } pm
  | [], _, _ => trivial
  | (l, .spilled _ _) :: rest, hWf, hM => by
      simp only [cpsSavedMapWellFormed, List.all_cons, Bool.and_eq_true] at hWf
      exact cps_savedInRegMatches_with_x30_x16 (pm := rest) hWf.2 hM
  | (l, .inReg) :: rest, hWf, hM => by
      simp only [cpsSavedMapWellFormed, List.all_cons, Bool.and_eq_true] at hWf
      obtain ⟨hWf1, hWf2⟩ := hWf
      refine ⟨?_, cps_savedInRegMatches_with_x30_x16 (show cpsSavedMapWellFormed rest = true from hWf2) hM.2⟩
      cases l with
      | x n =>
          have hR : 19 ≤ n.val ∧ n.val ≤ 29 := of_decide_eq_true hWf1
          have hEq := cps_readLocs_with_x30_x16 (rb := rb) (x30' := x30') (x16' := x16')
            (locs := [.x n]) (by
              rcases n with ⟨v, hv⟩; dsimp only at hR
              simp [arm64LocEq, arm64LocIdx]; omega)
          simp only [List.map, List.cons.injEq, and_true] at hEq
          dsimp only at hM ⊢
          rw [hEq]; exact hM.1
      | v n => exact hM.1
      | sp | flagN | flagZ | flagC | flagV => simp at hWf1

private theorem cps_l1StepRel_tr_irrel (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) (lm : LocMap Arm64Loc) (pm : PreservedMap Arm64Loc)
    (rs : SavedLocState) (env : List Val) (tr1 tr2 : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) :
    L1StepRel arm64L0Machine .erased cfg cc fs lm pm rs env tr1 s =
    L1StepRel arm64L0Machine .erased cfg cc fs lm pm rs env tr2 s := by
  dsimp only [L1StepRel]
  rw [L0Machine.leakRes_erased arm64L0Machine tr1, L0Machine.leakRes_erased arm64L0Machine tr2]

private theorem cps_ptsTo_to_uninit_len {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by
  rw [← h]
  exact AtomSep.IPM.ptsTo_to_uninit a bs

private theorem cps_wpAtEffAt_bind_wand
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P : SepProp} (Q : BitVec 64 → SepProp) :
    arm64L0Machine.wpAtEffAt onExit pc nextPc P ⊢
      ((P -∗ WpAtEff onExit nextPc Q) -∗ WpAtEff onExit pc Q) := by
  dsimp only [L0Machine.wpAtEffAt, arm64L0Machine]
  ipm enter as hWp
  ipm intro hWand
  ipm goal apply by wpAtEff_bind (mid := fun pc' => ⌜pc' = nextPc⌝ ∗ P)
  ipm goal split left [hWp]
  · ipm goal exact hWp
  · ipm intro pc'
    ipm intro [pure hEq, hP]
    subst hEq
    ipm have hQ from hyp hWand with [hyp hP]
    ipm goal exact hQ

private theorem cps_wpAtEffAt_bind_bupd_wand
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P : SepProp} (Q : BitVec 64 → SepProp) :
    arm64L0Machine.wpAtEffAt onExit pc nextPc P ⊢
      ((P -∗ |==> WpAtEff onExit nextPc Q) -∗ WpAtEff onExit pc Q) := by
  dsimp only [L0Machine.wpAtEffAt, arm64L0Machine]
  ipm enter as hWp
  ipm intro hWand
  have hM : (WpAtEff onExit pc (fun pc' => ⌜pc' = nextPc⌝ ∗ P) ∗ (P -∗ |==> WpAtEff onExit nextPc Q)) ⊢
      WpAtEff onExit pc (fun pc' => |==> WpAtEff onExit pc' Q) := by
    refine Entails.trans (wpAtEff_frame _) (wpAtEff_mono fun pc' => ?_)
    ipm enter as [[pure hEq, hP], hW]
    subst hEq
    ipm have hQ from hyp hW with [hyp hP]
    ipm goal exact hQ
  ipm have hB consuming [hWp, hWand] by hM
  ipm have hB' consuming hB by cps_wpAtEff_bupd_post
  ipm goal apply by wpAtEff_bind (mid := fun pc' => WpAtEff onExit pc' Q)
  ipm goal split left [hB']
  · ipm goal exact hB'
  · ipm intro pc'
    ipm intro hW
    ipm goal exact hW

private theorem cps_checkNoRelocStep_sound {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {localBaseOff? : Option Int}
    {pc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {freeSlots freeSlots' : List Int} {remOps ops2 : List Op}
    (hStep : checkCpsNoRelocStep cc localBaseOff? insn st freeSlots remOps = some (st', freeSlots', ops2))
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (env : List Val) (s : _root_.Arm64.State)
    (k : List Val → SepProp) (finalPost : BitVec 64 → SepProp)
    (hSpAlEntry : fs.entrySp.toNat % 16 = 0)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty)
    (hBase : ∀ baseOff, localBaseOff? = some baseOff → fs.ab 0 = fs.entrySp + intToBv64 baseOff)
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
         st'.locMap st'.savedMap st'.retState env' [] s' ∗
       freeSlotsRes fs.entrySp freeSlots' ∗
       wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) finalPost) :
    (ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
     L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
       st.locMap st.savedMap st.retState env [] s ∗
     freeSlotsRes fs.entrySp freeSlots ∗
     wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) pc finalPost := by
  have hL1Sp : L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
      st.locMap st.savedMap st.retState env [] s ⊢
      (⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗
       L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
         st.locMap st.savedMap st.retState env [] s) := by
    dsimp only [L1StepRel]
    ipm enter as [pure hP, hR]
    ipm goal split; · ipm goal pure; exact hP.2.1
    ipm goal split; · ipm goal pure; exact hP
    ipm frame!
  -- Helper to lift `Arm64InsnSimOk .erased` on a prefix `ops1 ++ ops2 = remOps`
  have hOfInsnSim : ∀ (ops1 : List Op),
      ops1 ++ ops2 = remOps → freeSlots' = freeSlots →
      Arm64InsnSimOk .erased ctx cc pc (pc + 4#64) insn st st' ops1 →
      (ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
       L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
         st.locMap st.savedMap st.retState env [] s ∗
       freeSlotsRes fs.entrySp freeSlots ∗
       wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) remOps env k) ⊢
      WpAtEff (fun out _ => onExit out) pc finalPost := by
    intro ops1 hApp hFsEq hSim
    subst hApp; subst hFsEq
    have hRun := hSim envCtx cfg fs (fun out _ => onExit out) env [] s
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k)
    have hAppWp : wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) (ops1 ++ ops2) env k =
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops1 env
          (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k) :=
      wpOps_append arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops1 ops2 env k
    rw [hAppWp]
    ipm enter as [pers hCtx, [pers hMode, [pers hDec, [hStepRel, [hFree, hWp]]]]]
    have hL1Ctx : (ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env [] s ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops1 env
          (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k)) ⊢
        arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
          (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
              st'.locMap st'.savedMap st'.retState env' tr' s' ∗
            wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k) := by
      refine Entails.trans ?_ hRun
      dsimp only [l1Ctx]
      rw [arm64L0Machine_ditCtx_erased]
      ipm enter as [pers hC, [pers hM, [pers hD, [hS, hW]]]]
      ipm frame!
    ipm have hNext consuming [hCtx, hMode, hDec, hStepRel, hWp] by hL1Ctx
    ipm have hBind consuming hNext by cps_wpAtEffAt_bind_wand finalPost
    ipm goal apply hyp hBind
    ipm intro ⟨s', env', tr', [hStep', hWp2]⟩
    have hStepNil : L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
        st'.locMap st'.savedMap st'.retState env' tr' s' =
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' [] s' := by
      exact cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState _ tr' [] s'
    rw [hStepNil]
    ipm goal apply by hCont s' env'
    ipm frame!
  -- Dispatch the 7 cases of `checkCpsNoRelocStep`
  unfold checkCpsNoRelocStep at hStep
  cases hNR : checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots remOps with
  | none =>
      rw [hNR] at hStep; dsimp only at hStep
      cases hBf : findArm64BfxilSplit cc insn st remOps with
      | none => rw [hBf] at hStep; simp at hStep
      | some res =>
          rcases res with ⟨st1, ops1, ops2'⟩
          rw [hBf] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          obtain ⟨rfl, rfl, rfl⟩ := hStep
          unfold findArm64BfxilSplit at hBf
          match remOps, hBf with
          | o1 :: o2 :: o3 :: rest, hBf =>
              dsimp only at hBf
              cases hC : checkArm64BfxilInsn cc insn st [o1, o2, o3] with
              | none => rw [hC] at hBf; simp at hBf
              | some st0 =>
                  rw [hC] at hBf; simp only [Option.some.injEq, Prod.mk.injEq] at hBf
                  obtain ⟨h1, h2, h3⟩ := hBf
                  cases h1; cases h2; cases h3
                  exact hOfInsnSim [o1, o2, o3] rfl rfl (checkArm64BfxilInsn_sound ctx cc pc insn st _ [o1, o2, o3] hC)
          | [], hBf | [_], hBf | [_, _], hBf => simp at hBf
  | some res =>
      rcases res with ⟨st0, fs0, ops0⟩
      rw [hNR] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      obtain ⟨hSt0, hFs0, hOps0⟩ := hStep
      cases hSt0; cases hFs0; cases hOps0
      unfold checkArm64AtomNoRelocStep at hNR
      -- 1. Prologue STP spill
      cases hStp : checkArm64PrologueStpSpill cc insn st with
      | some p =>
          rcases p with ⟨eaOff, st1⟩
          rw [hStp] at hNR; dsimp only at hNR
          split at hNR
          · rename_i hOffAl
            cases hR1 : removeSlot? eaOff freeSlots with
            | none => rw [hR1] at hNR; simp at hNR
            | some fs1 =>
                rw [hR1] at hNR; dsimp only at hNR
                cases hR2 : removeSlot? (eaOff + 8) fs1 with
                | none => rw [hR2] at hNR; simp at hNR
                | some fs2 =>
                    rw [hR2] at hNR; simp only [Option.some.injEq, Prod.mk.injEq] at hNR
                    obtain ⟨h1, h2, h3⟩ := hNR
                    cases h1; cases h2; cases h3
                    ipm enter as [pers hCtx, [pers hMode, [pers hDec, [hStepRel, [hFree, hWp]]]]]
                    ipm have [pure hSpEq, hSR] consuming hStepRel by hL1Sp
                    have hSpAl : (s.sp &&& 0xf#64) == 0#64 :=
                      cps_spAlign16_of_offset hSpAlEntry (of_decide_eq_true hOffAl) hSpEq
                    have hSound := checkArm64PrologueStpSpill_sound .erased ctx cfg cc
                      (fun out _ => onExit out) pc insn st st' eaOff fs env [] s hStp hSpAl
                    rw [cps_removeSlot?_sound fs.entrySp hR1, cps_removeSlot?_sound fs.entrySp hR2]
                    have hW1 : ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ⊢
                        wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 := by
                      ipm enter as hU; ipm goal left; ipm goal exact hU
                    have hW2 : ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ⊢
                        wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8 := by
                      ipm enter as hU; ipm goal left; ipm goal exact hU
                    have hRun : (ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
                          st.locMap st.savedMap st.retState env [] s ∗
                        ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                        ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8) ⊢
                        arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
                          (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                            L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                              st'.locMap st'.savedMap st'.retState env tr' s') := by
                      refine Entails.trans ?_ hSound
                      dsimp only [l1Ctx]
                      rw [arm64L0Machine_ditCtx_erased]
                      ipm enter as [pers hC, [pers hM, [pers hD, [hS, [hU1, hU2]]]]]
                      ipm have hW1' consuming hU1 by hW1
                      ipm have hW2' consuming hU2 by hW2
                      ipm frame!
                    ipm have [hU1, [hU2, hFree']] from hyp hFree
                    ipm have hNext consuming [hCtx, hMode, hDec, hSR, hU1, hU2] by hRun
                    ipm have hBind consuming hNext by cps_wpAtEffAt_bind_wand finalPost
                    ipm goal apply hyp hBind
                    ipm intro ⟨s', tr', hStep'⟩
                    have hStepNil : L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                        st'.locMap st'.savedMap st'.retState env tr' s' =
                        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
                          st'.locMap st'.savedMap st'.retState env [] s' := by
                      exact cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState _ tr' [] s'
                    rw [hStepNil]
                    ipm goal apply by hCont s' env
                    ipm frame!
          · simp at hNR
      | none =>
      rw [hStp] at hNR; dsimp only at hNR
      -- 1b. Prologue STR spill
      cases hStr : checkArm64PrologueStrSpill cc insn st with
      | some p =>
          rcases p with ⟨eaOff, st1⟩
          rw [hStr] at hNR; dsimp only at hNR
          split at hNR
          · rename_i hOffAl
            cases hR1 : removeSlot? eaOff freeSlots with
            | none => rw [hR1] at hNR; simp at hNR
            | some fs1 =>
                rw [hR1] at hNR; simp only [Option.some.injEq, Prod.mk.injEq] at hNR
                obtain ⟨h1, h2, h3⟩ := hNR
                cases h1; cases h2; cases h3
                ipm enter as [pers hCtx, [pers hMode, [pers hDec, [hStepRel, [hFree, hWp]]]]]
                ipm have [pure hSpEq, hSR] consuming hStepRel by hL1Sp
                have hSpAl : (s.sp &&& 0xf#64) == 0#64 :=
                  cps_spAlign16_of_offset hSpAlEntry (of_decide_eq_true hOffAl) hSpEq
                have hSound := checkArm64PrologueStrSpill_sound .erased ctx cfg cc
                  (fun out _ => onExit out) pc insn st st' eaOff fs env [] s hStr hSpAl
                rw [cps_removeSlot?_sound fs.entrySp hR1]
                have hW1 : ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ⊢
                    wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 := by
                  ipm enter as hU; ipm goal left; ipm goal exact hU
                have hRun : (ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                    L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
                      st.locMap st.savedMap st.retState env [] s ∗
                    ptsToUninit (fs.entrySp + intToBv64 eaOff) 8) ⊢
                    arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
                      (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                          st'.locMap st'.savedMap st'.retState env tr' s') := by
                  refine Entails.trans ?_ hSound
                  dsimp only [l1Ctx]
                  rw [arm64L0Machine_ditCtx_erased]
                  ipm enter as [pers hC, [pers hM, [pers hD, [hS, hU1]]]]
                  ipm have hW1' consuming hU1 by hW1
                  ipm frame!
                ipm have [hU1, hFree'] from hyp hFree
                ipm have hNext consuming [hCtx, hMode, hDec, hSR, hU1] by hRun
                ipm have hBind consuming hNext by cps_wpAtEffAt_bind_wand finalPost
                ipm goal apply hyp hBind
                ipm intro ⟨s', tr', hStep'⟩
                have hStepNil : L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                    st'.locMap st'.savedMap st'.retState env tr' s' =
                    L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
                      st'.locMap st'.savedMap st'.retState env [] s' := by
                  exact cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState _ tr' [] s'
                rw [hStepNil]
                ipm goal apply by hCont s' env
                ipm frame!
          · simp at hNR
      | none =>
      rw [hStr] at hNR; dsimp only at hNR
      -- 2. Epilogue LDP reload
      cases hLdp : checkArm64EpilogueLdpReload cc insn st with
      | some p =>
          rcases p with ⟨eaOff, st1⟩
          rw [hLdp] at hNR; dsimp only at hNR
          split at hNR
          · rename_i hOffAl
            simp only [Option.some.injEq, Prod.mk.injEq] at hNR
            obtain ⟨h1, h2, h3⟩ := hNR
            cases h1; cases h2; cases h3
            ipm enter as [pers hCtx, [pers hMode, [pers hDec, [hStepRel, [hFree, hWp]]]]]
            ipm have [pure hSpEq, hSR] consuming hStepRel by hL1Sp
            have hSpAl : (s.sp &&& 0xf#64) == 0#64 :=
              cps_spAlign16_of_offset hSpAlEntry (of_decide_eq_true hOffAl) hSpEq
            have hSound := checkArm64EpilogueLdpReload_sound .erased ctx cfg cc
              (fun out _ => onExit out) pc insn st st' eaOff fs env [] s hLdp hSpAl hSavedTy
            have hRun : (ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
                  st.locMap st.savedMap st.retState env [] s) ⊢
                arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
                  (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                    ∃ₛ bs1 bs2 : List (BitVec 8),
                      ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
                      L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                        st'.locMap st'.savedMap st'.retState env tr' s' ∗
                      ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                      ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) := by
              refine Entails.trans ?_ hSound
              dsimp only [l1Ctx]
              rw [arm64L0Machine_ditCtx_erased]
              ipm enter as [pers hC, [pers hM, [pers hD, hS]]]
              ipm frame!
            ipm have hNext consuming [hCtx, hMode, hDec, hSR] by hRun
            ipm have hBind consuming hNext by cps_wpAtEffAt_bind_bupd_wand finalPost
            ipm goal apply hyp hBind
            ipm intro ⟨s', tr', bs1, bs2, [pure hLens, [hStep', [hP1, hP2]]]⟩
            ipm update hU1 consuming hP1 by cps_ptsTo_to_uninit_len hLens.1
            ipm update hU2 consuming hP2 by cps_ptsTo_to_uninit_len hLens.2
            have hStepNil : L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                st'.locMap st'.savedMap st'.retState env tr' s' =
                L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
                  st'.locMap st'.savedMap st'.retState env [] s' := by
              exact cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState _ tr' [] s'
            rw [hStepNil]
            ipm goal apply by bupd_intro
            ipm goal apply by hCont s' env
            dsimp only [freeSlotsRes]
            ipm frame!
          · simp at hNR
      | none =>
      rw [hLdp] at hNR; dsimp only at hNR
      -- 2b. Epilogue LDR reload
      cases hLdr : checkArm64EpilogueLdrReload cc insn st with
      | some p =>
          rcases p with ⟨eaOff, st1⟩
          rw [hLdr] at hNR; dsimp only at hNR
          split at hNR
          · rename_i hOffAl
            simp only [Option.some.injEq, Prod.mk.injEq] at hNR
            obtain ⟨h1, h2, h3⟩ := hNR
            cases h1; cases h2; cases h3
            ipm enter as [pers hCtx, [pers hMode, [pers hDec, [hStepRel, [hFree, hWp]]]]]
            ipm have [pure hSpEq, hSR] consuming hStepRel by hL1Sp
            have hSpAl : (s.sp &&& 0xf#64) == 0#64 :=
              cps_spAlign16_of_offset hSpAlEntry (of_decide_eq_true hOffAl) hSpEq
            have hSound := checkArm64EpilogueLdrReload_sound .erased ctx cfg cc
              (fun out _ => onExit out) pc insn st st' eaOff fs env [] s hLdr hSpAl hSavedTy
            have hRun : (ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
                  st.locMap st.savedMap st.retState env [] s) ⊢
                arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
                  (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                    ∃ₛ bs : List (BitVec 8),
                      ⌜bs.length = 8⌝ ∗
                      L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                        st'.locMap st'.savedMap st'.retState env tr' s' ∗
                      ptsTo (fs.entrySp + intToBv64 eaOff) .full bs) := by
              refine Entails.trans ?_ hSound
              dsimp only [l1Ctx]
              rw [arm64L0Machine_ditCtx_erased]
              ipm enter as [pers hC, [pers hM, [pers hD, hS]]]
              ipm frame!
            ipm have hNext consuming [hCtx, hMode, hDec, hSR] by hRun
            ipm have hBind consuming hNext by cps_wpAtEffAt_bind_bupd_wand finalPost
            ipm goal apply hyp hBind
            ipm intro ⟨s', tr', bs, [pure hLen, [hStep', hP1]]⟩
            ipm update hU1 consuming hP1 by cps_ptsTo_to_uninit_len hLen
            have hStepNil : L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                st'.locMap st'.savedMap st'.retState env tr' s' =
                L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
                  st'.locMap st'.savedMap st'.retState env [] s' := by
              exact cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState _ tr' [] s'
            rw [hStepNil]
            ipm goal apply by bupd_intro
            ipm goal apply by hCont s' env
            dsimp only [freeSlotsRes]
            ipm frame!
          · simp at hNR
      | none =>
      rw [hLdr] at hNR; dsimp only at hNR
      -- 2c. Non-exiting `SVC #0` (`Op.syscall`)
      cases hSvc : checkArm64AtomSvc cc insn st remOps with
      | some p =>
          rcases p with ⟨st1, ops2'⟩
          rw [hSvc] at hNR; simp only [Option.some.injEq, Prod.mk.injEq] at hNR
          obtain ⟨h1, h2, h3⟩ := hNR
          cases h1; cases h2; cases h3
          refine Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) ?_)
          exact checkArm64AtomSvc_step (cc := cc) (pc := pc) (insn := insn)
            (st := st) (st' := st') (remOps := remOps) (opsRest := ops2)
            (onExit := onExit) (envCtx := envCtx) (cfg := cfg) (fs := fs)
            (env := env) (tr := []) (s := s) (F := freeSlotsRes fs.entrySp freeSlots)
            (k := k) (cont := finalPost) hSvc (fun s' env' tr' => by
              rw [cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset st'.spOffset)
                st'.locMap st'.savedMap st'.retState env' tr' [] s']
              exact hCont s' env')
      | none =>
      rw [hSvc] at hNR; dsimp only at hNR
      -- 3. Standard PC-irrelevant `checkArm64Insn`, extended `checkArm64MemExtInsn`, or `checkArm64StxrInsn`
      split at hNR
      · rename_i hIrrel
        cases hStd : findArm64InsnSplit .erased cc 0#64 insn st remOps with
        | some p =>
            rcases p with ⟨st1, ops1, ops2'⟩
            rw [hStd] at hNR; simp only [Option.some.injEq, Prod.mk.injEq] at hNR
            obtain ⟨h1, h2, h3⟩ := hNR
            cases h1; cases h2; cases h3
            rw [cps_findArm64InsnSplit_pcIrrel cc 0#64 pc insn st remOps hIrrel] at hStd
            obtain ⟨hChk, hApp⟩ := findArm64InsnSplit_sound .erased cc pc insn st st' remOps ops1 ops2 hStd
            exact hOfInsnSim ops1 hApp rfl (checkArm64Insn_sound .erased ctx cc pc insn st st' ops1 hChk)
        | none =>
            rw [hStd] at hNR; dsimp only at hNR
            cases hExt : findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
            | none =>
                rw [hExt] at hNR; dsimp only at hNR
                cases hStxr : findArm64StxrInsnSplit cc insn st remOps with
                | none =>
                    rw [hStxr] at hNR; dsimp only at hNR
                    cases hMovk : checkArm64AtomMovkUndef cc insn st remOps with
                    | none => rw [hMovk] at hNR; simp at hNR
                    | some p =>
                        rcases p with ⟨stM, opsM⟩
                        rw [hMovk] at hNR; simp only [Option.some.injEq, Prod.mk.injEq] at hNR
                        obtain ⟨h1, h2, h3⟩ := hNR
                        cases h1; cases h2; cases h3
                        cases insn with
                        | moveWide w op rd imm16 hw =>
                            cases op with
                            | MOVK =>
                                simp only [checkArm64AtomMovkUndef] at hMovk
                                cases hLoc : Arm64Loc.ofReg? rd with
                                | none => rw [hLoc] at hMovk; simp at hMovk
                                | some l =>
                                    rw [hLoc] at hMovk; dsimp only at hMovk
                                    cases remOps with
                                    | nil => simp [checkArm64AtomUndefLocs] at hMovk
                                    | cons op0 opsU =>
                                        cases op0 with
                                        | undef ty =>
                                            cases hUndef : checkArm64AtomUndefLocs cc [l] st (.undef ty :: opsU) with
                                            | none => rw [hUndef] at hMovk; simp at hMovk
                                            | some uRes =>
                                                rcases uRes with ⟨st1, opsU'⟩
                                                rw [hUndef] at hMovk; dsimp only at hMovk
                                                simp only [checkArm64AtomUndefLocs] at hUndef
                                                split at hUndef
                                                · rename_i hCond
                                                  simp only [Bool.and_eq_true] at hCond
                                                  simp only [Option.some.injEq, Prod.mk.injEq] at hUndef
                                                  obtain ⟨rfl, rfl⟩ := hUndef
                                                  have hTy : arm64L0Machine.locTy l = ty := by
                                                    have hEq := hCond.1
                                                    change l.ty = ty
                                                    cases hLTy : l.ty <;> cases ty <;> simp [arm64TyEq, hLTy] at hEq ⊢
                                                    rename_i w1 w2
                                                    cases w1 <;> cases w2 <;> simp at hEq ⊢
                                                  let st1 : Arm64StepState :=
                                                    { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) l 0 }
                                                  cases hMSplit : findArm64InsnSplit .erased cc 0#64 (.moveWide w .MOVK rd imm16 hw) st1 opsU with
                                                  | none => rw [hMSplit] at hMovk; simp at hMovk
                                                  | some mRes =>
                                                      rcases mRes with ⟨st2, ops1, ops2'⟩
                                                      rw [hMSplit] at hMovk; simp only [Option.some.injEq, Prod.mk.injEq] at hMovk
                                                      obtain ⟨rfl, rfl⟩ := hMovk
                                                      rw [cps_findArm64InsnSplit_pcIrrel cc 0#64 pc (.moveWide w .MOVK rd imm16 hw) st1 opsU hIrrel] at hMSplit
                                                      obtain ⟨hChk, hApp⟩ := findArm64InsnSplit_sound .erased cc pc
                                                        (.moveWide w .MOVK rd imm16 hw) st1 st2 opsU ops1 ops2' hMSplit
                                                      have hSim := checkArm64Insn_sound .erased ctx cc pc
                                                        (.moveWide w .MOVK rd imm16 hw) st1 st2 ops1 hChk
                                                      let F : SepProp := arm64ModeCtx .erased ∗ arm64DecodedAt pc (.moveWide w .MOVK rd imm16 hw) ∗
                                                        freeSlotsRes fs.entrySp freeSlots
                                                      have hStepU :
                                                          (l1Ctx arm64L0Machine .erased ctx ∗
                                                            L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
                                                              st.locMap st.savedMap st.retState env [] s ∗
                                                            wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) (.undef ty :: opsU) env k) ⊢
                                                          (F -∗ WpAtEff (fun out _ => onExit out) pc finalPost) := by
                                                        refine sim_readUntracked arm64L0Machine .erased ctx envCtx cfg cc
                                                          (fs.withSpOffset st.spOffset) (fun out _ => onExit out)
                                                          st.locMap st.savedMap st.retState env [] s l ty hTy opsU k
                                                          (F -∗ WpAtEff (fun out _ => onExit out) pc finalPost) ?_
                                                        refine sepImp_intro ?_
                                                        let envU := arm64L0Machine.readLoc s l :: env
                                                        have hRun := hSim envCtx cfg fs (fun out _ => onExit out) envU [] s
                                                          (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2' env' k)
                                                        have hWpEq : wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) opsU envU k =
                                                            wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops1 envU
                                                              (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2' env' k) := by
                                                          rw [← hApp]
                                                          exact wpOps_append arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops1 ops2' envU k
                                                        have hL1Ctx : (l1Ctx arm64L0Machine .erased ctx ∗
                                                            arm64ModeCtx .erased ∗ arm64DecodedAt pc (.moveWide w .MOVK rd imm16 hw) ∗
                                                            L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st1.spOffset)
                                                              st1.locMap st1.savedMap st1.retState envU [] s ∗
                                                            wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) opsU envU k) ⊢
                                                            arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
                                                              (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                                                L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st2.spOffset }
                                                                  st2.locMap st2.savedMap st2.retState env' tr' s' ∗
                                                                wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2' env' k) := by
                                                          rw [hWpEq]
                                                          exact hRun
                                                        dsimp only [F, st1]
                                                        ipm enter as [[hL1C, [hSR, hWp]], [pers hMode, [pers hDec, hFree]]]
                                                        ipm have hNext consuming [hL1C, hMode, hDec, hSR, hWp] by hL1Ctx
                                                        ipm have hBind consuming hNext by cps_wpAtEffAt_bind_wand finalPost
                                                        ipm goal apply hyp hBind
                                                        ipm intro ⟨s', env', tr', [hStep', hWp2]⟩
                                                        have hStepNil : L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st2.spOffset }
                                                            st2.locMap st2.savedMap st2.retState env' tr' s' =
                                                            L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st2.spOffset)
                                                              st2.locMap st2.savedMap st2.retState env' [] s' :=
                                                          cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset st2.spOffset) st2.locMap st2.savedMap st2.retState _ tr' [] s'
                                                        rw [hStepNil]
                                                        ipm goal apply by hCont s' env'
                                                        ipm frame!
                                                      refine Entails.trans
                                                        (Q := (l1Ctx arm64L0Machine .erased ctx ∗
                                                          L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
                                                            st.locMap st.savedMap st.retState env [] s ∗
                                                          wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) (.undef ty :: opsU) env k) ∗ F)
                                                        ?_ (Entails.trans (sepConj_mono_left F hStepU) (sepImp_mp _ _))
                                                      dsimp only [F, l1Ctx]
                                                      rw [arm64L0Machine_ditCtx_erased]
                                                      ipm enter as [pers hC, [pers hM, [pers hD, [hS, [hFr, hW]]]]]
                                                      ipm frame!
                                                · simp at hUndef
                                        | _ => simp [checkArm64AtomUndefLocs] at hMovk
                            | MOVZ | MOVN => simp [checkArm64AtomMovkUndef] at hMovk
                        | _ => simp [checkArm64AtomMovkUndef] at hMovk
                | some p =>
                    rcases p with ⟨st1, ops1, ops2'⟩
                    rw [hStxr] at hNR; simp only [Option.some.injEq, Prod.mk.injEq] at hNR
                    obtain ⟨h1, h2, h3⟩ := hNR
                    cases h1; cases h2; cases h3
                    obtain ⟨hChk, hApp⟩ := cps_findArm64StxrInsnSplit_sound cc insn st st' remOps ops1 ops2 hStxr
                    exact hOfInsnSim ops1 hApp rfl (checkArm64StxrInsn_eff_sound .erased ctx cc pc insn st st' ops1 hChk)
            | some p =>
                rcases p with ⟨st1, ops1, ops2'⟩
                rw [hExt] at hNR; simp only [Option.some.injEq, Prod.mk.injEq] at hNR
                obtain ⟨h1, h2, h3⟩ := hNR
                cases h1; cases h2; cases h3
                obtain ⟨hChk, hApp⟩ := cps_findArm64MemExtInsnSplit_sound cc localBaseOff? insn st st' remOps ops1 ops2 hExt
                subst hApp
                have hRun := checkArm64MemExtInsn_sound .erased ctx cc localBaseOff? pc insn st st' ops1 hChk
                  envCtx cfg fs (fun out _ => onExit out) env [] s
                  (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k)
                  (fun baseOff hb => ⟨hBase baseOff hb, hSpAlEntry⟩)
                have hAppWp : wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) (ops1 ++ ops2) env k =
                    wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops1 env
                      (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k) :=
                  wpOps_append arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops1 ops2 env k
                rw [hAppWp]
                ipm enter as [pers hCtx, [pers hMode, [pers hDec, [hStepRel, [hFree, hWp]]]]]
                have hL1Ctx : (ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                    L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
                      st.locMap st.savedMap st.retState env [] s ∗
                    wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops1 env
                      (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k)) ⊢
                    arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
                      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
                        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k) := by
                  refine Entails.trans ?_ hRun
                  dsimp only [l1Ctx]
                  rw [arm64L0Machine_ditCtx_erased]
                  ipm enter as [pers hC, [pers hM, [pers hD, [hS, hW]]]]
                  ipm frame!
                ipm have hNext consuming [hCtx, hMode, hDec, hStepRel, hWp] by hL1Ctx
                ipm have hBind consuming hNext by cps_wpAtEffAt_bind_wand finalPost
                ipm goal apply hyp hBind
                ipm intro ⟨s', env', tr', [hStep', hWp2]⟩
                have hStepNil : L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
                    st'.locMap st'.savedMap st'.retState env' tr' s' =
                    L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
                      st'.locMap st'.savedMap st'.retState env' [] s' := by
                  exact cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState _ tr' [] s'
                rw [hStepNil]
                ipm goal apply by hCont s' env'
                ipm frame!
      · simp at hNR

private theorem cps_entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q :=
  h ▸ Entails.refl P

private theorem cps_cast_entails {α : Type} (f : α → SepProp) {a b : α} (h : a = b) :
    f a ⊢ f b :=
  h ▸ Entails.refl _

private theorem cps_l1StepRel_eq (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) (lm : LocMap Arm64Loc) (pm : PreservedMap Arm64Loc)
    (retState : SavedLocState) (env : List Val) (s : _root_.Arm64.State) :
    L1StepRel arm64L0Machine .erased cfg cc fs lm pm retState env [] s =
    (⌜@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s ∧
       s.sp = fs.currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
     (regsOwn (MachineRegs.ofState s) ∗ tpidrOwn .discarded s.tpidrEl0) ∗
     emp ∗
     PreservedMap.interp arm64L0Machine fs pm s ∗
     retAddrRes arm64L0Machine cc fs retState s) :=
  rfl

private theorem cps_checkAdrpAdd_step {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : CpsAtomHints} {off : Nat}
    {st st' : Arm64StepState} {remOps ops2 : List Op}
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hAlign : Nat.max atom.align 4 % 4 = 0)
    (hChk : checkCpsAdrpAdd atom cc hints off st remOps = some (st', ops2))
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (env : List Val) (s : _root_.Arm64.State)
    (k : List Val → SepProp) (finalPost : BitVec 64 → SepProp)
    (hAdrp : ∀ d ∈ hints.adrpSyms,
      envCtx.symAddr d.sym + BitVec.ofInt 64 d.addend = pl.resolveTarget d.target d.addend)
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
         st'.locMap st'.savedMap st'.retState env' [] s' ∗
       wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8)) finalPost) :
    (effErased ∗ ctx ∗
     L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
       st.locMap st.savedMap st.retState env [] s ∗
     wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) finalPost := by
  unfold checkCpsAdrpAdd at hChk
  split at hChk
  · rename_i rdBits r1 sym addend restOps hPair
    cases hFind : hints.adrpSyms.find? (fun d =>
        (d.off == off) && (d.sym == sym) &&
        (d.target == r1.target) && (d.addend == r1.addend) && (d.addend == addend)) with
    | none => rw [hFind] at hChk; simp at hChk
    | some d =>
        rw [hFind] at hChk; dsimp only at hChk
        have hDMem : d ∈ hints.adrpSyms := List.mem_of_find?_eq_some hFind
        have hDPred := List.find?_some hFind
        simp only [Bool.and_eq_true, beq_iff_eq] at hDPred
        obtain ⟨⟨⟨⟨_, hSymEq⟩, hTgtEq⟩, hAdd1⟩, hAdd2⟩ := hDPred
        cases hUpd : checkGprWriteUpdate cc st (Reg.fromZRBits (rdBits.setWidth 5))
            (LocMap.shift st.locMap 1) 0 with
        | none => rw [hUpd] at hChk; simp at hChk
        | some lm' =>
            rw [hUpd] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
            obtain ⟨hStEq, hOpsEq⟩ := hChk
            cases hStEq; cases hOpsEq
            let tgtVal : BitVec 64 := pl.resolveTarget r1.target r1.addend
            have hSymVal : envCtx.symAddr sym + BitVec.ofInt 64 addend = tgtVal := by
              rw [← hSymEq, ← hAdd2, hAdrp d hDMem, hTgtEq, hAdd1]
            let env' : List Val := .int .w64 tgtVal :: env
            have hWpEq : wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                (.pure (.symAddr sym addend) [] :: ops2) env k =
                wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                  ops2 env' k := by
              simp only [wpOps, wpOp, 
                evalCorePureOp, arm64V4Arch, hSymVal, env']
            rw [hWpEq]
            ipm enter as [pers hEff, [pers hCtx, [hStep, hWp]]]
            ipm have [pure hPure, [[hRegs, pers hTp], [_, [hPm, hRet]]]] consuming hStep by
              cps_entails_of_eq (cps_l1StepRel_eq cfg cc (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env s)
            obtain ⟨hMatch, hSp, hTls⟩ := hPure
            let rd := Reg.fromZRBits (rdBits.setWidth 5)
            let rb' := (MachineRegs.ofState s).writeReg64 rd tgtVal
            let s' := arm64ApplyRegs rb' s
            have hShift : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc
                arm64LocDecEq Arm64Loc.readLoc (LocMap.shift st.locMap 1) env' s := by
              intro l v hLu
              rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hLu
              cases h0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
              | none => simp [h0] at hLu
              | some v0 =>
                  simp only [h0, Option.map_some, Option.some.injEq] at hLu
                  subst hLu
                  exact hMatch l v0 h0
            obtain ⟨hMatch', hSp', hTls', hPm', hRet'⟩ :=
              cps_checkGprWriteUpdate_sound cc (fs.withSpOffset st.spOffset) st .W64 rd
                (LocMap.shift st.locMap 1) lm' 0 env' s tgtVal hUpd hShift rfl
            dsimp only [MachineRegs.writeReg] at hMatch' hSp' hTls' hPm' hRet'
            have hPc8 : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 8#64 =
                pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8) := by
              rw [BitVec.add_assoc, BitVec.ofNat_add]
            have hStepReaches : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
                (ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                  (tpidrOwn .discarded s.tpidrEl0 ∗
                   PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                   retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                   wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env' k))
                finalPost := by
              refine step_atom_adrpAdd hCode hPair hAlign ?_
              rw [hPc8]
              refine cps_wpAtEff_to_reaches ?_
              ipm enter as [pers hE, [pers _hC, [hRegs', [pers hTp', [hPm0, [hRet0, hW0]]]]]]
              ipm goal apply by hCont s' env'
              ipm goal split right [hW0]
              · rw [cps_l1StepRel_eq]
                ipm goal split
                · ipm goal pure
                  refine ⟨hMatch', ?_, ?_⟩
                  · dsimp only [s', rb']; rw [hSp']; exact hSp
                  · dsimp only [s', rb']; rw [hTls']; exact hTls
                · have hOfS' : MachineRegs.ofState s' = rb' := MachineRegs.ofState_applyToState rb' s
                  have hTpS' : s'.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb' s
                  rw [hPm', hRet', hOfS', hTpS']
                  ipm frame!
              · ipm goal exact hW0
            ipm goal apply by cps_reaches_to_wpAtEff hStepReaches
            ipm frame!
  · simp at hChk

private theorem cps_checkCall26_step {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : CpsAtomHints} {off : Nat}
    {st st' : Arm64StepState} {op : Op} {ops2 : List Op}
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAlign : Nat.max atom.align 4 % 4 = 0)
    (hFrameAl : hints.frameSize % 16 = 0)
    (hChk : checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints off st op = some st')
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) (cap : Nat)
    (hCompat : CpsFsCompat rb0 ab fs)
    (hSpAlEntry : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + hints.maxCalleeStack ≤ cap)
    (hNoWeak : ∀ desc ∈ hints.callees, pl.isUndefWeakTarget desc.target = false)
    (hCallees : ∀ desc ∈ hints.callees, ∀ calleeCc sig spec,
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      arm64V4Arch.hasCall envCtx desc.sym desc.ccId spec →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (V4CallSpec.toCallSpec sig spec))
    (env : List Val) (s : _root_.Arm64.State)
    (k : List Val → SepProp) (finalPost : BitVec 64 → SepProp)
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State) (env' : List Val),
      CpsFsCompat rb0 ab fs' →
      (L1StepRel arm64L0Machine .erased cfg cc (fs'.withSpOffset st'.spOffset)
         st'.locMap st'.savedMap st'.retState env' [] s' ∗
       StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
       wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) ops2 env' k) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)) finalPost) :
    (effErased ∗ ctx ∗
     L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
       st.locMap st.savedMap st.retState env [] s ∗
     StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
     wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) (op :: ops2) env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) finalPost := by
  unfold checkArm64AtomCall26 at hChk
  dsimp only [CpsAtomHints.toArm64Hints] at hChk
  split at hChk
  · rename_i sym ccId argVars
    cases hRel : relocSiteAt atom.relocs off with
    | none => rw [hRel] at hChk; simp at hChk
    | some r =>
        rw [hRel] at hChk; dsimp only at hChk
        cases hFind : hints.callees.find? (fun c =>
            (c.sym == sym) && (c.ccId == ccId) &&
            (c.target == r.target) && (c.addend == r.addend)) with
        | none => rw [hFind] at hChk; simp at hChk
        | some desc =>
            rw [hFind] at hChk; dsimp only at hChk
            have hDescMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
            have hDescPred := List.find?_some hFind
            simp only [Bool.and_eq_true, beq_iff_eq] at hDescPred
            obtain ⟨⟨⟨hSymEq, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩ := hDescPred
            cases hCc : ccTable.lookup ccId with
            | none => rw [hCc] at hChk; simp at hChk
            | some calleeCc =>
                rw [hCc] at hChk; dsimp only at hChk
                split at hChk
                ·
                    rename_i hCond
                    simp only [Option.some.injEq] at hChk; subst hChk
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                      Bool.not_eq_true', Option.isSome_iff_exists] at hCond
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hw0⟩, _hCallerRet⟩, _hAlign16⟩, hSpOff0⟩,
                      hStackNeed0⟩, ⟨sig, hSig⟩⟩, hNoX30⟩, hArgsVars⟩, hRetDisj⟩, hSavOk⟩, hV8⟩ := hCond
                    have hSpOff : st.spOffset = -(hints.frameSize : Int) := of_decide_eq_true hSpOff0
                    have hStackNeed : desc.stackNeed ≤ hints.maxCalleeStack := of_decide_eq_true hStackNeed0
                    have hRMem : r ∈ atom.relocs := List.mem_of_find?_eq_some hRel
                    have hNoWeakR : pl.isUndefWeakTarget r.target = false := by
                      rw [← hTgtEq]; exact hNoWeak desc hDescMem
                    -- Unpack `wpOps` for `.call`
                    dsimp only [wpOps, wpOp]
                    ipm enter as [pers hEff, [pers hCtx, [hStep, [hStk, ⟨spec, [pure hHasCall, [hPre, hKCont]]⟩]]]]
                    have hFnSpec : ctx ⊢ FnSpecAt onExit (pl.resolveTarget r.target r.addend)
                        (V4CallSpec.toCallSpec sig spec) := by
                      rw [← hTgtEq, ← hAddEq]
                      exact hCallees desc hDescMem calleeCc sig spec
                        (by rw [hCcIdEq]; exact hCc) hSig
                        (by rw [hSymEq, hCcIdEq]; exact hHasCall)
                    have hFnSpecTgt : ctx ⊢ FnSpecAt onExit
                        (pl.callTargetAddend atom.id off r.target r.addend)
                        (V4CallSpec.toCallSpec sig spec) := by
                      rw [← hOffEq]
                      refine Entails.trans ?_ (atomVeneersLoaded_callTargetAddend hRMem (Or.inl hKind))
                      ipm enter as pers hC
                      ipm have pers hV by hVen
                      ipm have pers hF by hFnSpec
                      ipm frame!
                    have hSigFlavor : sig.flavor = desc.flavor := by
                      unfold callConvToCallSig? at hSig
                      cases hA : calleeCc.argLocs.mapM arm64LocToRegLoc? with
                      | none => rw [hA] at hSig; cases hSig
                      | some al =>
                          cases hR : calleeCc.retLocs.mapM arm64LocToRegLoc? with
                          | none => rw [hA, hR] at hSig; cases hSig
                          | some rl =>
                              rw [hA, hR] at hSig; cases hSig; rfl
                    have hAbiOk : AbiCallOk onExit (pl.callTargetAddend atom.id off r.target r.addend)
                        ctx (V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec) desc.flavor := by
                      rw [← V4CallSpec.toCallSpec_toAbiSpec_eq hSig spec, ← hSigFlavor]
                      exact abiCallOk_of_fnSpecAt hFnSpecTgt
                    ipm have [pure hPure, [[hRegs, pers hTp], [_, [hPm, hRet]]]] consuming hStep by
                      cps_entails_of_eq (cps_l1StepRel_eq cfg cc (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env s)
                    obtain ⟨hMatch, hSp, hTls⟩ := hPure
                    ipm have [pure hV8Eq, hPm] consuming hPm by
                      cps_v8To15_of_preservedMap rb0 ab (fs.withSpOffset st.spOffset) s
                        ⟨hCompat.1, hCompat.2.1, hCompat.2.2.1, hCompat.2.2.2.1,
                         hCompat.2.2.2.2.1, hCompat.2.2.2.2.2.1, hCompat.2.2.2.2.2.2⟩ hV8
                    have hSpEq : s.sp = rb0.sp - BitVec.ofNat 64 hints.frameSize := by
                      have hS : s.sp = rb0.sp + intToBv64 (-(hints.frameSize : Int)) := by
                        simpa [FrameState.withSpOffset, FrameState.currentSp, hCompat.1, hSpOff] using hSp
                      rw [hS]
                      unfold intToBv64
                      rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
                    have hSpAlCall : (MachineRegs.ofState s).sp.toNat % 16 = 0 := by
                      have hS : (MachineRegs.ofState s).sp = rb0.sp + intToBv64 (-(hints.frameSize : Int)) := by
                        simpa [MachineRegs.ofState, FrameState.withSpOffset, FrameState.currentSp,
                          hCompat.1, hSpOff] using hSp
                      have hNegAl : (-(hints.frameSize : Int)) % 16 = 0 := by omega
                      have hMask := cps_spAlign16_of_offset hSpAlEntry hNegAl hS
                      rw [beq_iff_eq] at hMask
                      have hToNat := congrArg BitVec.toNat hMask
                      rw [BitVec.toNat_and] at hToNat
                      have h15 : (0xf#64 : BitVec 64).toNat = 15 := rfl
                      rw [h15, Nat.and_two_pow_sub_one_eq_mod _ 4] at hToNat
                      simpa using hToNat
                    have hArgsEq : envGetList env argVars =
                        readCallConvArgs calleeCc
                          { MachineRegs.ofState s with
                            x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 } := by
                      rw [cps_checkLocsVars_sound hMatch hArgsVars]
                      unfold readCallConvArgs
                      have hMap : calleeCc.argLocs.map (Arm64Loc.readLoc s) =
                          calleeCc.argLocs.map (Arm64Loc.readMachineRegs (MachineRegs.ofState s)) := by
                        congr 1; funext l; exact (Arm64Loc.readMachineRegs_ofState s l).symm
                      rw [hMap]
                      symm
                      clear hMap
                      generalize calleeCc.argLocs = ls at hNoX30 ⊢
                      induction ls with
                      | nil => rfl
                      | cons l ls ih =>
                          rw [List.any_cons, Bool.or_eq_false_iff] at hNoX30
                          simp only [List.map, List.cons.injEq]
                          refine ⟨?_, ih hNoX30.2⟩
                          have hNe30 : l ≠ Arm64Loc.x30 := fun hE => by
                            have hT : arm64LocEq l Arm64Loc.x30 = true := (cps_arm64LocEq_iff _ _).mpr hE
                            rw [hNoX30.1] at hT; cases hT
                          cases l with
                          | x n =>
                              rcases n with ⟨v, hv⟩
                              have hv30 : v ≠ 30 := fun hV => hNe30 (by subst hV; rfl)
                              simp only [Arm64Loc.readMachineRegs, MachineRegs.readGpr]
                              have hCase : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨
                                v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨
                                v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 ∨ v = 22 ∨
                                v = 23 ∨ v = 24 ∨ v = 25 ∨ v = 26 ∨ v = 27 ∨ v = 28 ∨ v = 29 := by omega
                              rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                          | v _ | sp | flagN | flagZ | flagC | flagV => rfl
                    have hRetSpilled : ∀ s2 : _root_.Arm64.State,
                        retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s2 =
                        retAddrRes arm64L0Machine cc ((cpsFsUpdateV8To15 fs (MachineRegs.ofState s2)).withSpOffset st.spOffset)
                          st.retState s2 ∧
                        retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s2 =
                        retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s := by
                      intro s2
                      unfold retAddrRes
                      split
                      · exact ⟨rfl, rfl⟩
                      · rename_i hNotCaller
                        have hCcF : cc.callerReturnSlot = false := Bool.eq_false_iff.mpr hNotCaller
                        cases hRs : st.retState with
                        | spilled _ _ => exact ⟨rfl, rfl⟩
                        | inReg =>
                            rw [hRs] at hRetDisj
                            simp [retAddrDisjoint, hCcF] at hRetDisj
                    have hStepReaches : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
                        (ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                         StackBelow (MachineRegs.ofState s).sp (cap - hints.frameSize) ∗
                         (V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec).pre
                           { MachineRegs.ofState s with
                             x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 } ∗
                         (tpidrOwn .discarded s.tpidrEl0 ∗
                          PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                          retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                          (∀ₛ rets, spec.post (envGetList env argVars) rets -∗
                            wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
                              ops2 (rets.reverse ++ env) k)))
                        finalPost := by
                      refine step_atom_call26_addend hCode hRel hKind hNoWeakR hw0 hAlign
                        hSpAlCall (by dsimp [V4CallSpec.toAbiSpec]; omega) hAbiOk fun rb' hPres => ?_
                      have hPc4 : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 =
                          pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
                        rw [BitVec.add_assoc, BitVec.ofNat_add]
                      rw [hPc4]
                      refine cps_wpAtEff_to_reaches ?_
                      ipm enter as [pers _hE, [pers _hC, [hRegs', [hStk', [hPost, [pers hTp', [hPm0, [hRet0, hWand]]]]]]]]
                      let fs' := cpsFsUpdateV8To15 fs rb'
                      let s' := arm64ApplyRegs rb' s
                      let rets := readCallConvRets calleeCc rb'
                      have hCompat' : CpsFsCompat rb0 ab fs' :=
                        cpsFsCompat_updateV8To15 hCompat hPres hV8 hV8Eq
                      have hRetsEq : calleeCc.retLocs.map (Arm64Loc.readLoc s') = rets := by
                        unfold rets readCallConvRets
                        congr 1; funext l; exact arm64ApplyRegs_readLoc rb' s l
                      have hPost' : spec.post (envGetList env argVars) rets =
                          (V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec).post
                            { MachineRegs.ofState s with
                              x30 := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) } rb' := by
                        dsimp only [V4CallSpec.toAbiSpec]
                        rw [← hPc4, hArgsEq]
                      ipm have hPost consuming hPost by cps_entails_of_eq hPost'.symm
                      ipm have hWp2 from hyp hWand with [val rets, hyp hPost]
                      ipm have hPm' consuming hPm0 by
                        cps_preservedMap_across_call (fs.withSpOffset st.spOffset) s rb' desc.flavor hPres hSavOk
                      have hSurv : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc
                          arm64LocDecEq Arm64Loc.readLoc
                          (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) env s' := by
                        have h0 := cps_envMatches_surviving (pushed := []) hMatch hPres
                        simpa [LocMap.shift] using h0
                      have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc
                          arm64LocDecEq Arm64Loc.readLoc
                          (arm64AtomCallNextLocMap st.locMap calleeCc) (rets.reverse ++ env) s' := by
                        unfold arm64AtomCallNextLocMap
                        rw [← hRetsEq]
                        exact cps_envMatches_pushLocs calleeCc.retLocs _ env hSurv
                      ipm goal apply by hCont fs' s' (rets.reverse ++ env) hCompat'
                      ipm have hStk' consuming hStk' by
                        cps_cast_entails (fun a => StackBelow a (cap - hints.frameSize)) hSpEq
                      ipm goal split right [hStk', hWp2]
                      · rw [cps_l1StepRel_eq]
                        ipm goal split
                        · ipm goal pure
                          refine ⟨hMatch', ?_, ?_⟩
                          · have hSpS' : s'.sp = rb'.sp := by simp [s', arm64ApplyRegs, MachineRegs.applyToState]
                            rw [hSpS', (hPres.toSysv).sp_eq]
                            simpa [MachineRegs.ofState, FrameState.withSpOffset, FrameState.currentSp,
                              fs', cpsFsUpdateV8To15] using hSp
                          · have hTpS' : s'.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb' s
                            rw [hTpS']; exact hTls
                        · have hOfS' : MachineRegs.ofState s' = rb' := MachineRegs.ofState_applyToState rb' s
                          have hTpS' : s'.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb' s
                          have hRet1 : retAddrRes arm64L0Machine cc (fs'.withSpOffset st.spOffset) st.retState s' =
                              retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s := by
                            have h1 := hRetSpilled s'
                            rw [hOfS'] at h1
                            exact h1.1.symm.trans h1.2
                          rw [hOfS', hTpS', hRet1]
                          ipm frame!
                      · ipm frame!
                    ipm have hPre consuming hPre by
                      cps_entails_of_eq (show spec.pre (envGetList env argVars) =
                        (V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec).pre
                          { MachineRegs.ofState s with
                            x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 } by
                        dsimp only [V4CallSpec.toAbiSpec]; rw [hArgsEq])
                    ipm have hStk consuming hStk by
                      cps_cast_entails (fun a => StackBelow a (cap - hints.frameSize)) hSpEq.symm
                    ipm have hKCont consuming hKCont by
                      (show (arm64V4Arch.logic.sepForallT fun retVals =>
                          spec.post (envGetList env argVars) retVals -∗
                            wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
                              ops2 (retVals.reverse ++ env) k) ⊢
                        (∀ₛ rets, spec.post (envGetList env argVars) rets -∗
                          wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
                            ops2 (rets.reverse ++ env) k) from Entails.refl _)
                    ipm goal apply by cps_reaches_to_wpAtEff hStepReaches
                    ipm frame!
                · simp at hChk
  · simp at hChk

private theorem cps_checkNoreturnCall26_step {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : CpsAtomHints} {off : Nat}
    {st : Arm64StepState} {freeSlots : List Int} {remOps : List Op} {term : Term}
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAlign : Nat.max atom.align 4 % 4 = 0)
    (hCcNoRetSlot : cc.callerReturnSlot = false)
    (hChk : checkCpsNoreturnCall26 atom hints off st freeSlots remOps term = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) (cap : Nat)
    (hCompat : CpsFsCompat rb0 ab fs)
    (hFrameLeSp : hints.frameSize ≤ rb0.sp.toNat)
    (hNoWeak : ∀ d ∈ hints.cpsCalls, pl.isUndefWeakTarget d.target = false)
    (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (finalPost : BitVec 64 → SepProp)
    (hCpsCalls : ∀ d ∈ hints.cpsCalls,
      CpsNoreturnCallOk onExit atom pl ctx hints envCtx cfg rb0 cap tailPost finalPost d)
    (env : List Val) (s : _root_.Arm64.State) :
    (effErased ∗ ctx ∗
     L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
       st.locMap st.savedMap st.retState env [] s ∗
     freeSlotsRes rb0.sp freeSlots ∗
     frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
     StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
     wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) remOps env
       (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) finalPost := by
  unfold checkCpsNoreturnCall26 at hChk
  match remOps, term, hChk with
  | [], .tailCall sym ccId argVars, hChk =>
      dsimp only at hChk
      cases hRel : relocSiteAt atom.relocs off with
      | none => rw [hRel] at hChk; simp at hChk
      | some r =>
          rw [hRel] at hChk; dsimp only at hChk
          cases hFind : hints.cpsCalls.find? (fun d =>
              (d.off == off) && (d.sym == sym) && (d.ccId == ccId) &&
              (d.target == r.target) && (d.addend == r.addend)) with
          | none => rw [hFind] at hChk; simp at hChk
          | some d =>
              rw [hFind] at hChk; dsimp only at hChk
              have hDMem : d ∈ hints.cpsCalls := List.mem_of_find?_eq_some hFind
              have hDPred := List.find?_some hFind
              simp only [Bool.and_eq_true, beq_iff_eq] at hDPred
              obtain ⟨⟨⟨⟨hOffD, hSymEq⟩, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩ := hDPred
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                Bool.not_eq_true'] at hChk
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hNotPair⟩, hw0⟩, hSpOff⟩, _hSpAl⟩,
                hSavEq⟩, hRetEq⟩, hPerm⟩, hWf⟩, hNoX3016⟩, hArgVars⟩ := hChk
              have hSavEq' : st.savedMap = d.saved := cps_arm64SavedMapEq_sound hSavEq
              have hRetEq' : st.retState = d.retState := (cps_savedLocState_beq_iff _ _).mp hRetEq
              have hNoWeakR : pl.isUndefWeakTarget r.target = false := by
                rw [← hTgtEq]; exact hNoWeak d hDMem
              dsimp only [wpOps, wpTerm]
              ipm enter as [pers hEff, [pers hCtx, [hStep, [hFree, [hPad, [hStk, ⟨spec, [pure hHasCall, [hPre, hTailWand]]⟩]]]]]]
              ipm have [pure hPure, [[hRegs, pers hTp], [_, [hPm, hRet]]]] consuming hStep by
                cps_entails_of_eq (cps_l1StepRel_eq cfg cc (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env s)
              obtain ⟨hMatch, hSp, hTls⟩ := hPure
              ipm have [pure hInReg, hSpilled] consuming hPm by
                cps_savedSplit rb0 ab (fs.withSpOffset st.spOffset) s
                  ⟨hCompat.1, hCompat.2.1, hCompat.2.2.1, hCompat.2.2.2.1,
                   hCompat.2.2.2.2.1, hCompat.2.2.2.2.2.1, hCompat.2.2.2.2.2.2⟩ hWf
              ipm have hRetMem consuming hRet by
                cps_retAddrSplit cc rb0 (fs.withSpOffset st.spOffset) st.retState s
                  hCcNoRetSlot hCompat.1 hCompat.2.1
              rw [hSavEq'] at hInReg hWf
              ipm have hSpilled consuming hSpilled by cps_cast_entails (savedSpilledRes rb0) hSavEq'
              ipm have hRetMem consuming hRetMem by cps_cast_entails (retStateMemRes rb0) hRetEq'
              ipm have hFree consuming hFree by cps_entails_of_eq (cps_permSlots_sound rb0.sp hPerm)
              have hTlsEq : s.tpidrEl0 = cfg.tlsBase := hTls
              ipm have pers hTp' consuming hTp by cps_cast_entails (tpidrOwn .discarded) hTlsEq
              have hStepReaches : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
                  (ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                   (tpidrOwn .discarded cfg.tlsBase ∗
                    savedSpilledRes rb0 d.saved ∗ retStateMemRes rb0 d.retState ∗
                    freeSlotsRes rb0.sp d.freeSlots ∗
                    frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                    spec.pre (envGetList env argVars) ∗
                    (∀ₛ rets, spec.post (envGetList env argVars) rets -∗ tailPost rets)))
                  finalPost := by
                refine step_atom_call26_cps hCode hVen hRel hNotPair hKind hOffEq hNoWeakR hw0 hAlign
                  fun x16' => ?_
                let rbCall : MachineRegs :=
                  { MachineRegs.ofState s with
                    x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64
                    x16 := x16' }
                have hX30 : rbCall.x30 = pl.atomAddr atom.id + BitVec.ofNat 64 (d.off + 4) := by
                  simp only [rbCall, hOffD, BitVec.add_assoc, BitVec.ofNat_add]
                have hSpCall : rbCall.sp = rb0.sp + intToBv64 d.spOff := by
                  simpa [rbCall, MachineRegs.ofState, FrameState.withSpOffset,
                    FrameState.currentSp, hCompat.1, hSpOff] using hSp
                have hInRegCall : savedInRegMatches rb0 rbCall d.saved :=
                  cps_savedInRegMatches_with_x30_x16 hWf hInReg
                have hArgsCall : envGetList env argVars =
                    d.argLocs.map (Arm64Loc.readMachineRegs rbCall) := by
                  rw [cps_checkLocsVars_sound hMatch hArgVars]
                  have hMap : d.argLocs.map (Arm64Loc.readLoc s) =
                      d.argLocs.map (Arm64Loc.readMachineRegs (MachineRegs.ofState s)) := by
                    congr 1; funext l; exact (Arm64Loc.readMachineRegs_ofState s l).symm
                  rw [hMap]; exact (cps_readLocs_with_x30_x16 hNoX3016).symm
                have hCallOk := hCpsCalls d hDMem spec rbCall
                  (by rw [hSymEq, hCcIdEq]; exact hHasCall) hX30 hSpCall hFrameLeSp hInRegCall
                rw [hTgtEq, hAddEq] at hCallOk
                rw [hArgsCall]
                exact Reaches.conseq (by sep_perm) (fun _ => Entails.refl _) hCallOk
              ipm have hTailWand consuming hTailWand by
                (show (arm64V4Arch.logic.sepForallT fun retVals =>
                    spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ⊢
                  (∀ₛ rets, spec.post (envGetList env argVars) rets -∗ tailPost rets) from Entails.refl _)
              ipm goal apply by cps_reaches_to_wpAtEff hStepReaches
              ipm frame!
  | [], .br _ _, hChk | [], .condBr _ _ _ _ _, hChk | [], .switch _ _ _, hChk
  | [], .ret _, hChk | [], .tailCallInd _ _ _, hChk | [], .unreachable, hChk
  | _ :: _, _, hChk => simp at hChk

private theorem cps_checkInvokeCall26_step {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : CpsAtomHints} {off : Nat}
    {st : Arm64StepState} {freeSlots : List Int} {remOps : List Op} {term : Term}
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAlign : Nat.max atom.align 4 % 4 = 0)
    (hCcNoRetSlot : cc.callerReturnSlot = false)
    (hChk : checkCpsInvokeCall26 atom hints off st freeSlots remOps term = true)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (fs : FrameState Arm64Loc) (cap : Nat)
    (hCompat : CpsFsCompat rb0 ab fs)
    (hFrameLeSp : hints.frameSize ≤ rb0.sp.toNat)
    (hNoWeak : ∀ d ∈ hints.invokes, pl.isUndefWeakTarget d.target = false)
    (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post tailPost : List Val → SepProp) (finalPost : BitVec 64 → SepProp)
    (hInvokes : ∀ d ∈ hints.invokes,
      CpsInvokeCallOk onExit atom pl ctx hints envCtx cfg rb0 cap d)
    (hJump : ∀ (tgt : BlockId) (bh : Arm64AtomBlockHint) (tgtArgs : List Val)
        (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State),
      hints.blocks[tgt]? = some bh →
      CpsFsCompat rb0 ab fs' →
      (L1StepRel arm64L0Machine .erased cfg cc (fs'.withSpOffset bh.spOff)
         bh.entryLocs bh.saved bh.retState tgtArgs.reverse [] s' ∗
       freeSlotsRes rb0.sp bh.freeSlots ∗
       frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
       StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
       jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) finalPost)
    (env : List Val) (s : _root_.Arm64.State) :
    (effErased ∗ ctx ∗
     L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
       st.locMap st.savedMap st.retState env [] s ∗
     freeSlotsRes rb0.sp freeSlots ∗
     frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
     StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
     wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) remOps env
       (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) finalPost := by
  unfold checkCpsInvokeCall26 at hChk
  split at hChk
  · rename_i sym ccId argVars lpBlk lpArgs normBlk normArgs
    cases hRel : relocSiteAt atom.relocs off with
    | none => rw [hRel] at hChk; simp at hChk
    | some r =>
        rw [hRel] at hChk; dsimp only at hChk
        cases hFind : hints.invokes.find? (fun d =>
            (d.off == off) && (d.sym == sym) && (d.ccId == ccId) &&
            (d.target == r.target) && (d.addend == r.addend)) with
        | none => rw [hFind] at hChk; simp at hChk
        | some d =>
            rw [hFind] at hChk; dsimp only at hChk
            have hDMem : d ∈ hints.invokes := List.mem_of_find?_eq_some hFind
            have hDPred := List.find?_some hFind
            simp only [Bool.and_eq_true, beq_iff_eq] at hDPred
            obtain ⟨⟨⟨⟨hOffD, hSymEq⟩, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩ := hDPred
            cases hNormB : hints.blocks[normBlk]? with
            | none => rw [hNormB] at hChk; simp at hChk
            | some bhNorm =>
                cases hLpB : hints.blocks[lpBlk]? with
                | none => rw [hNormB, hLpB] at hChk; simp at hChk
                | some bhLp =>
                    rw [hNormB, hLpB] at hChk; dsimp only at hChk
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                      Bool.not_eq_true'] at hChk
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hNotPair⟩, hw0⟩, hSpOff⟩, _hSpAl⟩,
                      hSavEq⟩, hRetEq⟩, hPerm⟩, hRetSpilled⟩, hWf⟩, hV8⟩, hNoX3016⟩, hArgVars⟩,
                      hNormOff⟩, hNormSp⟩, hNormSav⟩, hNormRet⟩, hNormPerm⟩, hNormArgs⟩,
                      hLpOff⟩, hLpSp⟩, hLpSav⟩, hLpRet⟩, hLpPerm⟩, hLpArgs⟩ := hChk
                    have hSavEq' : st.savedMap = d.saved := cps_arm64SavedMapEq_sound hSavEq
                    have hRetEq' : st.retState = d.retState := (cps_savedLocState_beq_iff _ _).mp hRetEq
                    have hNormSav' : st.savedMap = bhNorm.saved := cps_arm64SavedMapEq_sound hNormSav
                    have hNormRet' : st.retState = bhNorm.retState := (cps_savedLocState_beq_iff _ _).mp hNormRet
                    have hLpSav' : st.savedMap = bhLp.saved := cps_arm64SavedMapEq_sound hLpSav
                    have hLpRet' : st.retState = bhLp.retState := (cps_savedLocState_beq_iff _ _).mp hLpRet
                    have hNoWeakR : pl.isUndefWeakTarget r.target = false := by
                      rw [← hTgtEq]; exact hNoWeak d hDMem
                    cases hRs : st.retState with
                    | inReg => rw [hRs] at hRetSpilled; simp at hRetSpilled
                    | spilled retOff retW =>
                          dsimp only [wpOps, wpOp]
                          ipm enter as [pers hEff, [pers hCtx, [hStep, [hFree, [hPad, [hStk,
                            ⟨spec, [pure hHasCall, [hPre, hKCont]]⟩]]]]]]
                          ipm have [pure hPure, [[hRegs, pers hTp], [_, [hPm, hRet]]]] consuming hStep by
                            cps_entails_of_eq (cps_l1StepRel_eq cfg cc (fs.withSpOffset st.spOffset) st.locMap st.savedMap (.spilled retOff retW) env s)
                          obtain ⟨hMatch, hSp, hTls⟩ := hPure
                          ipm have [pure hInReg, hSpilled] consuming hPm by
                            cps_savedSplit rb0 ab (fs.withSpOffset st.spOffset) s
                              ⟨hCompat.1, hCompat.2.1, hCompat.2.2.1, hCompat.2.2.2.1,
                               hCompat.2.2.2.2.1, hCompat.2.2.2.2.2.1, hCompat.2.2.2.2.2.2⟩ hWf
                          ipm have hRetMem consuming hRet by
                            cps_retAddrSplit cc rb0 (fs.withSpOffset st.spOffset) (.spilled retOff retW) s
                              hCcNoRetSlot hCompat.1 hCompat.2.1
                          have hTlsEq : s.tpidrEl0 = cfg.tlsBase := hTls
                          ipm have pers hTp' consuming hTp by cps_cast_entails (tpidrOwn .discarded) hTlsEq
                          ipm have hFree consuming hFree by cps_entails_of_eq (cps_permSlots_sound rb0.sp hPerm)
                          have hStepReaches : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
                              (ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                               (tpidrOwn .discarded cfg.tlsBase ∗
                                savedSpilledRes rb0 d.saved ∗ retStateMemRes rb0 d.retState ∗
                                freeSlotsRes rb0.sp d.freeSlots ∗
                                frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                                spec.pre (envGetList env argVars) ∗
                                (∀ₛ rets, spec.post (envGetList env argVars) rets -∗
                                  wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
                                    (.condBr 2 lpBlk lpArgs normBlk normArgs) (rets.reverse ++ env))))
                              finalPost := by
                            refine step_atom_call26_cps hCode hVen hRel hNotPair hKind hOffEq hNoWeakR hw0 hAlign
                              fun x16' => ?_
                            let rbCall : MachineRegs :=
                              { MachineRegs.ofState s with
                                x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64
                                x16 := x16' }
                            have hX30 : rbCall.x30 = pl.atomAddr atom.id + BitVec.ofNat 64 (d.off + 4) := by
                              simp only [rbCall, hOffD, BitVec.add_assoc, BitVec.ofNat_add]
                            have hSpCall : rbCall.sp = rb0.sp + intToBv64 d.spOff := by
                              simpa [rbCall, MachineRegs.ofState, FrameState.withSpOffset,
                                FrameState.currentSp, hCompat.1, hSpOff] using hSp
                            have hInRegCall : savedInRegMatches rb0 rbCall d.saved := by
                              rw [← hSavEq']
                              exact cps_savedInRegMatches_with_x30_x16 hWf hInReg
                            have hArgsCall : envGetList env argVars =
                                d.argLocs.map (Arm64Loc.readMachineRegs rbCall) := by
                              rw [cps_checkLocsVars_sound hMatch hArgVars]
                              have hMap : d.argLocs.map (Arm64Loc.readLoc s) =
                                  d.argLocs.map (Arm64Loc.readMachineRegs (MachineRegs.ofState s)) := by
                                congr 1; funext l; exact (Arm64Loc.readMachineRegs_ofState s l).symm
                              rw [hMap]; exact (cps_readLocs_with_x30_x16 hNoX3016).symm
                            have hInvOk := hInvokes d hDMem spec rbCall
                              (by rw [hSymEq, hCcIdEq]; exact hHasCall) hX30 hSpCall hFrameLeSp hInRegCall
                            rw [hTgtEq, hAddEq] at hInvOk
                            rw [hArgsCall]
                            -- Frame the `wpTerm` wand across `hInvOk` and bind on the postcondition!
                            refine Reaches.bind (mid := fun pc' =>
                                (∃ₛ rb' : MachineRegs,
                                  ⌜CalleeSavedPreservedFor .sysv rbCall rb' ∧ rb'.sp = rbCall.sp⌝ ∗
                                  regsOwn rb' ∗ tpidrOwn .discarded cfg.tlsBase ∗
                                  savedSpilledRes rb0 d.saved ∗ retStateMemRes rb0 d.retState ∗
                                  freeSlotsRes rb0.sp d.freeSlots ∗
                                  frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                  StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                                  ((⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (d.off + 4)⌝ ∗
                                     spec.post (d.argLocs.map (Arm64Loc.readMachineRegs rbCall))
                                       [.bool false, .int .w64 rb'.x0, .int .w64 rb'.x1]) ∨ₛ
                                   (⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 d.lpOff⌝ ∗
                                     spec.post (d.argLocs.map (Arm64Loc.readMachineRegs rbCall))
                                       [.bool true, .int .w64 rb'.x0, .int .w64 rb'.x1]))) ∗
                                (∀ₛ rets, spec.post (d.argLocs.map (Arm64Loc.readMachineRegs rbCall)) rets -∗
                                  wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
                                    (.condBr 2 lpBlk lpArgs normBlk normArgs) (rets.reverse ++ env))) ?_ ?_
                            · refine Reaches.conseq (by sep_perm) (fun _ => Entails.refl _)
                                (Reaches.frame _ hInvOk)
                            · intro pc'
                              refine cps_wpAtEff_to_reaches ?_
                              ipm enter as [pers hE, [⟨rb', [pure hPresPair, [hRegs', [pers hTp',
                                [hSpilled', [hRetMem', [hFree', [hPad', [hStk', hBranch]]]]]]]]⟩, hWand]]
                              obtain ⟨hPresCall, hSpEq'⟩ := hPresPair
                              have hPresS : CalleeSavedPreservedFor .sysv (MachineRegs.ofState s) rb' := by
                                cases hPresCall; constructor <;> assumption
                              let fs' := cpsFsUpdateV8To15 fs rb'
                              let s' := arm64ApplyRegs rb' s
                              have hV8InReg := cps_v8To15_of_savedInRegMatches hV8 hInReg
                              have hCompat' : CpsFsCompat rb0 ab fs' :=
                                cpsFsCompat_updateV8To15 hCompat hPresS hV8 hV8InReg
                              have hOfS' : MachineRegs.ofState s' = rb' := MachineRegs.ofState_applyToState rb' s
                              have hTpS' : s'.tpidrEl0 = cfg.tlsBase := by
                                rw [arm64ApplyRegs_tpidr rb' s, hTlsEq]
                              have hSpS' : s'.sp = (fs'.withSpOffset st.spOffset).currentSp := by
                                have h1 : s'.sp = rb'.sp := by simp [s', arm64ApplyRegs, MachineRegs.applyToState]
                                rw [h1, hSpEq', hSpCall]
                                simp [fs', FrameState.withSpOffset, FrameState.currentSp,
                                  cpsFsUpdateV8To15, hCompat.1, hSpOff]
                              ipm have hSpilled' consuming hSpilled' by
                                cps_cast_entails (savedSpilledRes rb0) hSavEq'.symm
                              ipm have hPm' consuming hSpilled' by
                                cps_savedCombine rb0 (MachineRegs.ofState s) rb' ab
                                  (fs.withSpOffset st.spOffset) s .sysv
                                  ⟨hCompat.1, hCompat.2.1, hCompat.2.2.1, hCompat.2.2.2.1,
                                   hCompat.2.2.2.2.1, hCompat.2.2.2.2.2.1, hCompat.2.2.2.2.2.2⟩
                                  hPresS hWf hInReg
                              have hRetResEq : retStateMemRes rb0 d.retState =
                                  retAddrRes arm64L0Machine cc (fs'.withSpOffset st.spOffset)
                                    (.spilled retOff retW) s' := by
                                rw [← hRetEq', hRs]
                                exact (cps_retAddrRes_spilled_eq cc rb0 (fs'.withSpOffset st.spOffset)
                                  retOff retW s' hCcNoRetSlot hCompat'.1 hCompat'.2.1).symm
                              ipm have hRetMem' consuming hRetMem' by cps_entails_of_eq hRetResEq
                              have hSurv : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc
                                  arm64LocDecEq Arm64Loc.readLoc
                                  (LocMap.shift (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3)
                                  ([.int .w64 rb'.x1, .int .w64 rb'.x0, .bool false] ++ env) s' :=
                                cps_envMatches_surviving (pushed := [.int .w64 rb'.x1, .int .w64 rb'.x0, .bool false])
                                  hMatch hPresS
                              have hSurvT : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc
                                  arm64LocDecEq Arm64Loc.readLoc
                                  (LocMap.shift (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3)
                                  ([.int .w64 rb'.x1, .int .w64 rb'.x0, .bool true] ++ env) s' :=
                                cps_envMatches_surviving (pushed := [.int .w64 rb'.x1, .int .w64 rb'.x0, .bool true])
                                  hMatch hPresS
                              ipm have ([pure hPcNorm, hPostNorm] | [pure hPcLp, hPostLp]) from hyp hBranch
                              · -- Normal return branch (`isUnwind = false`, `pc' = base + (off + 4)`)
                                subst hPcNorm
                                let rets := [Val.bool false, Val.int .w64 rb'.x0, Val.int .w64 rb'.x1]
                                ipm have hTerm from hyp hWand with [val rets, hyp hPostNorm]
                                ipm have [_, hTerm] consuming hTerm by
                                  cps_entails_of_eq (show wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
                                      (.condBr 2 lpBlk lpArgs normBlk normArgs) (rets.reverse ++ env) =
                                      emp ∗ jump normBlk (envGetList ([.int .w64 rb'.x1, .int .w64 rb'.x0, .bool false] ++ env) normArgs) from rfl)
                                have hNormMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc
                                    arm64LocDecEq Arm64Loc.readLoc
                                    ((Arm64Loc.x0, 1) ::
                                      (LocMap.shift (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3).filter
                                        (fun p => !arm64LocEq p.1 Arm64Loc.x0))
                                    ([.int .w64 rb'.x1, .int .w64 rb'.x0, .bool false] ++ env) s' := by
                                  intro l v hLu
                                  dsimp only [LocMap.lookup] at hLu
                                  split at hLu
                                  · rename_i hEq; cases hLu; subst hEq
                                    rw [arm64ApplyRegs_readLoc]
                                    simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr,
                                      envGet, List.getD]
                                  · rename_i hNe
                                    have hLuSurv : @LocMap.lookup Arm64Loc arm64LocDecEq
                                        (LocMap.shift (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3) l =
                                        some v := by
                                      clear hSurv
                                      generalize LocMap.shift (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3 = ls at hLu ⊢
                                      induction ls with
                                      | nil => simp [LocMap.lookup] at hLu
                                      | cons p ps ih =>
                                          obtain ⟨l', v'⟩ := p
                                          simp only [List.filter_cons] at hLu
                                          by_cases hN0 : arm64LocEq l' Arm64Loc.x0 = true
                                          · have hEq0 : l' = Arm64Loc.x0 := (cps_arm64LocEq_iff _ _).mp hN0
                                            subst hEq0
                                            simp only [hN0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLu
                                            simp only [LocMap.lookup, hNe, ↓reduceIte]
                                            exact ih hLu
                                          · have hF0 : arm64LocEq l' Arm64Loc.x0 = false := Bool.eq_false_iff.mpr hN0
                                            simp only [hF0, Bool.not_false, ↓reduceIte, LocMap.lookup] at hLu ⊢
                                            split at hLu
                                            · rename_i hE'; subst hE'; simp at hLu ⊢; exact hLu
                                            · rename_i hN'; simp [hN']; exact ih hLu
                                    exact hSurv l v hLuSurv
                                have hTgtMatch := cps_checkTargetArgs_sound hNormMatch hNormArgs
                                rw [hOffD, ← hNormOff]
                                ipm goal apply by hJump normBlk bhNorm
                                  (envGetList ([.int .w64 rb'.x1, .int .w64 rb'.x0, .bool false] ++ env) normArgs)
                                  fs' s' hNormB hCompat'
                                ipm have hFree' consuming hFree' by
                                  cps_entails_of_eq ((cps_permSlots_sound rb0.sp hPerm).symm.trans
                                    (cps_permSlots_sound rb0.sp hNormPerm))
                                ipm goal split right [hFree', hPad', hStk', hTerm]
                                · rw [cps_l1StepRel_eq]
                                  ipm goal split
                                  · ipm goal pure
                                    refine ⟨hTgtMatch, ?_, hTpS'⟩
                                    rw [← hNormSp]; exact hSpS'
                                  · rw [hOfS', hTpS', ← hNormSp, ← hNormSav', ← hNormRet', hRs]
                                    ipm frame!
                                · ipm frame!
                              · -- Unwind landing-pad branch (`isUnwind = true`, `pc' = base + d.lpOff`)
                                subst hPcLp
                                let rets := [Val.bool true, Val.int .w64 rb'.x0, Val.int .w64 rb'.x1]
                                ipm have hTerm from hyp hWand with [val rets, hyp hPostLp]
                                ipm have [_, hTerm] consuming hTerm by
                                  cps_entails_of_eq (show wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
                                      (.condBr 2 lpBlk lpArgs normBlk normArgs) (rets.reverse ++ env) =
                                      emp ∗ jump lpBlk (envGetList ([.int .w64 rb'.x1, .int .w64 rb'.x0, .bool true] ++ env) lpArgs) from rfl)
                                have hLpMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc
                                    arm64LocDecEq Arm64Loc.readLoc
                                    ((Arm64Loc.x1, 0) :: (Arm64Loc.x0, 1) ::
                                      (LocMap.shift (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3).filter
                                        (fun p => !arm64LocEq p.1 Arm64Loc.x0 && !arm64LocEq p.1 Arm64Loc.x1))
                                    ([.int .w64 rb'.x1, .int .w64 rb'.x0, .bool true] ++ env) s' := by
                                  intro l v hLu
                                  dsimp only [LocMap.lookup] at hLu
                                  split at hLu
                                  · rename_i hEq1; cases hLu; subst hEq1
                                    rw [arm64ApplyRegs_readLoc]
                                    simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr,
                                      envGet, List.getD]
                                  · rename_i hNe1
                                    split at hLu
                                    · rename_i hEq0; cases hLu; subst hEq0
                                      rw [arm64ApplyRegs_readLoc]
                                      simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr,
                                        envGet, List.getD]
                                    · rename_i hNe0
                                      have hLuSurv : @LocMap.lookup Arm64Loc arm64LocDecEq
                                          (LocMap.shift (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3) l =
                                          some v := by
                                        clear hSurvT
                                        generalize LocMap.shift (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) 3 = ls at hLu ⊢
                                        induction ls with
                                        | nil => simp [LocMap.lookup] at hLu
                                        | cons p ps ih =>
                                            obtain ⟨l', v'⟩ := p
                                            simp only [List.filter_cons] at hLu
                                            by_cases hKeep : (!arm64LocEq l' Arm64Loc.x0 && !arm64LocEq l' Arm64Loc.x1) = true
                                            · simp only [hKeep, ↓reduceIte, LocMap.lookup] at hLu ⊢
                                              split at hLu
                                              · rename_i hE'; subst hE'; simp at hLu ⊢; exact hLu
                                              · rename_i hN'; simp [hN']; exact ih hLu
                                            · have hDrop : (!arm64LocEq l' Arm64Loc.x0 && !arm64LocEq l' Arm64Loc.x1) = false :=
                                                Bool.eq_false_iff.mpr hKeep
                                              simp only [hDrop, Bool.false_eq_true, ↓reduceIte] at hLu
                                              have hOr : l' = Arm64Loc.x0 ∨ l' = Arm64Loc.x1 := by
                                                simp only [Bool.and_eq_false_iff, Bool.not_eq_false',
                                                  cps_arm64LocEq_iff] at hDrop
                                                exact hDrop
                                              have hNeL' : l' ≠ l := by
                                                rcases hOr with rfl | rfl
                                                · exact fun hE => hNe0 hE
                                                · exact fun hE => hNe1 hE
                                              simp only [LocMap.lookup, hNeL', ↓reduceIte]
                                              exact ih hLu
                                      exact hSurvT l v hLuSurv
                                have hTgtMatch := cps_checkTargetArgs_sound hLpMatch hLpArgs
                                rw [← hLpOff]
                                ipm goal apply by hJump lpBlk bhLp
                                  (envGetList ([.int .w64 rb'.x1, .int .w64 rb'.x0, .bool true] ++ env) lpArgs)
                                  fs' s' hLpB hCompat'
                                ipm have hFree' consuming hFree' by
                                  cps_entails_of_eq ((cps_permSlots_sound rb0.sp hPerm).symm.trans
                                    (cps_permSlots_sound rb0.sp hLpPerm))
                                ipm goal split right [hFree', hPad', hStk', hTerm]
                                · rw [cps_l1StepRel_eq]
                                  ipm goal split
                                  · ipm goal pure
                                    refine ⟨hTgtMatch, ?_, hTpS'⟩
                                    rw [← hLpSp]; exact hSpS'
                                  · rw [hOfS', hTpS', ← hLpSp, ← hLpSav', ← hLpRet', hRs]
                                    ipm frame!
                                · ipm frame!
                          ipm have hSpilled consuming hSpilled by cps_cast_entails (savedSpilledRes rb0) hSavEq'
                          ipm have hRetMem consuming hRetMem by
                            cps_cast_entails (retStateMemRes rb0) (hRs.symm.trans hRetEq')
                          ipm have hKCont consuming hKCont by
                            (show (arm64V4Arch.logic.sepForallT fun retVals =>
                                spec.post (envGetList env argVars) retVals -∗
                                  wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) []
                                    (retVals.reverse ++ env)
                                    (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
                                      (.condBr 2 lpBlk lpArgs normBlk normArgs) env')) ⊢
                              (∀ₛ rets, spec.post (envGetList env argVars) rets -∗
                                wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
                                  (.condBr 2 lpBlk lpArgs normBlk normArgs) (rets.reverse ++ env)) from Entails.refl _)
                          ipm goal apply by cps_reaches_to_wpAtEff hStepReaches
                          ipm frame!
  · simp at hChk

private theorem cps_wpAtEff_done {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {P : SepProp} :
    P ⊢ WpAtEff onExit pc (fun pc' => ⌜pc' = pc⌝ ∗ P) :=
  AtomSep.Effects.wpAtEff_of_reachesEff AtomSep.ReachesEff.refl

private theorem cps_arm64WpSyscall_frame_l (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp) :
    (R ∗ arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
    arm64V4Arch.wpSyscall lm cfg onExit nr args (fun r => R ∗ k r) := by
  dsimp only [arm64V4Arch, arm64WpSyscall]
  cases arm64SyscallContract.whitelist nr with
  | none =>
      dsimp only
      ipm enter as [_, pure hF]
      exact False.elim hF
  | some sc =>
      dsimp only
      cases hEx : sc.isExiting with
      | true =>
          simp only [↓reduceIte]
          ipm enter as [hR, hW]
          ipm intro pc, rb, dq, tr, hPure, hSite
          ipm have hRes from hyp hW with [val pc, val rb, val dq, val tr, hyp hPure, hyp hSite]
          ipm goal exact hRes
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          ipm enter as [hR, hW]
          ipm intro pc, rb, dq, tr, hPure, hSite, onExit', hSub
          ipm have hWp from hyp hW with
            [val pc, val rb, val dq, val tr, hyp hPure, hyp hSite, val onExit', hyp hSub]
          ipm have hF consuming [hWp, hR] by AtomSep.Effects.wpAtEff_frame R
          have hPostMono : ∀ pc' : BitVec 64,
              ((⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes lm tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
                  k (.int .w64 r)) ∗ R) ⊢
              (⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes lm tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
                  (R ∗ k (.int .w64 r))) := by
            intro pc'
            ipm enter as [[pure hPc, [hDit, [hTp, ⟨r, ⟨tr', [hLk, [hRegs, hK]]⟩⟩]]], hR0]
            ipm goal split
            · ipm goal pure; exact hPc
            · ipm goal split left [hDit]
              · ipm goal exact hDit
              · ipm goal split left [hTp]
                · ipm goal exact hTp
                · ipm goal exists r, tr'
                  ipm frame!
          ipm have hF2 consuming hF by AtomSep.Effects.wpAtEff_mono hPostMono
          ipm goal exact hF2

private theorem cps_checkTermFreeSlots_br_perm {blocks : List Arm64AtomBlockHint}
    {initFreeSlots freeSlots : List Int} {term : Term} {tgt : BlockId} {bh : Arm64AtomBlockHint}
    (hFree : checkTermFreeSlots blocks initFreeSlots freeSlots term = true)
    (hMem : tgt ∈ termTargets term) (hBlk : blocks[tgt]? = some bh) :
    permSlots freeSlots bh.freeSlots = true := by
  cases term with
  | ret _ | unreachable | tailCall _ _ _ | tailCallInd _ _ _ =>
      simp [termTargets] at hMem
  | br t _ =>
      simp only [termTargets, List.mem_singleton] at hMem; subst hMem
      simp only [checkTermFreeSlots, hBlk] at hFree
      exact hFree
  | condBr _ tBlk _ eBlk _ =>
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      unfold checkTermFreeSlots at hFree
      cases ht : blocks[tBlk]? <;> cases he : blocks[eBlk]? <;> simp [ht, he] at hFree
      rcases hMem with rfl | rfl
      · rw [hBlk] at ht; cases ht; exact hFree.1
      · rw [hBlk] at he; cases he; exact hFree.2
  | switch _ arms defTgt =>
      simp only [checkTermFreeSlots, Bool.and_eq_true, List.all_eq_true] at hFree
      simp only [termTargets, List.mem_append, List.mem_map] at hMem
      rcases hMem with ⟨⟨t, args⟩, hArmMem, rfl⟩ | hDefMem
      · have hArm := hFree.1 (t, args) hArmMem
        simpa [hBlk] using hArm
      · cases defTgt with
        | none => simp at hDefMem
        | some d =>
            rcases d with ⟨dBlk, dArgs⟩
            simp only [List.mem_singleton] at hDefMem; subst hDefMem
            simpa [hBlk] using hFree.2

private theorem cps_checkTermFreeSlots_ret_perm {blocks : List Arm64AtomBlockHint}
    {initFreeSlots freeSlots : List Int} {retVars : List VarId}
    (hFree : checkTermFreeSlots blocks initFreeSlots freeSlots (.ret retVars) = true) :
    permSlots freeSlots initFreeSlots = true := by
  simpa [checkTermFreeSlots] using hFree

private theorem cps_mcfgOfBase_getElem? (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (tgt : BlockId) (tgtMb : MachBlock Instr)
    (hGet : (mcfgOfBase base entry blocks).blocks[tgt]? = some tgtMb) :
    ∃ bh, blocks[tgt]? = some bh ∧ tgtMb.addr = base + BitVec.ofNat 64 bh.off := by
  unfold mcfgOfBase at hGet
  simp only [List.getElem?_map] at hGet
  cases hb : blocks[tgt]? with
  | none => rw [hb] at hGet; cases hGet
  | some bh =>
      rw [hb] at hGet; simp only [Option.map_some, Option.some.injEq] at hGet
      exact ⟨bh, rfl, by rw [← hGet]⟩

private theorem cps_checkArm64Term_not_tailCall {cc : CallConv Arm64Loc} {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRet : BlockId → SavedLocState}
    {pc : BitVec 64} {insn : Instr} {st : Arm64StepState} {remOps : List Op}
    {sym : SymId} {ccId : CallConvId} {args : List VarId}
    (h : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRet pc insn st remOps
      (.tailCall sym ccId args) = true) : False := by
  cases insn <;> simp [checkArm64Term] at h

private theorem cps_checkArm64Term_not_tailCallInd {cc : CallConv Arm64Loc} {mcfg : MachCFG Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRet : BlockId → SavedLocState}
    {pc : BitVec 64} {insn : Instr} {st : Arm64StepState} {remOps : List Op}
    {fp : VarId} {ccId : CallConvId} {args : List VarId}
    (h : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRet pc insn st remOps
      (.tailCallInd fp ccId args) = true) : False := by
  cases insn <;> simp [checkArm64Term] at h

private theorem cps_checkTermFreeSlots_wpTerm_nonRet {blocks : List Arm64AtomBlockHint}
    {initFreeSlots freeSlots : List Int} {term : Term}
    (hFree : checkTermFreeSlots blocks initFreeSlots freeSlots term = true)
    (hNonRet : ∀ vs, term ≠ .ret vs)
    (hNonTail : ∀ sym cc args, term ≠ .tailCall sym cc args)
    (hNonTailInd : ∀ fp cc args, term ≠ .tailCallInd fp cc args)
    (envCtx : Arm64EnvCtx) (blkId : BlockId) (jump : BlockId → List Val → SepProp)
    (post1 tailPost1 post2 tailPost2 : List Val → SepProp) (env : List Val) :
    wpTerm arm64V4Arch .erased envCtx blkId jump post1 tailPost1 term env =
    wpTerm arm64V4Arch .erased envCtx blkId jump post2 tailPost2 term env := by
  cases term with
  | br _ _ | condBr _ _ _ _ _ | unreachable | switch _ _ _ => rfl
  | ret vs => exact False.elim (hNonRet vs rfl)
  | tailCall sym cc args => exact False.elim (hNonTail sym cc args rfl)
  | tailCallInd fp cc args => exact False.elim (hNonTailInd fp cc args rfl)

private theorem cps_checkCpsBlockInsns_sound {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : CpsAtomHints} {fnEntry : BlockId} {fnAllocas : List AllocaSlot}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {rb0 : MachineRegs} {cap : Nat}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {retPost tailPost : List Val → SepProp} {finalPost : BitVec 64 → SepProp}
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAlign : Nat.max atom.align 4 % 4 = 0)
    (hFrameAl : hints.frameSize % 16 = 0)
    (hCcNoRetSlot : cc.callerReturnSlot = false)
    (hPresCC : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hSpAlEntry : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + hints.maxCalleeStack ≤ cap)
    (hFrameLeSp : hints.frameSize ≤ rb0.sp.toNat)
    (hFrameBytes : frameChunksBytes hints.chunks = hints.frameSize)
    (hChunksAllocas : checkFrameChunksAllocasAux 0 hints.chunks fnAllocas = true)
    (hAdrp : ∀ d ∈ hints.adrpSyms,
      envCtx.symAddr d.sym + BitVec.ofInt 64 d.addend = pl.resolveTarget d.target d.addend)
    (hNoWeakCallees : ∀ c ∈ hints.callees, pl.isUndefWeakTarget c.target = false)
    (hCallees : ∀ c ∈ hints.callees, ∀ calleeCc sig spec,
      ccTable.lookup c.ccId = some calleeCc →
      callConvToCallSig? calleeCc c.stackNeed c.flavor = some sig →
      arm64V4Arch.hasCall envCtx c.sym c.ccId spec →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget c.target c.addend) (V4CallSpec.toCallSpec sig spec))
    (hNoWeakCps : ∀ d ∈ hints.cpsCalls, pl.isUndefWeakTarget d.target = false)
    (hCpsCalls : ∀ d ∈ hints.cpsCalls,
      CpsNoreturnCallOk onExit atom pl ctx hints envCtx cfg rb0 cap tailPost finalPost d)
    (hNoWeakInv : ∀ d ∈ hints.invokes, pl.isUndefWeakTarget d.target = false)
    (hInvokes : ∀ d ∈ hints.invokes,
      CpsInvokeCallOk onExit atom pl ctx hints envCtx cfg rb0 cap d)
    (hRetPost : ∀ (rb' : MachineRegs),
      CalleeSavedPreserved rb0 rb' → rb'.sp = rb0.sp →
      (regsOwn rb' ∗ tpidrOwn .discarded cfg.tlsBase ∗ StackBelow rb0.sp cap ∗
       retPost (cc.retLocs.map (Arm64Loc.readMachineRegs rb'))) ⊢ finalPost rb0.x30)
    (hJump : ∀ (tgt : BlockId) (bh : Arm64AtomBlockHint) (tgtArgs : List Val)
      (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State),
      hints.blocks[tgt]? = some bh →
      CpsFsCompat rb0 (frameChunksAb rb0.sp hints.frameSize hints.chunks) fs' →
      (L1StepRel arm64L0Machine .erased cfg cc (fs'.withSpOffset bh.spOff)
         bh.entryLocs bh.saved bh.retState tgtArgs.reverse [] s' ∗
       freeSlotsRes rb0.sp bh.freeSlots ∗
       frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
       StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
       jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) finalPost)
    (term : Term) :
    ∀ (count : Nat) (off : Nat) (st : Arm64StepState) (freeSlots : List Int)
      (remOps : List Op) (fs : FrameState Arm64Loc) (env : List Val) (s : _root_.Arm64.State),
      checkCpsBlockInsns atom ccTable cc hints (mcfgOfBase 0#64 fnEntry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
        count off st freeSlots remOps = true →
      CpsFsCompat rb0 (frameChunksAb rb0.sp hints.frameSize hints.chunks) fs →
      (effErased ∗ ctx ∗
       L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
         st.locMap st.savedMap st.retState env [] s ∗
       freeSlotsRes rb0.sp freeSlots ∗
       frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
       StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
       wpOps arm64V4Arch .erased envCtx cfg (frameChunksAb rb0.sp hints.frameSize hints.chunks)
         (fun out _ => onExit out) remOps env
         (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump
           (fun rets => |==> (allocaRes fnAllocas (frameChunksAb rb0.sp hints.frameSize hints.chunks) ∗ retPost rets))
           tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) finalPost := by
  let ab := frameChunksAb rb0.sp hints.frameSize hints.chunks
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  let mcfg0 := mcfgOfBase 0#64 fnEntry hints.blocks
  let mcfg := mcfgOfBase (pl.atomAddr atom.id) fnEntry hints.blocks
  let entryLocs : BlockId → LocMap Arm64Loc := fun id =>
    match hints.blocks[id]? with | some b => b.entryLocs | none => []
  let blkSpOff : BlockId → Int := fun id =>
    match hints.blocks[id]? with | some b => b.spOff | none => 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun id =>
    match hints.blocks[id]? with | some b => b.saved | none => []
  let blkRet : BlockId → SavedLocState := fun id =>
    match hints.blocks[id]? with | some b => b.retState | none => .inReg
  let postBupd : List Val → SepProp := fun rets => |==> (allocaRes fnAllocas ab ∗ retPost rets)
  -- Shared 1-instruction helpers (for call26 and noReloc steps in both `count = 1` and `count = n + 2`)
  have hStepCall26 : ∀ (off : Nat) (st st' : Arm64StepState) (freeSlots : List Int)
      (op : Op) (ops2 : List Op) (fs : FrameState Arm64Loc) (env : List Val) (s : _root_.Arm64.State),
      checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints off st op = some st' →
      CpsFsCompat rb0 ab fs →
      (∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State) (env' : List Val),
        CpsFsCompat rb0 ab fs' →
        (effErased ∗ ctx ∗
         L1StepRel arm64L0Machine .erased cfg cc (fs'.withSpOffset st'.spOffset)
           st'.locMap st'.savedMap st'.retState env' [] s' ∗
         freeSlotsRes rb0.sp freeSlots ∗
         frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
         StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
         wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) ops2 env'
           (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')) ⊢
        WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)) finalPost) →
      (effErased ∗ ctx ∗
       L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
         st.locMap st.savedMap st.retState env [] s ∗
       freeSlotsRes rb0.sp freeSlots ∗
       frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
       StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
       wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) (op :: ops2) env
         (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) finalPost := by
    intro off st st' freeSlots op ops2 fs env s hCall hCompat hNext
    let Mid : SepProp :=
      ∃ₛ fs' : FrameState Arm64Loc, ∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
        ⌜CpsFsCompat rb0 ab fs'⌝ ∗
        L1StepRel arm64L0Machine .erased cfg cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' [] s' ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) ops2 env'
          (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')
    have hOne := cps_checkCall26_step hCode hVen hAlign hFrameAl hCall
      envCtx cfg rb0 ab fs cap hCompat hSpAlEntry hCap hNoWeakCallees hCallees
      env s (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')
      (fun pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)⌝ ∗ Mid)
      (by
        intro fs' s' env' hCompat'
        have hToMid : (L1StepRel arm64L0Machine .erased cfg cc (fs'.withSpOffset st'.spOffset)
            st'.locMap st'.savedMap st'.retState env' [] s' ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) ops2 env'
            (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')) ⊢ Mid := by
          dsimp only [Mid]
          ipm enter as [hSt', [hSk', hW']]
          ipm goal exists fs', s', env'
          ipm goal split
          · ipm goal pure; exact hCompat'
          · ipm frame!
        exact Entails.trans hToMid cps_wpAtEff_done)
    ipm enter as [pers hEff, [pers hCtx, [hStep, [hFr, [hPd, [hSk, hWp]]]]]]
    ipm have hW1 consuming [hEff, hCtx, hStep, hSk, hWp] by hOne
    ipm have hBind consuming hW1 by cps_wpAtEffAt_bind_wand finalPost
    ipm goal apply hyp hBind
    dsimp only [Mid]
    ipm intro ⟨fs', s', env', [pure hCompat', [hSt', [hSk', hW']]]⟩
    ipm goal apply by hNext fs' s' env' hCompat'
    ipm frame!
  have hStepNoReloc : ∀ (off : Nat) (insn : Instr) (st st' : Arm64StepState)
      (freeSlots freeSlots' : List Int) (remOps ops2 : List Op)
      (fs : FrameState Arm64Loc) (env : List Val) (s : _root_.Arm64.State),
      off % 4 = 0 ∧ off + 4 ≤ atom.bytes.length →
      relocSiteAt atom.relocs off = none →
      Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some insn →
      (insn = .system false 0#16 → Arm64.word32OfBytesLE atom.bytes off = svc0InstrWord) →
      checkCpsNoRelocStep cc (some (frameChunksLocalBaseOff hints.frameSize hints.chunks))
        insn st freeSlots remOps = some (st', freeSlots', ops2) →
      CpsFsCompat rb0 ab fs →
      (∀ (s' : _root_.Arm64.State) (env' : List Val),
        (effErased ∗ ctx ∗
         L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
           st'.locMap st'.savedMap st'.retState env' [] s' ∗
         freeSlotsRes rb0.sp freeSlots' ∗
         frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
         StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
         wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) ops2 env'
           (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')) ⊢
        WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)) finalPost) →
      (effErased ∗ ctx ∗
       L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
         st.locMap st.savedMap st.retState env [] s ∗
       freeSlotsRes rb0.sp freeSlots ∗
       frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
       StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
       wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) remOps env
         (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) finalPost := by
    intro off insn st st' freeSlots freeSlots' remOps ops2 fs env s hBounds hRel hDec hSvcOk hNr hCompat hNext
    have hPc4 : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 =
        pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hDecAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn :=
      Entails.trans hCode (cps_codeAtomLoaded_arm64DecodedAt hBounds.1 hBounds.2 hRel hAlign hDec hSvcOk)
    let Mid : SepProp :=
      ∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' [] s' ∗
        freeSlotsRes fs.entrySp freeSlots' ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env'
          (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')
    have hSpAlFs : fs.entrySp.toNat % 16 = 0 := by rw [hCompat.1]; exact hSpAlEntry
    have hBaseFs : ∀ baseOff, some (frameChunksLocalBaseOff hints.frameSize hints.chunks) = some baseOff →
        fs.ab 0 = fs.entrySp + intToBv64 baseOff := by
      intro baseOff hB; cases hB; rw [hCompat.2.2.1, hCompat.1]; rfl
    have hOne := cps_checkNoRelocStep_sound (ctx := ctx)
      (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off) hNr envCtx cfg fs env s
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')
      (fun pc' => ⌜pc' = (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64⌝ ∗ Mid)
      hSpAlFs hCompat.2.2.2.1 hBaseFs (by
        intro s' env'
        have hToMid : (L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
            st'.locMap st'.savedMap st'.retState env' [] s' ∗
          freeSlotsRes fs.entrySp freeSlots' ∗
          wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env'
            (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')) ⊢ Mid := by
          dsimp only [Mid]
          ipm enter as [hSt', [hFr', hW']]
          ipm goal exists s', env'
          ipm frame!
        exact Entails.trans hToMid cps_wpAtEff_done)
    ipm enter as [pers hEff, [pers hCtx, [hStep, [hFr, [hPd, [hSk, hWp]]]]]]
    ipm have hMode consuming hEff by
      (show effErased ⊢ arm64ModeCtx .erased from AtomSep.effErased_to_channels)
    ipm have pers hDecP consuming hCtx by hDecAt
    ipm have hFr consuming hFr by cps_cast_entails (fun a => freeSlotsRes a freeSlots) hCompat.1.symm
    ipm have hWp consuming hWp by cps_cast_entails
      (fun a => wpOps arm64V4Arch .erased envCtx cfg a (fun out _ => onExit out) remOps env
        (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')) hCompat.2.2.1.symm
    ipm have hW1 consuming [hCtx, hMode, hDecP, hStep, hFr, hWp] by hOne
    ipm have hBind consuming hW1 by cps_wpAtEffAt_bind_wand finalPost
    ipm goal apply hyp hBind
    dsimp only [Mid]
    ipm intro ⟨s', env', [hSt', [hFr', hW']]⟩
    rw [hPc4]
    ipm have hFr' consuming hFr' by cps_cast_entails (fun a => freeSlotsRes a freeSlots') hCompat.1
    ipm have hW' consuming hW' by cps_cast_entails
      (fun a => wpOps arm64V4Arch .erased envCtx cfg a (fun out _ => onExit out) ops2 env'
        (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')) hCompat.2.2.1
    ipm goal apply by hNext s' env'
    ipm frame!
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    rcases count with _ | _ | n
    · -- `count = 0`
        intro off st freeSlots remOps fs env s hChk hCompat
        simp only [checkCpsBlockInsns, Bool.and_eq_true] at hChk
        obtain ⟨hFall, hFreeTerm⟩ := hChk
        have hFallShift : checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRet
            (pl.atomAddr atom.id + BitVec.ofNat 64 off) st remOps term = true :=
          cps_checkArm64Fallthrough_shiftBase (pl.atomAddr atom.id) fnEntry hints.blocks
            entryLocs blkSpOff blkSaved blkRet (BitVec.ofNat 64 off) st remOps term hFall
        have hSim := checkArm64Fallthrough_sound .erased ctx cc mcfg
          entryLocs blkSpOff blkSaved blkRet blkId
          (pl.atomAddr atom.id + BitVec.ofNat 64 off) st remOps term hFallShift
        let R : SepProp :=
          freeSlotsRes rb0.sp freeSlots ∗
          frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize)
        have hFrame : (R ∗ wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) remOps env
            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')) ⊢
            wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) remOps env
              (fun env' => wpTerm arm64V4Arch .erased envCtx blkId (fun b vs => R ∗ jump b vs)
                (fun rets => R ∗ postBupd rets) (fun rets => R ∗ tailPost rets) term env') := by
          refine Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
            (cps_arm64WpSyscall_frame_l .erased cfg (fun out _ => onExit out)) R remOps env _) ?_
          exact wpOps_mono arm64V4Arch .erased envCtx cfg ab (fun _ _ h => h) remOps env fun env' =>
            wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump postBupd tailPost R term env'
        have hFallStep := hSim envCtx cfg fs (fun rets => R ∗ postBupd rets)
          (fun rets => R ∗ tailPost rets) (fun out _ => onExit out)
          (fun b vs => R ∗ jump b vs) finalPost env [] s (by
            intro tgt tgtArgs tgtMb tr' s' hMem hGet
            obtain ⟨bh, hBh, hAddr⟩ := cps_mcfgOfBase_getElem? (pl.atomAddr atom.id) fnEntry hints.blocks tgt tgtMb hGet
            have hPerm := cps_checkTermFreeSlots_br_perm hFreeTerm hMem hBh
            rw [hAddr]
            dsimp only [R]
            ipm enter as [_hL1, [hStep', [[hFr, [hPd, hSk]], hJ]]]
            ipm have hStep' consuming hStep' by
              cps_entails_of_eq (cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset (blkSpOff tgt))
                (entryLocs tgt) (blkSaved tgt) (blkRet tgt) tgtArgs.reverse tr' [] s')
            ipm have hFr consuming hFr by cps_entails_of_eq (cps_permSlots_sound rb0.sp hPerm)
            ipm goal apply by hJump tgt bh tgtArgs fs s' hBh hCompat
            dsimp only [entryLocs, blkSpOff, blkSaved, blkRet]
            rw [hBh]
            ipm frame!)
        ipm enter as [pers hEff, [pers hCtx, [hStep, [hFr, [hPd, [hSk, hWp]]]]]]
        ipm have hR consuming [hFr, hPd, hSk] by
          (show (freeSlotsRes rb0.sp freeSlots ∗ frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize)) ⊢ R from Entails.refl _)
        ipm have hWpF consuming [hR, hWp] by hFrame
        ipm have hWpF consuming hWpF by cps_cast_entails
          (fun a => wpOps arm64V4Arch .erased envCtx cfg a (fun out _ => onExit out) remOps env
            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId (fun b vs => R ∗ jump b vs)
              (fun rets => R ∗ postBupd rets) (fun rets => R ∗ tailPost rets) term env')) hCompat.2.2.1.symm
        ipm goal apply by hFallStep
        dsimp only [l1Ctx]; rw [arm64L0Machine_ditCtx_erased]
        ipm frame!
    · -- `count = 1`
        intro off st freeSlots remOps fs env s hChk hCompat
        dsimp only [checkCpsBlockInsns] at hChk
        by_cases hNr : checkCpsNoreturnCall26 atom hints off st freeSlots remOps term = true
        · exact cps_checkNoreturnCall26_step hCode hVen hAlign hCcNoRetSlot hNr
            envCtx cfg rb0 ab fs cap hCompat hFrameLeSp hNoWeakCps blkId jump
            postBupd tailPost finalPost hCpsCalls env s
        · rw [ite_eq_right hNr] at hChk
          by_cases hInv : checkCpsInvokeCall26 atom hints off st freeSlots remOps term = true
          · exact cps_checkInvokeCall26_step hCode hVen hAlign hCcNoRetSlot hInv
              envCtx cfg rb0 ab fs cap hCompat hFrameLeSp hNoWeakInv blkId jump
              postBupd tailPost finalPost hInvokes hJump env s
          · rw [ite_eq_right hInv] at hChk
            by_cases hBounds : off % 4 = 0 ∧ off + 4 ≤ atom.bytes.length
            · rw [ite_eq_left (decide_eq_true hBounds)] at hChk
              cases hRel : relocSiteAt atom.relocs off with
              | some r =>
                  rw [hRel] at hChk; dsimp only at hChk
                  cases remOps with
                  | nil => simp at hChk
                  | cons op ops2 =>
                      dsimp only at hChk
                      cases hNotPair : isInRelaxablePair atom off with
                      | false =>
                          rw [hNotPair, Bool.not_false, ite_eq_left rfl] at hChk
                          cases hCall : checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints off st op with
                          | none => rw [hCall] at hChk; simp at hChk
                          | some st' =>
                              rw [hCall] at hChk; dsimp only at hChk
                              exact hStepCall26 off st st' freeSlots op ops2 fs env s hCall hCompat
                                (fun fs' s' env' hCompat' =>
                                  ih 0 (by omega) (off + 4) st' freeSlots ops2 fs' env' s' hChk hCompat')
                      | true =>
                          rw [hNotPair] at hChk; simp at hChk
              | none =>
                  rw [hRel] at hChk; dsimp only at hChk
                  cases hDec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) with
                  | none => rw [hDec] at hChk; simp at hChk
                  | some insn =>
                      rw [hDec] at hChk; dsimp only at hChk
                      by_cases hSvcOk : cpsSvcWordOk (Arm64.word32OfBytesLE atom.bytes off) insn = true
                      · rw [ite_eq_left hSvcOk] at hChk
                        have hSvcFn : insn = .system false 0#16 → Arm64.word32OfBytesLE atom.bytes off = svc0InstrWord := by
                          intro hEq; subst hEq; exact beq_iff_eq.mp hSvcOk
                        by_cases hTerm : (checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRet
                            (BitVec.ofNat 64 off) insn st remOps term &&
                            checkTermFreeSlots hints.blocks initFreeSlots freeSlots term) = true
                        · simp only [Bool.and_eq_true] at hTerm
                          obtain ⟨hTermChk, hFreeTerm⟩ := hTerm
                          have hTermShift : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRet
                              (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn st remOps term = true :=
                            cps_checkArm64Term_shiftBase (pl.atomAddr atom.id) cc fnEntry hints.blocks
                              entryLocs blkSpOff blkSaved blkRet (BitVec.ofNat 64 off) st insn remOps term hTermChk
                          have hSim := checkArm64Term_sound .erased ctx cc mcfg
                            entryLocs blkSpOff blkSaved blkRet blkId
                            (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn st remOps term hTermShift
                          have hDecAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn :=
                            Entails.trans hCode (cps_codeAtomLoaded_arm64DecodedAt hBounds.1 hBounds.2 hRel hAlign hDec hSvcFn)
                          let R : SepProp :=
                            freeSlotsRes rb0.sp freeSlots ∗
                            frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                            StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize)
                          by_cases hIsRet : ∃ retVars, term = .ret retVars
                          · rcases hIsRet with ⟨retVars, hTermEq⟩
                            have hPermRet : permSlots freeSlots initFreeSlots = true := by
                              rw [hTermEq] at hFreeTerm
                              exact cps_checkTermFreeSlots_ret_perm hFreeTerm
                            have hFrame : (R ∗ wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) remOps env
                                (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')) ⊢
                                wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) remOps env
                                  (fun env' => wpTerm arm64V4Arch .erased envCtx blkId (fun b vs => R ∗ jump b vs)
                                    (fun rets => R ∗ postBupd rets) (fun rets => R ∗ postBupd rets) term env') := by
                              refine Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
                                (cps_arm64WpSyscall_frame_l .erased cfg (fun out _ => onExit out)) R remOps env _) ?_
                              refine wpOps_mono arm64V4Arch .erased envCtx cfg ab (fun _ _ h => h) remOps env fun env' => ?_
                              rw [hTermEq]
                              exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump postBupd postBupd R (.ret retVars) env'
                            have hTermStep := hSim envCtx cfg fs (fun rets => R ∗ postBupd rets)
                              (fun rets => R ∗ postBupd rets) (fun out _ => onExit out)
                              (fun b vs => R ∗ jump b vs) (fun pc' => |==> finalPost pc') env [] s
                              (by
                                intro tgt _ _ _ _ hMem _
                                rw [hTermEq] at hMem; simp [termTargets] at hMem)
                              (by
                                intro pc'
                                have hRetElim : L1RetRel arm64L0Machine .erased cfg cc fs
                                    (fun rets => R ∗ postBupd rets) pc' ⊢ |==> finalPost pc' := by
                                  dsimp only [L1RetRel, arm64L0Machine, arm64StateOwn, R]
                                  ipm enter as ⟨sRet, ⟨retVals, ⟨trRet, [pure hRetPure, [[hRegs, pers hTp], [_, [_, [[hFr, [hPd, hSk]], hPost]]]]]⟩⟩⟩
                                  obtain ⟨hPc', hRets, hPresM, hSpRet, hTlsRet⟩ := hRetPure
                                  rw [hCcNoRetSlot] at hSpRet
                                  dsimp only [Bool.false_eq_true, ↓reduceIte, arm64L0Machine, arm64V4Arch] at hSpRet hTlsRet hRets hPresM
                                  have hPc0 : pc' = rb0.x30 := hPc'.trans hCompat.2.1
                                  have hSp0 : (MachineRegs.ofState sRet).sp = rb0.sp := hSpRet.trans hCompat.1
                                  have hPres0 : CalleeSavedPreserved rb0 (MachineRegs.ofState sRet) :=
                                    cps_calleeSavedPreserved_of_fsCompat hCompat hPresCC hPresM hSpRet
                                  have hRets0 : retVals = cc.retLocs.map (Arm64Loc.readMachineRegs (MachineRegs.ofState sRet)) := by
                                    rw [← hRets]; congr 1; funext l; exact (Arm64Loc.readMachineRegs_ofState sRet l).symm
                                  ipm update [hAll, hRetP] from hyp hPost
                                  ipm have hFr consuming hFr by cps_entails_of_eq (cps_permSlots_sound rb0.sp hPermRet)
                                  ipm have hUninit consuming [hAll, hPd, hFr] by
                                    cps_frameChunks_merge rb0.sp hints.frameSize hints.chunks fnAllocas hFrameBytes hChunksAllocas hFrameLeSp
                                  have hStkEq : (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                                      ptsToUninit (rb0.sp - BitVec.ofNat 64 hints.frameSize) hints.frameSize) =
                                      StackBelow rb0.sp cap := by
                                    rw [stackBelow_free_uninit hFrameLeSp, Nat.sub_add_cancel (by omega)]
                                  ipm have hStkFull consuming [hSk, hUninit] by cps_entails_of_eq hStkEq
                                  ipm have pers hTp' consuming hTp by cps_cast_entails (tpidrOwn .discarded) hTlsRet
                                  ipm have hRetP consuming hRetP by cps_cast_entails retPost hRets0
                                  ipm update intro
                                  rw [hPc0]
                                  ipm goal apply by hRetPost (MachineRegs.ofState sRet) hPres0 hSp0
                                  ipm frame!
                                unfold L1ExitRel L1TailRel
                                ipm enter as (hL | hR)
                                · ipm goal apply by hRetElim; ipm goal exact hL
                                · ipm goal apply by hRetElim; ipm goal exact hR)
                            ipm enter as [pers hEff, [pers hCtx, [hStep, [hFr, [hPd, [hSk, hWp]]]]]]
                            ipm have hMode consuming hEff by
      (show effErased ⊢ arm64ModeCtx .erased from AtomSep.effErased_to_channels)
                            ipm have pers hDecP consuming hCtx by hDecAt
                            ipm have hR consuming [hFr, hPd, hSk] by
                              (show (freeSlotsRes rb0.sp freeSlots ∗ frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize)) ⊢ R from Entails.refl _)
                            ipm have hWpF consuming [hR, hWp] by hFrame
                            ipm have hWpF consuming hWpF by cps_cast_entails
                              (fun a => wpOps arm64V4Arch .erased envCtx cfg a (fun out _ => onExit out) remOps env
                                (fun env' => wpTerm arm64V4Arch .erased envCtx blkId (fun b vs => R ∗ jump b vs)
                                  (fun rets => R ∗ postBupd rets) (fun rets => R ∗ postBupd rets) term env')) hCompat.2.2.1.symm
                            ipm goal apply by cps_wpAtEff_bupd_post
                            ipm goal apply by hTermStep
                            dsimp only [l1Ctx]; rw [arm64L0Machine_ditCtx_erased]
                            ipm frame!
                          · have hNonRet : ∀ vs, term ≠ .ret vs := fun vs hE => hIsRet ⟨vs, hE⟩
                            let falsePost : List Val → SepProp := fun _ => ⌜False⌝
                            have hFrame : (R ∗ wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) remOps env
                                (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')) ⊢
                                wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) remOps env
                                  (fun env' => wpTerm arm64V4Arch .erased envCtx blkId (fun b vs => R ∗ jump b vs)
                                    falsePost falsePost term env') := by
                              refine Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
                                (cps_arm64WpSyscall_frame_l .erased cfg (fun out _ => onExit out)) R remOps env _) ?_
                              refine wpOps_mono arm64V4Arch .erased envCtx cfg ab (fun _ _ h => h) remOps env fun env' => ?_
                              have hNonTail : ∀ sym ccId args, term ≠ .tailCall sym ccId args := fun sym ccId args hEq =>
                                cps_checkArm64Term_not_tailCall (hEq ▸ hTermChk)
                              have hNonTailInd : ∀ fp ccId args, term ≠ .tailCallInd fp ccId args := fun fp ccId args hEq =>
                                cps_checkArm64Term_not_tailCallInd (hEq ▸ hTermChk)
                              rw [cps_checkTermFreeSlots_wpTerm_nonRet hFreeTerm hNonRet hNonTail hNonTailInd envCtx blkId jump
                                postBupd tailPost falsePost falsePost env']
                              refine Entails.trans (wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump
                                falsePost falsePost R term env') ?_
                              exact wpTerm_mono arm64V4Arch .erased envCtx blkId
                                (fun _ _ => Entails.refl _)
                                (fun _ => by dsimp only [falsePost]; ipm enter as [_, pure hF]; exact False.elim hF)
                                (fun _ => by dsimp only [falsePost]; ipm enter as [_, pure hF]; exact False.elim hF) term env'
                            have hTermStep := hSim envCtx cfg fs falsePost falsePost (fun out _ => onExit out)
                              (fun b vs => R ∗ jump b vs) finalPost env [] s
                              (by
                                intro tgt tgtArgs tgtMb tr' s' hMem hGet
                                obtain ⟨bh, hBh, hAddr⟩ := cps_mcfgOfBase_getElem? (pl.atomAddr atom.id) fnEntry hints.blocks tgt tgtMb hGet
                                have hPerm := cps_checkTermFreeSlots_br_perm hFreeTerm hMem hBh
                                rw [hAddr]
                                dsimp only [R]
                                ipm enter as [_hL1, [hStep', [[hFr, [hPd, hSk]], hJ]]]
                                ipm have hStep' consuming hStep' by
                                  cps_entails_of_eq (cps_l1StepRel_tr_irrel cfg cc (fs.withSpOffset (blkSpOff tgt))
                                    (entryLocs tgt) (blkSaved tgt) (blkRet tgt) tgtArgs.reverse tr' [] s')
                                ipm have hFr consuming hFr by cps_entails_of_eq (cps_permSlots_sound rb0.sp hPerm)
                                ipm goal apply by hJump tgt bh tgtArgs fs s' hBh hCompat
                                dsimp only [entryLocs, blkSpOff, blkSaved, blkRet]
                                rw [hBh]
                                ipm frame!)
                              (by
                                intro pc'
                                have hFalseElim : L1RetRel arm64L0Machine .erased cfg cc fs falsePost pc' ⊢ finalPost pc' := by
                                  dsimp only [L1RetRel, falsePost]
                                  ipm enter as ⟨_, ⟨_, ⟨_, [_, [_, [_, [_, pure hF]]]]⟩⟩⟩
                                  exact False.elim hF
                                unfold L1ExitRel L1TailRel
                                ipm enter as (hL | hR)
                                · ipm goal apply by hFalseElim; ipm goal exact hL
                                · ipm goal apply by hFalseElim; ipm goal exact hR)
                            ipm enter as [pers hEff, [pers hCtx, [hStep, [hFr, [hPd, [hSk, hWp]]]]]]
                            ipm have hMode consuming hEff by
      (show effErased ⊢ arm64ModeCtx .erased from AtomSep.effErased_to_channels)
                            ipm have pers hDecP consuming hCtx by hDecAt
                            ipm have hR consuming [hFr, hPd, hSk] by
                              (show (freeSlotsRes rb0.sp freeSlots ∗ frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize)) ⊢ R from Entails.refl _)
                            ipm have hWpF consuming [hR, hWp] by hFrame
                            ipm have hWpF consuming hWpF by cps_cast_entails
                              (fun a => wpOps arm64V4Arch .erased envCtx cfg a (fun out _ => onExit out) remOps env
                                (fun env' => wpTerm arm64V4Arch .erased envCtx blkId (fun b vs => R ∗ jump b vs)
                                  falsePost falsePost term env')) hCompat.2.2.1.symm
                            ipm goal apply by hTermStep
                            dsimp only [l1Ctx]; rw [arm64L0Machine_ditCtx_erased]
                            ipm frame!
                        · rw [ite_eq_right hTerm] at hChk
                          cases hNrStep : checkCpsNoRelocStep cc (some (frameChunksLocalBaseOff hints.frameSize hints.chunks))
                              insn st freeSlots remOps with
                          | none => rw [hNrStep] at hChk; simp at hChk
                          | some res =>
                              rcases res with ⟨st', freeSlots', ops2⟩
                              rw [hNrStep] at hChk; dsimp only at hChk
                              exact hStepNoReloc off insn st st' freeSlots freeSlots' remOps ops2 fs env s
                                hBounds hRel hDec hSvcFn hNrStep hCompat
                                (fun s' env' => ih 0 (by omega) (off + 4) st' freeSlots' ops2 fs env' s' hChk hCompat)
                      · rw [ite_eq_right hSvcOk] at hChk; cases hChk
            · rw [ite_eq_right (by intro hD; exact hBounds (of_decide_eq_true hD))] at hChk
              cases hChk
    · -- `count = n + 2`
        intro off st freeSlots remOps fs env s hChk hCompat
        dsimp only [checkCpsBlockInsns] at hChk
        cases hAdrpChk : checkCpsAdrpAdd atom cc hints off st remOps with
        | some res =>
            rcases res with ⟨st', ops2⟩
            rw [hAdrpChk] at hChk; dsimp only at hChk
            let Mid : SepProp :=
              ∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
                  st'.locMap st'.savedMap st'.retState env' [] s' ∗
                wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env'
                  (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')
            have hOne := cps_checkAdrpAdd_step hCode hAlign hAdrpChk envCtx cfg fs env s
              (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')
              (fun pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8)⌝ ∗ Mid)
              hAdrp (by
                intro s' env'
                have hToMid : (L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
                    st'.locMap st'.savedMap st'.retState env' [] s' ∗
                  wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops2 env'
                    (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')) ⊢ Mid := by
                  dsimp only [Mid]
                  ipm enter as [hSt', hW']
                  ipm goal exists s', env'
                  ipm frame!
                exact Entails.trans hToMid cps_wpAtEff_done)
            ipm enter as [pers hEff, [pers hCtx, [hStep, [hFr, [hPd, [hSk, hWp]]]]]]
            ipm have hWp consuming hWp by cps_cast_entails
              (fun a => wpOps arm64V4Arch .erased envCtx cfg a (fun out _ => onExit out) remOps env
                (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env')) hCompat.2.2.1.symm
            ipm have hW1 consuming [hEff, hCtx, hStep, hWp] by hOne
            ipm have hBind consuming hW1 by cps_wpAtEffAt_bind_wand finalPost
            ipm goal apply hyp hBind
            dsimp only [Mid]
            ipm intro ⟨s', env', [hSt', hW']⟩
            ipm have hW' consuming hW' by cps_cast_entails
              (fun a => wpOps arm64V4Arch .erased envCtx cfg a (fun out _ => onExit out) ops2 env'
                (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump postBupd tailPost term env'')) hCompat.2.2.1
            ipm goal apply by ih n (by omega) (off + 8) st' freeSlots ops2 fs env' s' hChk hCompat
            ipm frame!
        | none =>
            rw [hAdrpChk] at hChk; dsimp only at hChk
            by_cases hBounds : off % 4 = 0 ∧ off + 4 ≤ atom.bytes.length
            · rw [ite_eq_left (decide_eq_true hBounds)] at hChk
              cases hRel : relocSiteAt atom.relocs off with
              | some r =>
                  rw [hRel] at hChk; dsimp only at hChk
                  cases remOps with
                  | nil => simp at hChk
                  | cons op ops2 =>
                      dsimp only at hChk
                      cases hNotPair : isInRelaxablePair atom off with
                      | false =>
                          rw [hNotPair, Bool.not_false, ite_eq_left rfl] at hChk
                          cases hCall : checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints off st op with
                          | none => rw [hCall] at hChk; simp at hChk
                          | some st' =>
                              rw [hCall] at hChk; dsimp only at hChk
                              exact hStepCall26 off st st' freeSlots op ops2 fs env s hCall hCompat
                                (fun fs' s' env' hCompat' =>
                                  ih (n + 1) (by omega) (off + 4) st' freeSlots ops2 fs' env' s' hChk hCompat')
                      | true =>
                          rw [hNotPair] at hChk; simp at hChk
              | none =>
                  rw [hRel] at hChk; dsimp only at hChk
                  cases hDec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) with
                  | none => rw [hDec] at hChk; simp at hChk
                  | some insn =>
                      rw [hDec] at hChk; dsimp only at hChk
                      by_cases hSvcOk : cpsSvcWordOk (Arm64.word32OfBytesLE atom.bytes off) insn = true
                      · rw [ite_eq_left hSvcOk] at hChk
                        have hSvcFn : insn = .system false 0#16 → Arm64.word32OfBytesLE atom.bytes off = svc0InstrWord := by
                          intro hEq; subst hEq; exact beq_iff_eq.mp hSvcOk
                        cases hNrStep : checkCpsNoRelocStep cc (some (frameChunksLocalBaseOff hints.frameSize hints.chunks))
                            insn st freeSlots remOps with
                        | none => rw [hNrStep] at hChk; simp at hChk
                        | some res =>
                            rcases res with ⟨st', freeSlots', ops2⟩
                            rw [hNrStep] at hChk; dsimp only at hChk
                            exact hStepNoReloc off insn st st' freeSlots freeSlots' remOps ops2 fs env s
                              hBounds hRel hDec hSvcFn hNrStep hCompat
                              (fun s' env' => ih (n + 1) (by omega) (off + 4) st' freeSlots' ops2 fs env' s' hChk hCompat)
                      · rw [ite_eq_right hSvcOk] at hChk; cases hChk
            · rw [ite_eq_right (by intro hD; exact hBounds (of_decide_eq_true hD))] at hChk
              cases hChk

private theorem cps_checkCpsBlocksAux_getElem? (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : CpsAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block) (idx : Nat)
      (h : Arm64AtomBlockHint) (b : V4Block),
      checkCpsBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      hs[idx]? = some h → bs[idx]? = some b →
      checkCpsBlock atom ccTable cc hints mcfg0 initFreeSlots h b = true
  | [], [], _, _, _, _, hH, _ => by simp at hH
  | _ :: _, [], _, _, _, hChk, _, _ => by simp [checkCpsBlocksAux] at hChk
  | [], _ :: _, _, _, _, hChk, _, _ => by simp [checkCpsBlocksAux] at hChk
  | h0 :: hs, b0 :: bs, 0, h, b, hChk, hH, hB => by
      simp only [checkCpsBlocksAux, Bool.and_eq_true] at hChk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hH hB
      subst hH; subst hB; exact hChk.1
  | _ :: hs, _ :: bs, idx + 1, h, b, hChk, hH, hB => by
      simp only [checkCpsBlocksAux, Bool.and_eq_true] at hChk
      exact cps_checkCpsBlocksAux_getElem? atom ccTable cc hints mcfg0 initFreeSlots
        hs bs idx h b hChk.2 hH hB

private theorem cps_checkCpsBlocksAux_length (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : CpsAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkCpsBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      hs.length = bs.length
  | [], [], _ => rfl
  | _ :: _, [], hChk => by simp [checkCpsBlocksAux] at hChk
  | [], _ :: _, hChk => by simp [checkCpsBlocksAux] at hChk
  | _ :: hs, _ :: bs, hChk => by
      simp only [checkCpsBlocksAux, Bool.and_eq_true] at hChk
      simp [cps_checkCpsBlocksAux_length atom ccTable cc hints mcfg0 initFreeSlots hs bs hChk.2]

private theorem cps_entrySaved_interp (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) :
    ∀ (pm : PreservedMap Arm64Loc),
      (pm.all fun (_, st) => match st with | .inReg => true | .spilled _ _ => false) = true →
      emp ⊢ PreservedMap.interp arm64L0Machine
        { entrySp := rb0.sp, spOffset := 0, ab := ab, retAddr := rb0.x30,
          savedPreserved := Arm64Loc.readMachineRegs rb0 }
        pm { rb0.applyToState (default : _root_.Arm64.State) with tpidrEl0 := tls }
  | [], _ => Entails.refl _
  | (l, st) :: rest, hAll => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      cases st with
      | spilled _ _ => cases hAll.1
      | inReg =>
          dsimp only [PreservedMap.interp, PreservedMap.entryRes]
          ipm enter as _
          ipm goal split left []
          · ipm goal pure
            have hRd : Arm64Loc.readLoc { rb0.applyToState (default : _root_.Arm64.State) with tpidrEl0 := tls } l =
                Arm64Loc.readMachineRegs rb0 l := by
              have h1 := arm64ApplyRegs_readLoc rb0 (default : _root_.Arm64.State) l
              simpa [arm64ApplyRegs, Arm64Loc.readLoc] using h1
            exact hRd
          · ipm goal apply by cps_entrySaved_interp rb0 ab tls rest hAll.2
            ipm frame!

private theorem cps_entryRet_interp (cc : CallConv Arm64Loc) (rb0 : MachineRegs)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (hCcNoRetSlot : cc.callerReturnSlot = false) :
    emp ⊢ retAddrRes arm64L0Machine cc
      { entrySp := rb0.sp, spOffset := 0, ab := ab, retAddr := rb0.x30,
        savedPreserved := Arm64Loc.readMachineRegs rb0 }
      .inReg { rb0.applyToState (default : _root_.Arm64.State) with tpidrEl0 := tls } := by
  unfold retAddrRes
  simp only [hCcNoRetSlot, Bool.false_eq_true, ↓reduceIte, arm64L0Machine]
  ipm enter as _
  ipm goal pure
  have h1 := arm64ApplyRegs_readLoc rb0 default .x30
  simpa [arm64ApplyRegs, Arm64Loc.readLoc, Arm64Loc.readMachineRegs, Arm64Loc.x30,
    MachineRegs.readGpr] using h1

/-! ## Top-Level CPS / EH / Landing-Pad Soundness Theorems -/

/-- Soundness of `checkCpsAtom`: lowers a V4 `wpFnTerm` proof (supporting arbitrary `entryOff`,
    relaxable `ADRP+ADD` relocations, 32-bit `BFXIL`, normal `.call26` callees, noreturn CPS
    `.call26` calls exposing the caller's saved unwind frame, and dual-exit invoke
    `.call26` calls with landing pads) directly to AArch64 machine `Reaches` at
    `pl.atomAddr atom.id + hints.entryOff`. -/
theorem cpsAtom_reaches_of_wp {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : CpsAtomHints} {fn : V4Fn}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {rb0 : MachineRegs} {cap : Nat}
    {retPost tailPost : List Val → SepProp} {finalPost : BitVec 64 → SepProp}
    (hChk : checkCpsAtom atom ccTable cc hints fn = true)
    (hCcNoRetSlot : cc.callerReturnSlot = false)
    (hPresCC : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSpAl : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + hints.maxCalleeStack ≤ cap)
    (hAdrp : ∀ d ∈ hints.adrpSyms,
      envCtx.symAddr d.sym + BitVec.ofInt 64 d.addend = pl.resolveTarget d.target d.addend)
    (hNoWeakCallees : ∀ c ∈ hints.callees, pl.isUndefWeakTarget c.target = false)
    (hCallees : ∀ c ∈ hints.callees, ∀ calleeCc sig spec,
      ccTable.lookup c.ccId = some calleeCc →
      callConvToCallSig? calleeCc c.stackNeed c.flavor = some sig →
      arm64V4Arch.hasCall envCtx c.sym c.ccId spec →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget c.target c.addend) (V4CallSpec.toCallSpec sig spec))
    (hNoWeakCps : ∀ d ∈ hints.cpsCalls, pl.isUndefWeakTarget d.target = false)
    (hCpsCalls : ∀ d ∈ hints.cpsCalls,
      CpsNoreturnCallOk onExit atom pl ctx hints envCtx cfg rb0 cap tailPost finalPost d)
    (hNoWeakInv : ∀ d ∈ hints.invokes, pl.isUndefWeakTarget d.target = false)
    (hInvokes : ∀ d ∈ hints.invokes,
      CpsInvokeCallOk onExit atom pl ctx hints envCtx cfg rb0 cap d)
    (hRetPost : ∀ (rb' : MachineRegs),
      CalleeSavedPreserved rb0 rb' → rb'.sp = rb0.sp →
      (regsOwn rb' ∗ tpidrOwn .discarded cfg.tlsBase ∗ StackBelow rb0.sp cap ∗
       retPost (cc.retLocs.map (Arm64Loc.readMachineRegs rb'))) ⊢ finalPost rb0.x30) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 hints.entryOff)
      (ctx ∗ regsOwn rb0 ∗ tpidrOwn .discarded cfg.tlsBase ∗ StackBelow rb0.sp cap ∗
       (allocaRes fn.allocas (frameChunksAb rb0.sp hints.frameSize hints.chunks) -∗
         wpFnTerm arm64V4Arch .erased envCtx cfg fn
           (frameChunksAb rb0.sp hints.frameSize hints.chunks)
           (fun rets => |==> (allocaRes fn.allocas (frameChunksAb rb0.sp hints.frameSize hints.chunks) ∗ retPost rets))
           tailPost (fun out _ => onExit out)
           (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0))))
      finalPost := by
  unfold checkCpsAtom checkCpsAtomHeader at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAlign, hFrameAl⟩, hEntrySp0⟩, hFrameBytes⟩, hChunksAllocas⟩, _hSpills⟩,
    hArgNodup⟩, hEntrySavedOk⟩, hEntryRetOk⟩, hEntryBlk⟩, hBlocksOk⟩ := hChk
  cases hBh0 : hints.blocks[fn.entry]? with
  | none => rw [hBh0] at hEntryBlk; simp at hEntryBlk
  | some bh0 =>
      rw [hBh0] at hEntryBlk
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hEntryBlk
      obtain ⟨⟨⟨⟨⟨⟨hBh0Live, hBh0Off⟩, hBh0SpOff⟩, hBh0Lm⟩, hBh0Saved⟩, hBh0Ret⟩, hBh0Free⟩ := hEntryBlk
      have hBh0Lm' : bh0.entryLocs = @LocMap.ofParams Arm64Loc arm64LocDecEq hints.entryArgLocs :=
        cps_arm64LocMapEq_sound hBh0Lm
      have hBh0Saved' : bh0.saved = hints.entrySaved := cps_arm64SavedMapEq_sound hBh0Saved
      have hBh0Ret' : bh0.retState = hints.entryRetState := (cps_savedLocState_beq_iff _ _).mp hBh0Ret
      have hEntryRetInReg : hints.entryRetState = .inReg := by
        cases hR : hints.entryRetState with
        | inReg => rfl
        | spilled _ _ => rw [hR] at hEntryRetOk; cases hEntryRetOk
      have hEntrySavedInReg : (hints.entrySaved.all fun (_, st) =>
          match st with | .inReg => true | .spilled _ _ => false) = true := by
        rw [List.all_eq_true] at hEntrySavedOk ⊢
        intro p hp
        have h1 := hEntrySavedOk p hp
        rcases p with ⟨l, st⟩
        cases st with
        | inReg => rfl
        | spilled _ _ => simp at h1
      let ab := frameChunksAb rb0.sp hints.frameSize hints.chunks
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let postBupd : List Val → SepProp := fun rets => |==> (allocaRes fn.allocas ab ∗ retPost rets)
      have hFrameLeCap : hints.frameSize ≤ cap := Nat.le_trans (Nat.le_add_right _ _) hCap
      refine cps_wpAtEff_to_reaches ?_
      ipm enter as [pers hEff, [pers hCtx, [hRegs0, [pers hTp0, [hStk0, hWpWand]]]]]
      ipm have [pure hFrameLeSp, [hStkRem, hUninit]] consuming hStk0 by
        stackBelow_alloc (frame := hints.frameSize) hFrameLeCap
      ipm have [hAlloca0, [hPad0, hFree0]] consuming hUninit by
        cps_frameChunks_split rb0.sp hints.frameSize hints.chunks fn.allocas hFrameBytes hChunksAllocas hFrameLeSp
      ipm have hWpFn from hyp hWpWand with [hyp hAlloca0]
      -- Coinductive / Knaster-Tarski invariant `Φ` over all blocks via `wpBlockTerm_ind`
      let Φ0 : BlockId → List Val → SepProp := fun b vs =>
        ∀ₛ bh : Arm64AtomBlockHint, ∀ₛ fs : FrameState Arm64Loc, ∀ₛ s : _root_.Arm64.State,
          ⌜hints.blocks[b]? = some bh ∧ CpsFsCompat rb0 ab fs⌝ -∗
          (L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset bh.spOff)
             bh.entryLocs bh.saved bh.retState vs.reverse [] s ∗
           freeSlotsRes rb0.sp bh.freeSlots ∗
           frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
           StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize)) -∗
          WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) finalPost
      let Φ : BlockId → List Val → SepProp := fun b vs =>
        (effErased ∗ ctx) -∗ Φ0 b vs
      have hStepInd : ∀ b vs,
          wpBlockStep arm64V4Arch .erased envCtx cfg fn ab postBupd tailPost
            (fun out _ => onExit out) Φ b vs ⊢ Φ b vs := by
        intro b vs
        dsimp only [wpBlockStep]
        cases hBlk : fn.blocks[b]? with
        | none =>
            dsimp only
            ipm enter as pure hF; exact False.elim hF
        | some blk =>
            dsimp only
            have hPush : ((effErased ∗ ctx) ∗
                wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) blk.ops vs.reverse
                  (fun env' => wpTerm arm64V4Arch .erased envCtx b Φ postBupd tailPost blk.term env')) ⊢
                wpOps arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out) blk.ops vs.reverse
                  (fun env' => wpTerm arm64V4Arch .erased envCtx b Φ0 postBupd tailPost blk.term env') := by
              refine Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx cfg ab (fun out _ => onExit out)
                (cps_arm64WpSyscall_frame_l .erased cfg (fun out _ => onExit out)) (effErased ∗ ctx) blk.ops vs.reverse _) ?_
              refine wpOps_mono arm64V4Arch .erased envCtx cfg ab (fun _ _ h => h) blk.ops vs.reverse fun env' => ?_
              refine Entails.trans (wpTerm_frame_l arm64V4Arch .erased envCtx b Φ postBupd tailPost (effErased ∗ ctx) blk.term env') ?_
              exact wpTerm_mono arm64V4Arch .erased envCtx b
                (fun b' vs' => by
                  dsimp only [Φ]
                  ipm enter as [[pers hE, pers hC], hW]
                  ipm have hEC consuming [hE, hC] by Entails.refl (effErased ∗ ctx)
                  ipm have h0 from hyp hW with [hyp hEC]
                  ipm goal exact h0)
                (fun _ => by ipm enter as [_, hP]; ipm goal exact hP)
                (fun _ => by ipm enter as [_, hP]; ipm goal exact hP)
                blk.term env'
            ipm enter as [_, hOps]
            ipm goal apply by (show ((effErased ∗ ctx) -∗ Φ0 b vs) ⊢ Φ b vs from Entails.refl _)
            ipm intro [pers hEffI, pers hCtxI]
            ipm have hEC consuming [hEffI, hCtxI] by Entails.refl (effErased ∗ ctx)
            ipm have hOps0 consuming [hEC, hOps] by hPush
            ipm goal apply by
              (show (∀ₛ bh : Arm64AtomBlockHint, ∀ₛ fs : FrameState Arm64Loc, ∀ₛ s : _root_.Arm64.State,
                ⌜hints.blocks[b]? = some bh ∧ CpsFsCompat rb0 ab fs⌝ -∗
                (L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset bh.spOff)
                   bh.entryLocs bh.saved bh.retState vs.reverse [] s ∗
                 freeSlotsRes rb0.sp bh.freeSlots ∗
                 frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                 StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize)) -∗
                WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) finalPost) ⊢
                Φ0 b vs from Entails.refl _)
            ipm intro bh, fs, s, pure hPair, [hStep, [hFr, [hPd, hSk]]]
            obtain ⟨hBh, hCompat⟩ := hPair
            have hBlkOk : checkCpsBlock atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                initFreeSlots bh blk = true :=
              cps_checkCpsBlocksAux_getElem? atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                initFreeSlots hints.blocks fn.blocks b bh blk hBlocksOk hBh hBlk
            unfold checkCpsBlock at hBlkOk
            by_cases hDead : bh.dead = true
            · rw [ite_eq_left hDead] at hBlkOk
              simp only [Bool.and_eq_true, List.isEmpty_iff] at hBlkOk
              obtain ⟨hOpsNil, hUnreach⟩ := hBlkOk
              cases hTermB : blk.term with
              | unreachable =>
                  rw [hOpsNil, hTermB] at *
                  dsimp only [wpOps, wpTerm] at *
                  ipm have pure hF from hyp hOps0
                  exact False.elim hF
              | _ => rw [hTermB] at hUnreach; cases hUnreach
            · rw [ite_eq_right hDead] at hBlkOk
              have hJumpΦ : ∀ (tgt : BlockId) (bhT : Arm64AtomBlockHint) (tgtArgs : List Val)
                  (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State),
                  hints.blocks[tgt]? = some bhT →
                  CpsFsCompat rb0 ab fs' →
                  (L1StepRel arm64L0Machine .erased cfg cc (fs'.withSpOffset bhT.spOff)
                     bhT.entryLocs bhT.saved bhT.retState tgtArgs.reverse [] s' ∗
                   freeSlotsRes rb0.sp bhT.freeSlots ∗
                   frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                   StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                   Φ0 tgt tgtArgs) ⊢
                  WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bhT.off) finalPost := by
                intro tgt bhT tgtArgs fs' s' hBhT hCompat'
                ipm enter as [hStT, [hFrT, [hPdT, [hSkT, hPhi]]]]
                ipm have hPhi consuming hPhi by
                  (show Φ0 tgt tgtArgs ⊢
                    (∀ₛ bh : Arm64AtomBlockHint, ∀ₛ fs : FrameState Arm64Loc, ∀ₛ s : _root_.Arm64.State,
                      ⌜hints.blocks[tgt]? = some bh ∧ CpsFsCompat rb0 ab fs⌝ -∗
                      (L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset bh.spOff)
                         bh.entryLocs bh.saved bh.retState tgtArgs.reverse [] s ∗
                       freeSlotsRes rb0.sp bh.freeSlots ∗
                       frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                       StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize)) -∗
                      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) finalPost)
                    from Entails.refl _)
                ipm have hRes from hyp hPhi with [val bhT, val fs', val s', proof ⟨hBhT, hCompat'⟩]
                ipm goal apply hyp hRes
                ipm frame!
              ipm goal apply by cps_checkCpsBlockInsns_sound (blkId := b) hCode hVen hAlign hFrameAl
                hCcNoRetSlot hPresCC hSpAl hCap hFrameLeSp hFrameBytes hChunksAllocas
                hAdrp hNoWeakCallees hCallees hNoWeakCps hCpsCalls hNoWeakInv hInvokes
                hRetPost hJumpΦ blk.term bh.insnsLen bh.off
                { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                  retState := bh.retState, spills := hints.spills }
                bh.freeSlots blk.ops fs vs.reverse s hBlkOk hCompat
              ipm frame!
      have hPhiEntry : wpFnTerm arm64V4Arch .erased envCtx cfg fn ab postBupd tailPost
          (fun out _ => onExit out) (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0)) ⊢
          Φ fn.entry (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0)) :=
        wpBlockTerm_ind arm64V4Arch .erased envCtx cfg fn ab postBupd tailPost
          (fun out _ => onExit out) Φ hStepInd fn.entry (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0))
      ipm have hPhiW consuming hWpFn by hPhiEntry
      ipm have hPhiW consuming hPhiW by
        (show Φ fn.entry (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0)) ⊢
          ((effErased ∗ ctx) -∗ Φ0 fn.entry (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0)))
          from Entails.refl _)
      ipm have hEC0 consuming [hEff, hCtx] by Entails.refl (effErased ∗ ctx)
      ipm have hPhi0 from hyp hPhiW with [hyp hEC0]
      ipm have hPhi0 consuming hPhi0 by
        (show Φ0 fn.entry (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0)) ⊢
          (∀ₛ bh : Arm64AtomBlockHint, ∀ₛ fs : FrameState Arm64Loc, ∀ₛ s : _root_.Arm64.State,
            ⌜hints.blocks[fn.entry]? = some bh ∧ CpsFsCompat rb0 ab fs⌝ -∗
            (L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset bh.spOff)
               bh.entryLocs bh.saved bh.retState (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0)).reverse [] s ∗
             freeSlotsRes rb0.sp bh.freeSlots ∗
             frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
             StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize)) -∗
            WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) finalPost)
          from Entails.refl _)
      let fs0 : FrameState Arm64Loc :=
        { entrySp := rb0.sp, spOffset := 0, ab := ab, retAddr := rb0.x30,
          savedPreserved := Arm64Loc.readMachineRegs rb0 }
      let s0 : _root_.Arm64.State := { rb0.applyToState (default : _root_.Arm64.State) with tpidrEl0 := cfg.tlsBase }
      have hCompat0 : CpsFsCompat rb0 ab fs0 := cpsFsCompat_entry rb0 ab
      have hArgs0 : hints.entryArgLocs.map (Arm64Loc.readLoc s0) =
          hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0) := by
        congr 1; funext l
        have h1 := arm64ApplyRegs_readLoc rb0 (default : _root_.Arm64.State) l
        simpa [s0, arm64ApplyRegs, Arm64Loc.readLoc] using h1
      have hMatch0 : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          (@LocMap.ofParams Arm64Loc arm64LocDecEq hints.entryArgLocs)
          (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0)).reverse s0 :=
        @LocMap.envMatches_ofParams _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          hints.entryArgLocs (hints.entryArgLocs.map (Arm64Loc.readMachineRegs rb0)) s0
          (cps_arm64LocsNodup_sound hArgNodup) hArgs0
      have hSp0 : s0.sp = (fs0.withSpOffset bh0.spOff).currentSp := by
        have h1 : bh0.spOff = 0 := hBh0SpOff.trans hEntrySp0
        simp [s0, fs0, FrameState.withSpOffset, FrameState.currentSp, MachineRegs.applyToState,
          h1, intToBv64]
      have hOfS0 : MachineRegs.ofState s0 = rb0 := by
        have h1 := MachineRegs.ofState_applyToState rb0 (default : _root_.Arm64.State)
        simpa [s0, MachineRegs.ofState] using h1
      ipm have hPm0 by cps_entrySaved_interp rb0 ab cfg.tlsBase hints.entrySaved hEntrySavedInReg
      ipm have hRet0 by cps_entryRet_interp cc rb0 ab cfg.tlsBase hCcNoRetSlot
      ipm have hFree0 consuming hFree0 by cps_entails_of_eq (cps_permSlots_sound rb0.sp hBh0Free).symm
      rw [← hBh0Off]
      ipm have hGoal from hyp hPhi0 with [val bh0, val fs0, val s0, proof ⟨hBh0, hCompat0⟩]
      ipm goal apply hyp hGoal
      ipm goal split right [hFree0, hPad0, hStkRem]
      · rw [cps_l1StepRel_eq]
        ipm goal split
        · ipm goal pure
          refine ⟨?_, hSp0, rfl⟩
          rw [hBh0Lm']; exact hMatch0
        · have hBh0Sp0 : bh0.spOff = 0 := hBh0SpOff.trans hEntrySp0
          rw [hOfS0, hBh0Sp0, hBh0Saved', hBh0Ret', hEntryRetInReg]
          ipm frame!
      · ipm frame!

/-- Convenience wrapper deriving a standard `AbiCallOk ... .sysv` contract for a returning
    function with `hints.entryOff = 0` and `hints.entryArgLocs = cc.argLocs` (e.g., a caller
    containing dual-exit invokes and landing pads), automatically discharging `tpidrOwn .discarded`
    via `reaches_elim_tpidr_discarded`. -/
theorem cpsAtom_abiCallOk_of_wp {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : CpsAtomHints} {fn : V4Fn}
    {envCtx : Arm64EnvCtx} {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)]
    [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hChk : checkCpsAtom atom ccTable cc hints fn = true)
    (hEntryOff : hints.entryOff = 0)
    (hEntryArgs : hints.entryArgLocs = cc.argLocs)
    (hNoCps : hints.cpsCalls = [])
    (hCcNoRetSlot : cc.callerReturnSlot = false)
    (hPresCC : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hAdrp : ∀ d ∈ hints.adrpSyms,
      envCtx.symAddr d.sym + BitVec.ofInt 64 d.addend = pl.resolveTarget d.target d.addend)
    (hNoWeakCallees : ∀ c ∈ hints.callees, pl.isUndefWeakTarget c.target = false)
    (hCallees : ∀ c ∈ hints.callees, ∀ calleeCc sig cspec,
      ccTable.lookup c.ccId = some calleeCc →
      callConvToCallSig? calleeCc c.stackNeed c.flavor = some sig →
      arm64V4Arch.hasCall envCtx c.sym c.ccId cspec →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget c.target c.addend) (V4CallSpec.toCallSpec sig cspec))
    (hNoWeakInv : ∀ d ∈ hints.invokes, pl.isUndefWeakTarget d.target = false)
    (hInvokes : ∀ (tp : BitVec 64) (rb0 : MachineRegs) (cap : Nat),
      rb0.sp.toNat % 16 = 0 → hints.frameSize + hints.maxCalleeStack ≤ cap →
      ∀ d ∈ hints.invokes,
        CpsInvokeCallOk onExit atom pl ctx hints envCtx { tlsBase := tp } rb0 cap d)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
        (fun _ => ⌜False⌝) (fun out _ => onExit out) args) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (V4CallSpec.toAbiSpec cc (hints.frameSize + hints.maxCalleeStack) spec) .sysv := by
  intro rb cap hSpAl hCap
  dsimp only [V4CallSpec.toAbiSpec] at hCap ⊢
  refine reaches_elim_tpidr_discarded fun tp => ?_
  have hReach := cpsAtom_reaches_of_wp (onExit := onExit) (atom := atom) (pl := pl) (ctx := ctx)
    (ccTable := ccTable) (cc := cc) (hints := hints) (fn := fn)
    (envCtx := envCtx) (cfg := { tlsBase := tp }) (rb0 := rb) (cap := cap)
    (retPost := spec.post (readCallConvArgs cc rb))
    (tailPost := fun _ => ⌜False⌝)
    (finalPost := fun pc' =>
      (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) ∗
      tpidrOwn .discarded tp)
    hChk hCcNoRetSlot hPresCC hCode hVen hSpAl hCap hAdrp
    hNoWeakCallees hCallees
    (by intro d hd; rw [hNoCps] at hd; cases hd)
    (by intro d hd; rw [hNoCps] at hd; cases hd)
    hNoWeakInv (hInvokes tp rb cap hSpAl hCap)
    (by
      intro rb' hPres _hSpEq
      ipm enter as [hR', [pers hTp', [hS', hP']]]
      ipm goal split right [hTp']
      · ipm goal split
        · ipm goal pure; rfl
        · ipm goal exists rb'
          ipm goal split
          · ipm goal pure; exact hPres
          · ipm frame!
      · ipm goal exact hTp')
  rw [hEntryOff, BitVec.add_zero] at hReach
  refine Reaches.conseq ?_ (fun _ => Entails.refl _) hReach
  ipm enter as [[pers hC, [hR, [hS, hPre]]], pers hTp]
  ipm goal split left [hC]
  · ipm goal exact hC
  · ipm goal split left [hR]
    · ipm goal exact hR
    · ipm goal split left [hTp]
      · ipm goal exact hTp
      · ipm goal split left [hS]
        · ipm goal exact hS
        · ipm intro hAll
          rw [hEntryArgs]
          ipm goal apply by hWp tp (readCallConvArgs cc rb) (frameChunksAb rb.sp hints.frameSize hints.chunks)
          ipm frame!

end ProofLib.Arm64.V4
