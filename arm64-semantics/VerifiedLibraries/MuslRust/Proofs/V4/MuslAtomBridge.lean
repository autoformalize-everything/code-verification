/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Core.Lo12Reloc
public import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomRules
import ProofLib.Arm64.V4.Arm64Rules
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Core.ObjUnit
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.WP.Refinement
import ProofLib.Effects.Hoare
import ProofLib.IPM
import ProofLib.Logic.ABI
import ProofLib.Sep.Tactics

/-!
# MuslRust Placement-Generic V4 `CodeAtom` Bridge (`MuslAtomBridge`)

Zero-TCB placement-generic Cert 1 `CodeAtom` bridge layered strictly on top of
`ProofLib.Arm64.V4.*` and `VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomRules`.

Extends `Arm64AtomBridge` with:
1. Returning and exiting `SVC #0` (`checkMuslAtomSvcCall`, `checkMuslAtomSvcExiting`) for
   arbitrary polymorphic `onExit : ProcessOutcome → Prop`,
2. Standalone `.adrpHi21`, `.addLo12`, `.ldst{8,16,32,64}Lo12`, and both adjacent and
   interleaved GOT loads (`.adrGotPage` + `.ld64GotLo12Nc`),
3. Indirect calls (`BLR` → `Op.callInd`) and indirect tail calls (`BR` → `Term.tailCallInd`),
4. 32-bit `STXR`/`STLXR` (`.W32`), `MRS Xt, DCZID_EL0`, and `DC ZVA, Xt`,
5. `MuslFrameChunksAbLayout` exposing `sp0.toNat % 16 = 0 ∧ frameSize ≤ sp0.toNat ∧ stackNeed ≤ sp0.toNat`
   so stack alloca pointers are provably non-null (`ab i ≠ 0#64`),
6. Both `tpidr`-threading (`muslAtomBridge_abiLowerSoundTermTpidr{With,WithFrame,Mod16,}`) and
   `tpidr`-eliminating (`muslAtomBridge_abiLowerSoundNoTpidr{With,WithFrame}`) soundness theorems.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open AsmCore (leBytes32)
open AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open Arm64 (Instr Reg RegWidth MemWidth word32OfBytesLE)

public section

/-! ## 1. Stack Layout Invariant & Extended Checkers -/

/-- Pure stack-layout invariant exposed by `muslAtomBridge_abiLowerSoundTermTpidrWith`:
    `ab` is `frameChunksAb sp0 frameSize chunks` for a 16-byte-aligned entry stack pointer
    `sp0` satisfying both `frameSize ≤ sp0.toNat` and `stackNeed ≤ sp0.toNat`, ensuring
    non-wrapping stack arithmetic and non-null stack alloca pointers. -/
@[expose] def MuslFrameChunksAbLayout (frameSize stackNeed : Nat) (chunks : List FrameChunk)
    (ab : AllocaId → BitVec 64) : Prop :=
  ∃ sp0 : BitVec 64,
    sp0.toNat % 16 = 0 ∧
    frameSize ≤ sp0.toNat ∧
    stackNeed ≤ sp0.toNat ∧
    ab = frameChunksAb sp0 frameSize chunks

/-- Forget the stack-bound inequalities to recover `FrameChunksAbLayout`. -/
theorem MuslFrameChunksAbLayout.to_frameChunksAbLayout {frameSize stackNeed : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : MuslFrameChunksAbLayout frameSize stackNeed chunks ab) :
    FrameChunksAbLayout frameSize chunks ab := by
  rcases h with ⟨sp0, hAl, _, _, hEq⟩
  exact ⟨sp0, hAl, hEq⟩

/-- Any local alloca slot at strictly positive offset above `sp0 - frameSize` is non-null. -/
theorem MuslFrameChunksAbLayout.alloca_ne_zero {frameSize stackNeed : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : MuslFrameChunksAbLayout frameSize stackNeed chunks ab) (slot : AllocaId)
    (hPos : -(frameSize : Int) < frameChunkAllocaOff frameSize chunks slot)
    (hUpper : frameChunkAllocaOff frameSize chunks slot ≤ 0) :
    ab slot ≠ 0#64 := by
  rcases h with ⟨sp0, _, hFLe, _, rfl⟩
  intro hZero
  have hToNat : (frameChunksAb sp0 frameSize chunks slot).toNat = 0 := by
    rw [hZero]; rfl
  simp only [frameChunksAb, intToBv64, BitVec.toNat_add, BitVec.toNat_ofInt] at hToNat
  simp only [frameChunkAllocaOff] at hPos hUpper
  have hSpLt : sp0.toNat < 2 ^ 64 := sp0.isLt
  let off : Int := (frameChunkAllocaOffAux (-(frameSize : Int)) slot chunks).getD (-(frameSize : Int))
  change (sp0.toNat + (off % ((2 ^ 64 : Nat) : Int)).toNat) % 2 ^ 64 = 0 at hToNat
  change -(frameSize : Int) < off at hPos
  change off ≤ 0 at hUpper
  have hOff : (off % ((2 ^ 64 : Nat) : Int)).toNat =
      if off = 0 then 0 else (2 ^ 64 : Nat) - (-off).toNat := by
    split <;> omega
  rw [hOff] at hToNat
  split at hToNat <;> omega

/-- Check an indirect `BLR rn` call at byte offset `off` against `hints.indCalls` and `ccTable`,
    lowering to `Op.callInd targetVar ccId argVars`. -/
@[expose] def checkMuslAtomBlr (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (off : Nat) (insn : Instr)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match insn, remOps with
  | .blr rn, .callInd targetVar ccId argVars :: rest =>
      match arm64GprLoc? rn with
      | none => none
      | some rnLoc =>
          match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
          | none => none
          | some rnVar =>
              match hints.indCalls.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
              | none => none
              | some desc =>
                  match ccTable.lookup ccId with
                  | none => none
                  | some calleeCc =>
                      if (targetVar == rnVar) &&
                         !calleeCc.callerReturnSlot &&
                         decide (calleeCc.stackAlign = 16) &&
                         decide (st.spOffset = -(hints.frameSize : Int)) &&
                         decide (desc.stackNeed ≤ hints.maxCalleeStack) &&
                         (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                         !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                         checkLocsVars st.locMap calleeCc.argLocs argVars &&
                         @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                           st.retState [Arm64Loc.x30] &&
                         arm64SavedOkAcrossFnSpecCall st.savedMap &&
                         arm64V8To15InReg st.savedMap then
                        some ({ st with locMap := arm64AtomCallNextLocMap st.locMap calleeCc }, rest)
                      else none
  | _, _ => none

/-- Check an indirect tail-call `BR rn` terminator at byte offset `off` against `hints.indCalls`
    and `ccTable`, lowering to `Term.tailCallInd targetVar ccId argVars`. -/
@[expose] def checkMuslAtomTailBr (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (off : Nat) (insn : Instr)
    (st : Arm64StepState) (remOps : List Op) (term : Term) : Bool :=
  match insn, remOps, term with
  | .br rn, [], .tailCallInd targetVar ccId argVars =>
      match arm64GprLoc? rn with
      | none => false
      | some rnLoc =>
          match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
          | none => false
          | some rnVar =>
              match hints.indCalls.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
              | none => false
              | some desc =>
                  match ccTable.lookup ccId with
                  | none => false
                  | some calleeCc =>
                      (targetVar == rnVar) &&
                      !(hints.chunks.any fun | .localAlloca _ _ => true | _ => false) &&
                      !cc.callerReturnSlot &&
                      !calleeCc.callerReturnSlot &&
                      decide (calleeCc.stackAlign = 16) &&
                      decide (st.spOffset = 0) &&
                      decide (desc.stackNeed ≤ hints.frameSize + hints.maxCalleeStack) &&
                      (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                      SavedLocState.beq st.retState .inReg &&
                      arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                      arm64LocListEq calleeCc.retLocs cc.retLocs &&
                      checkLocsVars st.locMap calleeCc.argLocs argVars
  | _, _, _ => false

/-- Check that every successor edge in `term` preserves `freeSlots` (up to permutation) and
    restores all `initFreeSlots` on `ret`, `tailCall`, and `tailCallInd`. -/
@[expose] def checkMuslTermFreeSlots (blocks : List Arm64AtomBlockHint) (initFreeSlots : List Int)
    (freeSlots : List Int) (term : Term) : Bool :=
  match term with
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ => permSlots freeSlots initFreeSlots
  | .br tgt _ =>
      match blocks[tgt]? with
      | some h => permSlots freeSlots h.freeSlots
      | none => false
  | .condBr _ tBlk _ eBlk _ =>
      match blocks[tBlk]?, blocks[eBlk]? with
      | some ht, some he => permSlots freeSlots ht.freeSlots && permSlots freeSlots he.freeSlots
      | _, _ => false
  | .unreachable => true
  | _ => false

/-- Check one non-relocated non-terminator step in a MuslRust atom: returning `SVC #0`,
    indirect `BLR`, `MRS DCZID_EL0`, `DC ZVA`, 32-bit `STXR`/`STLXR`, or standard
    `checkArm64AtomNoRelocStep`. -/
@[expose] def checkMuslAtomNoRelocStep (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (curOff : Nat) (insn : Instr)
    (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op) :
    Option (Arm64StepState × List Int × List Op) :=
  match (if insn == .system false 0#16 then checkMuslAtomSvcCall cc hints curOff st remOps else none) with
  | some (st', opsRest) => some (st', freeSlots, opsRest)
  | none =>
  match checkMuslAtomBlr ccTable cc hints curOff insn st remOps with
  | some (st', opsRest) => some (st', freeSlots, opsRest)
  | none =>
  match checkMuslMrsDczidInsn cc insn st remOps with
  | some (st', opsRest) => some (st', freeSlots, opsRest)
  | none =>
  match checkMuslDcZvaInsn insn st remOps with
  | some (st', opsRest) => some (st', freeSlots, opsRest)
  | none =>
  match checkMuslStxr32Insn cc insn st remOps with
  | some (st', opsRest) => some (st', freeSlots, opsRest)
  | none =>
    checkArm64AtomNoRelocStep cc (some (frameChunksLocalBaseOff hints.frameSize hints.chunks))
      insn st freeSlots remOps

/-- Check a relocated 2-instruction `ADRP + ADD` pair at `off` against `hints.dataRefs`,
    lowering to `[.pure (.symAddr sym symAddend) []]`. Handles both unrelaxed `ADRP + ADD`
    and linker-relaxed `NOP + ADR` encodings via `relaxableAdrpAddAt`. -/
@[expose] def checkMuslAtomAdrpAdd (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState) (op : Op) :
    Option Arm64StepState :=
  match op with
  | .pure (.symAddr sym symAddend) [] =>
      match relaxableAdrpAddAt atom off with
      | none => none
      | some (rdBits, r1) =>
          match hints.dataRefs.find? fun d =>
              (d.sym == sym) && (d.symAddend == symAddend) &&
              (d.target == r1.target) && (d.addend == r1.addend) with
          | none => none
          | some _ =>
              let rd := Reg.fromZRBits (rdBits.setWidth 5)
              match arm64GprLoc? rd with
              | none => none
              | some loc =>
                  if canClobberLoc cc st loc then
                    some { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc 0 }
                  else none
  | _ => none

/-- Check a `.jump26` relocated tail-call `B` instruction against `hints.callees` and `ccTable`.
    Requires the caller frame to have no `.localAlloca` chunks and SP/preserved registers/x30
    already restored to entry state (`spOffset = 0`, `savedMap = allInReg`, `retState = .inReg`). -/
@[expose] def checkMuslAtomTailJump26 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (st : Arm64StepState)
    (remOps : List Op) (term : Term) : Bool :=
  match remOps, term with
  | [], .tailCall sym ccId argVars =>
      match relocSiteAt atom.relocs off with
      | none => false
      | some r =>
          match hints.callees.find? fun c =>
              (c.sym == sym) && (c.ccId == ccId) &&
              (c.target == r.target) && (c.addend == r.addend) with
          | none => false
          | some desc =>
              match ccTable.lookup ccId with
              | none => false
              | some calleeCc =>
                  let w0 := word32OfBytesLE atom.bytes off
                  (r.kind == .jump26) &&
                  decide (r.offset = off) &&
                  ((w0 &&& 0xfc000000#32) == 0x14000000#32) &&
                  !(hints.chunks.any fun | .localAlloca _ _ => true | _ => false) &&
                  !cc.callerReturnSlot &&
                  !calleeCc.callerReturnSlot &&
                  decide (calleeCc.stackAlign = 16) &&
                  decide (st.spOffset = 0) &&
                  decide (desc.stackNeed ≤ hints.frameSize + hints.maxCalleeStack) &&
                  (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                  SavedLocState.beq st.retState .inReg &&
                  arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                  arm64LocListEq calleeCc.retLocs cc.retLocs &&
                  checkLocsVars st.locMap calleeCc.argLocs argVars
  | _, _ => false

/-- Check a single block's instruction stream from `curOff` for `count` 4-byte instructions. -/
@[expose] def checkMuslAtomBlockInsns (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) (term : Term) :
    Nat → Nat → Arm64StepState → List Int → List Op → Bool
  | 0, curOff, st, freeSlots, remOps =>
      let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
      let blkSpOff : BlockId → Int := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
      let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
      let blkRetState : BlockId → SavedLocState := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
      checkArm64Fallthrough mcfg0 entryLocs blkSpOff blkSaved blkRetState
        (BitVec.ofNat 64 curOff) st remOps term &&
      checkMuslTermFreeSlots hints.blocks initFreeSlots freeSlots term
  | n + 1, curOff, st, freeSlots, remOps =>
      let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
      let blkSpOff : BlockId → Int := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
      let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
      let blkRetState : BlockId → SavedLocState := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
      match relocSiteAt atom.relocs curOff with
      | some r =>
          if r.kind == .jump26 then
            (n == 0) &&
            checkMuslAtomTailJump26 atom ccTable cc hints.toArm64Hints curOff st remOps term &&
            checkMuslTermFreeSlots hints.blocks initFreeSlots freeSlots term
          else if r.kind == .adrpHi21 then
            match n with
            | n' + 1 =>
                match remOps with
                | op :: opsRest =>
                    match checkMuslAtomAdrpAdd atom cc hints.toArm64Hints curOff st op with
                    | some st' =>
                        checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                          n' (curOff + 8) st' freeSlots opsRest
                    | none =>
                        match checkMuslAtomSingleAdrp atom cc hints curOff st (op :: opsRest) with
                        | some (st', opsRest') =>
                            checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                              (n' + 1) (curOff + 4) st' freeSlots opsRest'
                        | none => false
                | [] =>
                    match checkMuslAtomSingleAdrp atom cc hints curOff st [] with
                    | some (st', opsRest') =>
                        checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                          (n' + 1) (curOff + 4) st' freeSlots opsRest'
                    | none => false
            | 0 =>
                match checkMuslAtomSingleAdrp atom cc hints curOff st remOps with
                | some (st', opsRest) =>
                    checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                      0 (curOff + 4) st' freeSlots opsRest
                | none => false
          else if r.kind == .adrGotPage then
            match n with
            | n' + 1 =>
                match checkMuslAtomGotPair atom cc hints curOff st remOps with
                | some (st', opsRest) =>
                    checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                      n' (curOff + 8) st' freeSlots opsRest
                | none =>
                    match checkMuslAtomSingleAdrpGot atom cc hints curOff st remOps with
                    | some (st', opsRest) =>
                        checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                          (n' + 1) (curOff + 4) st' freeSlots opsRest
                    | none => false
            | 0 =>
                match checkMuslAtomSingleAdrpGot atom cc hints curOff st remOps with
                | some (st', opsRest) =>
                    checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                      0 (curOff + 4) st' freeSlots opsRest
                | none => false
          else if r.kind == .addLo12 then
            match checkMuslAtomSingleAddLo12 atom cc hints curOff st remOps with
            | some (st', opsRest) =>
                checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                  n (curOff + 4) st' freeSlots opsRest
            | none => false
          else if r.kind == .ld64GotLo12Nc then
            match checkMuslAtomSingleGotLdr atom cc hints curOff st remOps with
            | some (st', opsRest) =>
                checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                  n (curOff + 4) st' freeSlots opsRest
            | none => false
          else if (lo12RelocScale? r.kind).isSome then
            match checkMuslAtomSingleLdstLo12 atom cc hints curOff st remOps with
            | some (st', opsRest) =>
                checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                  n (curOff + 4) st' freeSlots opsRest
            | none => false
          else
            match remOps with
            | op :: opsRest =>
                match checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints curOff st op with
                | some st' =>
                    checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                      n (curOff + 4) st' freeSlots opsRest
                | none => false
            | [] => false
      | none =>
          if !(decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length)) then false
          else
            let w := word32OfBytesLE atom.bytes curOff
            match _root_.Arm64.decode w with
            | none => false
            | some insn =>
                if (insn == .system false 0#16) && (w != AtomSep.svc0InstrWord) then false
                else if (n == 0) && (insn == .system false 0#16) &&
                    checkMuslAtomSvcExiting hints curOff st remOps term then
                  true
                else if (n == 0) &&
                    checkMuslAtomTailBr ccTable cc hints curOff insn st remOps term then
                  checkMuslTermFreeSlots hints.blocks initFreeSlots freeSlots term
                else if (n == 0) &&
                    checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                      (BitVec.ofNat 64 curOff) insn st remOps term then
                  checkMuslTermFreeSlots hints.blocks initFreeSlots freeSlots term
                else
                  match n with
                  | n' + 3 =>
                      match (match insn with | .ldxr .W32 _ _ _ => checkMuslLlscOr32Loop atom cc curOff st remOps | _ => none) with
                      | some (st', opsRest) =>
                          checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                            n' (curOff + 16) st' freeSlots opsRest
                      | none =>
                          match checkMuslAtomNoRelocStep ccTable cc hints curOff insn st freeSlots remOps with
                          | some (st', fs', opsRest) =>
                              checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                                (n' + 3) (curOff + 4) st' fs' opsRest
                          | none => false
                  | m =>
                      match checkMuslAtomNoRelocStep ccTable cc hints curOff insn st freeSlots remOps with
                      | some (st', fs', opsRest) =>
                          checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                            m (curOff + 4) st' fs' opsRest
                      | none => false

/-- Check one block `(blkHint, blk)` against `atom`. -/
@[expose] def checkMuslAtomBlock (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (mcfg0 : MachCFG Instr)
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
    checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots blk.term
      h.insnsLen h.off st0 h.freeSlots blk.ops

/-- Zip-check all blocks `(hints.blocks[i], fn.blocks[i])`. -/
@[expose] def checkMuslAtomBlocksAux (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) : List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
      checkMuslAtomBlock atom ccTable cc hints mcfg0 initFreeSlots h b &&
      checkMuslAtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs
  | _, _ => false

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for placement-generic MuslRust `CodeAtom`s. -/
@[expose] def checkMuslAtom (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : MuslAtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
      decide (Nat.max atom.align 4 % 4 = 0) &&
      decide (hints.frameSize % 16 = 0) &&
      decide (hints.frameSize = frameChunksBytes hints.chunks) &&
      decide (hints.frameSize ≤ 2 ^ 64 - 16) &&
      checkFrameChunksAllocasAux 0 hints.chunks fn.allocas &&
      checkSpillDescs hints.frameSize hints.chunks hints.spills &&
      !cc.callerReturnSlot &&
      decide (cc.stackAlign = 16) &&
      arm64LocsNodup cc.argLocs &&
      (hints.blocks.length == fn.blocks.length) &&
      (match hints.blocks[fn.entry]?, fn.blocks[fn.entry]? with
       | some eh, some eb =>
           !eh.dead &&
           (eh.off == 0) &&
           (eb.params.length == cc.argLocs.length) &&
           arm64LocMapEq eh.entryLocs (@LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs) &&
           decide (eh.spOff = 0) &&
           arm64SavedMapEq eh.saved (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
           SavedLocState.beq eh.retState .inReg &&
           permSlots eh.freeSlots initFreeSlots
       | _, _ => false) &&
      checkMuslAtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hints.blocks fn.blocks

end -- public section

/-! ## 2. Private Infrastructure & Frame-Carving Lemmas -/

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_emp : arm64V4Arch.logic.emp = emp := rfl
private theorem v4_ptsTo (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    arm64V4Arch.logic.ptsTo a dq bs = ptsTo a dq bs := rfl
private theorem v4_sepExistsT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = sepExists Φ := rfl
private theorem v4_sepForallT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = sepForall Φ := rfl
private theorem v4_sepImp (P Q : SepProp) : arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl
private theorem v4_sepOr (P Q : SepProp) : arm64V4Arch.logic.sepOr P Q = (P ∨ₛ Q) := rfl
private theorem v4_pers (P : SepProp) : arm64V4Arch.logic.pers P = (□ P) := rfl
private theorem v4_entails (P Q : SepProp) : arm64V4Arch.logic.Entails P Q = (P ⊢ Q) := rfl
private theorem v4_hasCall (envCtx : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCall envCtx sym cc spec = envCtx.calls sym cc spec := rfl
private theorem v4_hasCallInd (envCtx : Arm64EnvCtx) (fnPtr : BitVec 64) (cc : CallConvId)
    (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCallInd envCtx fnPtr cc spec = envCtx.callsInd fnPtr cc spec := rfl
private theorem l0_readLoc : arm64L0Machine.readLoc = Arm64Loc.readLoc := rfl
private theorem l0_readSp : arm64L0Machine.readSp = fun s => s.sp := rfl
private theorem l0_readTls : arm64L0Machine.readTls = fun s => s.tpidrEl0 := rfl
private theorem l0_stateOwn : arm64L0Machine.stateOwn = arm64StateOwn := rfl
private theorem l0_lrLoc : arm64L0Machine.lrLoc? = some Arm64Loc.x30 := rfl
private theorem l0_spLoc : arm64L0Machine.spLoc = Arm64Loc.sp := rfl
private theorem v4_tlsBase (cfg : Arm64CallCfg) : arm64V4Arch.tlsBase cfg = cfg.tlsBase := rfl

private theorem sepImp_elim_pure {φ : Prop} {P : SepProp} (h : φ) :
    (⌜φ⌝ -∗ P) ⊢ P := by
  refine Entails.trans ?_ (sepImp_mp ⌜φ⌝ P)
  exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro h))

private theorem ptsToUninit_to_wpWritable (a : BitVec 64) (n : Nat) :
    ptsToUninit a n ⊢ wpWritable arm64V4Arch.logic a n :=
  sepOr_intro_left _ _

private theorem wpAtEff_frame_step
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P R : SepProp} {Q : _root_.Arm64.State → List Val → SepProp}
    {cont : BitVec 64 → SepProp}
    (hStep : ∀ (cont0 : BitVec 64 → SepProp),
      (∀ s' env', Q s' env' ⊢ WpAtEff onExit nextPc cont0) →
      P ⊢ WpAtEff onExit pc cont0)
    (hCont : ∀ s' env', (Q s' env' ∗ R) ⊢ WpAtEff onExit nextPc cont) :
    (P ∗ R) ⊢ WpAtEff onExit pc cont := by
  let mid : BitVec 64 → SepProp := fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ s', ∃ₛ env', Q s' env'
  have h1 : P ⊢ WpAtEff onExit pc mid := hStep mid fun s' env' => by
    refine Entails.trans ?_ (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)
      (onExit := onExit) (pc := nextPc) (P := ∃ₛ s', ∃ₛ env', Q s' env')))
    exact Entails.trans (sepExists_intro (Q s') env')
      (sepExists_intro (fun s0 => ∃ₛ env0, Q s0 env0) s')
  refine Entails.trans (Entails.trans (sepConj_mono_left R h1) (wpAtEff_frame R)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (sepConj_elim_right _ _) ?_
  dsimp only [mid]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hEq => ?_
  subst hEq
  simp only [sepExists_sepConj_left]
  apply sepExists_elim; intro s'
  apply sepExists_elim; intro env'
  exact hCont s' env'

private theorem wpAtEff_frame_step_fs
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {P R : SepProp}
    {Compat : FrameState Arm64Loc → Prop}
    {Q : FrameState Arm64Loc → _root_.Arm64.State → List Val → List (AsmCore.Effect RegWidth) → SepProp}
    {cont : BitVec 64 → SepProp}
    (hStep : ∀ (cont0 : BitVec 64 → SepProp),
      (∀ fs' s' env' tr', Compat fs' → Q fs' s' env' tr' ⊢ WpAtEff onExit nextPc cont0) →
      P ⊢ WpAtEff onExit pc cont0)
    (hCont : ∀ fs' s' env' tr', Compat fs' →
      (Q fs' s' env' tr' ∗ R) ⊢ WpAtEff onExit nextPc cont) :
    (P ∗ R) ⊢ WpAtEff onExit pc cont := by
  let mid : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = nextPc⌝ ∗ ∃ₛ fs', ∃ₛ s', ∃ₛ env', ∃ₛ tr', ⌜Compat fs'⌝ ∗ Q fs' s' env' tr'
  have h1 : P ⊢ WpAtEff onExit pc mid := hStep mid fun fs' s' env' tr' hC => by
    refine Entails.trans ?_ (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)
      (onExit := onExit) (pc := nextPc)
      (P := ∃ₛ fs', ∃ₛ s', ∃ₛ env', ∃ₛ tr', ⌜Compat fs'⌝ ∗ Q fs' s' env' tr')))
    refine Entails.trans (pure_sepConj_intro_left hC Entails.rfl) ?_
    exact Entails.trans (sepExists_intro (fun tr0 => ⌜Compat fs'⌝ ∗ Q fs' s' env' tr0) tr')
      (Entails.trans (sepExists_intro (fun env0 => ∃ₛ tr0, ⌜Compat fs'⌝ ∗ Q fs' s' env0 tr0) env')
        (Entails.trans (sepExists_intro (fun s0 => ∃ₛ env0, ∃ₛ tr0, ⌜Compat fs'⌝ ∗ Q fs' s0 env0 tr0) s')
          (sepExists_intro (fun fs0 => ∃ₛ s0, ∃ₛ env0, ∃ₛ tr0, ⌜Compat fs0⌝ ∗ Q fs0 s0 env0 tr0) fs')))
  refine Entails.trans (Entails.trans (sepConj_mono_left R h1) (wpAtEff_frame R)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (sepConj_elim_right _ _) ?_
  dsimp only [mid]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hEq => ?_
  subst hEq
  simp only [sepExists_sepConj_left]
  apply sepExists_elim; intro fs'
  apply sepExists_elim; intro s'
  apply sepExists_elim; intro env'
  apply sepExists_elim; intro tr'
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hC => ?_
  exact hCont fs' s' env' tr' hC

private theorem callConvToCallSig?_unpack {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {fl : AbiFlavor} {sig : CallSig}
    (h : callConvToCallSig? cc stackNeed fl = some sig) :
    cc.argLocs.mapM arm64LocToRegLoc? = some sig.argLocs ∧
    cc.retLocs.mapM arm64LocToRegLoc? = some sig.retLocs ∧
    sig.stackNeed = stackNeed ∧
    sig.flavor = fl := by
  unfold callConvToCallSig? at h
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
    cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [hA, hR, callConvToCallSigAux] at h
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem callConvToCallSig?_withStack {cc : CallConv Arm64Loc} {n1 n2 : Nat}
    {fl : AbiFlavor} {sig : CallSig}
    (h : callConvToCallSig? cc n1 fl = some sig) :
    callConvToCallSig? cc n2 fl = some { sig with stackNeed := n2 } := by
  rcases callConvToCallSig?_unpack h with ⟨hA, hR, _, hFl⟩
  simp only [callConvToCallSig?, hA, hR, callConvToCallSigAux, Option.some.injEq]
  cases sig; simp_all

private theorem arm64LocToRegLoc?_read (rb : MachineRegs) (l : Arm64Loc) (rl : RegLoc)
    (hrl : arm64LocToRegLoc? l = some rl) :
    abiValToValExact (rl.read rb) = Arm64Loc.readMachineRegs rb l := by
  cases l with
  | x n =>
      rcases n with ⟨k, hk⟩
      simp only [arm64LocToRegLoc?] at hrl
      by_cases h8 : k < 8
      · simp only [h8, ↓reduceDIte, Option.some.injEq] at hrl
        subst hrl
        match k, h8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
            simp [abiValToValExact, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
      · simp only [h8, ↓reduceDIte] at hrl
        by_cases hk8 : k = 8
        · subst hk8
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hrl
          subst hrl
          simp [abiValToValExact, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
        · have hne : (k == 8) = false := beq_false_of_ne hk8
          simp [hne] at hrl
  | v n =>
      rcases n with ⟨k, hk⟩
      simp only [arm64LocToRegLoc?] at hrl
      by_cases h8 : k < 8
      · simp only [h8, ↓reduceDIte, Option.some.injEq] at hrl
        subst hrl
        match k, h8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
            simp [abiValToValExact, Arm64Loc.readMachineRegs, readSimd8, MachineRegs.readVReg128]
            rfl
      · simp [h8] at hrl
  | sp | flagN | flagZ | flagC | flagV => simp [arm64LocToRegLoc?] at hrl

private theorem arm64Locs_mapM_read (rb : MachineRegs) :
    ∀ (ls : List Arm64Loc) (rls : List RegLoc),
      ls.mapM arm64LocToRegLoc? = some rls →
      rls.map (abiValToValExact ∘ RegLoc.read rb) = ls.map (Arm64Loc.readMachineRegs rb)
  | [], rls, h => by
      simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at h
      subst h; rfl
  | l :: rest, rls, h => by
      simp only [List.mapM_cons, Pure.pure, Bind.bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨rl, hrl, rls', hrls', hEq⟩
      cases hEq
      simp only [List.map_cons, Function.comp, arm64LocToRegLoc?_read rb l rl hrl,
        arm64Locs_mapM_read rb rest rls' hrls']

private theorem l1RetRel_extract_frame {lm : LeakModel} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {R : SepProp} {post : List Val → SepProp} {pc' : BitVec 64} :
    L1RetRel arm64L0Machine lm cfg cc fs (fun vs => R ∗ post vs) pc' ⊢
      (L1RetRel arm64L0Machine lm cfg cc fs post pc' ∗ R) := by
  have hL : L1RetRel arm64L0Machine lm cfg cc fs (fun vs => R ∗ post vs) pc' ⊢
      (R ∗ L1RetRel arm64L0Machine lm cfg cc fs post pc') := by
    simp only [L1RetRel, v4_sepExistsT, v4_sepConj, v4_pure, v4_emp]
    apply sepExists_elim; intro sRet
    apply sepExists_elim; intro retVals
    apply sepExists_elim; intro trRet
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ sRet)
    refine Entails.trans ?_ (sepExists_intro _ retVals)
    refine Entails.trans ?_ (sepExists_intro _ trRet)
    sep_perm
  exact Entails.trans hL (Entails.of_eq (sepConj_comm _ _))

private theorem l1ExitRel_extract_frame {lm : LeakModel} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {R : SepProp} {post tailPost : List Val → SepProp} {pc' : BitVec 64} :
    L1ExitRel arm64L0Machine lm cfg cc fs (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs) pc' ⊢
      (L1ExitRel arm64L0Machine lm cfg cc fs post tailPost pc' ∗ R) := by
  simp only [L1ExitRel, L1TailRel, v4_sepOr]
  exact sepOr_elim
    (Entails.trans l1RetRel_extract_frame (sepConj_mono_left R (sepOr_intro_left _ _)))
    (Entails.trans l1RetRel_extract_frame (sepConj_mono_left R (sepOr_intro_right _ _)))

private theorem l1RetRel_false_elim {lm : LeakModel} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc} {pc' : BitVec 64} {Q : SepProp} :
    L1RetRel arm64L0Machine lm cfg cc fs (fun _ => ⌜False⌝) pc' ⊢ Q := by
  simp only [L1RetRel, v4_sepExistsT, v4_sepConj, v4_pure]
  apply sepExists_elim; intro _
  apply sepExists_elim; intro _
  apply sepExists_elim; intro _
  exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)

private theorem l1ExitRel_false_elim {lm : LeakModel} {cfg : Arm64CallCfg}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc} {pc' : BitVec 64} {Q : SepProp} :
    L1ExitRel arm64L0Machine lm cfg cc fs (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) pc' ⊢ Q := by
  simp only [L1ExitRel, L1TailRel, v4_sepOr]
  exact sepOr_elim l1RetRel_false_elim l1RetRel_false_elim

private theorem findArm64MemExtInsnSplitAux_sound (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st st' : Arm64StepState) (revPref : List Op) :
    ∀ (rest ops1 ops2 : List Op),
      findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref rest = some (st', ops1, ops2) →
      checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧
        revPref.reverse ++ rest = ops1 ++ ops2
  | [], ops1, ops2, h => by
      simp only [findArm64MemExtInsnSplitAux] at h
      cases hChk : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | none => simp only [hChk] at h; cases h
      | some s1 =>
          simp only [hChk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hChk, rfl⟩
  | op :: more, ops1, ops2, h => by
      simp only [findArm64MemExtInsnSplitAux] at h
      cases hChk : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | some s1 =>
          simp only [hChk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hChk, rfl⟩
      | none =>
          simp only [hChk] at h
          have ⟨h1, h2⟩ := findArm64MemExtInsnSplitAux_sound cc localBaseOff? insn st st'
            (op :: revPref) more ops1 ops2 h
          exact ⟨h1, by simpa [List.reverse_cons, List.append_assoc] using h2⟩

private theorem findArm64MemExtInsnSplit_sound (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64MemExtInsnSplit cc localBaseOff? insn st ops = some (st', ops1, ops2)) :
    checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧ ops = ops1 ++ ops2 :=
  findArm64MemExtInsnSplitAux_sound cc localBaseOff? insn st st' [] ops ops1 ops2 h

private theorem removeSlot?_sound (sp : BitVec 64) {off : Int} {slots slots' : List Int}
    (h : removeSlot? off slots = some slots') :
    freeSlotsRes sp slots = (ptsToUninit (sp + intToBv64 off) 8 ∗ freeSlotsRes sp slots') := by
  induction slots generalizing slots' with
  | nil => simp [removeSlot?] at h
  | cons s rest ih =>
      simp only [removeSlot?] at h
      split at h
      · rename_i heq
        have hEq : s = off := beq_iff_eq.mp heq
        subst hEq; cases h; rfl
      · cases hRec : removeSlot? off rest with
        | none => rw [hRec] at h; cases h
        | some rest' =>
            rw [hRec] at h; cases h
            simp only [freeSlotsRes]
            rw [ih hRec]
            exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem permSlots_sound (sp : BitVec 64) : ∀ {xs ys : List Int},
    permSlots xs ys = true → freeSlotsRes sp xs = freeSlotsRes sp ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [permSlots] at h
  | x :: xs, ys, h => by
      simp only [permSlots] at h
      cases hRem : removeSlot? x ys with
      | none => rw [hRem] at h; simp at h
      | some ys' =>
          rw [hRem] at h
          simp only [freeSlotsRes]
          rw [removeSlot?_sound sp hRem, permSlots_sound sp h]

private theorem intToBv64_add (a b : Int) :
    intToBv64 (a + b) = intToBv64 a + intToBv64 b := by
  simp [intToBv64, BitVec.ofInt_add]

private theorem intToBv64_ofNat' (n : Nat) :
    intToBv64 (n : Int) = BitVec.ofNat 64 n := by
  simp [intToBv64]

private theorem chunksUninit_frameChunks (entrySp : BitVec 64) (frameSize : Nat)
    (allChunks : List FrameChunk) :
    ∀ (chunks : List FrameChunk) (allocas : List AllocaSlot) (nextIdx : Nat) (curOff : Int),
      (∀ c ∈ chunks, match c with
        | .localAlloca slot _ =>
            frameChunkAllocaOffAux (-(frameSize : Int)) slot allChunks =
              frameChunkAllocaOffAux curOff slot chunks
        | _ => True) →
      checkFrameChunksAllocasAux nextIdx chunks allocas = true →
      frameChunksBytes chunks ≤ 2 ^ 64 →
      (∀ (a : AllocaSlot) (off : Int),
        -(frameSize : Int) ≤ off → off + (a.size : Int) ≤ 0 →
        frameSize ≤ entrySp.toNat →
        (entrySp + intToBv64 off).toNat + a.size ≤ 2 ^ 64) →
      -(frameSize : Int) ≤ curOff →
      curOff + (frameChunksBytes chunks : Int) ≤ 0 →
      frameSize ≤ entrySp.toNat →
      ptsToUninit (entrySp + intToBv64 curOff) (frameChunksBytes chunks) =
        (allocaResAux nextIdx allocas (frameChunksAb entrySp frameSize allChunks) ∗
         frameChunksPadRes entrySp curOff chunks ∗
         freeSlotsRes entrySp (frameChunksInitSlots curOff chunks)) := by
  intro chunks
  induction chunks with
  | nil =>
      intro allocas nextIdx curOff _ hChk _ _ _ _ _
      cases allocas with
      | nil => simp [frameChunksBytes, allocaResAux, frameChunksPadRes, frameChunksInitSlots, freeSlotsRes, ptsToUninit_zero]
      | cons _ _ => simp [checkFrameChunksAllocasAux] at hChk
  | cons c rest ih =>
      intro allocas nextIdx curOff hSub hChk hBound hNoWrap hLo hHi hSpLe
      have hRestBound : frameChunksBytes rest ≤ 2 ^ 64 := by
        simp only [frameChunksBytes] at hBound; omega
      have hSplit : ptsToUninit (entrySp + intToBv64 curOff) (c.bytes + frameChunksBytes rest) =
          (ptsToUninit (entrySp + intToBv64 curOff) c.bytes ∗
           ptsToUninit (entrySp + intToBv64 (curOff + (c.bytes : Int))) (frameChunksBytes rest)) := by
        have hAdd : entrySp + intToBv64 curOff + BitVec.ofNat 64 c.bytes =
            entrySp + intToBv64 (curOff + (c.bytes : Int)) := by
          rw [intToBv64_add, intToBv64_ofNat', BitVec.add_assoc]
        rw [← hAdd]
        exact ptsToUninit_add (by simp only [frameChunksBytes] at hBound; exact hBound)
      cases c with
      | saved =>
          simp only [FrameChunk.bytes, frameChunksBytes, frameChunksPadRes, frameChunksInitSlots,
            freeSlotsRes] at hBound hHi hSplit ⊢
          simp only [checkFrameChunksAllocasAux] at hChk
          have hOff8 : curOff + (8 : Nat) = curOff + 8 := rfl
          rw [hOff8] at hSplit ⊢
          have hSub' : ∀ c' ∈ rest, match c' with
              | .localAlloca slot _ =>
                  frameChunkAllocaOffAux (-(frameSize : Int)) slot allChunks =
                    frameChunkAllocaOffAux (curOff + 8) slot rest
              | _ => True := by
            intro c' hc'
            have := hSub c' (List.mem_cons_of_mem _ hc')
            cases c' with
            | localAlloca slot sz => simpa [frameChunkAllocaOffAux, FrameChunk.bytes] using this
            | saved | pad _ => trivial
          rw [hSplit, ih allocas nextIdx (curOff + 8) hSub' hChk
            hRestBound hNoWrap (by omega) (by omega) hSpLe]
          sep_perm
      | pad sz =>
          simp only [FrameChunk.bytes, frameChunksBytes, frameChunksPadRes, frameChunksInitSlots] at hBound hHi hSplit ⊢
          simp only [checkFrameChunksAllocasAux] at hChk
          have hSub' : ∀ c' ∈ rest, match c' with
              | .localAlloca slot _ =>
                  frameChunkAllocaOffAux (-(frameSize : Int)) slot allChunks =
                    frameChunkAllocaOffAux (curOff + (sz : Int)) slot rest
              | _ => True := by
            intro c' hc'
            have := hSub c' (List.mem_cons_of_mem _ hc')
            cases c' with
            | localAlloca slot sz' => simpa [frameChunkAllocaOffAux, FrameChunk.bytes] using this
            | saved | pad _ => trivial
          rw [hSplit, ih allocas nextIdx (curOff + (sz : Int)) hSub' hChk
            hRestBound hNoWrap (by omega) (by omega) hSpLe]
          sep_perm
      | localAlloca slot sz =>
          cases allocas with
          | nil => simp [checkFrameChunksAllocasAux] at hChk
          | cons a al =>
              simp only [checkFrameChunksAllocasAux, Bool.and_eq_true, beq_iff_eq] at hChk
              rcases hChk with ⟨⟨hSlotEq, hSzEq⟩, hChkRest⟩
              subst hSlotEq; subst hSzEq
              have hHere := hSub (.localAlloca slot a.size) List.mem_cons_self
              simp only [frameChunkAllocaOffAux, beq_self_eq_true, ↓reduceIte] at hHere
              have hAbEq : frameChunksAb entrySp frameSize allChunks slot =
                  entrySp + intToBv64 curOff := by
                simp [frameChunksAb, hHere]
              have hNoWrapA : (frameChunksAb entrySp frameSize allChunks slot).toNat + a.size ≤ 2 ^ 64 := by
                rw [hAbEq]
                exact hNoWrap a curOff hLo (by simp only [frameChunksBytes, FrameChunk.bytes] at hHi; omega) hSpLe
              have hSub' : ∀ c' ∈ rest, match c' with
                  | .localAlloca s' _ =>
                      frameChunkAllocaOffAux (-(frameSize : Int)) s' allChunks =
                        frameChunkAllocaOffAux (curOff + (a.size : Int)) s' rest
                  | _ => True := by
                intro c' hc'
                have hAll := hSub c' (List.mem_cons_of_mem _ hc')
                cases c' with
                | localAlloca s' sz' =>
                    have hNe : s' ≠ slot := by
                      have hGe : ∀ (k : Nat) (cs : List FrameChunk) (al0 : List AllocaSlot),
                          checkFrameChunksAllocasAux k cs al0 = true →
                          ∀ s0 sz0, .localAlloca s0 sz0 ∈ cs → k ≤ s0 := by
                        intro k cs
                        induction cs generalizing k with
                        | nil => intro _ _ _ _ hm; cases hm
                        | cons ch r ihr =>
                            intro al0 hc s0 sz0 hm
                            cases ch with
                            | saved | pad _ =>
                                simp only [checkFrameChunksAllocasAux] at hc
                                cases hm with
                                | tail _ hm' => exact ihr k al0 hc s0 sz0 hm'
                            | localAlloca s1 sz1 =>
                                cases al0 with
                                | nil => simp [checkFrameChunksAllocasAux] at hc
                                | cons a1 al' =>
                                    simp only [checkFrameChunksAllocasAux, Bool.and_eq_true, beq_iff_eq] at hc
                                    rcases hc with ⟨⟨hs1, _⟩, hcRest⟩
                                    cases hm with
                                    | head => subst hs1; exact Nat.le_refl _
                                    | tail _ hm' =>
                                        have hrec := ihr (k + 1) al' hcRest s0 sz0 hm'
                                        exact Nat.le_trans (Nat.le_succ k) hrec
                      have hle := hGe (slot + 1) rest al hChkRest s' sz' hc'
                      exact Nat.ne_of_gt (Nat.lt_of_succ_le hle)
                    have hBeq : (slot == s') = false := beq_false_of_ne hNe.symm
                    simpa [frameChunkAllocaOffAux, FrameChunk.bytes, hBeq] using hAll
                | saved | pad _ => trivial
              simp only [FrameChunk.bytes, frameChunksBytes, frameChunksPadRes,
                frameChunksInitSlots, allocaResAux] at hBound hHi hSplit ⊢
              rw [hSplit, ih al (slot + 1) (curOff + (a.size : Int))
                hSub' hChkRest hRestBound hNoWrap (by omega) (by omega) hSpLe]
              have hPure : (⌜(frameChunksAb entrySp frameSize allChunks slot).toNat + a.size ≤ 2 ^ 64⌝ ∗
                  ptsToUninit (frameChunksAb entrySp frameSize allChunks slot) a.size) =
                  ptsToUninit (frameChunksAb entrySp frameSize allChunks slot) a.size :=
                Entails.antisymm (sepConj_elim_right _ _) (pure_sepConj_intro_left hNoWrapA Entails.rfl)
              rw [← hAbEq, ← hPure]; sep_perm

private theorem noWrap_stack_slot {entrySp : BitVec 64} {frameSize sz : Nat} {off : Int}
    (hLo : -(frameSize : Int) ≤ off) (hHi : off + (sz : Int) ≤ 0)
    (hSpLe : frameSize ≤ entrySp.toNat) :
    (entrySp + intToBv64 off).toNat + sz ≤ 2 ^ 64 := by
  have hSpLt := entrySp.isLt
  have hDiffNat : ∃ d : Nat, off = -(d : Int) ∧ sz ≤ d ∧ d ≤ frameSize := by
    refine ⟨(-off).toNat, ?_, ?_, ?_⟩ <;> omega
  rcases hDiffNat with ⟨d, rfl, hSzD, hDF⟩
  have hNeg : intToBv64 (-(d : Int)) = -BitVec.ofNat 64 d := by
    simp [intToBv64, BitVec.ofInt_neg]
  rw [hNeg, ← BitVec.sub_eq_add_neg]
  have hDLe : d ≤ entrySp.toNat := Nat.le_trans hDF hSpLe
  have hSubToNat : (entrySp - BitVec.ofNat 64 d).toNat = entrySp.toNat - d := by
    have hdLt : d < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt]
    omega
  omega

private theorem carve_frameChunks_eq {entrySp : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {allocas : List AllocaSlot}
    (hBytes : frameSize = frameChunksBytes chunks)
    (hBound : frameSize ≤ 2 ^ 64)
    (hAlloc : checkFrameChunksAllocasAux 0 chunks allocas = true)
    (hSpLe : frameSize ≤ entrySp.toNat) :
    ptsToUninit (entrySp - BitVec.ofNat 64 frameSize) frameSize =
      (allocaRes allocas (frameChunksAb entrySp frameSize chunks) ∗
       frameChunksPadRes entrySp (-(frameSize : Int)) chunks ∗
       freeSlotsRes entrySp (frameChunksInitSlots (-(frameSize : Int)) chunks)) := by
  have hBase : entrySp - BitVec.ofNat 64 frameSize = entrySp + intToBv64 (-(frameSize : Int)) := by
    rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
  rw [hBase, hBytes, allocaRes]
  exact chunksUninit_frameChunks entrySp (frameChunksBytes chunks) chunks chunks allocas 0
    (-(frameChunksBytes chunks : Int))
    (fun c _ => by cases c <;> trivial) hAlloc (by omega)
    (fun a off hLo hHi hLe => noWrap_stack_slot hLo hHi hLe) (by omega) (by omega) (by omega)

/-! ### Base-Shift Invariance & Atom Decoding -/

private theorem mcfgOfBase_getElem? (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (tgt : BlockId) :
    (mcfgOfBase base entry blocks).blocks[tgt]? =
      (blocks[tgt]?).map (fun h => { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] }) := by
  simp [mcfgOfBase]

private theorem checkBranchTarget_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState) (expectedOff : BitVec 64)
    (tgt : BlockId) (argVars : List VarId)
    (h : checkBranchTarget (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      locMap st expectedOff tgt argVars = true) :
    checkBranchTarget (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      locMap st (base + expectedOff) tgt argVars = true := by
  simp only [checkBranchTarget, mcfgOfBase_getElem?] at h ⊢
  cases hGet : blocks[tgt]? with
  | none => rw [hGet] at h; simp at h
  | some bh =>
      rw [hGet] at h
      simp only [Option.map_some, BitVec.zero_add, Bool.and_eq_true, beq_iff_eq] at h ⊢
      refine ⟨⟨⟨⟨?_, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
      rw [h.1.1.1.1]

private theorem checkArm64Fallthrough_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (nextOff : BitVec 64) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Fallthrough (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      nextOff st ops term = true) :
    checkArm64Fallthrough (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      (base + nextOff) st ops term = true := by
  cases ops with
  | cons _ _ => simp [checkArm64Fallthrough] at h
  | nil =>
      cases term with
      | br tgt args =>
          simp only [checkArm64Fallthrough] at h ⊢
          exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
            st.locMap st nextOff tgt args h
      | _ => simp [checkArm64Fallthrough] at h

private theorem checkArm64Term_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (cc : CallConv Arm64Loc)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (offBv : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Term cc (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      offBv insn st ops term = true) :
    checkArm64Term cc (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      (base + offBv) insn st ops term = true := by
  cases term with
  | unreachable =>
      cases insn with
      | system isHalt imm =>
          cases isHalt with
          | true => cases ops <;> exact h
          | false =>
              by_cases himm : imm = 0#16
              · subst himm; cases ops <;> exact h
              · cases ops with
                | nil => exact h
                | cons _ _ => simp [checkArm64Term, himm] at h
      | _ => cases ops <;> exact h
  | ret retVars =>
      cases insn with
      | ret rn => cases rn <;> cases ops <;> exact h
      | system isHalt imm => cases isHalt <;> cases ops <;> simp [checkArm64Term] at h ⊢
      | _ => cases ops <;> exact h
  | tailCall _ _ _ | tailCallInd _ _ _ | switch _ _ _ =>
      cases insn with
      | system isHalt imm => cases isHalt <;> cases ops <;> simp [checkArm64Term] at h ⊢
      | _ => cases ops <;> exact h
  | br tgt argVars =>
      cases ops with
      | cons _ _ =>
          cases insn with
          | system isHalt imm => cases isHalt <;> simp [checkArm64Term] at h ⊢
          | _ => exact h
      | nil =>
          cases insn with
          | b offset =>
              simp only [checkArm64Term] at h ⊢
              rw [BitVec.add_assoc]
              exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                blkRetState st.locMap st (offBv + offset) tgt argVars h
          | _ => exact h
  | condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      cases insn with
      | bCond cond offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64CondOps cond st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ elseBlk elseArgs h.2
      | cbz w isNZ rt offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64CbzOps w isNZ rt st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ elseBlk elseArgs h.2
      | tbz w isNZ rt bitPos offset =>
          simp only [checkArm64Term] at h ⊢
          cases hCond : arm64TbzOps isNZ rt bitPos st.locMap with
          | none => rw [hCond] at h; cases h
          | some p =>
              rw [hCond] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ thenBlk thenArgs h.1.2
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st _ elseBlk elseArgs h.2
      | _ => simp [checkArm64Term] at h

private theorem checkArm64Insn_pcIrrel (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hIrrel : insnPcIrrel insn = true) :
    checkArm64Insn lm cc 0#64 insn st ops = checkArm64Insn lm cc pc insn st ops := by
  unfold checkArm64Insn
  cases checkArm64AluInsn lm cc insn st ops with
  | some _ => rfl
  | none =>
      cases checkArm64FlagsInsn lm cc insn st ops with
      | some _ => rfl
      | none =>
          cases insn with
          | adr _ _ _ => simp [insnPcIrrel] at hIrrel
          | stp w _ _ _ => cases w <;> rfl
          | addSubImm w _ rd rn _ _ => cases w <;> cases rd <;> cases rn <;> rfl
          | ldarStlr _ isLoad _ _ => cases isLoad <;> rfl
          | _ => rfl

private theorem codeAtomLoaded_decoded_noReloc {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {insn : Instr}
    (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some insn)
    (hsvc : insn = .system false 0#16 → word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord) :
    CodeAtomLoaded atom pl ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn := by
  refine Entails.trans (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom) ?_
  refine pure_sepConj_elim_left fun hAl => ?_
  unfold arm64DecodedAt
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE atom.bytes off))
  exact pure_sepConj_intro_left ⟨hAl, hdec, hsvc⟩ Entails.rfl

/-! ### `FsCompat` Invariant for `d8..d15` Preservation Across `FnSpecAt` Calls -/

private def FsCompat (rb0 : MachineRegs) (ab : AllocaId → BitVec 64)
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

private def fsUpdateV8To15 (fs : FrameState Arm64Loc) (rb : MachineRegs) :
    FrameState Arm64Loc :=
  { fs with
    savedPreserved := fun l =>
      match l with
      | .v n =>
          if 8 ≤ n.val ∧ n.val ≤ 15 then .v128 (rb.readVReg128 (BitVec.ofNat 5 n.val))
          else fs.savedPreserved l
      | _ => fs.savedPreserved l }

private theorem fsCompat_entry (rb0 : MachineRegs) (ab : AllocaId → BitVec 64) :
    FsCompat rb0 ab
      { entrySp := rb0.sp
        spOffset := 0
        ab := ab
        retAddr := rb0.x30
        savedPreserved := Arm64Loc.readMachineRegs rb0 } := by
  refine ⟨rfl, rfl, rfl, fun l => ?_, fun _ _ => rfl, rfl, fun n _ _ => rfl⟩
  cases l <;> rfl

private theorem calleeSavedPreserved_of_fsCompat {rb0 rb' : MachineRegs}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc} {cc : CallConv Arm64Loc}
    (hCompat : FsCompat rb0 ab fs)
    (hSub : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hRet : ∀ l ∈ cc.preservedLocs, l ≠ .sp → Arm64Loc.readMachineRegs rb' l = fs.savedPreserved l)
    (hSp : rb'.sp = fs.entrySp) :
    CalleeSavedPreserved rb0 rb' := by
  rcases hCompat with ⟨hEntrySp, _, _, _, hGpr, _, hV815⟩
  have gprEq : ∀ (k : Nat) (hk : k < 31),
      Arm64Loc.x ⟨k, hk⟩ ∈ arm64GprCalleeSaved →
      Arm64Loc.x ⟨k, hk⟩ ∈ Arm64Loc.aapcs64Preserved →
      rb'.readGpr (BitVec.ofNat 5 k) = rb0.readGpr (BitVec.ofNat 5 k) := by
    intro k hk hMemGpr hMemPres
    have h1 := hRet (.x ⟨k, hk⟩) (hSub _ hMemPres) (by intro h; cases h)
    rw [hGpr _ hMemGpr] at h1
    simpa [Arm64Loc.readMachineRegs] using h1
  have dEq : ∀ (k : Nat) (hk : k < 32), 8 ≤ k → k ≤ 15 →
      Arm64Loc.v ⟨k, hk⟩ ∈ Arm64Loc.aapcs64Preserved →
      (rb'.readVReg128 (BitVec.ofNat 5 k)).truncate 64 =
        (rb0.readVReg128 (BitVec.ofNat 5 k)).truncate 64 := by
    intro k hk h8 h15 hMemPres
    have h1 := hRet (.v ⟨k, hk⟩) (hSub _ hMemPres) (by intro h; cases h)
    have hAs128 : rb'.readVReg128 (BitVec.ofNat 5 k) = (fs.savedPreserved (.v ⟨k, hk⟩)).as128 := by
      have := congrArg Val.as128 h1
      simpa [Arm64Loc.readMachineRegs] using this
    rw [hAs128]
    exact hV815 ⟨k, hk⟩ h8 h15
  exact
    { x19_eq := gprEq 19 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x20_eq := gprEq 20 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x21_eq := gprEq 21 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x22_eq := gprEq 22 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x23_eq := gprEq 23 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x24_eq := gprEq 24 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x25_eq := gprEq 25 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x26_eq := gprEq 26 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x27_eq := gprEq 27 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x28_eq := gprEq 28 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      x29_eq := gprEq 29 (by omega) (by simp [arm64GprCalleeSaved]) (by simp [Arm64Loc.aapcs64Preserved])
      sp_eq  := hSp.trans hEntrySp
      d8_eq  := dEq 8  (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d9_eq  := dEq 9  (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d10_eq := dEq 10 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d11_eq := dEq 11 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d12_eq := dEq 12 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d13_eq := dEq 13 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d14_eq := dEq 14 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved])
      d15_eq := dEq 15 (by omega) (by omega) (by omega) (by simp [Arm64Loc.aapcs64Preserved]) }

private theorem gpr_eq_of_calleeSaved {rb1 rb2 : MachineRegs} (hCs : CalleeSavedPreserved rb1 rb2)
    {l : Arm64Loc} (hl : l ∈ arm64GprCalleeSaved) :
    Arm64Loc.readMachineRegs rb2 l = Arm64Loc.readMachineRegs rb1 l := by
  simp only [arm64GprCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Arm64Loc.readMachineRegs]
  · exact congrArg (Val.int .w64) hCs.x19_eq
  · exact congrArg (Val.int .w64) hCs.x20_eq
  · exact congrArg (Val.int .w64) hCs.x21_eq
  · exact congrArg (Val.int .w64) hCs.x22_eq
  · exact congrArg (Val.int .w64) hCs.x23_eq
  · exact congrArg (Val.int .w64) hCs.x24_eq
  · exact congrArg (Val.int .w64) hCs.x25_eq
  · exact congrArg (Val.int .w64) hCs.x26_eq
  · exact congrArg (Val.int .w64) hCs.x27_eq
  · exact congrArg (Val.int .w64) hCs.x28_eq
  · exact congrArg (Val.int .w64) hCs.x29_eq

private theorem d815_eq_of_calleeSaved {rb1 rb2 : MachineRegs} (hCs : CalleeSavedPreserved rb1 rb2)
    (n : Fin 32) (h8 : 8 ≤ n.val) (h15 : n.val ≤ 15) :
    (rb2.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
      (rb1.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
  rcases n with ⟨k, hk⟩; dsimp only at h8 h15
  have hCases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hCs.d8_eq
  · exact hCs.d9_eq
  · exact hCs.d10_eq
  · exact hCs.d11_eq
  · exact hCs.d12_eq
  · exact hCs.d13_eq
  · exact hCs.d14_eq
  · exact hCs.d15_eq

private theorem calleeSaved_of_for {flavor : AbiFlavor} {rb1 rb2 : MachineRegs}
    (h : CalleeSavedPreservedFor flavor rb1 rb2) : CalleeSavedPreserved rb1 rb2 := by
  cases flavor with
  | sysv => exact h
  | fixedX18 => exact h.1

private theorem sp_aligned_of_offset {sp : BitVec 64} {off : Int}
    (hSp : sp.toNat % 16 = 0) (hOff : off % 16 = 0) :
    ((sp + intToBv64 off) &&& 0xf#64) == 0#64 := by
  have h16 : (sp + intToBv64 off).toNat % 16 = 0 := by
    have hBvToNat : (intToBv64 off).toNat % 16 = 0 := by
      have hEq : (intToBv64 off).toNat = (off % ((2 ^ 64 : Nat) : Int)).toNat := by
        simp [intToBv64, BitVec.toNat_ofInt]
      rw [hEq]; omega
    rw [BitVec.toNat_add]
    omega
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hMask : (0xf#64 : BitVec 64).toNat = 15 := rfl
  rw [hMask, Nat.and_two_pow_sub_one_eq_mod _ 4]
  simpa using h16

private theorem preservedMap_v815_sync {fs : FrameState Arm64Loc} {pm : PreservedMap Arm64Loc}
    {s1 s2 : _root_.Arm64.State}
    (hOk : arm64SavedOkAcrossFnSpecCall pm = true)
    (_hCs : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2))
    (hS2Eq : ∀ l ∈ arm64GprCalleeSaved, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l) :
    PreservedMap.interp arm64L0Machine fs pm s1 ⊢
      ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
        (Arm64Loc.v n, .inReg) ∈ pm →
        Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
      PreservedMap.interp arm64L0Machine (fsUpdateV8To15 fs (MachineRegs.ofState s2)) pm s2 := by
  induction pm with
  | nil =>
      refine pure_sepConj_intro_left (fun _ _ _ hm => by cases hm) Entails.rfl
  | cons p rest ih =>
      rcases p with ⟨l, st⟩
      simp only [arm64SavedOkAcrossFnSpecCall, List.all_cons, Bool.and_eq_true] at hOk
      rcases hOk with ⟨hp, hRest⟩
      have hRec := ih hRest
      cases st with
      | spilled off w =>
          have hSavedEq : (fsUpdateV8To15 fs (MachineRegs.ofState s2)).savedPreserved l =
              fs.savedPreserved l := by
            cases l with
            | v n =>
                simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hp
                simp [fsUpdateV8To15, hp]
            | _ => rfl
          simp only [PreservedMap.interp, PreservedMap.entryRes, v4_sepConj, v4_ptsTo, hSavedEq]
          refine Entails.trans (sepConj_mono_right _ hRec) ?_
          refine Entails.trans
            (Q := ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, SavedLocState.inReg) ∈ rest →
                Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
              (ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (fs.savedPreserved l)) ∗
                PreservedMap.interp arm64L0Machine (fsUpdateV8To15 fs (MachineRegs.ofState s2)) rest s2))
            (by sep_perm) (pure_sepConj_elim_left fun hAll => ?_)
          refine pure_sepConj_intro_left ?_ Entails.rfl
          intro n h8 h15 hm
          cases hm with
          | tail _ hm' => exact hAll n h8 h15 hm'
      | inReg =>
          cases l with
          | x n =>
              simp only [decide_eq_true_eq] at hp
              have hMemGpr : Arm64Loc.x n ∈ arm64GprCalleeSaved := by
                rcases n with ⟨k, hk⟩; dsimp only at hp
                have hCases : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
                    k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
                rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [arm64GprCalleeSaved]
              simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, v4_sepConj, v4_pure, fsUpdateV8To15]
              have hEq2 : Arm64Loc.readLoc s2 (.x n) = Arm64Loc.readLoc s1 (.x n) :=
                hS2Eq (.x n) hMemGpr
              rw [hEq2]
              refine Entails.trans (sepConj_mono_right _ hRec) ?_
              refine Entails.trans
                (Q := ⌜∀ m : Fin 32, 8 ≤ m.val → m.val ≤ 15 → (Arm64Loc.v m, SavedLocState.inReg) ∈ rest →
                    Arm64Loc.readLoc s1 (.v m) = fs.savedPreserved (.v m)⌝ ∗
                  (⌜Arm64Loc.readLoc s1 (.x n) = fs.savedPreserved (.x n)⌝ ∗
                    PreservedMap.interp arm64L0Machine (fsUpdateV8To15 fs (MachineRegs.ofState s2)) rest s2))
                (by sep_perm) (pure_sepConj_elim_left fun hAll => ?_)
              refine pure_sepConj_intro_left ?_ Entails.rfl
              intro m h8 h15 hm
              cases hm with
              | tail _ hm' => exact hAll m h8 h15 hm'
          | v n =>
              simp only [decide_eq_true_eq] at hp
              rcases hp with ⟨h8, h15⟩
              simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, v4_sepConj, v4_pure]
              refine pure_sepConj_elim_left fun hEq1 => ?_
              refine Entails.trans hRec (pure_sepConj_elim_left fun hAll => ?_)
              refine pure_sepConj_intro_left ?_ ?_
              · intro m hm8 hm15 hm
                cases hm with
                | head => exact hEq1
                | tail _ hm' => exact hAll m hm8 hm15 hm'
              · have hSelf : Arm64Loc.readLoc s2 (.v n) =
                    (fsUpdateV8To15 fs (MachineRegs.ofState s2)).savedPreserved (.v n) := by
                  simp only [fsUpdateV8To15, h8, h15, and_self, ↓reduceIte, Arm64Loc.readLoc,
                    MachineRegs.readVReg128_ofState]
                  rfl
                exact pure_sepConj_intro_left hSelf Entails.rfl
          | sp | flagN | flagZ | flagC | flagV =>
              simp at hp

private theorem fsCompat_updateV8To15 {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (hCompat : FsCompat rb0 ab fs)
    (hCs : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2))
    (hAllIn : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ pm)
    (hSync : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ pm →
      Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)) :
    FsCompat rb0 ab (fsUpdateV8To15 fs (MachineRegs.ofState s2)) := by
  rcases hCompat with ⟨hSp, hRet, hAb, hTy, hGpr, hSpSav, hV815⟩
  refine ⟨hSp, hRet, hAb, fun l => ?_, fun l hl => ?_, hSpSav, fun n h8 h15 => ?_⟩
  · cases l with
    | v n =>
        dsimp only [fsUpdateV8To15]
        split
        · rfl
        · exact hTy (.v n)
    | _ => exact hTy _
  · cases l with
    | v _ => simp [arm64GprCalleeSaved] at hl
    | _ => exact hGpr _ hl
  · simp only [fsUpdateV8To15, h8, h15, and_self, ↓reduceIte, Val.as128]
    rw [d815_eq_of_calleeSaved hCs n h8 h15]
    have hEq := hSync n h8 h15 (hAllIn n h8 h15)
    have h1 : (MachineRegs.ofState s1).readVReg128 (BitVec.ofNat 5 n.val) =
        (fs.savedPreserved (.v n)).as128 := by
      have := congrArg Val.as128 hEq
      simp only [Arm64Loc.readLoc, MachineRegs.readVReg128_ofState, Val.as128] at this ⊢
      exact this
    rw [h1]
    exact hV815 n h8 h15

private theorem arm64V8To15InReg_sound {pm : PreservedMap Arm64Loc}
    (h : arm64V8To15InReg pm = true) (n : Fin 32) (h8 : 8 ≤ n.val) (h15 : n.val ≤ 15) :
    (Arm64Loc.v n, .inReg) ∈ pm := by
  have hMemList : Arm64Loc.v n ∈ [Arm64Loc.v8, Arm64Loc.v9, Arm64Loc.v10, Arm64Loc.v11,
      Arm64Loc.v12, Arm64Loc.v13, Arm64Loc.v14, Arm64Loc.v15] := by
    rcases n with ⟨k, hk⟩; dsimp only at h8 h15
    have hCases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  simp only [arm64V8To15InReg, List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h (Arm64Loc.v n) hMemList with ⟨⟨l, sl⟩, hIn, hLocEq, hStEq⟩
  have hl : l = Arm64Loc.v n := arm64LocIdx_inj (eq_of_beq hLocEq)
  have hsl : sl = .inReg := by
    cases sl with
    | inReg => rfl
    | spilled _ _ => simp [SavedLocState.beq] at hStEq
  subst hl; subst hsl; exact hIn

private theorem locMap_lookup_filter_key' (m : LocMap Arm64Loc) (P : Arm64Loc → Bool)
    (l : Arm64Loc) :
    @LocMap.lookup Arm64Loc arm64LocDecEq (m.filter fun p => P p.1) l =
      if P l then @LocMap.lookup Arm64Loc arm64LocDecEq m l else none := by
  induction m with
  | nil => simp [LocMap.lookup]
  | cons p rest ih =>
    rcases p with ⟨l', v'⟩
    cases hp : P l' with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, ih, LocMap.lookup]
      by_cases heq : l' = l
      · subst heq; simp [hp]
      · simp [heq]
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, LocMap.lookup]
      by_cases heq : l' = l
      · subst heq; simp [hp]
      · simp [heq, ih]

private theorem envMatches_pushLocsAux_live' {locs : List Arm64Loc} {acc : LocMap Arm64Loc}
    {env : List Val} {s : _root_.Arm64.State}
    (hAcc : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc acc env s) :
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.pushLocsAux Arm64Loc arm64LocDecEq locs acc)
      ((locs.map (Arm64Loc.readLoc s)).reverse ++ env) s := by
  induction locs generalizing acc env with
  | nil => simpa [LocMap.pushLocsAux] using hAcc
  | cons l rest ih =>
    simp only [LocMap.pushLocsAux, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (@LocMap.envMatches_bind_live _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      acc env s hAcc l)

private theorem arm64LocListEq_sound' : ∀ {xs ys : List Arm64Loc},
    arm64LocListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
      simp only [arm64LocListEq, Bool.and_eq_true] at h
      rw [arm64LocIdx_inj (eq_of_beq h.1), arm64LocListEq_sound' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [arm64LocListEq] at h

private theorem arm64LocMapEq_sound' : ∀ {xs ys : LocMap Arm64Loc},
    arm64LocMapEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
      simp only [arm64LocMapEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [arm64LocIdx_inj (eq_of_beq h.1.1), h.1.2, arm64LocMapEq_sound' h.2]

private theorem savedLocState_beq_sound' {a b : SavedLocState}
    (h : SavedLocState.beq a b = true) : a = b := by
  cases a <;> cases b <;>
    simp only [SavedLocState.beq, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    try exact False.elim (Bool.false_ne_true h)
  · rfl
  · rename_i o1 w1 o2 w2
    rcases h with ⟨ho, hw⟩; subst ho
    cases w1 <;> cases w2 <;> simp only [memWEq] at hw <;>
      try exact False.elim (Bool.false_ne_true hw)
    all_goals rfl

private theorem arm64SavedMapEq_sound' : ∀ {xs ys : PreservedMap Arm64Loc},
    arm64SavedMapEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
      simp only [arm64SavedMapEq, Bool.and_eq_true] at h
      rw [arm64LocIdx_inj (eq_of_beq h.1.1), savedLocState_beq_sound' h.1.2, arm64SavedMapEq_sound' h.2]

private theorem allocas_nil_of_noLocalAlloca {nextIdx : Nat} {chunks : List FrameChunk}
    {al : List AllocaSlot}
    (hChk : checkFrameChunksAllocasAux nextIdx chunks al = true)
    (hNo : chunks.any (fun | .localAlloca _ _ => true | _ => false) = false) :
    al = [] := by
  induction chunks generalizing nextIdx al with
  | nil =>
      cases al with
      | nil => rfl
      | cons _ _ => simp [checkFrameChunksAllocasAux] at hChk
  | cons c cs ih =>
      cases c with
      | saved => exact ih hChk hNo
      | pad _ => exact ih hChk hNo
      | localAlloca _ _ => simp at hNo

private theorem calleeSavedPreserved_trans {rb0 rb1 rb2 : MachineRegs}
    (h1 : CalleeSavedPreserved rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) :
    CalleeSavedPreserved rb0 rb2 := by
  cases h1; cases h2; constructor <;> simp_all

private theorem arm64GprLoc?_readReg64 {rn : Reg} {loc : Arm64Loc} {s : _root_.Arm64.State}
    (hGpr : arm64GprLoc? rn = some loc) :
    (Arm64Loc.readLoc s loc).as64 = (MachineRegs.ofState s).readReg64 rn := by
  cases rn with
  | sp | xzr => simp [arm64GprLoc?] at hGpr
  | gpr idx =>
      simp only [arm64GprLoc?] at hGpr
      split at hGpr
      · rename_i hlt
        cases hGpr
        have hBit : BitVec.ofNat 5 idx.toNat = idx := by apply BitVec.eq_of_toNat_eq; simp
        have hNe31 : (idx == 31#5) = false := by
          rw [beq_eq_false_iff_ne]; intro h; subst h; exact absurd hlt (by decide)
        simp [Arm64Loc.readLoc, Val.as64, MachineRegs.readReg64, MachineRegs.readGpr_ofState, hBit, hNe31]
      · cases hGpr

private theorem l1Ctx_dup_extract_erased {ctx P : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ P) := by
  haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
    l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
  have h1 : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ P := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_right _ _) h))
  exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ h1)

private theorem l1Ctx_dup_mode_erased {ctx : SepProp} [SepPersistent ctx] :
    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ arm64ModeCtx .erased) := by
  haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
    l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
  have h1 : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ arm64ModeCtx .erased := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_left _ _) effErased_to_channels))
  exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ h1)

private theorem l1Ctx_dup_step_erased {ctx P : SepProp} [SepPersistent ctx] (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
       l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗ P) := by
  haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
    l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
  ipm enter as [hL]
  ipm have [hL, hL2] consuming hL by
    Entails.of_eq (pers_dup (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)))
  ipm have [hL, hM] consuming hL by l1Ctx_dup_mode_erased (ctx := ctx)
  ipm have [hL, hD] consuming hL by l1Ctx_dup_extract_erased (ctx := ctx) h
  ipm frame!

private theorem findArm64StxrInsnSplitAux_sound (cc : CallConv Arm64Loc)
    (insn : Instr) (st st' : Arm64StepState) (revPref ops ops1 ops2 : List Op)
    (h : findArm64StxrInsnSplitAux cc insn st revPref ops = some (st', ops1, ops2)) :
    checkArm64StxrInsn .erased cc insn st ops1 = some st' ∧ revPref.reverse ++ ops = ops1 ++ ops2 := by
  induction ops generalizing revPref with
  | nil =>
      simp only [findArm64StxrInsnSplitAux] at h
      cases hChk : checkArm64StxrInsn .erased cc insn st revPref.reverse with
      | none => simp [hChk] at h
      | some st0 =>
          simp only [hChk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hChk, by simp⟩
  | cons op more ih =>
      simp only [findArm64StxrInsnSplitAux] at h
      cases hChk : checkArm64StxrInsn .erased cc insn st revPref.reverse with
      | none =>
          simp only [hChk] at h
          obtain ⟨h1, h2⟩ := ih (op :: revPref) h
          exact ⟨h1, by simpa [List.reverse_cons, List.append_assoc] using h2⟩
      | some st0 =>
          simp only [hChk, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hChk, rfl⟩

private theorem findArm64StxrInsnSplit_sound_local (cc : CallConv Arm64Loc)
    (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64StxrInsnSplit cc insn st ops = some (st', ops1, ops2)) :
    checkArm64StxrInsn .erased cc insn st ops1 = some st' ∧ ops = ops1 ++ ops2 := by
  cases insn with
  | stxr sz rel rs rt rn =>
      have ⟨h1, h2⟩ := findArm64StxrInsnSplitAux_sound cc (.stxr sz rel rs rt rn) st st' [] ops ops1 ops2 h
      exact ⟨h1, by simpa using h2⟩
  | _ => simp [findArm64StxrInsnSplit] at h

public theorem arm64WpSyscall_frame (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp) :
    (R ∗ arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64V4Arch.wpSyscall lm cfg onExit nr args (fun r => R ∗ k r) := by
  simp only [arm64V4Arch, arm64WpSyscall]
  cases hwl : arm64SyscallContract.whitelist nr with
  | none => dsimp only; exact sepConj_elim_right _ _
  | some sc =>
      dsimp only
      refine sepForall_intro fun pc => sepForall_intro fun rb =>
        sepForall_intro fun dq => sepForall_intro fun tr =>
        sepImp_intro (sepImp_intro ?_)
      have hInst :
          (∀ₛ (pc' : BitVec 64) (rb' : MachineRegs) (dq' : Dfrac) (tr' : List (AsmCore.Effect RegWidth)),
            ⌜pc'.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb'⌝ -∗
            (arm64SyscallSite pc' rb' dq' cfg.tlsBase ∗ arm64SyscallLeakRes lm tr') -∗
            if sc.isExiting then ExecAtEff onExit pc'
            else ∀ₛ onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
              ⌜∀ o tr0, onExit o tr0 → onExit' o tr0⌝ -∗
              WpAtEff onExit' pc' (fun pc'' =>
                ⌜pc'' = pc' + 4#64⌝ ∗ arm64DitInv lm ∗ tpidrOwn dq' cfg.tlsBase ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes lm tr'' ∗ regsOwn { rb' with x0 := r } ∗ k (.int .w64 r))) ⊢
          (⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗
            (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) -∗
            if sc.isExiting then ExecAtEff onExit pc
            else ∀ₛ onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
              ⌜∀ o tr0, onExit o tr0 → onExit' o tr0⌝ -∗
              WpAtEff onExit' pc (fun pc'' =>
                ⌜pc'' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ tpidrOwn dq cfg.tlsBase ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes lm tr'' ∗ regsOwn { rb with x0 := r } ∗ k (.int .w64 r))) :=
        Entails.trans (sepForall_elim _ pc)
          (Entails.trans (sepForall_elim _ rb)
            (Entails.trans (sepForall_elim _ dq) (sepForall_elim _ tr)))
      have hEval :
          (((R ∗ (∀ₛ (pc' : BitVec 64) (rb' : MachineRegs) (dq' : Dfrac) (tr' : List (AsmCore.Effect RegWidth)),
                ⌜pc'.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb'⌝ -∗
                (arm64SyscallSite pc' rb' dq' cfg.tlsBase ∗ arm64SyscallLeakRes lm tr') -∗
                if sc.isExiting then ExecAtEff onExit pc'
                else ∀ₛ onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
                  ⌜∀ o tr0, onExit o tr0 → onExit' o tr0⌝ -∗
                  WpAtEff onExit' pc' (fun pc'' =>
                    ⌜pc'' = pc' + 4#64⌝ ∗ arm64DitInv lm ∗ tpidrOwn dq' cfg.tlsBase ∗
                    ∃ₛ r : BitVec 64, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                      arm64SyscallLeakRes lm tr'' ∗ regsOwn { rb' with x0 := r } ∗ k (.int .w64 r)))) ∗
            ⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝) ∗
            (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr)) ⊢
          (R ∗ if sc.isExiting then ExecAtEff onExit pc
            else ∀ₛ onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
              ⌜∀ o tr0, onExit o tr0 → onExit' o tr0⌝ -∗
              WpAtEff onExit' pc (fun pc'' =>
                ⌜pc'' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ tpidrOwn dq cfg.tlsBase ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes lm tr'' ∗ regsOwn { rb with x0 := r } ∗ k (.int .w64 r))) := by
        refine Entails.trans
          (Q := R ∗
            (((∀ₛ (pc' : BitVec 64) (rb' : MachineRegs) (dq' : Dfrac) (tr' : List (AsmCore.Effect RegWidth)),
                ⌜pc'.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb'⌝ -∗
                (arm64SyscallSite pc' rb' dq' cfg.tlsBase ∗ arm64SyscallLeakRes lm tr') -∗
                if sc.isExiting then ExecAtEff onExit pc'
                else ∀ₛ onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
                  ⌜∀ o tr0, onExit o tr0 → onExit' o tr0⌝ -∗
                  WpAtEff onExit' pc' (fun pc'' =>
                    ⌜pc'' = pc' + 4#64⌝ ∗ arm64DitInv lm ∗ tpidrOwn dq' cfg.tlsBase ∗
                    ∃ₛ r : BitVec 64, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                      arm64SyscallLeakRes lm tr'' ∗ regsOwn { rb' with x0 := r } ∗ k (.int .w64 r))) ∗
              ⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝) ∗
            (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr)))
          (by sep_perm)
          (sepConj_mono_right R (Entails.trans (sepConj_mono_left _
            (Entails.trans (sepConj_mono_left _ hInst) (sepImp_mp _ _))) (sepImp_mp _ _)))
      refine Entails.trans hEval ?_
      cases sc.isExiting with
      | true => exact sepConj_elim_right _ _
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine sepForall_intro fun onExit' => sepImp_intro ?_
          refine Entails.trans
            (Q := (WpAtEff onExit' pc (fun pc'' =>
              ⌜pc'' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ tpidrOwn dq cfg.tlsBase ∗
              ∃ₛ r : BitVec 64, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                arm64SyscallLeakRes lm tr'' ∗ regsOwn { rb with x0 := r } ∗ k (.int .w64 r)) ∗ R))
            ?_ ?_
          · refine Entails.trans
              (Q := ((∀ₛ onExit'' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
                ⌜∀ o tr0, onExit o tr0 → onExit'' o tr0⌝ -∗
                WpAtEff onExit'' pc (fun pc'' =>
                  ⌜pc'' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ tpidrOwn dq cfg.tlsBase ∗
                  ∃ₛ r : BitVec 64, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                    arm64SyscallLeakRes lm tr'' ∗ regsOwn { rb with x0 := r } ∗ k (.int .w64 r))) ∗
                ⌜∀ o tr0, onExit o tr0 → onExit' o tr0⌝) ∗ R)
              (by sep_perm) ?_
            exact sepConj_mono_left R (Entails.trans (sepConj_mono_left _ (sepForall_elim _ onExit')) (sepImp_mp _ _))
          · refine Entails.trans (wpAtEff_frame R) (wpAtEff_mono fun pc'' => ?_)
            refine Entails.trans
              (Q := ⌜pc'' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ tpidrOwn dq cfg.tlsBase ∗
                ((∃ₛ r : BitVec 64, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes lm tr'' ∗ regsOwn { rb with x0 := r } ∗ k (.int .w64 r)) ∗ R))
              (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
            simp only [sepExists_sepConj_left]
            apply sepExists_elim; intro r
            apply sepExists_elim; intro tr''
            refine Entails.trans ?_ (sepExists_intro _ r)
            refine Entails.trans ?_ (sepExists_intro _ tr'')
            sep_perm

/-! ## 3. Call, Indirect-Call, Tail-Call, and ADRP+ADD Step Soundness -/

private theorem checkArm64AtomCall26_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hFrameMod : hints.frameSize % 16 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hCompat : FsCompat rb0 ab fs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomCall26 atom ccTable cc hints off st (.call sym ccId argVars) = some st')
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      FsCompat rb0 ab fs' →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        (.call sym ccId argVars) env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomCall26] at hChk
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp only [hRel] at hChk; simp at hChk
  | some r =>
    simp only [hRel] at hChk
    cases hFind : hints.callees.find? (fun c =>
        (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
    | none => simp only [hFind] at hChk; simp at hChk
    | some desc =>
      simp only [hFind] at hChk
      cases hCc : ccTable.lookup ccId with
      | none => simp only [hCc] at hChk; simp at hChk
      | some calleeCc =>
        simp only [hCc] at hChk
        split at hChk
        · rename_i hCond
          injection hChk with hSt'Eq
          have hDescMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
          have hFindPred := List.find?_some hFind
          simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
          rcases hFindPred with ⟨⟨⟨hSymEq, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
            Option.isSome_iff_exists] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hw0⟩, hNoSlot⟩, hAlign16⟩, hSpOff⟩,
            hNeedLe0⟩, ⟨sig0, hSig0⟩⟩, hNoX30⟩, hArgsChk⟩, hRetDisj⟩, hSavedOk⟩, hV815In⟩
          let sig := { sig0 with stackNeed := calleeStack desc }
          have hSig : callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig :=
            callConvToCallSig?_withStack hSig0
          have hNeedLe : calleeStack desc ≤ maxCalleeStack := hStackLe desc hDescMem hNeedLe0
          have hAllV : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ st.savedMap :=
            arm64V8To15InReg_sound hV815In
          simp only [wpOp, v4_hasCall, v4_sepExistsT, v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp]
          simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
          refine Entails.trans (Q := ⌜envCtx.calls sym ccId spec⌝ ∗ _) (by sep_perm)
            (pure_sepConj_elim_left fun hEnvCall => ?_)
          have hCalleeInfo := hCalls desc calleeCc sig spec hDescMem (by rw [hCcIdEq]; exact hCc)
            hSig (by rw [hSymEq, hCcIdEq]; exact hEnvCall)
          rcases hCalleeInfo with ⟨hNotUndef, hFnSpecBase⟩
          have hStand : isStandaloneRelocOffset atom off = true :=
            isStandaloneRelocOffset_of_kind hRel
              (by rw [hKind]; decide) (by rw [hKind]; decide)
              (by rw [hKind]; decide) (by rw [hKind]; decide)
              (by rw [hKind]; decide) (by rw [hKind]; decide)
          have hRelMem : r ∈ atom.relocs := (relocSiteAt_some hRel).1
          have hFnSpecDest : ctx ⊢ FnSpecAt onExit (pl.callTargetAddend atom.id off r.target r.addend)
              (V4CallSpec.toCallSpec sig spec) := by
            have h1 : ctx ⊢ (AtomVeneersLoaded atom pl ∗
                FnSpecAt onExit (pl.resolveTarget r.target r.addend) (V4CallSpec.toCallSpec sig spec)) := by
              rw [← hTgtEq, ← hAddEq]
              exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hVen hFnSpecBase)
            have h2 := atomVeneersLoaded_callTargetAddend (onExit := onExit) (atom := atom) (pl := pl)
              (r := r) (spec := V4CallSpec.toCallSpec sig spec) hRelMem (Or.inl hKind)
            rw [hOffEq] at h2
            exact Entails.trans h1 h2
          have hCtxExtract : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
               effErased ∗ arm64ModeCtx .erased ∗
               CodeAtomLoaded atom pl ∗
               FnSpecAt onExit (pl.callTargetAddend atom.id off r.target r.addend)
                 (V4CallSpec.toCallSpec sig spec)) := by
            haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
              l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
            have hEff : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ effErased := by
              simp only [l1Ctx, v4_sepConj, v4_pers]
              exact Entails.trans (sepConj_elim_left _ _)
                (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
            have hCtx' : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ ctx := by
              simp only [l1Ctx, v4_sepConj, v4_pers]
              exact Entails.trans (sepConj_elim_left _ _)
                (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
            have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
            ipm enter as [hL]
            ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
            ipm have [hL, hE2] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hEff hMode))
            ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCode))
            ipm have [hL, hF1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
            ipm frame!
          refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
          refine Entails.trans (Q := CodeAtomLoaded atom pl ∗ _) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _
            (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom)) ?_
          rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
          have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
          have hNotUndefR : pl.isUndefWeakTarget r.target = false := by rw [← hTgtEq]; exact hNotUndef
          simp only [singleRelocRealizesWord, hKind, hNotUndefR,
            Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hSingleComp
          rcases hSingleComp with ⟨hRange, hWElfEq⟩
          let dest := pl.callTargetAddend atom.id off r.target r.addend
          have hDecBl : _root_.Arm64.decode wElf = some (.bl (dest - pc)) := by
            rw [hWElfEq]
            exact decode_branchWord_bl hw0 hRange
          have hDecodedBl : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.bl (dest - pc)) := by
            unfold arm64DecodedAt
            refine Entails.trans ?_ (sepExists_intro _ wElf)
            exact pure_sepConj_intro_left ⟨hPcAl, hDecBl, fun h => by cases h⟩ Entails.rfl
          simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
            arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure]
          refine Entails.trans
            (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
              (codeAt pc (leBytes32 wElf) ∗
               l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
               effErased ∗ arm64ModeCtx .erased ∗ CodeAtomLoaded atom pl ∗
               FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
               arm64StateOwn s ∗ emp ∗
               PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
               retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
               StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
               ⌜envCtx.calls sym ccId spec⌝ ∗
               spec.pre (envGetList env argVars) ∗
               (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))))
            (by dsimp only [pc, dest]; sep_perm)
            (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
          let rb1 : MachineRegs := (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)
          let s1 : _root_.Arm64.State := arm64ApplyRegs rb1 s
          have hEvalBl : evalPureInstr? pc (.bl (dest - pc)) (MachineRegs.ofState s) =
              some (dest, rb1) := by
            have hPcAdd : pc + (dest - pc) = dest := by bv_omega
            change some (pc + (dest - pc), rb1) = some (dest, rb1)
            rw [hPcAdd]
          have hStepBl := arm64_step_pure_erased_wp (onExit := fun out _ => onExit out)
            (pc := pc) (nextPc := dest) (insn := .bl (dest - pc)) (s := s) (rb' := rb1) (tr := tr)
            hEvalBl rfl (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
          simp only [arm64L0Machine_ditCtx_erased, arm64L0Machine_leakRes_erased] at hStepBl
          have hSp1 : rb1.sp = rb0.sp - BitVec.ofNat 64 hints.frameSize := by
            have h1 : rb1.sp = s.sp := rfl
            rw [h1, hSpEq]
            simp only [FrameState.withSpOffset, FrameState.currentSp, hSpOff, hCompat.1]
            rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
          have hSp1Al : rb1.sp.toNat % 16 = 0 := by
            rw [hSp1]
            have hNeg : rb0.sp - BitVec.ofNat 64 hints.frameSize =
                rb0.sp + intToBv64 (-(hints.frameSize : Int)) := by
              rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
            rw [hNeg]
            have hAl := sp_aligned_of_offset hSp0Al (by omega : (-(hints.frameSize : Int)) % 16 = 0)
            rw [beq_iff_eq] at hAl
            have hToNat := congrArg BitVec.toNat hAl
            rw [BitVec.toNat_and] at hToNat
            have hMask : (0xf#64 : BitVec 64).toNat = 15 := rfl
            rw [hMask, Nat.and_two_pow_sub_one_eq_mod _ 4] at hToNat
            simpa using hToNat
          have hCapCallee : (V4CallSpec.toCallSpec sig spec).sig.stackNeed ≤ cap - hints.frameSize := by
            have hNeed := (callConvToCallSig?_unpack hSig).2.2.1
            dsimp only [V4CallSpec.toCallSpec]; rw [hNeed]; omega
          have hX30_1 : rb1.x30 = pc + 4#64 := rfl
          have hS1Other : ∀ l : Arm64Loc, l ≠ .x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l := by
            intro l hne
            have hR : Arm64Loc.readLoc s1 l = Arm64Loc.readMachineRegs rb1 l := by
              rw [arm64ApplyRegs_readLoc]
            rw [hR]
            have hRbEq : rb1 = MachineRegs.ofState (Arm64Loc.writeLoc s .x30 (.int .w64 (pc + 4#64))) := by
              have h1 := MachineRegs.ofState_writeReg64 s (.gpr 30#5) (pc + 4#64)
              simpa [rb1, Reg.lr, Arm64Loc.writeLoc, Arm64Loc.x30, _root_.Arm64.CpuState.writeReg64,
                Val.as64] using h1.symm
            rw [hRbEq, Arm64Loc.readMachineRegs_ofState]
            exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
          have hArgsEq : ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1).map abiValToValExact =
              envGetList env argVars := by
            have h1 : (sig.readArgs rb1).map abiValToValExact = readCallConvArgs calleeCc rb1 := by
              rcases callConvToCallSig?_unpack hSig with ⟨hA, _, _, _⟩
              rw [CallSig.readArgs, List.map_map]
              exact arm64Locs_mapM_read rb1 calleeCc.argLocs sig.argLocs hA
            dsimp only [V4CallSpec.toCallSpec]
            rw [h1, readCallConvArgs]
            have hReadEq : calleeCc.argLocs.map (Arm64Loc.readMachineRegs rb1) =
                calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
              apply List.map_congr_left; intro l hl
              have hne : l ≠ .x30 := by
                intro h30; subst h30
                rw [List.any_eq_false] at hNoX30
                have := hNoX30 .x30 hl; simp [arm64LocEq] at this
              have hS1 := hS1Other l hne
              rw [arm64ApplyRegs_readLoc] at hS1
              exact hS1
            rw [hReadEq]
            have hCL : ∀ {locs : List Arm64Loc} {vars : List VarId},
                checkLocsVars st.locMap locs vars = true →
                locs.map (Arm64Loc.readLoc s) = envGetList env vars := by
              intro locs
              induction locs with
              | nil =>
                  intro vars h; cases vars with
                  | nil => rfl
                  | cons _ _ => simp [checkLocsVars] at h
              | cons l rest ih =>
                  intro vars h; cases vars with
                  | nil => simp [checkLocsVars] at h
                  | cons v vs =>
                      simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
                      have hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l = some v := h.1
                      simp only [List.map_cons, envGetList, hMatch l v hLu, ih h.2]
            exact hCL hArgsChk
          have hCallWp :
              (effErased ∗
                FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                regsOwn rb1 ∗
                StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                spec.pre (envGetList env argVars)) ⊢
              WpAtEff (fun out _ => onExit out) dest (fun pc' =>
                ⌜pc' = pc + 4#64⌝ ∗
                ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
                  regsOwn rb2 ∗
                  StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                  spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2)) := by
            have hRetsEq : ∀ rb2, (sig.readRets rb2).map abiValToValExact = readCallConvRets calleeCc rb2 := by
              intro rb2
              rcases callConvToCallSig?_unpack hSig with ⟨_, hR, _, _⟩
              rw [CallSig.readRets, List.map_map]
              exact arm64Locs_mapM_read rb2 calleeCc.retLocs sig.retLocs hR
            have hFnReach : Reaches onExit dest
                (FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                 regsOwn rb1 ∗ StackBelow rb1.sp (cap - hints.frameSize) ∗
                 (V4CallSpec.toCallSpec sig spec).pre ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1))
                (fun pc' =>
                  ⌜pc' = rb1.x30⌝ ∗ ∃ₛ rb2,
                    ⌜CalleeSavedPreservedFor (V4CallSpec.toCallSpec sig spec).sig.flavor rb1 rb2⌝ ∗
                    regsOwn rb2 ∗ StackBelow rb1.sp (cap - hints.frameSize) ∗
                    (V4CallSpec.toCallSpec sig spec).post
                      ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1)
                      ((V4CallSpec.toCallSpec sig spec).sig.readRets rb2)) := by
              have hAbi := fnSpecAt_iff_abiCallOk.mp
                (Entails.refl (FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec)))
              exact (AbiCallOk.def_iff.mp hAbi) rb1 (cap - hints.frameSize) hSp1Al hCapCallee
            have hWp := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hFnReach)
            rw [hSp1, hX30_1] at hWp
            refine Entails.trans ?_ (Entails.trans hWp (wpAtEff_mono fun pc' =>
              sepConj_mono_right _ (sepExists_elim fun rb2 => ?_)))
            · dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
              rw [hArgsEq]; sep_perm
            · refine Entails.trans ?_ (sepExists_intro _ rb2)
              dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
              rw [hArgsEq, hRetsEq rb2]; exact Entails.rfl
          let FrameAfterBl :=
            l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
            effErased ∗
            FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
            retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
            spec.pre (envGetList env argVars) ∗
            (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
              k (retVals.reverse ++ env))
          have hStepBlFramed :
              ((arm64ModeCtx .erased ∗ arm64DecodedAt pc (.bl (dest - pc)) ∗ arm64StateOwn s) ∗
                FrameAfterBl) ⊢
              arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc dest
                (arm64StateOwn s1 ∗ FrameAfterBl) := by
            have hStep0 : (arm64ModeCtx .erased ∗ arm64DecodedAt pc (.bl (dest - pc)) ∗ arm64StateOwn s) ⊢
                arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc dest (arm64StateOwn s1) := by
              refine Entails.trans (by sep_perm) (Entails.trans hStepBl ?_)
              exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
            exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameAfterBl hStep0
          refine L0Machine.wpAtEffAt_bind arm64L0Machine (pc1 := dest)
            (mid := arm64StateOwn s1 ∗ FrameAfterBl) ?_ ?_
          · refine Entails.trans ?_ hStepBlFramed
            refine Entails.trans (Q := (arm64ModeCtx .erased ∗ codeAt pc (leBytes32 wElf) ∗ arm64StateOwn s) ∗ FrameAfterBl)
              (by dsimp only [FrameAfterBl]; sep_perm) ?_
            exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hDecodedBl))
          · let FrameCall :=
              l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
              tpidrOwn .discarded s1.tpidrEl0 ∗
              PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                k (retVals.reverse ++ env))
            have hState1 : arm64StateOwn s1 = (regsOwn rb1 ∗ tpidrOwn .discarded s1.tpidrEl0) := by
              simp [arm64StateOwn, s1, arm64ApplyRegs_ofState]
            have hCallFramed : (arm64StateOwn s1 ∗ FrameAfterBl) ⊢
                WpAtEff (fun out _ => onExit out) dest (fun pc' =>
                  (⌜pc' = pc + 4#64⌝ ∗
                   ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
                     regsOwn rb2 ∗
                     StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                     spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2)) ∗
                  FrameCall) := by
              rw [hState1]
              refine Entails.trans
                (Q := (effErased ∗ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                    regsOwn rb1 ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                    spec.pre (envGetList env argVars)) ∗ FrameCall)
                (by dsimp only [FrameAfterBl, FrameCall]; sep_perm) ?_
              exact Entails.trans (sepConj_mono_left _ hCallWp) (wpAtEff_frame FrameCall)
            refine Entails.trans (Entails.trans hCallFramed
              (Entails.of_eq (sepConj_emp _).symm)) ?_
            refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
              wpAtEff_bind
            refine Entails.trans (sepConj_elim_right _ _) ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hPc' => ?_
            subst hPc'
            rw [sepExists_sepConj_left]
            apply sepExists_elim; intro rb2
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hCsFor => ?_
            have hCs : CalleeSavedPreserved rb1 rb2 := calleeSaved_of_for hCsFor
            let s2 : _root_.Arm64.State := arm64ApplyRegs rb2 s1
            have hRb2Eq : MachineRegs.ofState s2 = rb2 := arm64ApplyRegs_ofState rb2 s1
            have hRb1Eq : MachineRegs.ofState s1 = rb1 := arm64ApplyRegs_ofState rb1 s
            have hCsS : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2) := by
              rw [hRb1Eq, hRb2Eq]; exact hCs
            have hS2Gpr : ∀ l ∈ arm64GprCalleeSaved, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
              intro l hl
              rw [← Arm64Loc.readMachineRegs_ofState s2, ← Arm64Loc.readMachineRegs_ofState s1,
                hRb2Eq, hRb1Eq]
              exact gpr_eq_of_calleeSaved hCs hl
            have hS2Sp : s2.sp = s.sp := by
              have h1 : s2.sp = rb2.sp := by
                have := congrArg MachineRegs.sp hRb2Eq; simpa [MachineRegs.ofState] using this
              have h2 : rb1.sp = s.sp := rfl
              rw [h1, hCs.sp_eq, h2]
            have hS2Tls : s2.tpidrEl0 = tp := by
              rw [arm64ApplyRegs_tpidr, arm64ApplyRegs_tpidr, hTlsEq]
            have hState2 : (regsOwn rb2 ∗ tpidrOwn .discarded s1.tpidrEl0) = arm64StateOwn s2 := by
              simp [arm64StateOwn, hRb2Eq, s2, arm64ApplyRegs_tpidr]
            have hPresS1 : PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s =
                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s1 := by
              have hAux : ∀ (pm : PreservedMap Arm64Loc),
                  arm64SavedOkAcrossFnSpecCall pm = true →
                  PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) pm s =
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) pm s1 := by
                intro pm hok
                induction pm with
                | nil => rfl
                | cons p rest ih =>
                    rcases p with ⟨l, sl⟩
                    simp only [arm64SavedOkAcrossFnSpecCall, List.all_cons, Bool.and_eq_true] at hok
                    simp only [PreservedMap.interp, ih hok.2]
                    cases sl with
                    | spilled _ _ => rfl
                    | inReg =>
                        have hne : l ≠ .x30 := by
                          cases l with
                          | x n =>
                              simp only [decide_eq_true_eq] at hok
                              intro heq; cases heq; exact absurd hok.1.2 (by decide)
                          | v _ => intro heq; cases heq
                          | sp | flagN | flagZ | flagC | flagV => simp at hok
                        simp [PreservedMap.entryRes, arm64L0Machine, hS1Other l hne]
              exact hAux st.savedMap hSavedOk
            let fs' : FrameState Arm64Loc := fsUpdateV8To15 fs rb2
            have hFs'Eq : fsUpdateV8To15 (fs.withSpOffset st.spOffset) (MachineRegs.ofState s2) =
                fs'.withSpOffset st.spOffset := by
              rw [hRb2Eq]; rfl
            have hPresSync :
                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ⊢
                ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ st.savedMap →
                  Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
                PreservedMap.interp arm64L0Machine (fs'.withSpOffset st.spOffset) st.savedMap s2 := by
              rw [hPresS1, ← hFs'Eq]
              exact preservedMap_v815_sync hSavedOk hCsS hS2Gpr
            have hRetEq : retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s =
                retAddrRes arm64L0Machine cc (fs'.withSpOffset st.spOffset) st.retState s2 := by
              simp only [retAddrRes, arm64L0Machine]
              split
              · rfl
              · rename_i hNoCallerSlot
                cases hst : st.retState with
                | spilled _ _ => rfl
                | inReg =>
                    simp only [retAddrDisjoint, hNoCallerSlot, hst, Bool.false_eq_true, ite_false,
                      List.all_cons, List.all_nil, Bool.and_true] at hRetDisj
                    exact absurd rfl (@of_decide_eq_true _ (@instDecidableNot _ (arm64LocDecEq _ _)) hRetDisj)
            let retVals := readCallConvRets calleeCc rb2
            have hRetsS2 : calleeCc.retLocs.map (Arm64Loc.readLoc s2) = retVals := by
              dsimp only [retVals, readCallConvRets]
              apply List.map_congr_left; intro l _
              rw [← Arm64Loc.readMachineRegs_ofState s2, hRb2Eq]
            have hKeptMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) env s2 := by
              intro l v hl
              rw [locMap_lookup_filter_key'] at hl
              cases hsurv : arm64AtomCallSurvivingLoc l with
              | false => rw [hsurv] at hl; cases hl
              | true =>
                  rw [hsurv] at hl
                  have hOrig := hMatch l v hl
                  simp only [arm64AtomCallSurvivingLoc, Bool.or_eq_true, List.any_eq_true] at hsurv
                  rcases hsurv with hsp | ⟨pl', hplMem, hplEq⟩
                  · have hlSp : l = .sp := arm64LocIdx_inj (eq_of_beq hsp)
                    subst hlSp; simp [Arm64Loc.readLoc, hS2Sp] at hOrig ⊢; exact hOrig
                  · have hEq : pl' = l := arm64LocIdx_inj (eq_of_beq hplEq)
                    subst hEq
                    have hne30 : pl' ≠ .x30 := by
                      intro h30; subst h30; simp [arm64GprCalleeSaved] at hplMem
                    rw [hS2Gpr pl' hplMem, hS1Other pl' hne30, hOrig]
            have hNextMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (arm64AtomCallNextLocMap st.locMap calleeCc) (retVals.reverse ++ env) s2 := by
              dsimp only [arm64AtomCallNextLocMap, LocMap.pushLocs]
              rw [← hRetsS2]
              exact envMatches_pushLocsAux_live' hKeptMatch
            have hStepRel2 :
                (arm64StateOwn s2 ∗
                 PreservedMap.interp arm64L0Machine (fs'.withSpOffset st.spOffset) st.savedMap s2 ∗
                 retAddrRes arm64L0Machine cc (fs'.withSpOffset st.spOffset) st.retState s2) ⊢
                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
                  st'.locMap st'.savedMap st'.retState (retVals.reverse ++ env) tr s2 := by
              rw [← hSt'Eq]
              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure]
              refine pure_sepConj_intro_left ⟨hNextMatch, ?_, hS2Tls⟩ ?_
              · rw [hS2Sp, hSpEq]; rfl
              · sep_perm
            have hWandK : ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
                spec.post (envGetList env argVars) retVals) ⊢ k (retVals.reverse ++ env) :=
              Entails.trans (sepConj_mono_left _ (sepForall_elim _ retVals)) (sepImp_mp _ _)
            refine Entails.trans
              (Q := PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                 (regsOwn rb2 ∗ tpidrOwn .discarded s1.tpidrEl0) ∗
                 retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                 StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                 ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
                  spec.post (envGetList env argVars) retVals)))
              (by dsimp only [FrameCall, retVals]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ hPresSync) ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hSync => ?_
            have hCompat' : FsCompat rb0 ab fs' := by
              have hEqFs' : fs' = fsUpdateV8To15 fs (MachineRegs.ofState s2) := by rw [hRb2Eq]
              rw [hEqFs']
              exact fsCompat_updateV8To15 hCompat hCsS hAllV hSync
            refine Entails.trans ?_ (hCont fs' s2 (retVals.reverse ++ env) tr hCompat')
            rw [hState2, hRetEq]
            refine Entails.trans
              (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                (arm64StateOwn s2 ∗
                 PreservedMap.interp arm64L0Machine (fs'.withSpOffset st.spOffset) st.savedMap s2 ∗
                 retAddrRes arm64L0Machine cc (fs'.withSpOffset st.spOffset) st.retState s2) ∗
                StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
                 spec.post (envGetList env argVars) retVals))
              (by sep_perm) ?_
            exact sepConj_mono_right _ (sepConj_mono hStepRel2 (sepConj_mono_right _ hWandK))
        · cases hChk

private theorem checkMuslAtomAdrpAdd_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st st' : Arm64StepState} {sym : SymId} {symAddend : Int}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkMuslAtomAdrpAdd atom cc hints off st (.pure (.symAddr sym symAddend) []) = some st')
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 8#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        (.pure (.symAddr sym symAddend) []) env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkMuslAtomAdrpAdd] at hChk
  cases hPair : relaxableAdrpAddAt atom off with
  | none => simp only [hPair] at hChk; cases hChk
  | some p =>
      rcases p with ⟨rdBits, r1⟩
      simp only [hPair] at hChk
      cases hFind : hints.dataRefs.find? (fun d =>
          (d.sym == sym) && (d.symAddend == symAddend) &&
          (d.target == r1.target) && (d.addend == r1.addend)) with
      | none => simp only [hFind] at hChk; cases hChk
      | some desc =>
          simp only [hFind] at hChk
          let rd := Reg.fromZRBits (rdBits.setWidth 5)
          cases hGpr : arm64GprLoc? rd with
          | none => simp only [rd, hGpr] at hChk; cases hChk
          | some loc =>
              simp only [rd, hGpr] at hChk
              cases hClob : canClobberLoc cc st loc with
              | false => simp only [hClob] at hChk; cases hChk
              | true =>
                  simp only [hClob, ↓reduceIte, Option.some.injEq] at hChk
                  have hDescMem : desc ∈ hints.dataRefs := List.mem_of_find?_eq_some hFind
                  have hFindPred := List.find?_some hFind
                  simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                  rcases hFindPred with ⟨⟨⟨hSymEq, hSymAddEq⟩, hTgtEq⟩, hAddEq⟩
                  have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend =
                      pl.resolveTarget r1.target r1.addend := by
                    rw [← hSymEq, ← hSymAddEq, ← hTgtEq, ← hAddEq]
                    exact hDataRefs desc hDescMem
                  let targetAddr := pl.resolveTarget r1.target r1.addend
                  let rb := MachineRegs.ofState s
                  let rb' := rb.writeReg64 rd targetAddr
                  let s' := arm64ApplyRegs rb' s
                  have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc = false := by
                    simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at hClob
                    exact hClob.1
                  have hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [loc] = true := by
                    simp only [canClobberLoc, Bool.and_eq_true] at hClob
                    exact hClob.2
                  have hReach : Reaches onExit pc (ctx ∗ regsOwn rb ∗ emp)
                      (fun pc' => ⌜pc' = pc + 8#64⌝ ∗ regsOwn rb') :=
                    step_atom_adrpAdd hCode hPair hAlignAtom
                      (Reaches.mono_pre
                        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                        (Reaches.refl onExit (pc + 8#64) (regsOwn rb')))
                  have hWpStep : (effErased ∗ ctx ∗ regsOwn rb) ⊢
                      WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 8#64⌝ ∗ regsOwn rb') := by
                    have h1 := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
                    refine Entails.trans ?_ h1
                    have hEmp : (ctx ∗ regsOwn rb) ⊢ (ctx ∗ regsOwn rb ∗ emp) :=
                      Entails.of_eq (by sep_perm)
                    exact sepConj_mono_right _ hEmp
                  have hCtxExtract : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
                      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ effErased ∗ ctx) := by
                    haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
                      l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
                    have hEC : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ (effErased ∗ ctx) := by
                      simp only [l1Ctx, v4_sepConj, v4_pers]
                      exact Entails.trans (sepConj_elim_left _ _) (pers_elim _)
                    exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEC)
                  simp only [wpOp, evalCorePureOp, L1StepRel, l0_readLoc, l0_readSp, l0_readTls,
                    l0_stateOwn, v4_tlsBase, arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure,
                    arm64StateOwn]
                  have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
                  rw [hSymArch, hAddrEq]
                  refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
                  refine Entails.trans
                    (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                        s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                      ((effErased ∗ ctx ∗ regsOwn rb) ∗
                        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                         tpidrOwn .discarded s.tpidrEl0 ∗
                         PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                         retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                         k (Val.int .w64 targetAddr :: env))))
                    (by dsimp only [rb, targetAddr]; sep_perm)
                    (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                  let FrameR :=
                    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    tpidrOwn .discarded s.tpidrEl0 ∗
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                    k (Val.int .w64 targetAddr :: env)
                  have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
                  refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                    wpAtEff_bind
                  refine Entails.trans (sepConj_elim_right _ _) ?_
                  rw [sepConj_assoc]
                  refine pure_sepConj_elim_left fun hPc' => ?_
                  subst hPc'
                  have hRdGpr : ∃ idx : BitVec 5, ∃ hlt : idx.toNat < 31,
                      rd = .gpr idx ∧ loc = .x ⟨idx.toNat, hlt⟩ := by
                    cases hRd : rd with
                    | sp | xzr => rw [hRd] at hGpr; simp [arm64GprLoc?] at hGpr
                    | gpr idx =>
                        rw [hRd] at hGpr
                        simp only [arm64GprLoc?] at hGpr
                        split at hGpr
                        · rename_i hlt; cases hGpr; exact ⟨idx, hlt, rfl, rfl⟩
                        · cases hGpr
                  rcases hRdGpr with ⟨idx, hlt, hRdEq, hLocEq⟩
                  have hRb'Eq : rb' = MachineRegs.ofState (Arm64Loc.writeLoc s loc (.int .w64 targetAddr)) := by
                    have hBit : BitVec.ofNat 5 idx.toNat = idx := by apply BitVec.eq_of_toNat_eq; simp
                    have hNe31 : (idx == 31#5) = false := by
                      rw [beq_eq_false_iff_ne]; intro h; subst h; exact absurd hlt (by decide)
                    have hW : Arm64Loc.writeLoc s loc (.int .w64 targetAddr) = s.writeReg64 (.gpr idx) targetAddr := by
                      rw [hLocEq]
                      simp [Arm64Loc.writeLoc, Val.as64, hBit, _root_.Arm64.CpuState.writeReg64, hNe31]
                    rw [hW, MachineRegs.ofState_writeReg64]
                    dsimp only [rb', rb]; rw [hRdEq]
                  have hReadEq : ∀ l : Arm64Loc, Arm64Loc.readLoc s' l =
                      Arm64Loc.readLoc (Arm64Loc.writeLoc s loc (.int .w64 targetAddr)) l := by
                    intro l
                    rw [arm64ApplyRegs_readLoc, hRb'Eq]
                    exact Arm64Loc.readMachineRegs_ofState _ l
                  have hLocTy : loc.ty = .int .w64 := by rw [hLocEq]
                  have hSp' : s'.sp = (fs.withSpOffset st.spOffset).currentSp := by
                    have hNeSp : loc ≠ .sp := by rw [hLocEq]; intro h; cases h
                    have h1 := hReadEq .sp
                    rw [Arm64Loc.readLoc_writeLoc_other s hNeSp] at h1
                    simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1
                    exact h1.trans hSpEq
                  have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc 0)
                      (Val.int .w64 targetAddr :: env) s' := by
                    intro l v hlu
                    rw [hReadEq l]
                    by_cases hld : l = loc
                    · subst hld
                      rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu; cases hlu
                      rw [Arm64Loc.readLoc_writeLoc_same s l (.int .w64 targetAddr) hLocTy.symm]
                      rfl
                    · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld,
                          @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
                      cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                      | none => simp [hlu0] at hlu
                      | some v0 =>
                          simp only [hlu0, Option.map_some, Option.some.injEq] at hlu; subst hlu
                          rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld)]
                          simpa [envGet] using hMatch l v0 hlu0
                  have hPresEq : PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s' =
                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s := by
                    have h1 : ∀ pm : PreservedMap Arm64Loc,
                        (∀ l, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
                          Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l) →
                        PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) pm s' =
                          PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) pm s := by
                      intro pm; induction pm with
                      | nil => intro _; rfl
                      | cons p rest ih =>
                          intro hAg
                          rcases p with ⟨l, st0⟩
                          simp only [PreservedMap.interp]
                          have hRest := ih (fun l0 hl0 => hAg l0 (by
                            simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]
                            exact Or.inr hl0))
                          rw [hRest]
                          cases st0 with
                          | spilled _ _ => rfl
                          | inReg =>
                              have hL : Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l :=
                                hAg l (by simp [PreservedMap.hasInReg])
                              simp only [PreservedMap.entryRes, l0_readLoc, hL]
                    refine h1 st.savedMap fun l hl => ?_
                    rw [hReadEq l]
                    have hne : l ≠ loc := by intro heq; subst heq; rw [hl] at hNotSaved; cases hNotSaved
                    exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
                  have hRetEq : retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s' =
                      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s := by
                    cases hRS : st.retState with
                    | spilled _ _ => simp [retAddrRes]
                    | inReg =>
                        cases hSl : cc.callerReturnSlot with
                        | true => simp [retAddrRes, hSl]
                        | false =>
                            have hne : loc ≠ .x30 := by
                              intro hEq; subst hEq
                              simp [retAddrDisjoint, hRS, hSl] at hRetDisj
                            have hX30 : Arm64Loc.readLoc s' .x30 = Arm64Loc.readLoc s .x30 := by
                              rw [hReadEq .x30]
                              exact Arm64Loc.readLoc_writeLoc_other s hne _
                            simp [retAddrRes, hSl, l0_readLoc, l0_lrLoc, hX30]
                  have hState' : arm64StateOwn s' = (regsOwn rb' ∗ tpidrOwn .discarded s.tpidrEl0) := by
                    simp [arm64StateOwn, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
                  refine Entails.trans ?_ (hCont s' (Val.int .w64 targetAddr :: env))
                  rw [← hChk]
                  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                    arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure, hState', hPresEq, hRetEq]
                  refine Entails.trans
                    (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                      ((regsOwn rb' ∗ tpidrOwn .discarded s.tpidrEl0) ∗
                        emp ∗
                        PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                        retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                      k (Val.int .w64 targetAddr :: env))
                    (by dsimp only [FrameR]; sep_perm) ?_
                  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                  exact pure_sepConj_intro_left ⟨hMatch', hSp', hTlsEq⟩ Entails.rfl

private theorem checkMuslAtomTailJump26_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st : Arm64StepState}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCompat : FsCompat rb0 ab fs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkMuslAtomTailJump26 atom ccTable cc hints off st [] (.tailCall sym ccId argVars) = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailStack :
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
      StackBelow rb0.sp cap)
    (hTailPost : ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      pc' = rb0.x30 → CalleeSavedPreserved rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ tpidrOwn .discarded tp) ⊢ cont pc') :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
      freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) ∗
      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCall sym ccId argVars) env) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkMuslAtomTailJump26] at hChk
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp only [hRel] at hChk; cases hChk
  | some r =>
    simp only [hRel] at hChk
    cases hFind : hints.callees.find? (fun c =>
        (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
    | none => simp only [hFind] at hChk; cases hChk
    | some desc =>
      simp only [hFind] at hChk
      cases hCc : ccTable.lookup ccId with
      | none => simp only [hCc] at hChk; cases hChk
      | some calleeCc =>
        simp only [hCc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
          Option.isSome_iff_exists] at hChk
        rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hw0⟩, hNoAlloc⟩, hNoSlot⟩, hNoSlotC⟩,
          hAlign16⟩, hSp0⟩, hNeedLe0⟩, ⟨sig0, hSig0⟩⟩, hRetInReg⟩, hSavedEq⟩, hRetLocsEq⟩, hArgsChk⟩
        have hDescMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
        let sig := { sig0 with stackNeed := calleeStack desc }
        have hSig : callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig :=
          callConvToCallSig?_withStack hSig0
        have hNeedLe : calleeStack desc ≤ hints.frameSize + maxCalleeStack :=
          hTailStackLe desc hDescMem hNeedLe0
        have hFindPred := List.find?_some hFind
        simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
        rcases hFindPred with ⟨⟨⟨hSymEq, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩
        have hRetState : st.retState = .inReg := by
          cases h : st.retState <;> simp [h, SavedLocState.beq] at hRetInReg; rfl
        have hSavedAll : st.savedMap = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
          arm64SavedMapEq_sound' hSavedEq
        have hRetLocs : calleeCc.retLocs = cc.retLocs := arm64LocListEq_sound' hRetLocsEq
        have hStackEq := hTailStack hNoAlloc
        simp only [wpTerm, v4_hasCall, v4_sepExistsT, v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp]
        simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
        refine Entails.trans (Q := ⌜envCtx.calls sym ccId spec⌝ ∗ _) (by sep_perm)
          (pure_sepConj_elim_left fun hEnvCall => ?_)
        have hCalleeInfo := hCalls desc calleeCc sig spec hDescMem (by rw [hCcIdEq]; exact hCc)
          hSig (by rw [hSymEq, hCcIdEq]; exact hEnvCall)
        rcases hCalleeInfo with ⟨hNotUndef, hFnSpecBase⟩
        have hStand : isStandaloneRelocOffset atom off = true :=
          isStandaloneRelocOffset_of_kind hRel
            (by rw [hKind]; decide) (by rw [hKind]; decide)
            (by rw [hKind]; decide) (by rw [hKind]; decide)
            (by rw [hKind]; decide) (by rw [hKind]; decide)
        have hRelMem : r ∈ atom.relocs := (relocSiteAt_some hRel).1
        have hFnSpecDest : ctx ⊢ FnSpecAt onExit (pl.callTargetAddend atom.id off r.target r.addend)
            (V4CallSpec.toCallSpec sig spec) := by
          have h1 : ctx ⊢ (AtomVeneersLoaded atom pl ∗
              FnSpecAt onExit (pl.resolveTarget r.target r.addend) (V4CallSpec.toCallSpec sig spec)) := by
            rw [← hTgtEq, ← hAddEq]
            exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hVen hFnSpecBase)
          have h2 := atomVeneersLoaded_callTargetAddend (onExit := onExit) (atom := atom) (pl := pl)
            (r := r) (spec := V4CallSpec.toCallSpec sig spec) hRelMem (Or.inr hKind)
          rw [hOffEq] at h2
          exact Entails.trans h1 h2
        have hCtxExtract : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
            (effErased ∗ arm64ModeCtx .erased ∗
             CodeAtomLoaded atom pl ∗
             FnSpecAt onExit (pl.callTargetAddend atom.id off r.target r.addend)
               (V4CallSpec.toCallSpec sig spec)) := by
          haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
            l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
          have hEff : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ effErased := by
            simp only [l1Ctx, v4_sepConj, v4_pers]
            exact Entails.trans (sepConj_elim_left _ _)
              (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
          have hCtx' : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ ctx := by
            simp only [l1Ctx, v4_sepConj, v4_pers]
            exact Entails.trans (sepConj_elim_left _ _)
              (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
          have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
          ipm enter as [hL]
          ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
          ipm have [hL, hE2] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hEff hMode))
          ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCode))
          ipm have [hL, hF1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
          ipm frame!
        refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
        refine Entails.trans (Q := CodeAtomLoaded atom pl ∗ _) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _
          (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom)) ?_
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
        have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
        have hNotUndefR : pl.isUndefWeakTarget r.target = false := by rw [← hTgtEq]; exact hNotUndef
        simp only [singleRelocRealizesWord, hKind, hNotUndefR,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hSingleComp
        rcases hSingleComp with ⟨hRange, hWElfEq⟩
        let dest := pl.callTargetAddend atom.id off r.target r.addend
        have hDecB : _root_.Arm64.decode wElf = some (.b (dest - pc)) := by
          rw [hWElfEq]
          exact decode_branchWord_b hw0 hRange
        have hDecodedB : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.b (dest - pc)) := by
          unfold arm64DecodedAt
          refine Entails.trans ?_ (sepExists_intro _ wElf)
          exact pure_sepConj_intro_left ⟨hPcAl, hDecB, fun h => by cases h⟩ Entails.rfl
        rw [hRetState, hSavedAll]
        simp only [L1StepRel, retAddrRes, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
          l0_lrLoc, v4_tlsBase, arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure,
          hNoSlot, Bool.false_eq_true, ↓reduceIte]
        have hToPres := PreservedMap.to_preservedMatch arm64L0Machine cc (fs.withSpOffset st.spOffset) s
        simp only [v4_pure, l0_spLoc, l0_readLoc] at hToPres
        refine Entails.trans
          (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
              s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
            (⌜Arm64Loc.readLoc s .x30 = Val.int .w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
             (PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset)
                (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s ∗
              (codeAt pc (leBytes32 wElf) ∗
               effErased ∗ arm64ModeCtx .erased ∗
               FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
               arm64StateOwn s ∗
               ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                 frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) ∗
               spec.pre (envGetList env argVars) ∗
               (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))))
          (by dsimp only [pc, dest]; sep_perm)
          (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
            pure_sepConj_elim_left fun hLrEq =>
              Entails.trans (sepConj_mono_left _ hToPres)
                (pure_sepConj_elim_left fun hPresS => ?_))
        rw [hStackEq]
        let rb1 := MachineRegs.ofState s
        let s1 := arm64ApplyRegs rb1 s
        have hSp1 : rb1.sp = rb0.sp := by
          have h1 : rb1.sp = s.sp := rfl
          rw [h1, hSpEq]
          simp only [FrameState.withSpOffset, FrameState.currentSp, hSp0, hCompat.1, intToBv64]
          bv_omega
        have hX30_1 : rb1.x30 = rb0.x30 := by
          have h1 : Arm64Loc.readLoc s .x30 = .int .w64 rb1.x30 := by
            rw [← Arm64Loc.readMachineRegs_ofState s]; rfl
          rw [h1] at hLrEq
          injection hLrEq with _ hV
          exact hV.trans hCompat.2.1
        have hPres01 : CalleeSavedPreserved rb0 rb1 := by
          refine calleeSavedPreserved_of_fsCompat hCompat hPres ?_ (by rw [hCompat.1]; exact hSp1)
          intro l hl hneSp
          rw [Arm64Loc.readMachineRegs_ofState]
          exact hPresS l hl hneSp
        have hCapCallee : (V4CallSpec.toCallSpec sig spec).sig.stackNeed ≤ cap := by
          have hNeed := (callConvToCallSig?_unpack hSig).2.2.1
          dsimp only [V4CallSpec.toCallSpec]; rw [hNeed]; omega
        have hArgsEq : ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1).map abiValToValExact =
            envGetList env argVars := by
          have h1 : (sig.readArgs rb1).map abiValToValExact = readCallConvArgs calleeCc rb1 := by
            rcases callConvToCallSig?_unpack hSig with ⟨hA, _, _, _⟩
            rw [CallSig.readArgs, List.map_map]
            exact arm64Locs_mapM_read rb1 calleeCc.argLocs sig.argLocs hA
          dsimp only [V4CallSpec.toCallSpec]
          rw [h1, readCallConvArgs]
          have hReadEq : calleeCc.argLocs.map (Arm64Loc.readMachineRegs rb1) =
              calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
            apply List.map_congr_left; intro l _
            exact Arm64Loc.readMachineRegs_ofState s l
          rw [hReadEq]
          have hCL : ∀ {locs : List Arm64Loc} {vars : List VarId},
              checkLocsVars st.locMap locs vars = true →
              locs.map (Arm64Loc.readLoc s) = envGetList env vars := by
            intro locs
            induction locs with
            | nil =>
                intro vars h; cases vars with
                | nil => rfl
                | cons _ _ => simp [checkLocsVars] at h
            | cons l rest ih =>
                intro vars h; cases vars with
                | nil => simp [checkLocsVars] at h
                | cons v vs =>
                    simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
                    have hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l = some v := h.1
                    simp only [List.map_cons, envGetList, hMatch l v hLu, ih h.2]
          exact hCL hArgsChk
        have hEvalB : evalPureInstr? pc (.b (dest - pc)) rb1 = some (dest, rb1) := by
          have hPcAdd : pc + (dest - pc) = dest := by bv_omega
          change some (pc + (dest - pc), rb1) = some (dest, rb1)
          rw [hPcAdd]
        have hStepB := arm64_step_pure_erased_wp (onExit := fun out _ => onExit out)
          (pc := pc) (nextPc := dest) (insn := .b (dest - pc)) (s := s) (rb' := rb1) (tr := tr)
          hEvalB rfl (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
        simp only [arm64L0Machine_ditCtx_erased, arm64L0Machine_leakRes_erased] at hStepB
        have hCallWp :
            (effErased ∗
              FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
              regsOwn rb1 ∗
              StackBelow rb0.sp cap ∗
              spec.pre (envGetList env argVars)) ⊢
            WpAtEff (fun out _ => onExit out) dest (fun pc' =>
              ⌜pc' = rb0.x30⌝ ∗
              ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
                regsOwn rb2 ∗
                StackBelow rb0.sp cap ∗
                spec.post (envGetList env argVars) (readCallConvRets cc rb2)) := by
          have hRetsEq : ∀ rb2, (sig.readRets rb2).map abiValToValExact = readCallConvRets cc rb2 := by
            intro rb2
            rcases callConvToCallSig?_unpack hSig with ⟨_, hR, _, _⟩
            have h2 : (sig.readRets rb2).map abiValToValExact = readCallConvRets calleeCc rb2 := by
              rw [CallSig.readRets, List.map_map]
              exact arm64Locs_mapM_read rb2 calleeCc.retLocs sig.retLocs hR
            rw [h2]
            simp [readCallConvRets, hRetLocs]
          have hFnReach : Reaches onExit dest
              (FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
               regsOwn rb1 ∗ StackBelow rb1.sp cap ∗
               (V4CallSpec.toCallSpec sig spec).pre ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1))
              (fun pc' =>
                ⌜pc' = rb1.x30⌝ ∗ ∃ₛ rb2,
                  ⌜CalleeSavedPreservedFor (V4CallSpec.toCallSpec sig spec).sig.flavor rb1 rb2⌝ ∗
                  regsOwn rb2 ∗ StackBelow rb1.sp cap ∗
                  (V4CallSpec.toCallSpec sig spec).post
                    ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1)
                    ((V4CallSpec.toCallSpec sig spec).sig.readRets rb2)) := by
            have hAbi := fnSpecAt_iff_abiCallOk.mp
              (Entails.refl (FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec)))
            exact (AbiCallOk.def_iff.mp hAbi) rb1 cap (by rw [hSp1]; exact hSp0Al) hCapCallee
          have hWp := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hFnReach)
          rw [hSp1, hX30_1] at hWp
          refine Entails.trans ?_ (Entails.trans hWp (wpAtEff_mono fun pc' =>
            sepConj_mono_right _ (sepExists_elim fun rb2 => ?_)))
          · dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
            rw [hArgsEq]; sep_perm
          · refine Entails.trans ?_ (sepExists_intro _ rb2)
            dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
            rw [hArgsEq, hRetsEq rb2]; exact Entails.rfl
        let FrameAfterB :=
          effErased ∗
          FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
          StackBelow rb0.sp cap ∗
          spec.pre (envGetList env argVars) ∗
          (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
        have hStepBFramed :
            ((arm64ModeCtx .erased ∗ arm64DecodedAt pc (.b (dest - pc)) ∗ arm64StateOwn s) ∗
              FrameAfterB) ⊢
            arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc dest
              (arm64StateOwn s1 ∗ FrameAfterB) := by
          have hStep0 : (arm64ModeCtx .erased ∗ arm64DecodedAt pc (.b (dest - pc)) ∗ arm64StateOwn s) ⊢
              arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc dest (arm64StateOwn s1) := by
            refine Entails.trans (by sep_perm) (Entails.trans hStepB ?_)
            exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
          exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameAfterB hStep0
        refine L0Machine.wpAtEffAt_bind arm64L0Machine (pc1 := dest)
          (mid := arm64StateOwn s1 ∗ FrameAfterB) ?_ ?_
        · refine Entails.trans ?_ hStepBFramed
          refine Entails.trans (Q := (arm64ModeCtx .erased ∗ codeAt pc (leBytes32 wElf) ∗ arm64StateOwn s) ∗ FrameAfterB)
            (by dsimp only [FrameAfterB]; sep_perm) ?_
          exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hDecodedB))
        · let FrameCall :=
            tpidrOwn .discarded tp ∗
            (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
          have hState1 : arm64StateOwn s1 = (regsOwn rb1 ∗ tpidrOwn .discarded tp) := by
            simp [arm64StateOwn, s1, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hTlsEq]
          rw [hState1]
          refine Entails.trans
            (Q := (effErased ∗ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                regsOwn rb1 ∗ StackBelow rb0.sp cap ∗ spec.pre (envGetList env argVars)) ∗ FrameCall)
            (by dsimp only [FrameAfterB, FrameCall]; sep_perm) ?_
          refine Entails.trans (Entails.trans (sepConj_mono_left FrameCall hCallWp) (wpAtEff_frame FrameCall))
            (wpAtEff_mono fun pc' => ?_)
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hPc' => ?_
          rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb2
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hCsFor => ?_
          have hCs02 : CalleeSavedPreserved rb0 rb2 :=
            calleeSavedPreserved_trans hPres01 (calleeSaved_of_for hCsFor)
          have hWand : ((∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ∗
              spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ⊢
              tailPost (readCallConvRets cc rb2) :=
            Entails.trans (sepConj_mono_left _ (sepForall_elim _ (readCallConvRets cc rb2))) (sepImp_mp _ _)
          refine Entails.trans ?_ (hTailPost pc' rb2 hNoAlloc hPc' hCs02)
          refine Entails.trans
            (Q := regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
              ((∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ∗
                spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ∗
              tpidrOwn .discarded tp)
            (by dsimp only [FrameCall]; sep_perm) ?_
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hWand))

/-- Soundness of `checkMuslAtomBlr` (`BLR rn` → `Op.callInd targetVar ccId argVars`). -/
private theorem checkMuslAtomBlr_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : MuslAtomHints} {off : Nat} {insn : Instr}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {indCalleeStack : MuslIndCallDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hFrameMod : hints.frameSize % 16 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hIndStackLe : ∀ d ∈ hints.indCalls, d.stackNeed ≤ hints.maxCalleeStack → indCalleeStack d ≤ maxCalleeStack)
    (hCompat : FsCompat rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn)
    (hChk : checkMuslAtomBlr ccTable cc hints off insn st remOps = some (st', opsRest))
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      FsCompat rb0 ab fs' →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs'.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomBlr at hChk
  split at hChk
  · rename_i rn targetVar ccId argVars rest
    cases hGpr : arm64GprLoc? rn with
    | none => simp [hGpr] at hChk
    | some rnLoc =>
      simp only [hGpr] at hChk
      cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
      | none => simp [hLu] at hChk
      | some rnVar =>
        simp only [hLu] at hChk
        cases hFind : hints.indCalls.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
        | none => simp [hFind] at hChk
        | some desc =>
          simp only [hFind] at hChk
          cases hCc : ccTable.lookup ccId with
          | none => simp [hCc] at hChk
          | some calleeCc =>
            simp only [hCc] at hChk
            split at hChk
            · rename_i hCond
              injection hChk with hPairEq
              have hSt'Eq : { st with locMap := arm64AtomCallNextLocMap st.locMap calleeCc } = st' :=
                congrArg Prod.fst hPairEq
              have hRestEq : rest = opsRest := congrArg Prod.snd hPairEq
              subst hRestEq
              have hDescMem : desc ∈ hints.indCalls := List.mem_of_find?_eq_some hFind
              have hFindPred := List.find?_some hFind
              simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
              rcases hFindPred with ⟨_, hCcIdEq⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
                Option.isSome_iff_exists] at hCond
              rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTgtEq, hNoSlot⟩, hAlign16⟩, hSpOff⟩,
                hNeedLe0⟩, ⟨sig0, hSig0⟩⟩, hNoX30⟩, hArgsChk⟩, hRetDisj⟩, hSavedOk⟩, hV815In⟩
              subst hTgtEq
              let sig := { sig0 with stackNeed := indCalleeStack desc }
              have hSig : callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig :=
                callConvToCallSig?_withStack hSig0
              have hNeedLe : indCalleeStack desc ≤ maxCalleeStack := hIndStackLe desc hDescMem hNeedLe0
              have hAllV : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ st.savedMap :=
                arm64V8To15InReg_sound hV815In
              -- Unpack `wpOps (.callInd ... :: rest)` and `L1StepRel`
              simp only [wpOps, wpOp, v4_hasCallInd, v4_sepExistsT, v4_sepConj, v4_pure,
                v4_sepForallT, v4_sepImp, arm64V4Arch_emitLeak_erased, emp_sepConj,
                L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                arm64L0Machine_leakRes_erased]
              simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
              refine Entails.trans
                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                  (⌜envCtx.callsInd (envGet env targetVar).as64 ccId spec⌝ ∗
                   (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    arm64StateOwn s ∗ emp ∗
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                    spec.pre (envGetList env argVars) ∗
                    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) rest (retVals.reverse ++ env) k))))
                (by sep_perm)
                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
                  pure_sepConj_elim_left fun hEnvCall => ?_)
              let dest : BitVec 64 := (MachineRegs.ofState s).readReg64 rn
              have hDestEq : (envGet env targetVar).as64 = dest := by
                have hVal := hMatch rnLoc targetVar hLu
                rw [← hVal]
                exact arm64GprLoc?_readReg64 hGpr
              have hFnSpecDest : ctx ⊢ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) :=
                hIndCalls desc calleeCc sig dest spec hDescMem (by rw [hCcIdEq]; exact hCc)
                  hSig (by rw [hCcIdEq, ← hDestEq]; exact hEnvCall)
              have hCtxExtract : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                   effErased ∗ arm64ModeCtx .erased ∗
                   arm64DecodedAt pc (.blr rn) ∗
                   FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec)) := by
                haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
                  l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
                have hEff : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ effErased := by
                  simp only [l1Ctx, v4_sepConj, v4_pers]
                  exact Entails.trans (sepConj_elim_left _ _)
                    (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
                have hCtx' : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ ctx := by
                  simp only [l1Ctx, v4_sepConj, v4_pers]
                  exact Entails.trans (sepConj_elim_left _ _)
                    (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
                have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
                ipm enter as [hL]
                ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
                ipm have [hL, hE2] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hEff hMode))
                ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCodeAt))
                ipm have [hL, hF1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
                ipm frame!
              refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
              -- Step hardware `BLR rn`
              let rb1 : MachineRegs := (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)
              let s1 : _root_.Arm64.State := arm64ApplyRegs rb1 s
              have hEvalBlr : evalPureInstr? pc (.blr rn) (MachineRegs.ofState s) =
                  some (dest, rb1) := rfl
              have hStepBlr := arm64_step_pure_erased_wp (onExit := fun out _ => onExit out)
                (pc := pc) (nextPc := dest) (insn := .blr rn) (s := s) (rb' := rb1) (tr := tr)
                hEvalBlr rfl (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
              simp only [arm64L0Machine_ditCtx_erased, arm64L0Machine_leakRes_erased] at hStepBlr
              have hSp1 : rb1.sp = rb0.sp - BitVec.ofNat 64 hints.frameSize := by
                have h1 : rb1.sp = s.sp := rfl
                rw [h1, hSpEq]
                simp only [FrameState.withSpOffset, FrameState.currentSp, hSpOff, hCompat.1]
                rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
              have hSp1Al : rb1.sp.toNat % 16 = 0 := by
                rw [hSp1]
                have hNeg : rb0.sp - BitVec.ofNat 64 hints.frameSize =
                    rb0.sp + intToBv64 (-(hints.frameSize : Int)) := by
                  rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
                rw [hNeg]
                have hAl := sp_aligned_of_offset hSp0Al (by omega : (-(hints.frameSize : Int)) % 16 = 0)
                rw [beq_iff_eq] at hAl
                have hToNat := congrArg BitVec.toNat hAl
                rw [BitVec.toNat_and] at hToNat
                have hMask : (0xf#64 : BitVec 64).toNat = 15 := rfl
                rw [hMask, Nat.and_two_pow_sub_one_eq_mod _ 4] at hToNat
                simpa using hToNat
              have hCapCallee : (V4CallSpec.toCallSpec sig spec).sig.stackNeed ≤ cap - hints.frameSize := by
                have hNeed := (callConvToCallSig?_unpack hSig).2.2.1
                dsimp only [V4CallSpec.toCallSpec]; rw [hNeed]; omega
              have hX30_1 : rb1.x30 = pc + 4#64 := rfl
              have hS1Other : ∀ l : Arm64Loc, l ≠ .x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l := by
                intro l hne
                have hR : Arm64Loc.readLoc s1 l = Arm64Loc.readMachineRegs rb1 l := by
                  rw [arm64ApplyRegs_readLoc]
                rw [hR]
                have hRbEq : rb1 = MachineRegs.ofState (Arm64Loc.writeLoc s .x30 (.int .w64 (pc + 4#64))) := by
                  have h1 := MachineRegs.ofState_writeReg64 s (.gpr 30#5) (pc + 4#64)
                  simpa [rb1, Reg.lr, Arm64Loc.writeLoc, Arm64Loc.x30, _root_.Arm64.CpuState.writeReg64,
                    Val.as64] using h1.symm
                rw [hRbEq, Arm64Loc.readMachineRegs_ofState]
                exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
              have hArgsEq : ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1).map abiValToValExact =
                  envGetList env argVars := by
                have h1 : (sig.readArgs rb1).map abiValToValExact = readCallConvArgs calleeCc rb1 := by
                  rcases callConvToCallSig?_unpack hSig with ⟨hA, _, _, _⟩
                  rw [CallSig.readArgs, List.map_map]
                  exact arm64Locs_mapM_read rb1 calleeCc.argLocs sig.argLocs hA
                dsimp only [V4CallSpec.toCallSpec]
                rw [h1, readCallConvArgs]
                have hReadEq : calleeCc.argLocs.map (Arm64Loc.readMachineRegs rb1) =
                    calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
                  apply List.map_congr_left; intro l hl
                  have hne : l ≠ .x30 := by
                    intro h30; subst h30
                    rw [List.any_eq_false] at hNoX30
                    have := hNoX30 .x30 hl; simp [arm64LocEq] at this
                  have hS1 := hS1Other l hne
                  rw [arm64ApplyRegs_readLoc] at hS1
                  exact hS1
                rw [hReadEq]
                have hCL : ∀ {locs : List Arm64Loc} {vars : List VarId},
                    checkLocsVars st.locMap locs vars = true →
                    locs.map (Arm64Loc.readLoc s) = envGetList env vars := by
                  intro locs
                  induction locs with
                  | nil =>
                      intro vars h; cases vars with
                      | nil => rfl
                      | cons _ _ => simp [checkLocsVars] at h
                  | cons l rest ih =>
                      intro vars h; cases vars with
                      | nil => simp [checkLocsVars] at h
                      | cons v vs =>
                          simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
                          have hLu' : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l = some v := h.1
                          simp only [List.map_cons, envGetList, hMatch l v hLu', ih h.2]
                exact hCL hArgsChk
              have hCallWp :
                  (effErased ∗
                    FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                    regsOwn rb1 ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                    spec.pre (envGetList env argVars)) ⊢
                  WpAtEff (fun out _ => onExit out) dest (fun pc' =>
                    ⌜pc' = pc + 4#64⌝ ∗
                    ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
                      regsOwn rb2 ∗
                      StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                      spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2)) := by
                have hRetsEq : ∀ rb2, (sig.readRets rb2).map abiValToValExact = readCallConvRets calleeCc rb2 := by
                  intro rb2
                  rcases callConvToCallSig?_unpack hSig with ⟨_, hR, _, _⟩
                  rw [CallSig.readRets, List.map_map]
                  exact arm64Locs_mapM_read rb2 calleeCc.retLocs sig.retLocs hR
                have hFnReach : Reaches onExit dest
                    (FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                     regsOwn rb1 ∗ StackBelow rb1.sp (cap - hints.frameSize) ∗
                     (V4CallSpec.toCallSpec sig spec).pre ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1))
                    (fun pc' =>
                      ⌜pc' = rb1.x30⌝ ∗ ∃ₛ rb2,
                        ⌜CalleeSavedPreservedFor (V4CallSpec.toCallSpec sig spec).sig.flavor rb1 rb2⌝ ∗
                        regsOwn rb2 ∗ StackBelow rb1.sp (cap - hints.frameSize) ∗
                        (V4CallSpec.toCallSpec sig spec).post
                          ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1)
                          ((V4CallSpec.toCallSpec sig spec).sig.readRets rb2)) := by
                  have hAbi := fnSpecAt_iff_abiCallOk.mp
                    (Entails.refl (FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec)))
                  exact (AbiCallOk.def_iff.mp hAbi) rb1 (cap - hints.frameSize) hSp1Al hCapCallee
                have hWp := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hFnReach)
                rw [hSp1, hX30_1] at hWp
                refine Entails.trans ?_ (Entails.trans hWp (wpAtEff_mono fun pc' =>
                  sepConj_mono_right _ (sepExists_elim fun rb2 => ?_)))
                · dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
                  rw [hArgsEq]; sep_perm
                · refine Entails.trans ?_ (sepExists_intro _ rb2)
                  dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
                  rw [hArgsEq, hRetsEq rb2]; exact Entails.rfl
              let FrameAfterBlr :=
                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                effErased ∗
                FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                spec.pre (envGetList env argVars) ∗
                (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) rest (retVals.reverse ++ env) k)
              have hStepBlrFramed :
                  ((arm64ModeCtx .erased ∗ arm64DecodedAt pc (.blr rn) ∗ arm64StateOwn s) ∗
                    FrameAfterBlr) ⊢
                  arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc dest
                    (arm64StateOwn s1 ∗ FrameAfterBlr) := by
                have hStep0 : (arm64ModeCtx .erased ∗ arm64DecodedAt pc (.blr rn) ∗ arm64StateOwn s) ⊢
                    arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc dest (arm64StateOwn s1) := by
                  refine Entails.trans (by sep_perm) (Entails.trans hStepBlr ?_)
                  exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
                exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameAfterBlr hStep0
              refine L0Machine.wpAtEffAt_bind arm64L0Machine (pc1 := dest)
                (mid := arm64StateOwn s1 ∗ FrameAfterBlr) ?_ ?_
              · refine Entails.trans ?_ hStepBlrFramed
                dsimp only [FrameAfterBlr]; sep_perm
              · let FrameCall :=
                  l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                  tpidrOwn .discarded s1.tpidrEl0 ∗
                  PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                  retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                  (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) rest (retVals.reverse ++ env) k)
                have hState1 : arm64StateOwn s1 = (regsOwn rb1 ∗ tpidrOwn .discarded s1.tpidrEl0) := by
                  simp [arm64StateOwn, s1, arm64ApplyRegs_ofState]
                have hCallFramed : (arm64StateOwn s1 ∗ FrameAfterBlr) ⊢
                    WpAtEff (fun out _ => onExit out) dest (fun pc' =>
                      (⌜pc' = pc + 4#64⌝ ∗
                       ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
                         regsOwn rb2 ∗
                         StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                         spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2)) ∗
                      FrameCall) := by
                  rw [hState1]
                  refine Entails.trans
                    (Q := (effErased ∗ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                        regsOwn rb1 ∗
                        StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                        spec.pre (envGetList env argVars)) ∗ FrameCall)
                    (by dsimp only [FrameAfterBlr, FrameCall]; sep_perm) ?_
                  exact Entails.trans (sepConj_mono_left _ hCallWp) (wpAtEff_frame FrameCall)
                refine Entails.trans (Entails.trans hCallFramed
                  (Entails.of_eq (sepConj_emp _).symm)) ?_
                refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                  wpAtEff_bind
                refine Entails.trans (sepConj_elim_right _ _) ?_
                rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun hPc' => ?_
                subst hPc'
                rw [sepExists_sepConj_left]
                apply sepExists_elim; intro rb2
                rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun hCsFor => ?_
                have hCs : CalleeSavedPreserved rb1 rb2 := calleeSaved_of_for hCsFor
                let s2 : _root_.Arm64.State := arm64ApplyRegs rb2 s1
                have hRb2Eq : MachineRegs.ofState s2 = rb2 := arm64ApplyRegs_ofState rb2 s1
                have hRb1Eq : MachineRegs.ofState s1 = rb1 := arm64ApplyRegs_ofState rb1 s
                have hCsS : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2) := by
                  rw [hRb1Eq, hRb2Eq]; exact hCs
                have hS2Gpr : ∀ l ∈ arm64GprCalleeSaved, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
                  intro l hl
                  rw [← Arm64Loc.readMachineRegs_ofState s2, ← Arm64Loc.readMachineRegs_ofState s1,
                    hRb2Eq, hRb1Eq]
                  exact gpr_eq_of_calleeSaved hCs hl
                have hS2Sp : s2.sp = s.sp := by
                  have h1 : s2.sp = rb2.sp := by
                    have := congrArg MachineRegs.sp hRb2Eq; simpa [MachineRegs.ofState] using this
                  have h2 : rb1.sp = s.sp := rfl
                  rw [h1, hCs.sp_eq, h2]
                have hS2Tls : s2.tpidrEl0 = tp := by
                  rw [arm64ApplyRegs_tpidr, arm64ApplyRegs_tpidr, hTlsEq]
                have hState2 : (regsOwn rb2 ∗ tpidrOwn .discarded s1.tpidrEl0) = arm64StateOwn s2 := by
                  simp [arm64StateOwn, hRb2Eq, s2, arm64ApplyRegs_tpidr]
                have hPresS1 : PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s =
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s1 := by
                  have hAux : ∀ (pm : PreservedMap Arm64Loc),
                      arm64SavedOkAcrossFnSpecCall pm = true →
                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) pm s =
                        PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) pm s1 := by
                    intro pm hok
                    induction pm with
                    | nil => rfl
                    | cons p rest ih =>
                        rcases p with ⟨l, sl⟩
                        simp only [arm64SavedOkAcrossFnSpecCall, List.all_cons, Bool.and_eq_true] at hok
                        simp only [PreservedMap.interp, ih hok.2]
                        cases sl with
                        | spilled _ _ => rfl
                        | inReg =>
                            have hne : l ≠ .x30 := by
                              cases l with
                              | x n =>
                                  simp only [decide_eq_true_eq] at hok
                                  intro heq; cases heq; exact absurd hok.1.2 (by decide)
                              | v _ => intro heq; cases heq
                              | sp | flagN | flagZ | flagC | flagV => simp at hok
                            simp [PreservedMap.entryRes, arm64L0Machine, hS1Other l hne]
                  exact hAux st.savedMap hSavedOk
                let fs' : FrameState Arm64Loc := fsUpdateV8To15 fs rb2
                have hFs'Eq : fsUpdateV8To15 (fs.withSpOffset st.spOffset) (MachineRegs.ofState s2) =
                    fs'.withSpOffset st.spOffset := by
                  rw [hRb2Eq]; rfl
                have hPresSync :
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ⊢
                    ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ st.savedMap →
                      Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
                    PreservedMap.interp arm64L0Machine (fs'.withSpOffset st.spOffset) st.savedMap s2 := by
                  rw [hPresS1, ← hFs'Eq]
                  exact preservedMap_v815_sync hSavedOk hCsS hS2Gpr
                have hRetEq : retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s =
                    retAddrRes arm64L0Machine cc (fs'.withSpOffset st.spOffset) st.retState s2 := by
                  simp only [retAddrRes, arm64L0Machine]
                  split
                  · rfl
                  · rename_i hNoCallerSlot
                    cases hst : st.retState with
                    | spilled _ _ => rfl
                    | inReg =>
                        simp only [retAddrDisjoint, hNoCallerSlot, hst, Bool.false_eq_true, ite_false,
                          List.all_cons, List.all_nil, Bool.and_true] at hRetDisj
                        exact absurd rfl (@of_decide_eq_true _ (@instDecidableNot _ (arm64LocDecEq _ _)) hRetDisj)
                let retVals := readCallConvRets calleeCc rb2
                have hRetsS2 : calleeCc.retLocs.map (Arm64Loc.readLoc s2) = retVals := by
                  dsimp only [retVals, readCallConvRets]
                  apply List.map_congr_left; intro l _
                  rw [← Arm64Loc.readMachineRegs_ofState s2, hRb2Eq]
                have hKeptMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) env s2 := by
                  intro l v hl
                  rw [locMap_lookup_filter_key'] at hl
                  cases hsurv : arm64AtomCallSurvivingLoc l with
                  | false => rw [hsurv] at hl; cases hl
                  | true =>
                      rw [hsurv] at hl
                      have hOrig := hMatch l v hl
                      simp only [arm64AtomCallSurvivingLoc, Bool.or_eq_true, List.any_eq_true] at hsurv
                      rcases hsurv with hsp | ⟨pl', hplMem, hplEq⟩
                      · have hlSp : l = .sp := arm64LocIdx_inj (eq_of_beq hsp)
                        subst hlSp; simp [Arm64Loc.readLoc, hS2Sp] at hOrig ⊢; exact hOrig
                      · have hEq : pl' = l := arm64LocIdx_inj (eq_of_beq hplEq)
                        subst hEq
                        have hne30 : pl' ≠ .x30 := by
                          intro h30; subst h30; simp [arm64GprCalleeSaved] at hplMem
                        rw [hS2Gpr pl' hplMem, hS1Other pl' hne30, hOrig]
                have hNextMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (arm64AtomCallNextLocMap st.locMap calleeCc) (retVals.reverse ++ env) s2 := by
                  dsimp only [arm64AtomCallNextLocMap, LocMap.pushLocs]
                  rw [← hRetsS2]
                  exact envMatches_pushLocsAux_live' hKeptMatch
                have hStepRel2 :
                    (arm64StateOwn s2 ∗
                     PreservedMap.interp arm64L0Machine (fs'.withSpOffset st.spOffset) st.savedMap s2 ∗
                     retAddrRes arm64L0Machine cc (fs'.withSpOffset st.spOffset) st.retState s2) ⊢
                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
                      st'.locMap st'.savedMap st'.retState (retVals.reverse ++ env) tr s2 := by
                  rw [← hSt'Eq]
                  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                    arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure]
                  refine pure_sepConj_intro_left ⟨hNextMatch, ?_, hS2Tls⟩ ?_
                  · rw [hS2Sp, hSpEq]; rfl
                  · sep_perm
                have hWandK :
                    ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) rest (rv.reverse ++ env) k) ∗
                     spec.post (envGetList env argVars) retVals) ⊢
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs'.ab
                      (fun out _ => onExit out) rest (retVals.reverse ++ env) k := by
                  have hAbEq : fs'.ab = fs.ab := rfl
                  rw [hAbEq]
                  exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ retVals)) (sepImp_mp _ _)
                refine Entails.trans
                  (Q := PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                     (regsOwn rb2 ∗ tpidrOwn .discarded s1.tpidrEl0) ∗
                     retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                     StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                     ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) rest (rv.reverse ++ env) k) ∗
                      spec.post (envGetList env argVars) retVals)))
                  (by dsimp only [FrameCall, retVals]; sep_perm) ?_
                refine Entails.trans (sepConj_mono_left _ hPresSync) ?_
                rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun hSync => ?_
                have hCompat' : FsCompat rb0 ab fs' := by
                  have hEqFs' : fs' = fsUpdateV8To15 fs (MachineRegs.ofState s2) := by rw [hRb2Eq]
                  rw [hEqFs']
                  exact fsCompat_updateV8To15 hCompat hCsS hAllV hSync
                refine Entails.trans ?_ (hCont fs' s2 (retVals.reverse ++ env) tr hCompat')
                rw [hState2, hRetEq]
                refine Entails.trans
                  (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    (arm64StateOwn s2 ∗
                     PreservedMap.interp arm64L0Machine (fs'.withSpOffset st.spOffset) st.savedMap s2 ∗
                     retAddrRes arm64L0Machine cc (fs'.withSpOffset st.spOffset) st.retState s2) ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                    ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) rest (rv.reverse ++ env) k) ∗
                     spec.post (envGetList env argVars) retVals))
                  (by sep_perm) ?_
                exact sepConj_mono_right _ (sepConj_mono hStepRel2 (sepConj_mono_right _ hWandK))
            · cases hChk
  · cases hChk

/-- Soundness of `checkMuslAtomTailBr` (`BR rn` → `Term.tailCallInd targetVar ccId argVars`). -/
private theorem checkMuslAtomTailBr_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : MuslAtomHints} {off : Nat} {insn : Instr} {st : Arm64StepState}
    {remOps : List Op} {term : Term}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {indCalleeStack : MuslIndCallDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hIndTailStackLe : ∀ d ∈ hints.indCalls, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCompat : FsCompat rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn)
    (hChk : checkMuslAtomTailBr ccTable cc hints off insn st remOps term = true)
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hTailStack :
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
      StackBelow rb0.sp cap)
    (hTailPost : ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      pc' = rb0.x30 → CalleeSavedPreserved rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ tpidrOwn .discarded tp) ⊢ cont pc') :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
      freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomTailBr at hChk
  split at hChk
  · rename_i rn targetVar ccId argVars
    cases hGpr : arm64GprLoc? rn with
    | none => simp [hGpr] at hChk
    | some rnLoc =>
      simp only [hGpr] at hChk
      cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
      | none => simp [hLu] at hChk
      | some rnVar =>
        simp only [hLu] at hChk
        cases hFind : hints.indCalls.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
        | none => simp [hFind] at hChk
        | some desc =>
          simp only [hFind] at hChk
          cases hCc : ccTable.lookup ccId with
          | none => simp [hCc] at hChk
          | some calleeCc =>
            simp only [hCc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
              Option.isSome_iff_exists] at hChk
            rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTgtEq, hNoAlloc⟩, hNoSlot⟩, hNoSlotC⟩,
              hAlign16⟩, hSp0⟩, hNeedLe0⟩, ⟨sig0, hSig0⟩⟩, hRetInReg⟩, hSavedEq⟩, hRetLocsEq⟩, hArgsChk⟩
            subst hTgtEq
            have hDescMem : desc ∈ hints.indCalls := List.mem_of_find?_eq_some hFind
            let sig := { sig0 with stackNeed := indCalleeStack desc }
            have hSig : callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig :=
              callConvToCallSig?_withStack hSig0
            have hNeedLe : indCalleeStack desc ≤ hints.frameSize + maxCalleeStack :=
              hIndTailStackLe desc hDescMem hNeedLe0
            have hFindPred := List.find?_some hFind
            simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
            rcases hFindPred with ⟨_, hCcIdEq⟩
            have hRetState : st.retState = .inReg := by
              cases h : st.retState <;> simp [h, SavedLocState.beq] at hRetInReg; rfl
            have hSavedAll : st.savedMap = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
              arm64SavedMapEq_sound' hSavedEq
            have hRetLocs : calleeCc.retLocs = cc.retLocs := arm64LocListEq_sound' hRetLocsEq
            have hStackEq := hTailStack hNoAlloc
            rw [hRetState, hSavedAll]
            simp only [wpOps, wpTerm, v4_hasCallInd, v4_sepExistsT, v4_sepConj, v4_pure,
              v4_sepForallT, v4_sepImp, arm64V4Arch_emitLeak_erased, emp_sepConj,
              L1StepRel, retAddrRes, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
              l0_lrLoc, v4_tlsBase, arm64L0Machine_leakRes_erased, hNoSlot,
              Bool.false_eq_true, ↓reduceIte]
            simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
            have hToPres := PreservedMap.to_preservedMatch arm64L0Machine cc (fs.withSpOffset st.spOffset) s
            simp only [v4_pure, l0_spLoc, l0_readLoc] at hToPres
            refine Entails.trans
              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                  s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                (⌜envCtx.callsInd (envGet env targetVar).as64 ccId spec⌝ ∗
                 (⌜Arm64Loc.readLoc s .x30 = Val.int .w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
                  (PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset)
                     (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s ∗
                   (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    arm64StateOwn s ∗
                    ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                      frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                     freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) ∗
                    spec.pre (envGetList env argVars) ∗
                    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals))))))
              (by sep_perm)
              (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
                pure_sepConj_elim_left fun hEnvCall =>
                  pure_sepConj_elim_left fun hLrEq =>
                    Entails.trans (sepConj_mono_left _ hToPres)
                      (pure_sepConj_elim_left fun hPresS => ?_))
            rw [hStackEq]
            let rb1 := MachineRegs.ofState s
            let s1 := arm64ApplyRegs rb1 s
            let dest : BitVec 64 := rb1.readReg64 rn
            have hDestEq : (envGet env targetVar).as64 = dest := by
              have hVal := hMatch rnLoc targetVar hLu
              rw [← hVal]
              exact arm64GprLoc?_readReg64 hGpr
            have hFnSpecDest : ctx ⊢ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) :=
              hIndCalls desc calleeCc sig dest spec hDescMem (by rw [hCcIdEq]; exact hCc)
                hSig (by rw [hCcIdEq, ← hDestEq]; exact hEnvCall)
            have hCtxExtract : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
                (effErased ∗ arm64ModeCtx .erased ∗
                 arm64DecodedAt pc (.br rn) ∗
                 FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec)) := by
              haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
                l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
              have hEff : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ effErased := by
                simp only [l1Ctx, v4_sepConj, v4_pers]
                exact Entails.trans (sepConj_elim_left _ _)
                  (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
              have hCtx' : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ ctx := by
                simp only [l1Ctx, v4_sepConj, v4_pers]
                exact Entails.trans (sepConj_elim_left _ _)
                  (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
              have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
              ipm enter as [hL]
              ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
              ipm have [hL, hE2] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hEff hMode))
              ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCodeAt))
              ipm have [hL, hF1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
              ipm frame!
            refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
            have hSp1 : rb1.sp = rb0.sp := by
              have h1 : rb1.sp = s.sp := rfl
              rw [h1, hSpEq]
              simp only [FrameState.withSpOffset, FrameState.currentSp, hSp0, hCompat.1, intToBv64]
              bv_omega
            have hX30_1 : rb1.x30 = rb0.x30 := by
              have h1 : Arm64Loc.readLoc s .x30 = .int .w64 rb1.x30 := by
                rw [← Arm64Loc.readMachineRegs_ofState s]; rfl
              rw [h1] at hLrEq
              injection hLrEq with _ hV
              exact hV.trans hCompat.2.1
            have hPres01 : CalleeSavedPreserved rb0 rb1 := by
              refine calleeSavedPreserved_of_fsCompat hCompat hPres ?_ (by rw [hCompat.1]; exact hSp1)
              intro l hl hneSp
              rw [Arm64Loc.readMachineRegs_ofState]
              exact hPresS l hl hneSp
            have hCapCallee : (V4CallSpec.toCallSpec sig spec).sig.stackNeed ≤ cap := by
              have hNeed := (callConvToCallSig?_unpack hSig).2.2.1
              dsimp only [V4CallSpec.toCallSpec]; rw [hNeed]; omega
            have hArgsEq : ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1).map abiValToValExact =
                envGetList env argVars := by
              have h1 : (sig.readArgs rb1).map abiValToValExact = readCallConvArgs calleeCc rb1 := by
                rcases callConvToCallSig?_unpack hSig with ⟨hA, _, _, _⟩
                rw [CallSig.readArgs, List.map_map]
                exact arm64Locs_mapM_read rb1 calleeCc.argLocs sig.argLocs hA
              dsimp only [V4CallSpec.toCallSpec]
              rw [h1, readCallConvArgs]
              have hReadEq : calleeCc.argLocs.map (Arm64Loc.readMachineRegs rb1) =
                  calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
                apply List.map_congr_left; intro l _
                exact Arm64Loc.readMachineRegs_ofState s l
              rw [hReadEq]
              have hCL : ∀ {locs : List Arm64Loc} {vars : List VarId},
                  checkLocsVars st.locMap locs vars = true →
                  locs.map (Arm64Loc.readLoc s) = envGetList env vars := by
                intro locs
                induction locs with
                | nil =>
                    intro vars h; cases vars with
                    | nil => rfl
                    | cons _ _ => simp [checkLocsVars] at h
                | cons l rest ih =>
                    intro vars h; cases vars with
                    | nil => simp [checkLocsVars] at h
                    | cons v vs =>
                        simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
                        have hLu' : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l = some v := h.1
                        simp only [List.map_cons, envGetList, hMatch l v hLu', ih h.2]
              exact hCL hArgsChk
            have hEvalBr : evalPureInstr? pc (.br rn) rb1 = some (dest, rb1) := rfl
            have hStepBr := arm64_step_pure_erased_wp (onExit := fun out _ => onExit out)
              (pc := pc) (nextPc := dest) (insn := .br rn) (s := s) (rb' := rb1) (tr := tr)
              hEvalBr rfl (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
            simp only [arm64L0Machine_ditCtx_erased, arm64L0Machine_leakRes_erased] at hStepBr
            have hCallWp :
                (effErased ∗
                  FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                  regsOwn rb1 ∗
                  StackBelow rb0.sp cap ∗
                  spec.pre (envGetList env argVars)) ⊢
                WpAtEff (fun out _ => onExit out) dest (fun pc' =>
                  ⌜pc' = rb0.x30⌝ ∗
                  ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
                    regsOwn rb2 ∗
                    StackBelow rb0.sp cap ∗
                    spec.post (envGetList env argVars) (readCallConvRets cc rb2)) := by
              have hRetsEq : ∀ rb2, (sig.readRets rb2).map abiValToValExact = readCallConvRets cc rb2 := by
                intro rb2
                rcases callConvToCallSig?_unpack hSig with ⟨_, hR, _, _⟩
                have h2 : (sig.readRets rb2).map abiValToValExact = readCallConvRets calleeCc rb2 := by
                  rw [CallSig.readRets, List.map_map]
                  exact arm64Locs_mapM_read rb2 calleeCc.retLocs sig.retLocs hR
                rw [h2]
                simp [readCallConvRets, hRetLocs]
              have hFnReach : Reaches onExit dest
                  (FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                   regsOwn rb1 ∗ StackBelow rb1.sp cap ∗
                   (V4CallSpec.toCallSpec sig spec).pre ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1))
                  (fun pc' =>
                    ⌜pc' = rb1.x30⌝ ∗ ∃ₛ rb2,
                      ⌜CalleeSavedPreservedFor (V4CallSpec.toCallSpec sig spec).sig.flavor rb1 rb2⌝ ∗
                      regsOwn rb2 ∗ StackBelow rb1.sp cap ∗
                      (V4CallSpec.toCallSpec sig spec).post
                        ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1)
                        ((V4CallSpec.toCallSpec sig spec).sig.readRets rb2)) := by
                have hAbi := fnSpecAt_iff_abiCallOk.mp
                  (Entails.refl (FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec)))
                exact (AbiCallOk.def_iff.mp hAbi) rb1 cap (by rw [hSp1]; exact hSp0Al) hCapCallee
              have hWp := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hFnReach)
              rw [hSp1, hX30_1] at hWp
              refine Entails.trans ?_ (Entails.trans hWp (wpAtEff_mono fun pc' =>
                sepConj_mono_right _ (sepExists_elim fun rb2 => ?_)))
              · dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
                rw [hArgsEq]; sep_perm
              · refine Entails.trans ?_ (sepExists_intro _ rb2)
                dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
                rw [hArgsEq, hRetsEq rb2]; exact Entails.rfl
            let FrameAfterBr :=
              effErased ∗
              FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
              StackBelow rb0.sp cap ∗
              spec.pre (envGetList env argVars) ∗
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
            have hStepBrFramed :
                ((arm64ModeCtx .erased ∗ arm64DecodedAt pc (.br rn) ∗ arm64StateOwn s) ∗
                  FrameAfterBr) ⊢
                arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc dest
                  (arm64StateOwn s1 ∗ FrameAfterBr) := by
              have hStep0 : (arm64ModeCtx .erased ∗ arm64DecodedAt pc (.br rn) ∗ arm64StateOwn s) ⊢
                  arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc dest (arm64StateOwn s1) := by
                refine Entails.trans (by sep_perm) (Entails.trans hStepBr ?_)
                exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
              exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameAfterBr hStep0
            refine L0Machine.wpAtEffAt_bind arm64L0Machine (pc1 := dest)
              (mid := arm64StateOwn s1 ∗ FrameAfterBr) ?_ ?_
            · refine Entails.trans ?_ hStepBrFramed
              dsimp only [FrameAfterBr]; sep_perm
            · let FrameCall :=
                tpidrOwn .discarded tp ∗
                (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
              have hState1 : arm64StateOwn s1 = (regsOwn rb1 ∗ tpidrOwn .discarded tp) := by
                simp [arm64StateOwn, s1, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hTlsEq]
              rw [hState1]
              refine Entails.trans
                (Q := (effErased ∗ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                    regsOwn rb1 ∗ StackBelow rb0.sp cap ∗ spec.pre (envGetList env argVars)) ∗ FrameCall)
                (by dsimp only [FrameAfterBr, FrameCall]; sep_perm) ?_
              refine Entails.trans (Entails.trans (sepConj_mono_left FrameCall hCallWp) (wpAtEff_frame FrameCall))
                (wpAtEff_mono fun pc' => ?_)
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hPc' => ?_
              rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb2
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hCsFor => ?_
              have hCs02 : CalleeSavedPreserved rb0 rb2 :=
                calleeSavedPreserved_trans hPres01 (calleeSaved_of_for hCsFor)
              have hWand : ((∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ∗
                  spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ⊢
                  tailPost (readCallConvRets cc rb2) :=
                Entails.trans (sepConj_mono_left _ (sepForall_elim _ (readCallConvRets cc rb2))) (sepImp_mp _ _)
              refine Entails.trans ?_ (hTailPost pc' rb2 hNoAlloc hPc' hCs02)
              refine Entails.trans
                (Q := regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
                  ((∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ∗
                    spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ∗
                  tpidrOwn .discarded tp)
                (by dsimp only [FrameCall]; sep_perm) ?_
              exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hWand))
  · cases hChk

/-! ## 4. Block-Level & Whole-Atom Cyclic Simulation -/

private theorem checkMuslAtomBlocksAux_getElem? (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkMuslAtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      ∀ (i : Nat) (h : Arm64AtomBlockHint) (b : V4Block),
        hs[i]? = some h → bs[i]? = some b →
        checkMuslAtomBlock atom ccTable cc hints mcfg0 initFreeSlots h b = true
  | [], [], _, _, _, _, hh, _ => by simp at hh
  | [], _ :: _, hChk, _, _, _, _, _ => by simp [checkMuslAtomBlocksAux] at hChk
  | _ :: _, [], hChk, _, _, _, _, _ => by simp [checkMuslAtomBlocksAux] at hChk
  | h0 :: hs, b0 :: bs, hChk, 0, h, b, hh, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hh hb
      subst hh; subst hb
      simp only [checkMuslAtomBlocksAux, Bool.and_eq_true] at hChk
      exact hChk.1
  | _ :: hs, _ :: bs, hChk, i + 1, h, b, hh, hb => by
      simp only [List.getElem?_cons_succ] at hh hb
      simp only [checkMuslAtomBlocksAux, Bool.and_eq_true] at hChk
      exact checkMuslAtomBlocksAux_getElem? atom ccTable cc hints mcfg0 initFreeSlots hs bs
        hChk.2 i h b hh hb

private theorem checkMuslTermFreeSlots_jump {blocks : List Arm64AtomBlockHint}
    {initFreeSlots freeSlots : List Int} {term : Term} {tgt : BlockId} {bh : Arm64AtomBlockHint}
    (hChk : checkMuslTermFreeSlots blocks initFreeSlots freeSlots term = true)
    (hMem : tgt ∈ termTargets term) (hGet : blocks[tgt]? = some bh) :
    permSlots freeSlots bh.freeSlots = true := by
  cases term with
  | br t _ =>
      simp only [termTargets, List.mem_singleton] at hMem; subst hMem
      simp only [checkMuslTermFreeSlots, hGet] at hChk; exact hChk
  | condBr _ t _ e _ =>
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      simp only [checkMuslTermFreeSlots] at hChk
      cases ht : blocks[t]? <;> cases he : blocks[e]? <;> simp [ht, he] at hChk
      rcases hMem with rfl | rfl
      · rw [ht] at hGet; injection hGet with hEq; subst hEq; exact hChk.1
      · rw [he] at hGet; injection hGet with hEq; subst hEq; exact hChk.2
  | ret _ | unreachable | tailCall _ _ _ | tailCallInd _ _ _ =>
      simp [termTargets] at hMem
  | switch _ _ _ =>
      simp [checkMuslTermFreeSlots] at hChk

private theorem checkMuslTermFreeSlots_ret {blocks : List Arm64AtomBlockHint}
    {initFreeSlots freeSlots : List Int} {retVars : List VarId}
    (hChk : checkMuslTermFreeSlots blocks initFreeSlots freeSlots (.ret retVars) = true) :
    permSlots freeSlots initFreeSlots = true := hChk

private theorem checkMuslAtomBlockInsns_sound
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : MuslAtomHints} {fn : V4Fn}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : MuslIndCallDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hFrameMod : hints.frameSize % 16 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hAb0 : ab 0 = rb0.sp + intToBv64 (frameChunksLocalBaseOff hints.frameSize hints.chunks))
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCalls, d.stackNeed ≤ hints.maxCalleeStack → indCalleeStack d ≤ maxCalleeStack)
    (hIndTailStackLe : ∀ d ∈ hints.indCalls, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = false →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]))
    (hSvcExiting : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = true →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
          spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))) ⊢
          ExecAt onExit pc0)
    (hTailStack :
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
      StackBelow rb0.sp cap)
    (hTailPost : ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      pc' = rb0.x30 → CalleeSavedPreserved rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ tpidrOwn .discarded tp) ⊢ cont pc')
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (bh : Arm64AtomBlockHint)
        (fs : FrameState Arm64Loc) (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      hints.blocks[tgt]? = some bh →
      FsCompat rb0 ab fs →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
          bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp bh.freeSlots ∗
        jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) cont)
    (hExit : ∀ (fs : FrameState Arm64Loc) (pc' : BitVec 64),
      FsCompat rb0 ab fs →
      (L1ExitRel arm64L0Machine .erased { tlsBase := tp } cc fs post tailPost pc' ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) ⊢
      cont pc') :
    ∀ (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op)
      (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State),
      FsCompat rb0 ab fs →
      checkMuslAtomBlockInsns atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
        count curOff st freeSlots remOps = true →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp freeSlots ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          remOps env (fun env' =>
            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) cont := by
  let base := pl.atomAddr atom.id
  let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
  let mcfg := mcfgOfBase base fn.entry hints.blocks
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
  let blkSpOff : BlockId → Int := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
  let blkRetState : BlockId → SavedLocState := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
  let StackRem := StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
    frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  cases count with
  | zero =>
      intro curOff st freeSlots remOps fs env tr s hCompat hChk
      simp only [checkMuslAtomBlockInsns, Bool.and_eq_true] at hChk
      rcases hChk with ⟨hFall0, hTermFs⟩
      have hFall := checkArm64Fallthrough_shiftBase base fn.entry hints.blocks
        entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff) st remOps term hFall0
      let R := StackRem ∗ freeSlotsRes rb0.sp freeSlots
      have hFrameWp :
          (R ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            remOps env (fun env' =>
              wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            remOps env (fun env' =>
              wpTerm arm64V4Arch .erased envCtx blkId
                (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
                term env') :=
        Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
          (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
            arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
          R remOps env _)
          (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
            remOps env (fun env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost R term env'))
      have hSim := checkArm64Fallthrough_sound .erased (effErased ∗ ctx) cc mcfg
        entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
        st remOps term hFall envCtx { tlsBase := tp } fs
        (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
        (fun out _ => onExit out) (fun b vs => R ∗ jump b vs) cont env tr s
        (fun tgt tgtArgs tgtMb tr' s' hMem hMb => by
          rw [mcfgOfBase_getElem?, Option.map_eq_some_iff] at hMb
          rcases hMb with ⟨bh, hBh, rfl⟩
          have hPerm := permSlots_sound rb0.sp (checkMuslTermFreeSlots_jump hTermFs hMem hBh)
          have hEntryEq : entryLocs tgt = bh.entryLocs := by simp [entryLocs, hBh]
          have hSpEq : blkSpOff tgt = bh.spOff := by simp [blkSpOff, hBh]
          have hSavEq : blkSaved tgt = bh.saved := by simp [blkSaved, hBh]
          have hRetEq : blkRetState tgt = bh.retState := by simp [blkRetState, hBh]
          rw [hEntryEq, hSpEq, hSavEq, hRetEq]
          refine Entails.trans ?_ (hJump tgt tgtArgs bh fs tr' s' hMem hBh hCompat)
          dsimp only [R, StackRem]; rw [hPerm]; sep_perm)
      simp only [arm64L0Machine_wpAtEff_eq] at hSim
      refine Entails.trans ?_ hSim
      refine Entails.trans (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
            st.locMap st.savedMap st.retState env tr s ∗
          (R ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            remOps env (fun env' =>
              wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')))
        (by dsimp only [R, StackRem]; sep_perm) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hFrameWp)
  | succ n =>
      intro curOff st freeSlots remOps fs env tr s hCompat hChk
      have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
      have hNextPc8 : (base + BitVec.ofNat 64 curOff) + 8#64 = base + BitVec.ofNat 64 (curOff + 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
      let termK : List Val → SepProp := fun env' =>
        wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'
      let FrameR : SepProp := StackRem ∗ freeSlotsRes rb0.sp freeSlots
      unfold checkMuslAtomBlockInsns at hChk
      cases hRel : relocSiteAt atom.relocs curOff with
      | some r =>
          simp only [hRel] at hChk
          by_cases hJmp : (r.kind == .jump26) = true
          · simp only [hJmp, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hChk
            rcases hChk with ⟨⟨_, hTailChk⟩, hTermFs⟩
            cases remOps with
            | cons _ _ => simp [checkMuslAtomTailJump26] at hTailChk
            | nil =>
                cases term with
                | tailCall sym ccId argVars =>
                    have hPerm := permSlots_sound rb0.sp (by simpa [checkMuslTermFreeSlots] using hTermFs)
                    have hStep := checkMuslAtomTailJump26_step (atom := atom) (pl := pl) (ctx := ctx)
                      (ccTable := ccTable) (cc := cc) (hints := hints.toArm64Hints) (off := curOff)
                      (st := st) (sym := sym) (ccId := ccId) (argVars := argVars)
                      (onExit := onExit) (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
                      (ab := ab) (blkId := blkId) (fs := fs) (env := env) (tr := tr) (s := s)
                      (jump := jump) (post := post) (tailPost := tailPost) (cont := cont)
                      hAlignAtom hSp0Al hCap hTailStackLe hPres hCompat hCode hVen hTailChk hCalls
                      hTailStack hTailPost
                    refine Entails.trans ?_ hStep
                    simp only [wpOps]
                    rw [hPerm]
                    exact Entails.rfl
                | _ => simp [checkMuslAtomTailJump26] at hTailChk
          · have hJmpF : (r.kind == .jump26) = false := Bool.eq_false_iff.mpr hJmp
            simp only [hJmpF, Bool.false_eq_true, ↓reduceIte] at hChk
            by_cases hAdrp : (r.kind == .adrpHi21) = true
            · simp only [hAdrp, ↓reduceIte] at hChk
              have hDoSingleAdrp :
                  (match checkMuslAtomSingleAdrp atom cc hints curOff st remOps with
                   | some (st', opsRest) =>
                       checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                         n (curOff + 4) st' freeSlots opsRest
                   | none => false) = true →
                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                      st.locMap st.savedMap st.retState env tr s ∗
                    StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                      remOps env termK) ⊢
                  WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff) cont := by
                intro hS
                cases hSingle : checkMuslAtomSingleAdrp atom cc hints curOff st remOps with
                | none => rw [hSingle] at hS; cases hS
                | some res =>
                    rcases res with ⟨st', opsRest⟩
                    rw [hSingle] at hS
                    refine Entails.trans ?_
                      (wpAtEff_frame_step (R := FrameR)
                        (fun cont0 hc => checkMuslAtomSingleAdrp_step (envCtx := envCtx) (tp := tp)
                          (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                          hAlignAtom hCode hDataRefs hSingle hc)
                        (fun s' env' => by
                          rw [hNextPc]
                          refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                            (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr s' hCompat hS)))
                    dsimp only [FrameR, StackRem]; sep_perm
              cases n with
              | zero => exact hDoSingleAdrp hChk
              | succ n' =>
                  cases remOps with
                  | nil => exact hDoSingleAdrp hChk
                  | cons op opsRest =>
                      dsimp only at hChk
                      cases hAdrpChk : checkMuslAtomAdrpAdd atom cc hints.toArm64Hints curOff st op with
                      | none =>
                          rw [hAdrpChk] at hChk
                          exact hDoSingleAdrp hChk
                      | some st' =>
                          rw [hAdrpChk] at hChk
                          cases op with
                          | pure pop args =>
                              cases pop with
                              | symAddr sym symAddend =>
                                  cases args with
                                  | cons _ _ => simp [checkMuslAtomAdrpAdd] at hAdrpChk
                                  | nil =>
                                      have hStep := checkMuslAtomAdrpAdd_step (atom := atom) (pl := pl) (ctx := ctx)
                                        (cc := cc) (hints := hints.toArm64Hints) (off := curOff)
                                        (st := st) (st' := st') (sym := sym) (symAddend := symAddend)
                                        (onExit := onExit) (envCtx := envCtx) (tp := tp)
                                        (fs := fs) (env := env) (tr := tr) (s := s)
                                        (k := fun env' => FrameR ∗
                                          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) opsRest env' termK)
                                        (cont := cont)
                                        hAlignAtom hCode hAdrpChk hDataRefs
                                        (fun s' env' => by
                                          rw [hNextPc8]
                                          refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                            (ih n' (by omega) (curOff + 8) st' freeSlots opsRest fs env' tr s' hCompat hChk))
                                      have hFrameOp :
                                          (FrameR ∗
                                            wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) (.pure (.symAddr sym symAddend) []) env (fun env' =>
                                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                  (fun out _ => onExit out) opsRest env' termK)) ⊢
                                          wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) (.pure (.symAddr sym symAddend) []) env (fun env' =>
                                              FrameR ∗
                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                (fun out _ => onExit out) opsRest env' termK) := by
                                        have hF := wpOps_frame_l arm64V4Arch .erased envCtx
                                          { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                          (fun R0 nr0 args0 k0 =>
                                            arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                                          FrameR [.pure (.symAddr sym symAddend) []] env
                                          (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) opsRest env' termK)
                                        simpa only [wpOps, v4_sepConj, v4_entails] using hF
                                      refine Entails.trans ?_ hStep
                                      simp only [wpOps]
                                      refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                        (sepConj_mono_right _ (sepConj_mono_right _ hFrameOp))
                              | _ => simp [checkMuslAtomAdrpAdd] at hAdrpChk
                          | _ => simp [checkMuslAtomAdrpAdd] at hAdrpChk
            · have hAdrpF : (r.kind == .adrpHi21) = false := Bool.eq_false_iff.mpr hAdrp
              simp only [hAdrpF, Bool.false_eq_true, ↓reduceIte] at hChk
              by_cases hGot : (r.kind == .adrGotPage) = true
              · simp only [hGot, ↓reduceIte] at hChk
                have hDoSingleGot :
                    (match checkMuslAtomSingleAdrpGot atom cc hints curOff st remOps with
                     | some (st', opsRest) =>
                         checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                           n (curOff + 4) st' freeSlots opsRest
                     | none => false) = true →
                    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                        st.locMap st.savedMap st.retState env tr s ∗
                      StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                        remOps env termK) ⊢
                    WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff) cont := by
                  intro hS
                  cases hSingle : checkMuslAtomSingleAdrpGot atom cc hints curOff st remOps with
                  | none => rw [hSingle] at hS; cases hS
                  | some res =>
                      rcases res with ⟨st', opsRest⟩
                      rw [hSingle] at hS
                      refine Entails.trans ?_
                        (wpAtEff_frame_step (R := FrameR)
                          (fun cont0 hc => checkMuslAtomSingleAdrpGot_step (envCtx := envCtx) (tp := tp)
                            (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                            hAlignAtom hCode hGotRefs hSingle hc)
                          (fun s' env' => by
                            rw [hNextPc]
                            refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                              (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr s' hCompat hS)))
                      dsimp only [FrameR, StackRem]; sep_perm
                cases n with
                | zero => exact hDoSingleGot hChk
                | succ n' =>
                    dsimp only at hChk
                    cases hGP : checkMuslAtomGotPair atom cc hints curOff st remOps with
                    | none =>
                        rw [hGP] at hChk
                        exact hDoSingleGot hChk
                    | some res =>
                        rcases res with ⟨st', opsRest⟩
                        rw [hGP] at hChk
                        refine Entails.trans ?_
                          (wpAtEff_frame_step (R := FrameR)
                            (fun cont0 hc => checkMuslAtomGotPair_step (envCtx := envCtx) (tp := tp)
                              (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                              hAlignAtom hCode hGotRefs hGP hc)
                            (fun s' env' => by
                              rw [hNextPc8]
                              refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                (ih n' (by omega) (curOff + 8) st' freeSlots opsRest fs env' tr s' hCompat hChk)))
                        dsimp only [FrameR, StackRem]; sep_perm
              · have hGotF : (r.kind == .adrGotPage) = false := Bool.eq_false_iff.mpr hGot
                simp only [hGotF, Bool.false_eq_true, ↓reduceIte] at hChk
                by_cases hAdd : (r.kind == .addLo12) = true
                · simp only [hAdd, ↓reduceIte] at hChk
                  cases hSingle : checkMuslAtomSingleAddLo12 atom cc hints curOff st remOps with
                  | none => rw [hSingle] at hChk; cases hChk
                  | some res =>
                      rcases res with ⟨st', opsRest⟩
                      rw [hSingle] at hChk
                      refine Entails.trans ?_
                        (wpAtEff_frame_step (R := FrameR)
                          (fun cont0 hc => checkMuslAtomSingleAddLo12_step (envCtx := envCtx) (tp := tp)
                            (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                            hAlignAtom hCode hDataRefs hSingle hc)
                          (fun s' env' => by
                            rw [hNextPc]
                            refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                              (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr s' hCompat hChk)))
                      dsimp only [FrameR, StackRem]; sep_perm
                · have hAddF : (r.kind == .addLo12) = false := Bool.eq_false_iff.mpr hAdd
                  simp only [hAddF, Bool.false_eq_true, ↓reduceIte] at hChk
                  by_cases hGotLdr : (r.kind == .ld64GotLo12Nc) = true
                  · simp only [hGotLdr, ↓reduceIte] at hChk
                    cases hSingle : checkMuslAtomSingleGotLdr atom cc hints curOff st remOps with
                    | none => rw [hSingle] at hChk; cases hChk
                    | some res =>
                        rcases res with ⟨st', opsRest⟩
                        rw [hSingle] at hChk
                        refine Entails.trans ?_
                          (wpAtEff_frame_step (R := FrameR)
                            (fun cont0 hc => checkMuslAtomSingleGotLdr_step (envCtx := envCtx) (tp := tp)
                              (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                              hAlignAtom hCode hGotRefs hSingle hc)
                            (fun s' env' => by
                              rw [hNextPc]
                              refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr s' hCompat hChk)))
                        dsimp only [FrameR, StackRem]; sep_perm
                  · have hGotLdrF : (r.kind == .ld64GotLo12Nc) = false := Bool.eq_false_iff.mpr hGotLdr
                    simp only [hGotLdrF, Bool.false_eq_true, ↓reduceIte] at hChk
                    by_cases hLdst : (lo12RelocScale? r.kind).isSome = true
                    · simp only [hLdst, ↓reduceIte] at hChk
                      cases hSingle : checkMuslAtomSingleLdstLo12 atom cc hints curOff st remOps with
                      | none => rw [hSingle] at hChk; cases hChk
                      | some res =>
                          rcases res with ⟨st', opsRest⟩
                          rw [hSingle] at hChk
                          refine Entails.trans ?_
                            (wpAtEff_frame_step (R := FrameR)
                              (fun cont0 hc => checkMuslAtomSingleLdstLo12_step (envCtx := envCtx) (tp := tp)
                                (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                                hAlignAtom hCode hDataRefs hSingle hc)
                              (fun s' env' => by
                                rw [hNextPc]
                                refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                  (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr s' hCompat hChk)))
                          dsimp only [FrameR, StackRem]; sep_perm
                    · have hLdstF : (lo12RelocScale? r.kind).isSome = false := Bool.eq_false_iff.mpr hLdst
                      simp only [hLdstF, Bool.false_eq_true, ↓reduceIte] at hChk
                      cases remOps with
                      | nil => simp at hChk
                      | cons op opsRest =>
                          cases hCallChk : checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints curOff st op with
                          | none => simp only [hCallChk] at hChk; simp at hChk
                          | some st' =>
                              simp only [hCallChk] at hChk
                              cases op with
                              | call sym ccId argVars =>
                                  let FrameCall := frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                    freeSlotsRes rb0.sp freeSlots
                                  have hStep := checkArm64AtomCall26_step (atom := atom) (pl := pl) (ctx := ctx)
                                    (ccTable := ccTable) (cc := cc) (hints := hints.toArm64Hints) (off := curOff)
                                    (st := st) (st' := st') (sym := sym) (ccId := ccId) (argVars := argVars)
                                    (onExit := onExit) (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
                                    (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
                                    (k := fun env' => FrameCall ∗
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) opsRest env' termK)
                                    (cont := cont)
                                    hAlignAtom hFrameMod hSp0Al hCap hStackLe hCompat hCode hVen hCallChk hCalls
                                    (fun fs' s' env' tr' hCompat' => by
                                      rw [hNextPc]
                                      have hAbEq : fs'.ab = fs.ab := hCompat'.2.2.1.trans hCompat.2.2.1.symm
                                      rw [← hAbEq]
                                      refine Entails.trans (by dsimp only [FrameCall]; sep_perm)
                                        (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs' env' tr' s' hCompat' hChk))
                                  have hFrameOp :
                                      (FrameCall ∗
                                        wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) (.call sym ccId argVars) env (fun env' =>
                                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) opsRest env' termK)) ⊢
                                      wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) (.call sym ccId argVars) env (fun env' =>
                                          FrameCall ∗
                                          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) opsRest env' termK) := by
                                    have hF := wpOps_frame_l arm64V4Arch .erased envCtx
                                      { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                      (fun R0 nr0 args0 k0 =>
                                        arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                                      FrameCall [.call sym ccId argVars] env
                                      (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) opsRest env' termK)
                                    simpa only [wpOps, v4_sepConj, v4_entails] using hF
                                  refine Entails.trans ?_ hStep
                                  simp only [wpOps]
                                  refine Entails.trans (by dsimp only [FrameCall]; sep_perm)
                                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hFrameOp)))
                              | _ => simp [checkArm64AtomCall26] at hCallChk
      | none =>
          simp only [hRel] at hChk
          by_cases hBounds : curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length
          · rcases hBounds with ⟨hOffAl, hOffBound⟩
            have hBoundsT : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = true :=
              decide_eq_true ⟨hOffAl, hOffBound⟩
            simp only [hBoundsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
            cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
            | none => simp only [hDec] at hChk; simp at hChk
            | some insn =>
                simp only [hDec] at hChk
                by_cases hSvcBad : ((insn == .system false 0#16) &&
                    (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = true
                · simp only [hSvcBad, ↓reduceIte] at hChk; cases hChk
                · have hSvcBadF : ((insn == .system false 0#16) &&
                      (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = false :=
                    Bool.eq_false_iff.mpr hSvcBad
                  simp only [hSvcBadF, Bool.false_eq_true, ↓reduceIte] at hChk
                  have hSvc : insn = .system false 0#16 →
                      word32OfBytesLE atom.bytes curOff = AtomSep.svc0InstrWord := by
                    intro hSys
                    exact Classical.byContradiction fun hNe => by
                      have h1 : (insn == .system false 0#16) = true := beq_iff_eq.mpr hSys
                      have h2 : (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord) = true :=
                        bne_iff_ne.mpr hNe
                      exact hSvcBad (by simp [h1, h2])
                  have hCodeAt : ctx ⊢ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn :=
                    Entails.trans hCode
                      (codeAtomLoaded_decoded_noReloc hOffAl hOffBound hRel hAlignAtom hDec hSvc)
                  -- Branch A: Exiting `SVC #0` terminator
                  by_cases hSvcExit : ((n == 0) && (insn == .system false 0#16) &&
                      checkMuslAtomSvcExiting hints curOff st remOps term) = true
                  · simp only [Bool.and_eq_true, beq_iff_eq] at hSvcExit
                    rcases hSvcExit with ⟨⟨_, hIsSvc⟩, hExitChk⟩
                    have hSvcW := hSvc hIsSvc
                    have hStep := checkMuslAtomSvcExiting_step (atom := atom) (pl := pl) (ctx := ctx)
                      (cc := cc) (hints := hints) (off := curOff) (st := st) (remOps := remOps)
                      (term := term) (onExit := onExit) (envCtx := envCtx) (tp := tp) (fs := fs)
                      (env := env) (tr := tr) (s := s) (k := termK) (cont := cont)
                      hAlignAtom hCode hOffAl hOffBound hRel hSvcW hSvcExiting hExitChk
                    refine Entails.trans ?_ hStep
                    refine Entails.trans (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                          st.locMap st.savedMap st.retState env tr s ∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          remOps env termK) ∗ FrameR)
                      (by dsimp only [FrameR, StackRem]; sep_perm) (sepConj_elim_left _ _)
                  · have hSvcExitF : ((n == 0) && (insn == .system false 0#16) &&
                        checkMuslAtomSvcExiting hints curOff st remOps term) = false :=
                      Bool.eq_false_iff.mpr hSvcExit
                    simp only [hSvcExitF, Bool.false_eq_true, ↓reduceIte] at hChk
                    -- Branch B: Indirect tail-call `BR rn`
                    by_cases hTailBr : ((n == 0) &&
                        checkMuslAtomTailBr ccTable cc hints curOff insn st remOps term) = true
                    · simp only [hTailBr, ↓reduceIte] at hChk
                      simp only [Bool.and_eq_true, beq_iff_eq] at hTailBr
                      rcases hTailBr with ⟨_, hBrChk⟩
                      cases term with
                      | tailCallInd targetVar ccId argVars =>
                          have hPerm := permSlots_sound rb0.sp (by simpa [checkMuslTermFreeSlots] using hChk)
                          have hStep := checkMuslAtomTailBr_step (atom := atom) (pl := pl) (ctx := ctx)
                            (ccTable := ccTable) (cc := cc) (hints := hints) (off := curOff) (insn := insn)
                            (st := st) (remOps := remOps) (term := .tailCallInd targetVar ccId argVars)
                            (onExit := onExit) (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
                            (ab := ab) (blkId := blkId) (fs := fs) (env := env) (tr := tr) (s := s)
                            (jump := jump) (post := post) (tailPost := tailPost) (cont := cont)
                            hSp0Al hCap hIndTailStackLe hPres hCompat hCodeAt hBrChk hIndCalls
                            hTailStack hTailPost
                          refine Entails.trans ?_ hStep
                          rw [hPerm]; exact Entails.rfl
                      | _ => simp [checkMuslAtomTailBr] at hBrChk
                    · have hTailBrF : ((n == 0) &&
                          checkMuslAtomTailBr ccTable cc hints curOff insn st remOps term) = false :=
                        Bool.eq_false_iff.mpr hTailBr
                      simp only [hTailBrF, Bool.false_eq_true, ↓reduceIte] at hChk
                      -- Branch C: Standard terminator (`checkArm64Term`)
                      by_cases hIsTerm : ((n == 0) &&
                          checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                            (BitVec.ofNat 64 curOff) insn st remOps term) = true
                      · have hIsTerm' : ((n == 0) &&
                            checkArm64Term cc (mcfgOfBase 0#64 fn.entry hints.blocks)
                              (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                              (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                              (BitVec.ofNat 64 curOff) insn st remOps term) = true := hIsTerm
                        simp only [hIsTerm', ↓reduceIte] at hChk
                        simp only [Bool.and_eq_true, beq_iff_eq] at hIsTerm
                        rcases hIsTerm with ⟨_, hTerm0⟩
                        have hTerm := checkArm64Term_shiftBase base fn.entry hints.blocks cc
                          entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff)
                          insn st remOps term hTerm0
                        have hFrameWp :
                            (FrameR ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              remOps env termK) ⊢
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              remOps env (fun env' =>
                                wpTerm arm64V4Arch .erased envCtx blkId
                                  (fun b vs => FrameR ∗ jump b vs) (fun vs => FrameR ∗ post vs) (fun vs => FrameR ∗ tailPost vs)
                                  term env') :=
                          Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                            (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
                              arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                            FrameR remOps env _)
                            (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
                              remOps env (fun env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost FrameR term env'))
                        have hSim :
                            (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                              arm64ModeCtx .erased ∗
                              arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                remOps env (fun env' =>
                                  wpTerm arm64V4Arch .erased envCtx blkId
                                    (fun b vs => FrameR ∗ jump b vs) (fun vs => FrameR ∗ post vs) (fun vs => FrameR ∗ tailPost vs)
                                    term env')) ⊢
                            WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff) cont := by
                          have hJump' : ∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
                              (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
                              tgt ∈ termTargets term → mcfg.blocks[tgt]? = some tgtMb →
                              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                  (fs.withSpOffset (blkSpOff tgt)) (entryLocs tgt) (blkSaved tgt)
                                  (blkRetState tgt) tgtArgs.reverse tr' s' ∗
                                (FrameR ∗ jump tgt tgtArgs)) ⊢
                              arm64L0Machine.wpAtEff (fun out _ => onExit out) tgtMb.addr cont := by
                            intro tgt tgtArgs tgtMb tr' s' hMem hMb
                            rw [mcfgOfBase_getElem?, Option.map_eq_some_iff] at hMb
                            rcases hMb with ⟨bh, hBh, rfl⟩
                            have hPerm := permSlots_sound rb0.sp (checkMuslTermFreeSlots_jump hChk hMem hBh)
                            have hEntryEq : entryLocs tgt = bh.entryLocs := by simp [entryLocs, hBh]
                            have hSpEq : blkSpOff tgt = bh.spOff := by simp [blkSpOff, hBh]
                            have hSavEq : blkSaved tgt = bh.saved := by simp [blkSaved, hBh]
                            have hRetEq : blkRetState tgt = bh.retState := by simp [blkRetState, hBh]
                            rw [hEntryEq, hSpEq, hSavEq, hRetEq]
                            simp only []
                            refine Entails.trans ?_ (hJump tgt tgtArgs bh fs tr' s' hMem hBh hCompat)
                            dsimp only [FrameR, StackRem]; rw [hPerm]; sep_perm
                          cases term with
                          | ret retVars =>
                              have hPerm := permSlots_sound rb0.sp (checkMuslTermFreeSlots_ret hChk)
                              have hS := checkArm64Term_sound .erased (effErased ∗ ctx) cc mcfg
                                entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                                insn st remOps (.ret retVars) hTerm envCtx { tlsBase := tp } fs
                                (fun vs => FrameR ∗ post vs) (fun vs => FrameR ∗ tailPost vs)
                                (fun out _ => onExit out) (fun b vs => FrameR ∗ jump b vs) cont env tr s
                                hJump' (fun pc' => by
                                  refine Entails.trans l1ExitRel_extract_frame ?_
                                  refine Entails.trans ?_ (hExit fs pc' hCompat)
                                  dsimp only [FrameR, StackRem]; rw [hPerm]; sep_perm)
                              rw [← arm64L0Machine_wpAtEff_eq]; exact hS
                          | br tgt args =>
                              have hS := checkArm64Term_sound .erased (effErased ∗ ctx) cc mcfg
                                entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                                insn st remOps (.br tgt args) hTerm envCtx { tlsBase := tp } fs
                                (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                                (fun out _ => onExit out) (fun b vs => FrameR ∗ jump b vs) cont env tr s
                                hJump' (fun _ => l1ExitRel_false_elim)
                              rw [← arm64L0Machine_wpAtEff_eq]
                              have hEqWp :
                                  (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                                    (fun b vs => FrameR ∗ jump b vs) (fun vs => FrameR ∗ post vs) (fun vs => FrameR ∗ tailPost vs)
                                    (.br tgt args) env') =
                                  (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                                    (fun b vs => FrameR ∗ jump b vs) (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                                    (.br tgt args) env') := rfl
                              rw [hEqWp]; exact hS
                          | condBr c t ta e ea =>
                              have hS := checkArm64Term_sound .erased (effErased ∗ ctx) cc mcfg
                                entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                                insn st remOps (.condBr c t ta e ea) hTerm envCtx { tlsBase := tp } fs
                                (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                                (fun out _ => onExit out) (fun b vs => FrameR ∗ jump b vs) cont env tr s
                                hJump' (fun _ => l1ExitRel_false_elim)
                              rw [← arm64L0Machine_wpAtEff_eq]
                              have hEqWp :
                                  (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                                    (fun b vs => FrameR ∗ jump b vs) (fun vs => FrameR ∗ post vs) (fun vs => FrameR ∗ tailPost vs)
                                    (.condBr c t ta e ea) env') =
                                  (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                                    (fun b vs => FrameR ∗ jump b vs) (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                                    (.condBr c t ta e ea) env') := rfl
                              rw [hEqWp]; exact hS
                          | unreachable =>
                              have hS := checkArm64Term_sound .erased (effErased ∗ ctx) cc mcfg
                                entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                                insn st remOps .unreachable hTerm envCtx { tlsBase := tp } fs
                                (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                                (fun out _ => onExit out) (fun b vs => FrameR ∗ jump b vs) cont env tr s
                                hJump' (fun _ => l1ExitRel_false_elim)
                              rw [← arm64L0Machine_wpAtEff_eq]
                              have hEqWp :
                                  (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                                    (fun b vs => FrameR ∗ jump b vs) (fun vs => FrameR ∗ post vs) (fun vs => FrameR ∗ tailPost vs)
                                    .unreachable env') =
                                  (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                                    (fun b vs => FrameR ∗ jump b vs) (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                                    .unreachable env') := rfl
                              rw [hEqWp]; exact hS
                          | tailCall _ _ _ | tailCallInd _ _ _ =>
                              simp [checkArm64Term] at hTerm0
                          | switch _ _ _ =>
                              simp [checkMuslTermFreeSlots] at hChk
                        refine Entails.trans ?_ hSim
                        have hCtx3 : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
                            (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                             arm64ModeCtx .erased ∗
                             arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn) := by
                          ipm enter as [hC]
                          ipm have [hC, hM] consuming hC by l1Ctx_dup_mode_erased (ctx := ctx)
                          ipm have [hC, hD] consuming hC by l1Ctx_dup_extract_erased (ctx := ctx) hCodeAt
                          ipm frame!
                        refine Entails.trans (sepConj_mono_left _ hCtx3) ?_
                        refine Entails.trans
                          (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                            arm64ModeCtx .erased ∗
                            arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                              (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                            (FrameR ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              remOps env termK))
                          (by dsimp only [FrameR, StackRem]; sep_perm) ?_
                        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                          (sepConj_mono_right _ hFrameWp)))
                      · -- Branch D: Non-terminator instruction via `checkMuslAtomNoRelocStep`
                        have hIsTermF : ((n == 0) &&
                            checkArm64Term cc (mcfgOfBase 0#64 fn.entry hints.blocks)
                              (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                              (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                              (BitVec.ofNat 64 curOff) insn st remOps term) = false :=
                          Bool.eq_false_iff.mpr hIsTerm
                        simp only [hIsTermF, Bool.false_eq_true, ↓reduceIte] at hChk
                        have hBranchD :
                            (∃ n' st' opsRest, n = n' + 3 ∧
                              checkMuslLlscOr32Loop atom cc curOff st remOps = some (st', opsRest) ∧
                              checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                                n' (curOff + 16) st' freeSlots opsRest = true) ∨
                            (match checkMuslAtomNoRelocStep ccTable cc hints curOff insn st freeSlots remOps with
                             | some (st', fs', opsRest) =>
                                 checkMuslAtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                                   n (curOff + 4) st' fs' opsRest
                             | none => false) = true := by
                          match hN : n with
                          | 0 | 1 | 2 =>
                              subst hN; exact Or.inr hChk
                          | n' + 3 =>
                              subst hN
                              dsimp only at hChk
                              split at hChk
                              · rename_i st1 ops1 hLlscOpt
                                have hLlscEq : checkMuslLlscOr32Loop atom cc curOff st remOps = some (st1, ops1) := by
                                  cases insn with
                                  | ldxr sz _ _ _ =>
                                      cases sz with
                                      | W32 => exact hLlscOpt
                                      | B8 | H16 | X64 => simp at hLlscOpt
                                  | _ => simp at hLlscOpt
                                exact Or.inl ⟨n', st1, ops1, rfl, hLlscEq, hChk⟩
                              · exact Or.inr hChk
                        rcases hBranchD with ⟨n', st1, ops1, hNEq, hLlscEq, hChkNext⟩ | hChk
                        · have hNextPc16 : base + BitVec.ofNat 64 curOff + 16#64 = base + BitVec.ofNat 64 (curOff + 16) := by
                            simp only [BitVec.ofNat_add, BitVec.add_assoc]
                          refine Entails.trans ?_
                            (wpAtEff_frame_step (R := FrameR)
                              (fun cont0 hc => checkMuslLlscOr32Loop_step (envCtx := envCtx) (tp := tp)
                                (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                                hAlignAtom hCode hLlscEq hc)
                              (fun s' env' => by
                                rw [hNextPc16]
                                refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                  (ih n' (by omega) (curOff + 16) st1 freeSlots ops1 fs env' tr s' hCompat hChkNext)))
                          dsimp only [FrameR, StackRem]; sep_perm
                        cases hStepChk : checkMuslAtomNoRelocStep ccTable cc hints curOff insn st freeSlots remOps with
                        | none => simp only [hStepChk] at hChk; simp at hChk
                        | some res =>
                            rcases res with ⟨st', fs', opsRest⟩
                            simp only [hStepChk] at hChk
                            unfold checkMuslAtomNoRelocStep at hStepChk
                            -- Subbranch 1: Returning `SVC #0`
                            cases hSvcOpt : (if insn == .system false 0#16 then checkMuslAtomSvcCall cc hints curOff st remOps else none) with
                            | some p =>
                                rcases p with ⟨st1, ops1⟩
                                simp only [hSvcOpt, Option.some.injEq, Prod.mk.injEq] at hStepChk
                                rcases hStepChk with ⟨rfl, rfl, rfl⟩
                                split at hSvcOpt
                                · rename_i hIsSvcEq
                                  have hSvcW := hSvc (beq_iff_eq.mp hIsSvcEq)
                                  refine Entails.trans ?_
                                    (wpAtEff_frame_step (R := FrameR)
                                      (fun cont0 hc => checkMuslAtomSvcCall_step (envCtx := envCtx) (tp := tp)
                                        (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                                        hAlignAtom hCode hOffAl hOffBound hRel hSvcW hSvcCalls hSvcOpt hc)
                                      (fun s' env' => by
                                        rw [hNextPc]
                                        refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                          (ih n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots ops1 fs env' tr s' hCompat hChk)))
                                  dsimp only [FrameR, StackRem]; sep_perm
                                · cases hSvcOpt
                            | none =>
                            simp only [hSvcOpt] at hStepChk
                            -- Subbranch 2: Indirect `BLR`
                            cases hBlr : checkMuslAtomBlr ccTable cc hints curOff insn st remOps with
                            | some p =>
                                rcases p with ⟨st1, ops1⟩
                                simp only [hBlr, Option.some.injEq, Prod.mk.injEq] at hStepChk
                                rcases hStepChk with ⟨rfl, rfl, rfl⟩
                                let FrameCall := frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                  freeSlotsRes rb0.sp freeSlots
                                refine Entails.trans ?_
                                  (wpAtEff_frame_step_fs (R := FrameCall) (Compat := FsCompat rb0 ab)
                                    (fun cont0 hc => checkMuslAtomBlr_step (envCtx := envCtx) (tp := tp)
                                      (rb0 := rb0) (cap := cap) (ab := ab) (fs := fs) (env := env)
                                      (tr := tr) (s := s) (k := termK)
                                      hFrameMod hSp0Al hCap hIndStackLe hCompat hCodeAt hBlr hIndCalls hc)
                                    (fun fs' s' env' tr' hCompat' => by
                                      rw [hNextPc]
                                      refine Entails.trans (by dsimp only [FrameCall, StackRem]; sep_perm)
                                        (ih n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots ops1 fs' env' tr' s' hCompat' hChk)))
                                dsimp only [FrameCall, StackRem]; sep_perm
                            | none =>
                            simp only [hBlr] at hStepChk
                            -- Subbranch 3: `MRS Xt, DCZID_EL0`
                            cases hMrs : checkMuslMrsDczidInsn cc insn st remOps with
                            | some p =>
                                rcases p with ⟨st1, ops1⟩
                                simp only [hMrs, Option.some.injEq, Prod.mk.injEq] at hStepChk
                                rcases hStepChk with ⟨rfl, rfl, rfl⟩
                                refine Entails.trans ?_
                                  (wpAtEff_frame_step (R := FrameR)
                                    (fun cont0 hc => checkMuslMrsDczidInsn_step (envCtx := envCtx) (tp := tp)
                                      (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                                      hAlignAtom hCode hOffAl hOffBound hRel hDec hMrs hc)
                                    (fun s' env' => by
                                      rw [hNextPc]
                                      refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                        (ih n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots ops1 fs env' tr s' hCompat hChk)))
                                dsimp only [FrameR, StackRem]; sep_perm
                            | none =>
                            simp only [hMrs] at hStepChk
                            -- Subbranch 4: `DC ZVA, Xt`
                            cases hZva : checkMuslDcZvaInsn insn st remOps with
                            | some p =>
                                rcases p with ⟨st1, ops1⟩
                                simp only [hZva, Option.some.injEq, Prod.mk.injEq] at hStepChk
                                rcases hStepChk with ⟨rfl, rfl, rfl⟩
                                refine Entails.trans ?_
                                  (wpAtEff_frame_step (R := FrameR)
                                    (fun cont0 hc => checkMuslDcZvaInsn_step (cc := cc) (envCtx := envCtx) (tp := tp)
                                      (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                                      hAlignAtom hCode hOffAl hOffBound hRel hDec hZva hc)
                                    (fun s' env' => by
                                      rw [hNextPc]
                                      refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                        (ih n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots ops1 fs env' tr s' hCompat hChk)))
                                dsimp only [FrameR, StackRem]; sep_perm
                            | none =>
                            simp only [hZva] at hStepChk
                            -- Subbranch 5: 32-bit `STXR`/`STLXR`
                            cases hStxr : checkMuslStxr32Insn cc insn st remOps with
                            | some p =>
                                rcases p with ⟨st1, ops1⟩
                                simp only [hStxr, Option.some.injEq, Prod.mk.injEq] at hStepChk
                                rcases hStepChk with ⟨rfl, rfl, rfl⟩
                                refine Entails.trans ?_
                                  (wpAtEff_frame_step (R := FrameR)
                                    (fun cont0 hc => checkMuslStxr32Insn_step (envCtx := envCtx) (tp := tp)
                                      (fs := fs) (env := env) (tr := tr) (s := s) (k := termK)
                                      hAlignAtom hCode hOffAl hOffBound hRel hDec hStxr hc)
                                    (fun s' env' => by
                                      rw [hNextPc]
                                      refine Entails.trans (by dsimp only [FrameR, StackRem]; sep_perm)
                                        (ih n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots ops1 fs env' tr s' hCompat hChk)))
                                dsimp only [FrameR, StackRem]; sep_perm
                            | none =>
                            simp only [hStxr] at hStepChk
                            -- Subbranch 6: Standard `checkArm64AtomNoRelocStep`
                            unfold checkArm64AtomNoRelocStep at hStepChk
                            cases hPro : checkArm64PrologueStpSpill cc insn st with
                            | some p =>
                                rcases p with ⟨eaOff, st1⟩
                                simp only [hPro] at hStepChk
                                split at hStepChk
                                · rename_i hSpOff16
                                  have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
                                  cases hRem1 : removeSlot? eaOff freeSlots with
                                  | none => simp only [hRem1] at hStepChk; cases hStepChk
                                  | some fs1 =>
                                      simp only [hRem1] at hStepChk
                                      cases hRem2 : removeSlot? (eaOff + 8) fs1 with
                                      | none => simp only [hRem2] at hStepChk; cases hStepChk
                                      | some fs2 =>
                                          simp only [hRem2] at hStepChk
                                          injection hStepChk with hEqTup
                                          have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                                          have hFsEq : fs2 = fs' := congrArg (fun x => x.2.1) hEqTup
                                          have hOpsEq : remOps = opsRest := congrArg (fun x => x.2.2) hEqTup
                                          subst st1; subst fs2; subst opsRest
                                          have hSpPeek :
                                              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                                (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                                st.retState env tr s ⊢
                                              ⌜(s.sp &&& 0xf#64) == 0#64⌝ ∗
                                              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                                (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                                st.retState env tr s := by
                                            simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase, arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure]
                                            refine pure_sepConj_elim_left fun hStP => ?_
                                            have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                                              rw [hStP.2.1]; simp only [FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                                              exact sp_aligned_of_offset hSp0Al hSpOffMod
                                            exact pure_sepConj_intro_left hSpAl (pure_sepConj_intro_left hStP Entails.rfl)
                                          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSpPeek)) ?_
                                          rw [sepConj_assoc, sepConj_left_comm]
                                          refine pure_sepConj_elim_left fun hSpAl => ?_
                                          have hProSound := checkArm64PrologueStpSpill_sound .erased
                                            (effErased ∗ ctx) { tlsBase := tp } cc (fun out _ => onExit out)
                                            (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hPro hSpAl
                                          have hSlotSplit : freeSlotsRes rb0.sp freeSlots =
                                              (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                                               ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗
                                               freeSlotsRes rb0.sp fs') := by
                                            rw [hCompat.1, removeSlot?_sound rb0.sp hRem1,
                                                removeSlot?_sound rb0.sp hRem2]
                                          have hToWr1 : ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ⊢
                                              wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 :=
                                            ptsToUninit_to_wpWritable _ _
                                          have hToWr2 : ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ⊢
                                              wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8 :=
                                            ptsToUninit_to_wpWritable _ _
                                          let FrameStep :=
                                            l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                            StackRem ∗ freeSlotsRes rb0.sp fs' ∗
                                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) remOps env termK
                                          refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                            (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                            (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                                { fs with spOffset := st'.spOffset }
                                                st'.locMap st'.savedMap st'.retState env tr' s') ∗ FrameStep) ?_ ?_
                                          · rw [hSlotSplit]
                                            refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeAt)) ?_
                                            refine Entails.trans
                                              (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                                arm64ModeCtx .erased ∗
                                                arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                                emp ∗
                                                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                                  { fs with spOffset := st.spOffset }
                                                  st.locMap st.savedMap st.retState env tr s ∗
                                                ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                                                ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8) ∗ FrameStep)
                                              (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                                            exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep
                                              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                                                (sepConj_mono_right _ (sepConj_mono_right _
                                                  (sepConj_mono_right _ (sepConj_mono hToWr1 hToWr2)))))) hProSound)
                                          · rw [hNextPc]
                                            simp only [sepExists_sepConj_left]
                                            apply sepExists_elim; intro s'
                                            apply sepExists_elim; intro tr'
                                            refine Entails.trans ?_
                                              (by rw [arm64L0Machine_wpAtEff_eq]; exact ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' remOps fs env tr' s' hCompat hChk)
                                            dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm
                                · simp at hStepChk
                            | none =>
                            simp only [hPro] at hStepChk
                            cases hProStr : checkArm64PrologueStrSpill cc insn st with
                            | some p =>
                                rcases p with ⟨eaOff, st1⟩
                                simp only [hProStr] at hStepChk
                                split at hStepChk
                                · rename_i hSpOff16
                                  have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
                                  cases hRem1 : removeSlot? eaOff freeSlots with
                                  | none => simp only [hRem1] at hStepChk; cases hStepChk
                                  | some fs1 =>
                                      simp only [hRem1] at hStepChk
                                      injection hStepChk with hEqTup
                                      have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                                      have hFsEq : fs1 = fs' := congrArg (fun x => x.2.1) hEqTup
                                      have hOpsEq : remOps = opsRest := congrArg (fun x => x.2.2) hEqTup
                                      subst st1; subst fs1; subst opsRest
                                      have hSpPeek :
                                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                            (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                            st.retState env tr s ⊢
                                          ⌜(s.sp &&& 0xf#64) == 0#64⌝ ∗
                                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                            (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                            st.retState env tr s := by
                                        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase, arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure]
                                        refine pure_sepConj_elim_left fun hStP => ?_
                                        have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                                          rw [hStP.2.1]; simp only [FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                                          exact sp_aligned_of_offset hSp0Al hSpOffMod
                                        exact pure_sepConj_intro_left hSpAl (pure_sepConj_intro_left hStP Entails.rfl)
                                      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSpPeek)) ?_
                                      rw [sepConj_assoc, sepConj_left_comm]
                                      refine pure_sepConj_elim_left fun hSpAl => ?_
                                      have hProSound := checkArm64PrologueStrSpill_sound .erased
                                        (effErased ∗ ctx) { tlsBase := tp } cc (fun out _ => onExit out)
                                        (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hProStr hSpAl
                                      have hSlotSplit : freeSlotsRes rb0.sp freeSlots =
                                          (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                                           freeSlotsRes rb0.sp fs') := by
                                        rw [hCompat.1, removeSlot?_sound rb0.sp hRem1]
                                      have hToWr1 : ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ⊢
                                          wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 :=
                                        ptsToUninit_to_wpWritable _ _
                                      let FrameStep :=
                                        l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        StackRem ∗ freeSlotsRes rb0.sp fs' ∗
                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) remOps env termK
                                      refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                        (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                        (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                            { fs with spOffset := st'.spOffset }
                                            st'.locMap st'.savedMap st'.retState env tr' s') ∗ FrameStep) ?_ ?_
                                      · rw [hSlotSplit]
                                        refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeAt)) ?_
                                        refine Entails.trans
                                          (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                            arm64ModeCtx .erased ∗
                                            arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                            emp ∗
                                            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                              { fs with spOffset := st.spOffset }
                                              st.locMap st.savedMap st.retState env tr s ∗
                                            ptsToUninit (fs.entrySp + intToBv64 eaOff) 8) ∗ FrameStep)
                                          (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                                        exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep
                                          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                                            (sepConj_mono_right _ (sepConj_mono_right _
                                              (sepConj_mono_right _ hToWr1))))) hProSound)
                                      · rw [hNextPc]
                                        simp only [sepExists_sepConj_left]
                                        apply sepExists_elim; intro s'
                                        apply sepExists_elim; intro tr'
                                        refine Entails.trans ?_
                                          (by rw [arm64L0Machine_wpAtEff_eq]; exact ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' remOps fs env tr' s' hCompat hChk)
                                        dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm
                                · simp at hStepChk
                            | none =>
                            simp only [hProStr] at hStepChk
                            cases hEpi : checkArm64EpilogueLdpReload cc insn st with
                            | some p =>
                                rcases p with ⟨eaOff, st1⟩
                                simp only [hEpi] at hStepChk
                                split at hStepChk
                                · rename_i hSpOff16
                                  have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
                                  injection hStepChk with hEqTup
                                  have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                                  have hFsEq : eaOff :: (eaOff + 8) :: freeSlots = fs' :=
                                    congrArg (fun x => x.2.1) hEqTup
                                  have hOpsEq : remOps = opsRest := congrArg (fun x => x.2.2) hEqTup
                                  subst st1; subst fs'; subst opsRest
                                  have hSpPeek :
                                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                        st.retState env tr s ⊢
                                      ⌜(s.sp &&& 0xf#64) == 0#64⌝ ∗
                                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                        st.retState env tr s := by
                                    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase, arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure]
                                    refine pure_sepConj_elim_left fun hStP => ?_
                                    have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                                      rw [hStP.2.1]; simp only [FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                                      exact sp_aligned_of_offset hSp0Al hSpOffMod
                                    exact pure_sepConj_intro_left hSpAl (pure_sepConj_intro_left hStP Entails.rfl)
                                  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSpPeek)) ?_
                                  rw [sepConj_assoc, sepConj_left_comm]
                                  refine pure_sepConj_elim_left fun hSpAl => ?_
                                  have hEpiSound := checkArm64EpilogueLdpReload_sound .erased
                                    (effErased ∗ ctx) { tlsBase := tp } cc (fun out _ => onExit out)
                                    (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s
                                    hEpi hSpAl hCompat.2.2.2.1
                                  let FrameStep :=
                                    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) remOps env termK
                                  refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                    (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                    (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                      ∃ₛ bs1 bs2 : List (BitVec 8),
                                        ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                          { fs with spOffset := st'.spOffset }
                                          st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                        ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                        ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗ FrameStep) ?_ ?_
                                  · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeAt)) ?_
                                    refine Entails.trans
                                      (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        arm64ModeCtx .erased ∗
                                        arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                        emp ∗
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                          { fs with spOffset := st.spOffset }
                                          st.locMap st.savedMap st.retState env tr s) ∗ FrameStep)
                                      (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                                    exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hEpiSound
                                  · rw [hNextPc]
                                    simp only [sepExists_sepConj_left]
                                    apply sepExists_elim; intro s'
                                    apply sepExists_elim; intro tr'
                                    apply sepExists_elim; intro bs1
                                    apply sepExists_elim; intro bs2
                                    rw [sepConj_assoc]
                                    refine pure_sepConj_elim_left fun ⟨hl1, hl2⟩ => ?_
                                    refine L0Machine.wpAtEff_bupd_left arm64L0Machine
                                      (P' := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                          (fs.withSpOffset st'.spOffset)
                                          st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                        StackRem ∗
                                        freeSlotsRes rb0.sp (eaOff :: (eaOff + 8) :: freeSlots) ∗
                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) remOps env termK) ?_
                                      (by rw [arm64L0Machine_wpAtEff_eq]; exact ih n (Nat.lt_succ_self n) (curOff + 4) st' (eaOff :: (eaOff + 8) :: freeSlots) remOps fs env tr' s' hCompat hChk)
                                    have hb1 : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ⊢
                                        |==> ptsToUninit (rb0.sp + intToBv64 eaOff) 8 := by
                                      rw [hCompat.1, ← hl1]; exact ptsTo_uninit_of_full _ _
                                    have hb2 : ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2 ⊢
                                        |==> ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 := by
                                      rw [hCompat.1, ← hl2]; exact ptsTo_uninit_of_full _ _
                                    simp only [freeSlotsRes]
                                    refine Entails.trans
                                      (Q := (ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                             ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗
                                        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                         L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                           (fs.withSpOffset st'.spOffset)
                                           st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                         StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗
                                         wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                           (fun out _ => onExit out) remOps env termK))
                                      (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                                    have hbPair :
                                        (ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                         ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ⊢
                                        |==> (ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ∗
                                              ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8) :=
                                      Entails.trans (sepConj_mono hb1 hb2)
                                        (Entails.trans (bupd_frame_r _ _)
                                          (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))
                                    refine Entails.trans (sepConj_mono_left _ hbPair) ?_
                                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
                                · simp at hStepChk
                            | none =>
                            simp only [hEpi] at hStepChk
                            cases hEpiLdr : checkArm64EpilogueLdrReload cc insn st with
                            | some p =>
                                rcases p with ⟨eaOff, st1⟩
                                simp only [hEpiLdr] at hStepChk
                                split at hStepChk
                                · rename_i hSpOff16
                                  have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
                                  injection hStepChk with hEqTup
                                  have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                                  have hFsEq : eaOff :: freeSlots = fs' :=
                                    congrArg (fun x => x.2.1) hEqTup
                                  have hOpsEq : remOps = opsRest := congrArg (fun x => x.2.2) hEqTup
                                  subst st1; subst fs'; subst opsRest
                                  have hSpPeek :
                                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                        st.retState env tr s ⊢
                                      ⌜(s.sp &&& 0xf#64) == 0#64⌝ ∗
                                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                        st.retState env tr s := by
                                    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase, arm64L0Machine_leakRes_erased, v4_sepConj, v4_pure]
                                    refine pure_sepConj_elim_left fun hStP => ?_
                                    have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                                      rw [hStP.2.1]; simp only [FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                                      exact sp_aligned_of_offset hSp0Al hSpOffMod
                                    exact pure_sepConj_intro_left hSpAl (pure_sepConj_intro_left hStP Entails.rfl)
                                  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSpPeek)) ?_
                                  rw [sepConj_assoc, sepConj_left_comm]
                                  refine pure_sepConj_elim_left fun hSpAl => ?_
                                  have hEpiSound := checkArm64EpilogueLdrReload_sound .erased
                                    (effErased ∗ ctx) { tlsBase := tp } cc (fun out _ => onExit out)
                                    (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s
                                    hEpiLdr hSpAl hCompat.2.2.2.1
                                  let FrameStep :=
                                    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) remOps env termK
                                  refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                    (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                    (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                      ∃ₛ bs1 : List (BitVec 8),
                                        ⌜bs1.length = 8⌝ ∗
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                          { fs with spOffset := st'.spOffset }
                                          st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                        ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1) ∗ FrameStep) ?_ ?_
                                  · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeAt)) ?_
                                    refine Entails.trans
                                      (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        arm64ModeCtx .erased ∗
                                        arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                        emp ∗
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                          { fs with spOffset := st.spOffset }
                                          st.locMap st.savedMap st.retState env tr s) ∗ FrameStep)
                                      (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                                    exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hEpiSound
                                  · rw [hNextPc]
                                    simp only [sepExists_sepConj_left]
                                    apply sepExists_elim; intro s'
                                    apply sepExists_elim; intro tr'
                                    apply sepExists_elim; intro bs1
                                    rw [sepConj_assoc]
                                    refine pure_sepConj_elim_left fun hl1 => ?_
                                    refine L0Machine.wpAtEff_bupd_left arm64L0Machine
                                      (P' := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                          (fs.withSpOffset st'.spOffset)
                                          st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                        StackRem ∗
                                        freeSlotsRes rb0.sp (eaOff :: freeSlots) ∗
                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) remOps env termK) ?_
                                      (by rw [arm64L0Machine_wpAtEff_eq]; exact ih n (Nat.lt_succ_self n) (curOff + 4) st' (eaOff :: freeSlots) remOps fs env tr' s' hCompat hChk)
                                    have hb1 : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ⊢
                                        |==> ptsToUninit (rb0.sp + intToBv64 eaOff) 8 := by
                                      rw [hCompat.1, ← hl1]; exact ptsTo_uninit_of_full _ _
                                    simp only [freeSlotsRes]
                                    refine Entails.trans
                                      (Q := ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                         L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                           (fs.withSpOffset st'.spOffset)
                                           st'.locMap st'.savedMap st'.retState env tr' s' ∗
                                         StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗
                                         wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                           (fun out _ => onExit out) remOps env termK))
                                      (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                                    refine Entails.trans (sepConj_mono_left _ hb1) ?_
                                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
                                · simp at hStepChk
                            | none =>
                            simp only [hEpiLdr] at hStepChk
                            cases hSvcChk : checkArm64AtomSvc cc insn st remOps with
                            | some p =>
                                rcases p with ⟨st1, ops1⟩
                                simp only [hSvcChk] at hStepChk
                                injection hStepChk with hEqTup
                                have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                                have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
                                have hOpsEq : ops1 = opsRest := congrArg (fun x => x.2.2) hEqTup
                                subst st1; subst fs'; subst ops1
                                let FrameStep :=
                                  l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  StackRem ∗ freeSlotsRes rb0.sp freeSlots
                                refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeAt)) ?_
                                refine Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
                                  (checkArm64AtomSvc_step (cc := cc)
                                    (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
                                    (st := st) (st' := st') (remOps := remOps) (opsRest := opsRest)
                                    (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := tp })
                                    (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameStep)
                                    (k := termK) (cont := cont) hSvcChk
                                    (fun s' env' tr' => by
                                      rw [hNextPc]
                                      exact Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
                                        (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr' s' hCompat hChk)))
                            | none =>
                            simp only [hSvcChk] at hStepChk
                            split at hStepChk
                            · rename_i hPcIrr
                              cases hSplit : findArm64InsnSplit .erased cc 0#64 insn st remOps with
                              | none =>
                                  simp only [hSplit] at hStepChk
                                  cases hExtSplit : findArm64MemExtInsnSplit cc
                                      (some (frameChunksLocalBaseOff hints.frameSize hints.chunks))
                                      insn st remOps with
                                  | none =>
                                      simp only [hExtSplit] at hStepChk
                                      cases hStxrSplit : findArm64StxrInsnSplit cc insn st remOps with
                                      | none =>
                                          simp only [hStxrSplit] at hStepChk
                                          cases hMovk : checkArm64AtomMovkUndef cc insn st remOps with
                                          | none => simp only [hMovk] at hStepChk; cases hStepChk
                                          | some r =>
                                              rcases r with ⟨st1, ops2⟩
                                              simp only [hMovk] at hStepChk
                                              injection hStepChk with hEqTup
                                              have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                                              have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
                                              have hOpsEq : ops2 = opsRest := congrArg (fun x => x.2.2) hEqTup
                                              subst st1; subst fs'; subst ops2
                                              have hSimMovk := checkArm64AtomMovkUndef_sound (effErased ∗ ctx) cc
                                                (base + BitVec.ofNat 64 curOff) insn st st' remOps opsRest hMovk
                                                envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s termK
                                              let FrameStep :=
                                                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                                StackRem ∗ freeSlotsRes rb0.sp freeSlots
                                              refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                                (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                                (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                                  ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                                    (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                                                    st'.retState env' tr' s' ∗
                                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                    (fun out _ => onExit out) opsRest env' termK) ∗
                                                  FrameStep) ?_ ?_
                                              · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeAt)) ?_
                                                refine Entails.trans
                                                  (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                                    arm64ModeCtx .erased ∗
                                                    arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                                      st.retState env tr s ∗
                                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                      (fun out _ => onExit out) remOps env termK) ∗
                                                    FrameStep)
                                                  (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                                                exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimMovk
                                              · rw [hNextPc]
                                                simp only [sepExists_sepConj_left]
                                                apply sepExists_elim; intro s'
                                                apply sepExists_elim; intro env'
                                                apply sepExists_elim; intro tr'
                                                refine Entails.trans ?_
                                                  (by rw [arm64L0Machine_wpAtEff_eq]; exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr' s' hCompat hChk)
                                                dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm
                                      | some r =>
                                          rcases r with ⟨st1, ops1, ops2⟩
                                          simp only [hStxrSplit] at hStepChk
                                          injection hStepChk with hEqTup
                                          have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                                          have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
                                          have hOpsEq : ops2 = opsRest := congrArg (fun x => x.2.2) hEqTup
                                          subst st1; subst fs'; subst ops2
                                          have ⟨hStxr0, hApp⟩ := findArm64StxrInsnSplit_sound_local cc
                                            insn st st' remOps ops1 opsRest hStxrSplit
                                          have hSimStxr := checkArm64StxrInsn_eff_sound .erased (effErased ∗ ctx) cc
                                            (base + BitVec.ofNat 64 curOff) insn st st' ops1 hStxr0
                                            envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                            (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) opsRest env' termK)
                                          let FrameStep :=
                                            l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                            StackRem ∗ freeSlotsRes rb0.sp freeSlots
                                          refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                            (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                            (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                              ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                                (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                                                st'.retState env' tr' s' ∗
                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                (fun out _ => onExit out) opsRest env' termK) ∗
                                              FrameStep) ?_ ?_
                                          · have hWpApp := wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) ops1 opsRest env termK
                                            rw [hApp, hWpApp]
                                            refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeAt)) ?_
                                            refine Entails.trans
                                              (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                                arm64ModeCtx .erased ∗
                                                arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                                  { fs with spOffset := st.spOffset } st.locMap st.savedMap
                                                  st.retState env tr s ∗
                                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                  (fun out _ => onExit out) ops1 env (fun env' =>
                                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                      (fun out _ => onExit out) opsRest env' termK)) ∗
                                                FrameStep)
                                              (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                                            exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimStxr
                                          · rw [hNextPc]
                                            simp only [sepExists_sepConj_left]
                                            apply sepExists_elim; intro s'
                                            apply sepExists_elim; intro env'
                                            apply sepExists_elim; intro tr'
                                            refine Entails.trans ?_
                                              (by rw [arm64L0Machine_wpAtEff_eq]; exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr' s' hCompat hChk)
                                            dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm
                                  | some r =>
                                      rcases r with ⟨st1, ops1, ops2⟩
                                      simp only [hExtSplit] at hStepChk
                                      injection hStepChk with hEqTup
                                      have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                                      have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
                                      have hOpsEq : ops2 = opsRest := congrArg (fun x => x.2.2) hEqTup
                                      subst st1; subst fs'; subst ops2
                                      have ⟨hExt0, hApp⟩ := findArm64MemExtInsnSplit_sound cc
                                        (some (frameChunksLocalBaseOff hints.frameSize hints.chunks))
                                        insn st st' remOps ops1 opsRest hExtSplit
                                      have hBaseOk : ∀ baseOff,
                                          some (frameChunksLocalBaseOff hints.frameSize hints.chunks) = some baseOff →
                                          fs.ab 0 = fs.entrySp + intToBv64 baseOff ∧ fs.entrySp.toNat % 16 = 0 := by
                                        intro baseOff hEqB
                                        injection hEqB with hEqB'; subst hEqB'
                                        exact ⟨by rw [hCompat.2.2.1, hCompat.1, hAb0], by rw [hCompat.1]; exact hSp0Al⟩
                                      have hSimExt := checkArm64MemExtInsn_sound .erased (effErased ∗ ctx) cc
                                        (some (frameChunksLocalBaseOff hints.frameSize hints.chunks))
                                        (base + BitVec.ofNat 64 curOff) insn st st' ops1 hExt0
                                        envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                        (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) opsRest env' termK)
                                        hBaseOk
                                      let FrameStep :=
                                        l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        StackRem ∗ freeSlotsRes rb0.sp freeSlots
                                      refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                        (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                        (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                          ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                            (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                                            st'.retState env' tr' s' ∗
                                          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) opsRest env' termK) ∗
                                          FrameStep) ?_ ?_
                                      · have hWpApp := wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) ops1 opsRest env termK
                                        rw [hApp, hWpApp]
                                        refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeAt)) ?_
                                        refine Entails.trans
                                          (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                            arm64ModeCtx .erased ∗
                                            arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                              { fs with spOffset := st.spOffset } st.locMap st.savedMap
                                              st.retState env tr s ∗
                                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) ops1 env (fun env' =>
                                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                  (fun out _ => onExit out) opsRest env' termK)) ∗
                                            FrameStep)
                                          (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                                        exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimExt
                                      · rw [hNextPc]
                                        simp only [sepExists_sepConj_left]
                                        apply sepExists_elim; intro s'
                                        apply sepExists_elim; intro env'
                                        apply sepExists_elim; intro tr'
                                        refine Entails.trans ?_
                                          (by rw [arm64L0Machine_wpAtEff_eq]; exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr' s' hCompat hChk)
                                        dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm
                              | some r =>
                                  rcases r with ⟨st1, ops1, ops2⟩
                                  simp only [hSplit] at hStepChk
                                  injection hStepChk with hEqTup
                                  have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                                  have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
                                  have hOpsEq : ops2 = opsRest := congrArg (fun x => x.2.2) hEqTup
                                  subst st1; subst fs'; subst ops2
                                  have ⟨hInsn0, hApp⟩ := findArm64InsnSplit_sound .erased cc 0#64 insn st st' remOps ops1 opsRest hSplit
                                  have hInsnPc : checkArm64Insn .erased cc (base + BitVec.ofNat 64 curOff) insn st ops1 = some st' := by
                                    rw [← checkArm64Insn_pcIrrel .erased cc (base + BitVec.ofNat 64 curOff) insn st ops1 hPcIrr]
                                    exact hInsn0
                                  have hSimInsn := checkArm64Insn_sound .erased (effErased ∗ ctx) cc
                                    (base + BitVec.ofNat 64 curOff) insn st st' ops1 hInsnPc
                                    envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                    (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) opsRest env' termK)
                                  let FrameStep :=
                                    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    StackRem ∗ freeSlotsRes rb0.sp freeSlots
                                  refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                    (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                    (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                      ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                        (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                                        st'.retState env' tr' s' ∗
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) opsRest env' termK) ∗
                                      FrameStep) ?_ ?_
                                  · have hWpApp := wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) ops1 opsRest env termK
                                    rw [← hApp, hWpApp]
                                    refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeAt)) ?_
                                    refine Entails.trans
                                      (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        arm64ModeCtx .erased ∗
                                        arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                          st.retState env tr s ∗
                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) ops1 env (fun env' =>
                                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                              (fun out _ => onExit out) opsRest env' termK)) ∗
                                        FrameStep)
                                      (by dsimp only [FrameStep, StackRem]; sep_perm) ?_
                                    exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSimInsn
                                  · rw [hNextPc]
                                    simp only [sepExists_sepConj_left]
                                    apply sepExists_elim; intro s'
                                    apply sepExists_elim; intro env'
                                    apply sepExists_elim; intro tr'
                                    refine Entails.trans ?_
                                      (by rw [arm64L0Machine_wpAtEff_eq]; exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots opsRest fs env' tr' s' hCompat hChk)
                                    dsimp only [FrameStep, StackRem]; sep_perm
                            · simp at hStepChk
          · have hBoundsF : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = false :=
              decide_eq_false hBounds
            simp only [hBoundsF, Bool.not_false, ↓reduceIte] at hChk; cases hChk

private theorem wpAtEff_bupd_post
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {Q : BitVec 64 → SepProp} :
    WpAtEff onExit pc (fun pc' => |==> Q pc') ⊢ WpAtEff onExit pc Q := by
  refine Entails.trans ?_ (wpAtEff_bind (mid := fun pc' => |==> Q pc') (Q := Q))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ ?_)
  apply sepForall_intro; intro pc'
  refine sepImp_intro (Entails.trans (Entails.of_eq (emp_sepConj _)) ?_)
  exact wpAtEff_of_reachesEff (reachesEffG_bupd_left (A := arm64EffHoareArch) (Entails.refl _)
    (reachesEffG_conseq (A := arm64EffHoareArch) (Entails.refl _)
      (reachesEffG_refl (A := arm64EffHoareArch) (onExit := onExit) (pc := pc') (P := Q pc'))
      (fun pc'' => pure_sepConj_elim_left fun hEq => by subst hEq; exact Entails.refl _)))

private theorem add_intToBv64_toNat_mod16 (sp : BitVec 64) (off : Int)
    (hsp : sp.toNat % 16 = 0) :
    (sp + intToBv64 off).toNat % 16 = (Int.emod off 16).toNat := by
  simp only [intToBv64, BitVec.toNat_add, BitVec.toNat_ofInt]
  change (sp.toNat + (off % (2 ^ 64 : Int)).toNat) % 2 ^ 64 % 16 = (off % (16 : Int)).toNat
  omega

private theorem muslAtomBridge_abiLowerSoundTermTpidrCore
    (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack abStackBound : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : MuslIndCallDesc → Nat)
    (hAbLo : hints.frameSize ≤ abStackBound)
    (hAbHi : abStackBound ≤ hints.frameSize + maxCalleeStack)
    (hAbCap : abStackBound ≤ 2 ^ 64 - 16)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkMuslAtom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCalls, d.stackNeed ≤ hints.maxCalleeStack → indCalleeStack d ≤ maxCalleeStack)
    (hIndTailStackLe : ∀ d ∈ hints.indCalls, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = false →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]))
    (hSvcExiting : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = true →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
          spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))) ⊢
          ExecAt onExit pc0) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (MuslFrameChunksAbLayout hints.frameSize abStackBound hints.chunks) fn := by
  unfold checkMuslAtom at hChk
  rw [hcc] at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAlignAtom, hFrameMod⟩, hFrameBytes⟩, hFrameBound16⟩, hChunksAlloc⟩,
    _hSpillsChk⟩, hNoSlot⟩, hStackAl16⟩, hNodup⟩, hLenEq⟩, hEntryChk⟩, hBlocksChk⟩
  have hFrameBound : hints.frameSize ≤ 2 ^ 64 := by omega
  cases hEntryH : hints.blocks[fn.entry]? with
  | none => rw [hEntryH] at hEntryChk; simp at hEntryChk
  | some eh =>
    rw [hEntryH] at hEntryChk
    cases hEntryB : fn.blocks[fn.entry]? with
    | none => rw [hEntryB] at hEntryChk; simp at hEntryChk
    | some eb =>
      rw [hEntryB] at hEntryChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hEntryChk
      rcases hEntryChk with ⟨⟨⟨⟨⟨⟨⟨hEhNotDead, hEhOff0⟩, hEbParamsLen⟩, hEhLocsEq⟩, hEhSp0⟩,
        hEhSavedEq⟩, hEhRetEq⟩, hEhFsPerm⟩
      have hEhLocs : eh.entryLocs = @LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs :=
        arm64LocMapEq_sound' hEhLocsEq
      have hEhSaved : eh.saved = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
        arm64SavedMapEq_sound' hEhSavedEq
      have hEhRet : eh.retState = .inReg := by
        cases h : eh.retState <;> simp [h, SavedLocState.beq] at hEhRetEq; rfl
      intro tp rb cap post tailPost hSpAl hCap
      by_cases hSpGe : abStackBound ≤ rb.sp.toNat
      · let ab : AllocaId → BitVec 64 := frameChunksAb rb.sp hints.frameSize hints.chunks
        refine ⟨ab, ⟨rb.sp, hSpAl, Nat.le_trans hAbLo hSpGe, hSpGe, rfl⟩, ?_⟩
        rw [reaches_iff_reachesEff_erased]
        apply reachesEff_of_wpAtEff
        have hFrameLeCap : hints.frameSize ≤ cap := by omega
        let PadRes := frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks
        let StackRem := StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗ PadRes
        let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
        refine Entails.trans
          (Q := StackBelow rb.sp cap ∗
            (effErased ∗ ctx ∗ regsOwn rb ∗ tpidrOwn .discarded tp ∗
             (allocaRes fn.allocas ab -∗
               wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                 (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                 (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                 (fun out _ => onExit out) (readCallConvArgs cc rb))))
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hFrameLeCap)) ?_
        refine Entails.trans
          (Q := ⌜hints.frameSize ≤ rb.sp.toNat⌝ ∗
            (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
             ptsToUninit (rb.sp - BitVec.ofNat 64 hints.frameSize) hints.frameSize ∗
             effErased ∗ ctx ∗ regsOwn rb ∗ tpidrOwn .discarded tp ∗
             (allocaRes fn.allocas ab -∗
               wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                 (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                 (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                 (fun out _ => onExit out) (readCallConvArgs cc rb))))
          (by sep_perm) (pure_sepConj_elim_left fun hFrameLeSp => ?_)
        have hCarve := carve_frameChunks_eq (entrySp := rb.sp) hFrameBytes hFrameBound hChunksAlloc hFrameLeSp
        rw [hCarve]
        have hStackBack :
            (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
            StackBelow rb.sp cap := by
          have hRearr : (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
              (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots)) := by
            dsimp only [StackRem]; exact Entails.antisymm (by sep_perm) (by sep_perm)
          rw [hRearr, ← hCarve]
          have hCapEq : cap - hints.frameSize + hints.frameSize = cap := by omega
          simpa [hCapEq] using stackBelow_free_uninit (rem := cap - hints.frameSize) hFrameLeSp
        let retTarget : BitVec 64 → SepProp := fun pc' =>
          (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp
        let innerTarget : BitVec 64 → SepProp := fun pc' => |==> retTarget pc'
        let Φ : BlockId → List Val → SepProp := fun b vs =>
          ∀ₛ (bh : Arm64AtomBlockHint), ∀ₛ (fs : FrameState Arm64Loc),
          ∀ₛ (s : _root_.Arm64.State), ∀ₛ (tr : List (AsmCore.Effect RegWidth)),
            ⌜hints.blocks[b]? = some bh ∧ FsCompat rb ab fs⌝ -∗
            l1Ctx arm64L0Machine .erased (effErased ∗ ctx) -∗
            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
              bh.entryLocs bh.saved bh.retState vs.reverse tr s -∗
            StackRem -∗
            freeSlotsRes rb.sp bh.freeSlots -∗
            WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) innerTarget
        have hIndStep : ∀ (b : BlockId) (vs : List Val),
            wpBlockStep arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) Φ b vs ⊢ Φ b vs := by
          intro b vs
          dsimp only [Φ]
          apply sepForall_intro; intro bh
          apply sepForall_intro; intro fs
          apply sepForall_intro; intro s
          apply sepForall_intro; intro tr
          refine sepImp_intro (pure_sepConj_elim_right fun ⟨hBh, hCompat⟩ => ?_)
          refine sepImp_intro ?_; refine sepImp_intro ?_; refine sepImp_intro ?_; refine sepImp_intro ?_
          simp only [wpBlockStep, v4_sepConj, v4_pure]
          cases hBlk : fn.blocks[b]? with
          | none =>
              simp only []
              refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
          | some blk =>
              simp only [arm64V4Arch_emitLeak_erased, emp_sepConj]
              have hBlkOk := checkMuslAtomBlocksAux_getElem? atom ccTable cc hints
                (mcfgOfBase 0#64 fn.entry hints.blocks) initFreeSlots hints.blocks fn.blocks
                hBlocksChk b bh blk hBh hBlk
              unfold checkMuslAtomBlock at hBlkOk
              cases hDead : bh.dead with
              | true =>
                  rw [hDead] at hBlkOk
                  simp only [↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hBlkOk
                  rcases hBlkOk with ⟨hOpsNil, hTermUnr⟩
                  cases hT : blk.term <;> simp [hT] at hTermUnr
                  rw [hOpsNil]
                  simp only [wpOps, wpTerm, v4_pure]
                  exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
              | false =>
                  rw [hDead] at hBlkOk
                  simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
                  have hBlockSim := checkMuslAtomBlockInsns_sound (atom := atom) (pl := pl)
                    (ctx := ctx) (ccTable := ccTable) (cc := cc) (hints := hints) (fn := fn)
                    (onExit := onExit) (envCtx := envCtx) (tp := tp) (rb0 := rb) (cap := cap)
                    (ab := ab) (blkId := b) (term := blk.term)
                    (post := fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                    (tailPost := fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                    (jump := Φ) (cont := innerTarget)
                    hAlignAtom hFrameMod hSpAl rfl hCap hStackLe hTailStackLe
                    hIndStackLe hIndTailStackLe hPres hCode hVen hDataRefs hGotRefs
                    hCalls hIndCalls hSvcCalls hSvcExiting
                    (fun hNoAlloc => by
                      have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
                      have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
                      calc ((StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                              frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                              freeSlotsRes rb.sp initFreeSlots)
                          = (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) := by
                              rw [hAlEmp]; dsimp only [StackRem, PadRes]
                              exact Entails.antisymm (by sep_perm) (by sep_perm)
                        _ = StackBelow rb.sp cap := hStackBack)
                    (fun pc' rb2 hNoAlloc hPc' hCs => by
                      have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
                      have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
                      dsimp only [innerTarget, retTarget]
                      refine Entails.trans
                        (Q := (|==> (allocaRes fn.allocas ab ∗ tailPost (readCallConvRets cc rb2))) ∗
                          ((regsOwn rb2 ∗ StackBelow rb.sp cap) ∗ tpidrOwn .discarded tp))
                        (by sep_perm)
                        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                      rw [hAlEmp]
                      refine Entails.trans
                        (Q := (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tailPost (readCallConvRets cc rb2)) ∗
                          tpidrOwn .discarded tp)
                        (by sep_perm) (sepConj_mono_left _ ?_)
                      refine pure_sepConj_intro_left hPc' ?_
                      refine Entails.trans ?_ (sepExists_intro _ rb2)
                      refine pure_sepConj_intro_left hCs ?_
                      exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _)))
                    (fun tgt tgtArgs tgtBh fs' tr' s' _hMem hTgtBh hCompat' => by
                      have hElim : Φ tgt tgtArgs ⊢
                          (⌜hints.blocks[tgt]? = some tgtBh ∧ FsCompat rb ab fs'⌝ -∗
                            l1Ctx arm64L0Machine .erased (effErased ∗ ctx) -∗
                            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                              (fs'.withSpOffset tgtBh.spOff) tgtBh.entryLocs tgtBh.saved
                              tgtBh.retState tgtArgs.reverse tr' s' -∗
                            StackRem -∗
                            freeSlotsRes rb.sp tgtBh.freeSlots -∗
                            WpAtEff (fun out _ => onExit out)
                              (pl.atomAddr atom.id + BitVec.ofNat 64 tgtBh.off) innerTarget) :=
                        Entails.trans (sepForall_elim _ tgtBh)
                          (Entails.trans (sepForall_elim _ fs')
                            (Entails.trans (sepForall_elim _ s') (sepForall_elim _ tr')))
                      refine Entails.trans
                        (Q := ((((Φ tgt tgtArgs ∗ l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) ∗
                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc
                            (fs'.withSpOffset tgtBh.spOff) tgtBh.entryLocs tgtBh.saved
                            tgtBh.retState tgtArgs.reverse tr' s') ∗
                          StackRem) ∗
                          freeSlotsRes rb.sp tgtBh.freeSlots))
                        (by dsimp only [StackRem]; sep_perm) ?_
                      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
                        (sepConj_mono_left _ (Entails.trans hElim (sepImp_elim_pure ⟨hTgtBh, hCompat'⟩)))))) ?_
                      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _)))) ?_
                      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _))) ?_
                      refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
                      exact sepImp_mp _ _)
                    (fun fs' pc' hCompat' => by
                      have hArm : ∀ (P : List Val → SepProp)
                          (hInj : ∀ vs, P vs ⊢ (post vs ∨ₛ tailPost vs)),
                          (L1RetRel arm64L0Machine .erased { tlsBase := tp } cc fs'
                            (fun rets => |==> (allocaRes fn.allocas ab ∗ P rets)) pc' ∗
                           StackRem ∗ freeSlotsRes rb.sp initFreeSlots) ⊢ innerTarget pc' := by
                        intro P hInj
                        simp only [L1RetRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                          v4_tlsBase, v4_sepConj, v4_pure, v4_emp,
                          v4_sepExistsT, hNoSlot, Bool.false_eq_true, ↓reduceIte]
                        simp only [sepExists_sepConj_left]
                        apply sepExists_elim; intro sRet
                        apply sepExists_elim; intro retVals
                        apply sepExists_elim; intro trRet
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun hEx => ?_
                        rcases hEx with ⟨hPcRet, hRetsRet, hPresRet, hSpRet, hTlsRet⟩
                        let rb' := MachineRegs.ofState sRet
                        have hCs : CalleeSavedPreserved rb rb' := by
                          refine calleeSavedPreserved_of_fsCompat hCompat' hPres ?_ ?_
                          · intro l hl hneSp
                            exact (Arm64Loc.readMachineRegs_ofState sRet l).trans (hPresRet l hl hneSp)
                          · exact hSpRet
                        have hRetsEq : retVals = readCallConvRets cc rb' := by
                          rw [← hRetsRet, readCallConvRets]
                          apply List.map_congr_left; intro l _
                          exact (Arm64Loc.readMachineRegs_ofState sRet l).symm
                        have hStateRet : arm64StateOwn sRet = (regsOwn rb' ∗ tpidrOwn .discarded tp) := by
                          simp [arm64StateOwn, rb', hTlsRet]
                        rw [hStateRet, hRetsEq]
                        dsimp only [innerTarget, retTarget]
                        refine Entails.trans
                          (Q := (|==> (allocaRes fn.allocas ab ∗ P (readCallConvRets cc rb'))) ∗
                            ((regsOwn rb' ∗ StackRem ∗ freeSlotsRes rb.sp initFreeSlots) ∗
                              tpidrOwn .discarded tp))
                          (by change (((regsOwn rb' ∗ tpidrOwn .discarded tp) ∗
                                emp ∗ emp ∗ |==> (allocaRes fn.allocas ab ∗ P (readCallConvRets cc rb'))) ∗
                                StackRem ∗ freeSlotsRes rb.sp initFreeSlots) ⊢ _; sep_perm)
                          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                        refine Entails.trans
                          (Q := (regsOwn rb' ∗ (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗
                            allocaRes fn.allocas ab) ∗ P (readCallConvRets cc rb')) ∗
                            tpidrOwn .discarded tp)
                          (by sep_perm) (sepConj_mono_left _ ?_)
                        rw [hStackBack]
                        refine pure_sepConj_intro_left (hPcRet.trans hCompat'.2.1) ?_
                        refine Entails.trans ?_ (sepExists_intro _ rb')
                        refine pure_sepConj_intro_left hCs ?_
                        exact sepConj_mono_right _ (sepConj_mono_right _
                          (hInj (readCallConvRets cc rb')))
                      simp only [L1ExitRel, L1TailRel, v4_sepOr]
                      refine Entails.trans (Entails.of_eq (sepOr_sepConj_left _ _ _)) ?_
                      exact sepOr_elim
                        (hArm post (fun _ => sepOr_intro_left _ _))
                        (hArm tailPost (fun _ => sepOr_intro_right _ _)))
                    bh.insnsLen bh.off
                    { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                      retState := bh.retState, spills := hints.spills }
                    bh.freeSlots blk.ops fs vs.reverse tr s hCompat hBlkOk
                  have hAbFs : fs.ab = ab := hCompat.2.2.1
                  rw [hAbFs] at hBlockSim
                  refine Entails.trans (by dsimp only [StackRem]; sep_perm) hBlockSim
        have hWpInd := wpBlockTerm_ind arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) Φ hIndStep fn.entry (readCallConvArgs cc rb)
        let s0 : _root_.Arm64.State := arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
        let fs0 : FrameState Arm64Loc :=
          { entrySp := rb.sp, spOffset := 0, ab := ab, retAddr := rb.x30,
            savedPreserved := Arm64Loc.readMachineRegs rb }
        have hRb0Eq : MachineRegs.ofState s0 = rb := arm64ApplyRegs_ofState _ _
        have hS0Read : ∀ l : Arm64Loc, Arm64Loc.readLoc s0 l = Arm64Loc.readMachineRegs rb l := by
          intro l; rw [← Arm64Loc.readMachineRegs_ofState s0, hRb0Eq]
        have hS0Sp : s0.sp = rb.sp := by
          have := congrArg MachineRegs.sp hRb0Eq; simpa [MachineRegs.ofState] using this
        have hS0Tls : s0.tpidrEl0 = tp := by simp [s0, arm64ApplyRegs_tpidr]
        have hEntryMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            eh.entryLocs (readCallConvArgs cc rb).reverse s0 := by
          rw [hEhLocs]
          have hNodup' : cc.argLocs.Nodup := arm64LocsNodup_sound cc.argLocs hNodup
          have hMapEq : cc.argLocs.map (Arm64Loc.readLoc s0) = readCallConvArgs cc rb := by
            apply List.map_congr_left; intro l _; exact hS0Read l
          exact @LocMap.envMatches_ofParams _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            cc.argLocs (readCallConvArgs cc rb) s0 hNodup' hMapEq
        have hEntrySaved : (emp : SepProp) ⊢ PreservedMap.interp arm64L0Machine fs0 eh.saved s0 := by
          rw [hEhSaved]
          exact PreservedMap.of_preservedMatch arm64L0Machine cc fs0 s0 (fun l _ _ => hS0Read l)
        have hEntryRet : (emp : SepProp) ⊢ retAddrRes arm64L0Machine cc fs0 eh.retState s0 := by
          rw [hEhRet]
          simp only [retAddrRes, l0_readLoc, l0_lrLoc, v4_pure, hNoSlot,
            Bool.false_eq_true, ↓reduceIte]
          have hX30 : Arm64Loc.readLoc s0 .x30 = .int .w64 rb.x30 := by
            rw [hS0Read]; rfl
          exact pure_intro hX30
        have hEntryStepRel : (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
              eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 := by
          have hFs0Eq : fs0.withSpOffset eh.spOff = fs0 := by
            simp [FrameState.withSpOffset, hEhSp0, fs0]
          rw [hFs0Eq]
          simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
            v4_tlsBase, v4_sepConj, v4_pure]
          refine pure_sepConj_intro_left ⟨hEntryMatch, ?_, hS0Tls⟩ ?_
          · simp only [FrameState.currentSp, fs0, intToBv64]; rw [hS0Sp]; bv_omega
          · have hState0 : arm64StateOwn s0 = (regsOwn rb ∗ tpidrOwn .discarded tp) := by
              simp [arm64StateOwn, hRb0Eq, hS0Tls]
            rw [hState0]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
              (sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
                (sepConj_mono (Entails.of_eq rfl) (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
                  (sepConj_mono hEntrySaved hEntryRet)))))
        have hL1Ctx : (effErased ∗ ctx) ⊢ l1Ctx arm64L0Machine .erased (effErased ∗ ctx) := by
          simp only [l1Ctx, arm64L0Machine_ditCtx_erased, v4_sepConj, v4_pers]
          exact Entails.trans (SepPersistent.persistent (P := effErased ∗ ctx))
            (Entails.of_eq (sepConj_emp _).symm)
        have hEhFsEq : freeSlotsRes rb.sp initFreeSlots = freeSlotsRes rb.sp eh.freeSlots :=
          (permSlots_sound rb.sp hEhFsPerm).symm
        have hAddr0 : pl.atomAddr atom.id + BitVec.ofNat 64 eh.off = pl.atomAddr atom.id := by
          rw [hEhOff0]; simp
        refine Entails.trans ?_ wpAtEff_bupd_post
        refine Entails.trans
          (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
            L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
              eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 ∗
            StackRem ∗
            freeSlotsRes rb.sp eh.freeSlots ∗
            Φ fn.entry (readCallConvArgs cc rb))
          ?_ ?_
        · refine Entails.trans
            (Q := (effErased ∗ ctx) ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
              StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗
              ((allocaRes fn.allocas ab -∗
                wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb)) ∗
               allocaRes fn.allocas ab))
            (by dsimp only [StackRem, PadRes, initFreeSlots, ab]; sep_perm) ?_
          refine sepConj_mono hL1Ctx (sepConj_mono hEntryStepRel
            (sepConj_mono Entails.rfl (sepConj_mono (Entails.of_eq hEhFsEq) ?_)))
          exact Entails.trans (sepImp_mp _ _) hWpInd
        · rw [← hAddr0]
          have hElim : Φ fn.entry (readCallConvArgs cc rb) ⊢
              (⌜hints.blocks[fn.entry]? = some eh ∧ FsCompat rb ab fs0⌝ -∗
                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) -∗
                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
                  eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 -∗
                StackRem -∗
                freeSlotsRes rb.sp eh.freeSlots -∗
                WpAtEff (fun out _ => onExit out)
                  (pl.atomAddr atom.id + BitVec.ofNat 64 eh.off) innerTarget) :=
            Entails.trans (sepForall_elim _ eh)
              (Entails.trans (sepForall_elim _ fs0)
                (Entails.trans (sepForall_elim _ s0) (sepForall_elim _ [])))
          refine Entails.trans
            (Q := ((((Φ fn.entry (readCallConvArgs cc rb) ∗
              l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) ∗
              L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
                eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0) ∗
              StackRem) ∗
              freeSlotsRes rb.sp eh.freeSlots))
            (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
            (sepConj_mono_left _ (Entails.trans hElim (sepImp_elim_pure ⟨hEntryH, fsCompat_entry rb ab⟩)))))) ?_
          refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _)))) ?_
          refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _))) ?_
          refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
          exact sepImp_mp _ _
      · -- Vacuous case: `¬ abStackBound ≤ rb.sp.toNat`, contradicts `StackBelow rb.sp cap` + `hCap`
        let spDummy : BitVec 64 := 0xfffffffffffffff0#64
        let ab : AllocaId → BitVec 64 := frameChunksAb spDummy hints.frameSize hints.chunks
        have hDummyAl : spDummy.toNat % 16 = 0 := by decide
        have hDummyToNat : spDummy.toNat = 2 ^ 64 - 16 := by decide
        refine ⟨ab, ⟨spDummy, hDummyAl, by omega, by omega, rfl⟩, ?_⟩
        rw [reaches_iff_reachesEff_erased]
        apply reachesEff_of_wpAtEff
        refine Entails.trans (Q := StackBelow rb.sp cap ∗ _) (by sep_perm) ?_
        unfold StackBelow
        rw [sepConj_assoc]
        exact pure_sepConj_elim_left fun hCapLeSp => False.elim (hSpGe (by omega))

/-! ## 5. Exported Whole-Atom Soundness Theorems -/

public section

/-- Whole-atom placement-generic Cert 1 soundness theorem exposing
    `MuslFrameChunksAbLayout hints.frameSize (hints.frameSize + maxCalleeStack) hints.chunks`
    (with both `frameSize ≤ sp0.toNat` and `frameSize + maxCalleeStack ≤ sp0.toNat`). -/
theorem muslAtomBridge_abiLowerSoundTermTpidrWith
    (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkMuslAtom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hStackBound : hints.frameSize + maxCalleeStack ≤ 2 ^ 64 - 16 := by omega)
    (indCalleeStack : MuslIndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = false →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]) := by intro _ _ h; cases h)
    (hSvcExiting : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = true →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
          spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))) ⊢
          ExecAt onExit pc0 := by intro _ _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (MuslFrameChunksAbLayout hints.frameSize (hints.frameSize + maxCalleeStack) hints.chunks) fn :=
  muslAtomBridge_abiLowerSoundTermTpidrCore onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack (hints.frameSize + maxCalleeStack) calleeStack indCalleeStack
    (Nat.le_add_right _ _) (Nat.le_refl _) hStackBound
    hcc hPres hCode hVen hChk
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hCalls hDataRefs hGotRefs hIndCalls hSvcCalls hSvcExiting

/-- Unbounded-`maxCalleeStack` variant of `muslAtomBridge_abiLowerSoundTermTpidrWith` requiring
    no `hStackBound` hypothesis on symbolic `maxCalleeStack`, exposing
    `MuslFrameChunksAbLayout hints.frameSize hints.frameSize hints.chunks`. -/
theorem muslAtomBridge_abiLowerSoundTermTpidrWithFrame
    (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkMuslAtom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (indCalleeStack : MuslIndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = false →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]) := by intro _ _ h; cases h)
    (hSvcExiting : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = true →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
          spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))) ⊢
          ExecAt onExit pc0 := by intro _ _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (MuslFrameChunksAbLayout hints.frameSize hints.frameSize hints.chunks) fn := by
  have hFrameCap : hints.frameSize ≤ 2 ^ 64 - 16 := by
    unfold checkMuslAtom at hChk
    rw [hcc] at hChk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
    exact hChk.1.1.1.1.1.1.1.1.2
  exact muslAtomBridge_abiLowerSoundTermTpidrCore onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack hints.frameSize calleeStack indCalleeStack
    (Nat.le_refl _) (Nat.le_add_right _ _) hFrameCap
    hcc hPres hCode hVen hChk
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hCalls hDataRefs hGotRefs hIndCalls hSvcCalls hSvcExiting

/-- Whole-atom Cert 1 soundness theorem exposing exact modulo-16 alignment of every local alloca. -/
theorem muslAtomBridge_abiLowerSoundTermTpidrMod16
    (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkMuslAtom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = false →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]) := by intro _ _ h; cases h)
    (hSvcExiting : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = true →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
          spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))) ⊢
          ExecAt onExit pc0 := by intro _ _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrMod16 onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv
      (fun s => (Int.emod (frameChunkAllocaOff hints.frameSize hints.chunks s) 16).toNat) fn := by
  have hFrameCap : hints.frameSize ≤ 2 ^ 64 - 16 := by
    unfold checkMuslAtom at hChk
    rw [hcc] at hChk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
    exact hChk.1.1.1.1.1.1.1.1.2
  have hCore := muslAtomBridge_abiLowerSoundTermTpidrCore onExit atom pl ctx ccTable cc hints fn
    envCtx hints.maxCalleeStack hints.frameSize (fun d => d.stackNeed) (fun d => d.stackNeed)
    (Nat.le_refl _) (Nat.le_add_right _ _) hFrameCap
    hcc hPres hCode hVen hChk
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    hCalls hDataRefs hGotRefs hIndCalls hSvcCalls hSvcExiting
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, ⟨sp0, hSp0Al, _, _, rfl⟩, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  exact ⟨_, fun s => add_intToBv64_toNat_mod16 sp0 _ hSp0Al, hReach⟩

/-- Whole-atom Cert 1 soundness theorem producing `Arm64AbiLowerSoundTermTpidr`. -/
theorem muslAtomBridge_abiLowerSoundTermTpidr
    (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkMuslAtom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = false →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]) := by intro _ _ h; cases h)
    (hSvcExiting : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = true →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
          spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))) ⊢
          ExecAt onExit pc0 := by intro _ _ h; cases h) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn :=
  (muslAtomBridge_abiLowerSoundTermTpidrMod16 onExit atom pl ctx ccTable cc hints fn envCtx
    hcc hPres hCode hVen hChk hCalls hDataRefs hGotRefs hIndCalls hSvcCalls hSvcExiting).to_tpidr

/-- Convenience `tpidr`-eliminating wrapper calling `abiCallOk_of_abiLowerSoundTermTpidrWith`
    (`reaches_elim_tpidr_discarded`) over `MuslFrameChunksAbLayout` to produce a `tpidr`-free
    `AbiCallOk` directly. -/
theorem muslAtomBridge_abiLowerSoundNoTpidrWith
    (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkMuslAtom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (calleeSpec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId calleeSpec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig calleeSpec)))
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      MuslFrameChunksAbLayout hints.frameSize (hints.frameSize + maxCalleeStack) hints.chunks ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args)
    (hStackBound : hints.frameSize + maxCalleeStack ≤ 2 ^ 64 - 16 := by omega)
    (indCalleeStack : MuslIndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (calleeSpec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId calleeSpec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig calleeSpec) := by intro _ _ _ _ _ h; cases h)
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (svcSpec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = false →
      envCtx.calls desc.sym desc.ccId svcSpec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            svcSpec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              svcSpec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]) := by intro _ _ h; cases h)
    (hSvcExiting : ∀ (desc : MuslSvcCallDesc) (svcSpec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = true →
      envCtx.calls desc.sym desc.ccId svcSpec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
          svcSpec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))) ⊢
          ExecAt onExit pc0 := by intro _ _ h; cases h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (V4CallSpec.toAbiSpec cc (hints.frameSize + maxCalleeStack) spec) .sysv :=
  abiCallOk_of_abiLowerSoundTermTpidrWith
    (muslAtomBridge_abiLowerSoundTermTpidrWith onExit atom pl ctx ccTable cc hints fn envCtx
      maxCalleeStack calleeStack hcc hPres hCode hVen hChk hStackLe hCalls
      hStackBound indCalleeStack hIndStackLe hDataRefs hGotRefs hIndCalls hSvcCalls hSvcExiting)
    hWp

/-- Unbounded-`maxCalleeStack` variant of `muslAtomBridge_abiLowerSoundNoTpidrWith`. -/
theorem muslAtomBridge_abiLowerSoundNoTpidrWithFrame
    (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkMuslAtom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (calleeSpec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId calleeSpec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig calleeSpec)))
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      MuslFrameChunksAbLayout hints.frameSize hints.frameSize hints.chunks ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args)
    (indCalleeStack : MuslIndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : MuslIndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (calleeSpec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId calleeSpec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig calleeSpec) := by intro _ _ _ _ _ h; cases h)
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (svcSpec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = false →
      envCtx.calls desc.sym desc.ccId svcSpec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            svcSpec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              svcSpec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]) := by intro _ _ h; cases h)
    (hSvcExiting : ∀ (desc : MuslSvcCallDesc) (svcSpec : V4CallSpec SepProp),
      desc ∈ hints.svcCalls →
      desc.exiting = true →
      envCtx.calls desc.sym desc.ccId svcSpec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
          svcSpec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))) ⊢
          ExecAt onExit pc0 := by intro _ _ h; cases h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (V4CallSpec.toAbiSpec cc (hints.frameSize + maxCalleeStack) spec) .sysv :=
  abiCallOk_of_abiLowerSoundTermTpidrWith
    (muslAtomBridge_abiLowerSoundTermTpidrWithFrame onExit atom pl ctx ccTable cc hints fn envCtx
      maxCalleeStack calleeStack hcc hPres hCode hVen hChk hStackLe hCalls
      indCalleeStack hIndStackLe hDataRefs hGotRefs hIndCalls hSvcCalls hSvcExiting)
    hWp

end -- public section

end VerifiedLibraries.MuslRust.V4
