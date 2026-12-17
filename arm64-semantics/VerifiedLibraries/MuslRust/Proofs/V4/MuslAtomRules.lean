/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64RulesMem
public import ProofLib.Core.Lo12Reloc
public import ProofLib.Core.ObjUnit
public import ProofLib.Effects.Hoare
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.BV.Decode
import ProofLib.BV.EvalPure
import ProofLib.BV.MemEval
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.WP.Refinement
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# MuslRust V4 `CodeAtom` Extension Rules (`MuslAtomRules`)

Zero-TCB placement-generic step checkers and soundness proofs layered strictly on top of
`ProofLib.Arm64.V4.*` and `ProofLib.Core.{ObjUnit,Lo12Reloc}` covering the AArch64 features
required by `VerifiedLibraries/MuslRust` beyond `Arm64AtomBridge`:
1. `MRS Xt, DCZID_EL0` (`0x5807#15` → `[.pure (.const .w64 4#64) []]`),
2. `DC ZVA, Xt` (64-byte aligned zeroing → 4×16B `.store .w128` of `0#128`),
3. 32-bit `STXR`/`STLXR` (`.stxr .W32` → `Op.storeExcl .w32`),
4. Standalone `.adrpHi21`, `.addLo12`, and `.ldst{8,16,32,64}Lo12` relocations,
5. Adjacent (`relaxableGotPairAt`) and interleaved (`.adrGotPage` + `.ld64GotLo12Nc`) GOT accesses
   via persistent `GotSlotFrozen pl target`,
6. Polymorphic-`onExit` `SVC #0` syscalls (both returning and exiting) via `MuslSvcCallDesc`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open AsmCore (leBytes32)
open AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open Arm64 (Instr Reg RegWidth MemWidth AddrMode word32OfBytesLE)

public section

/-! ## 1. MuslRust Bridge Hint Descriptors -/

/-- Metadata describing one GOT-indirect symbol reference (`sym` = `pl.targetBase target`,
    `gotPageSym` = `pageOf (pl.gotSlot target)`). Used by both adjacent `relaxableGotPairAt`
    and interleaved `.adrGotPage` + `.ld64GotLo12Nc` accesses. -/
structure MuslGotRefDesc where
  sym : SymId
  gotPageSym : SymId
  target : TargetRef
  deriving DecidableEq, Repr

/-- Metadata describing one indirect call (`BLR` → `Op.callInd`) or indirect tail call
    (`BR` → `Term.tailCallInd`) site at byte offset `off`. -/
structure MuslIndCallDesc where
  off : Nat
  ccId : CallConvId
  stackNeed : Nat
  flavor : AbiFlavor := .sysv
  deriving DecidableEq, Repr

/-- Metadata describing one `SVC #0` syscall site at byte offset `off`, modeled as an
    `Op.call sym ccId argVars` over the live subset `argLocs` of syscall registers
    (`x8, x0..x5`) for arbitrary polymorphic `onExit : ProcessOutcome → Prop`. -/
structure MuslSvcCallDesc where
  off : Nat
  sym : SymId
  ccId : CallConvId
  argLocs : List Arm64Loc
  exiting : Bool := false
  deriving DecidableEq, Repr

/-- Whole-atom Cert 1 verification hints for `checkMuslAtom`. -/
structure MuslAtomHints where
  frameSize : Nat
  maxCalleeStack : Nat
  chunks : List FrameChunk
  spills : List SpillSlotDesc := []
  callees : List Arm64AtomCalleeDesc := []
  blocks : List Arm64AtomBlockHint
  dataRefs : List Arm64DataRefDesc := []
  gotRefs : List MuslGotRefDesc := []
  indCalls : List MuslIndCallDesc := []
  svcCalls : List MuslSvcCallDesc := []
  deriving DecidableEq, Repr

/-- Project `MuslAtomHints` to `Arm64AtomHints` for reusing `Arm64AtomBridge` checkers. -/
@[expose] def MuslAtomHints.toArm64Hints (h : MuslAtomHints) : Arm64AtomHints where
  frameSize := h.frameSize
  maxCalleeStack := h.maxCalleeStack
  chunks := h.chunks
  spills := h.spills
  callees := h.callees
  blocks := h.blocks
  dataRefs := h.dataRefs

/-! ## 2. Prefix Matcher & Shared Op-List Helpers -/

/-- Match an exact prefix `pref` of `remOps`, returning the remaining ops on success. -/
@[expose] def matchExactOpsPrefix (pref remOps : List Op) : Option (List Op) :=
  if arm64OpsEq (remOps.take pref.length) pref then
    some (remOps.drop pref.length)
  else none

/-- Expected ops for `DC ZVA, Xt` given `rt` lookup `(bOps, rtVar)`. -/
@[expose] def muslDcZvaOps (bOps : List Op) (rtVar : VarId) : List Op :=
  bOps ++
    [ .pure (.const .w64 (~~~63#64)) [],
      .pure (.bin .and .w64) [rtVar + 1, 0],
      .pure (.const128 0#128) [],
      .store .w128 1 0,
      .pure (.const .w64 16#64) [],
      .pure (.bin .add .w64) [2, 0],
      .store .w128 0 2,
      .pure (.const .w64 32#64) [],
      .pure (.bin .add .w64) [4, 0],
      .store .w128 0 4,
      .pure (.const .w64 48#64) [],
      .pure (.bin .add .w64) [6, 0],
      .store .w128 0 6 ]

/-- Expected ops for 32-bit `STXR`/`STLXR` (`.stxr .W32 rel rs rn rt`). -/
@[expose] def muslStxr32Ops (bOps spOps alOps vOps : List Op) (ord : AtomOrd)
    (eaVar vVar : VarId) : List Op :=
  bOps ++ spOps ++ alOps ++ vOps ++
    [ .pure (.trunc .w64 .w32) [vVar],
      .storeExcl .w32 ord (eaVar + 1) 0,
      .pure (.const .w64 0#64) [],
      .pure (.const .w64 1#64) [],
      .pure (.select (.int .w64)) [2, 1, 0] ]

/-- Memory ordering for a fused 32-bit LL/SC loop given `ldxr` acquire and `stxr` release flags. -/
@[expose] def muslLlscOr32Ord (acq rel : Bool) : AtomOrd :=
  match acq, rel with
  | true, true => .acqRel
  | true, false => .acquire
  | false, true => .release
  | false, false => .relaxed

/-- Expected ops for a fused 4-instruction 32-bit LL/SC atomic-OR retry loop (`ldaxr`/`orr`/`stlxr`/`cbnz`):
    4-byte alignment assert on `rnVar` (4 pushes), 32-bit truncation of `rmVar` (1 push), and
    `Op.rmwAtm .or .w32 ord` (1 push, total 6 pushes). -/
@[expose] def muslLlscOr32Ops (rnVar rmVar : VarId) (ord : AtomOrd) : List Op :=
  natAlignAssertOps rnVar .W32 ++
    [ .pure (.trunc .w64 .w32) [rmVar + 4],
      .rmwAtm .or .w32 ord (rnVar + 5) 0 ]

/-- Match a 4-instruction 32-bit LL/SC atomic-OR retry loop at non-relocated byte offset `off`:
    `off+0`: `ldxr`/`ldaxr w_rd, [x_rn]`
    `off+4`: `orr w_rd, w_rm, w_rd` or `orr w_rd, w_rd, w_rm`
    `off+8`: `stxr`/`stlxr w_rs, w_rd, [x_rn]`
    `off+12`: `cbnz w_rs, -12`
    with GPRs `rn, rm, rd, rs` and `rd, rs` disjoint from `{rn, rm}` and each other.
    Returns `some (acq, rel, rn, rm, rd, rs)`. -/
@[expose] def matchMuslLlscOr32LoopAt (atom : CodeAtom) (off : Nat) :
    Option (Bool × Bool × Reg × Reg × Reg × Reg) :=
  if decide (off % 4 = 0 ∧ off + 16 ≤ atom.bytes.length) &&
     (relocSiteAt atom.relocs off).isNone &&
     (relocSiteAt atom.relocs (off + 4)).isNone &&
     (relocSiteAt atom.relocs (off + 8)).isNone &&
     (relocSiteAt atom.relocs (off + 12)).isNone then
    match _root_.Arm64.decode (word32OfBytesLE atom.bytes off),
          _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 4)),
          _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 8)),
          _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 12)) with
    | some (.ldxr .W32 acq rn rd),
      some (.logicalShift .W32 .ORR rd1 op1 op2 .LSL 0),
      some (.stxr .W32 rel rs rn2 rd2),
      some (.cbz .W32 true rs2 offCbz) =>
        if (rd1 == rd) && (rn2 == rn) && (rd2 == rd) && (rs2 == rs) &&
           (offCbz == BitVec.ofInt 64 (-12)) then
          let rm? : Option Reg :=
            if op2 == rd then some op1
            else if op1 == rd then some op2
            else none
          match rm? with
          | none => none
          | some rm =>
              match arm64GprLoc? rn, arm64GprLoc? rm, arm64GprLoc? rd, arm64GprLoc? rs with
              | some _, some _, some _, some _ =>
                  if (rd != rn) && (rs != rn) && (rd != rm) && (rs != rm) && (rs != rd) then
                    some (acq, rel, rn, rm, rd, rs)
                  else none
              | _, _, _, _ => none
        else none
    | _, _, _, _ => none
  else none

/-- Extract `(isLoad, sz, rt, rn)` for unsigned GPR `:lo12:` load/store template words
    (`ldrb`/`strb`, `ldrh`/`strh`, `ldr w`/`str w`, `ldr x`/`str x`) with `rn` a GPR. -/
@[expose] def muslLo12MemOp? (scale : Nat) (w0 : BitVec 32) :
    Option (Bool × MemWidth × Reg × Reg) :=
  match decodeLo12MemWord? scale w0 0#64 with
  | some (.ldr rw sz false rt (.Offset rn _)) =>
      if rw == (match sz with | .X64 => .W64 | _ => .W32) then
        match rn with
        | .gpr _ => some (true, sz, rt, rn)
        | _ => none
      else none
  | some (.str sz rt (.Offset rn _)) =>
      match rn with
      | .gpr _ => some (false, sz, rt, rn)
      | _ => none
  | _ => none

/-- Expected pure ops computing `rn + (symAddr sym symAddend &&& 0xfff#64)` (pushes 4 vals). -/
@[expose] def muslLo12AddrOps (sym : SymId) (symAddend : Int) (rnVar : VarId) : List Op :=
  [ .pure (.symAddr sym symAddend) [],
    .pure (.const .w64 0xfff#64) [],
    .pure (.bin .and .w64) [1, 0],
    .pure (.bin .add .w64) [rnVar + 3, 0] ]

/-- Expected ops for storing a GPR value at `ea` (at var `0`) for `sz : MemWidth` (`B8..X64`),
    given `rt` lookup `(vOps, kv, vVar)` in `LocMap.shift st.locMap 4`. Returns `(ops, pushed)`. -/
@[expose] def muslLo12StoreTailOps (sz : MemWidth) (vOps : List Op) (kv : Nat) (vVar : VarId) :
    List Op × Nat :=
  match sz with
  | .X64 => (vOps ++ [.store .w64 kv vVar], kv)
  | .W32 => (vOps ++ [.pure (.trunc .w64 .w32) [vVar], .store .w32 (kv + 1) 0], kv + 1)
  | .H16 => (vOps ++ [.pure (.trunc .w64 .w16) [vVar], .store .w16 (kv + 1) 0], kv + 1)
  | .B8  => (vOps ++ [.pure (.trunc .w64 .w8) [vVar], .store .w8 (kv + 1) 0], kv + 1)

/-- Expected ops for unsigned GPR `:lo12:` load tail after `ea` is pushed at var `0`.
    Returns `(ops, pushed)`. -/
@[expose] def muslLo12LoadTailOps (sz : MemWidth) : List Op × Nat :=
  match sz with
  | .X64 => ([.load .w64 0], 1)
  | .W32 => ([.load .w32 0, .pure (.zext .w32 .w64) [0]], 2)
  | .H16 => ([.load .w16 0, .pure (.zext .w16 .w64) [0]], 2)
  | .B8  => ([.load .w8 0, .pure (.zext .w8 .w64) [0]], 2)

/-! ## 3. Decidable Step Checkers -/

/-- Check `MRS Xt, DCZID_EL0` (`.sysReg true 0x5807#15 rt`). -/
@[expose] def checkMuslMrsDczidInsn (cc : CallConv Arm64Loc) (insn : Instr)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match insn with
  | .sysReg true sysreg rt =>
      if sysreg == 0x5807#15 then
        match rt with
        | .xzr => some (st, remOps)
        | .gpr _ =>
            match matchExactOpsPrefix [.pure (.const .w64 4#64) []] remOps with
            | none => none
            | some rest =>
                match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 1) 0 with
                | some lm1 => some ({ st with locMap := lm1 }, rest)
                | none => none
        | .sp => none
      else none
  | _ => none

/-- Check `DC ZVA, Xt` (`.dcZva rt`) lowered to 4×16B `.store .w128` of `0#128`. -/
@[expose] def checkMuslDcZvaInsn (insn : Instr) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match insn with
  | .dcZva rt =>
      match lookupRegOps st.locMap rt with
      | none => none
      | some (bOps, kb, rtVar) =>
          match matchExactOpsPrefix (muslDcZvaOps bOps rtVar) remOps with
          | none => none
          | some rest => some ({ st with locMap := LocMap.shift st.locMap (kb + 9) }, rest)
  | _ => none

/-- Check 32-bit `STXR`/`STLXR` (`.stxr .W32 rel rs rn rt`). -/
@[expose] def checkMuslStxr32Insn (cc : CallConv Arm64Loc) (insn : Instr)
    (st : Arm64StepState) (remOps : List Op) : Option (Arm64StepState × List Op) :=
  match insn with
  | .stxr .W32 rel rs rn rt =>
      match lookupRegOps st.locMap rn with
      | none => none
      | some (bOps, kb, bVar) =>
          let spInfo := baseSpOps rn bVar
          let alOps := natAlignAssertOps spInfo.2.2 .W32
          let bVar2 := spInfo.2.2 + 4
          match lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + 4)) rt with
          | none => none
          | some (vOps, kv, vVar) =>
              let ord : AtomOrd := if rel then .release else .relaxed
              let pref := muslStxr32Ops bOps spInfo.1 alOps vOps ord (bVar2 + kv) vVar
              match matchExactOpsPrefix pref remOps with
              | none => none
              | some rest =>
                  let totalShift := kb + spInfo.2.1 + 4 + kv + 5
                  match checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 with
                  | some lm1 => some ({ st with locMap := lm1 }, rest)
                  | none => none
  | _ => none

/-- Check an adjacent relaxable GOT pair (`relaxableGotPairAt atom off`). -/
@[expose] def checkMuslAtomGotPair (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym 0) [] :: rest =>
      match relaxableGotPairAt atom off with
      | none => none
      | some (rdBits, r1) =>
          match hints.gotRefs.find? fun g => (g.sym == sym) && (g.target == r1.target) with
          | none => none
          | some _ =>
              let rd := Reg.fromZRBits (rdBits.setWidth 5)
              match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
              | some lm1 => some ({ st with locMap := lm1 }, rest)
              | none => none
  | _ => none

/-- Check a standalone `.adrpHi21` instruction (`isStandaloneRelocOffset atom off = true`). -/
@[expose] def checkMuslAtomSingleAdrp (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym symAddend) [] ::
    .pure (.const .w64 mask) [] ::
    .pure (.bin .and .w64) [1, 0] :: rest =>
      if mask == ~~~0xfff#64 then
        match relocSiteAt atom.relocs off with
        | none => none
        | some r =>
            let w0 := word32OfBytesLE atom.bytes off
            if (r.kind == .adrpHi21) &&
               isStandaloneRelocOffset atom off &&
               ((w0 &&& 0x9f000000#32) == 0x90000000#32) then
              match hints.dataRefs.find? fun d =>
                  (d.sym == sym) && (d.symAddend == symAddend) &&
                  (d.target == r.target) && (d.addend == r.addend) with
              | none => none
              | some _ =>
                  let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
                  match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 0 with
                  | some lm1 => some ({ st with locMap := lm1 }, rest)
                  | none => none
            else none
      else none
  | _ => none

/-- Check a standalone `.adrGotPage` instruction (`isStandaloneRelocOffset atom off = true`). -/
@[expose] def checkMuslAtomSingleAdrpGot (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr gotPageSym 0) [] :: rest =>
      match relocSiteAt atom.relocs off with
      | none => none
      | some r =>
          let w0 := word32OfBytesLE atom.bytes off
          if (r.kind == .adrGotPage) &&
             isStandaloneRelocOffset atom off &&
             ((w0 &&& 0x9f000000#32) == 0x90000000#32) then
            match hints.gotRefs.find? fun g =>
                (g.gotPageSym == gotPageSym) && (g.target == r.target) with
            | none => none
            | some _ =>
                let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
                match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
                | some lm1 => some ({ st with locMap := lm1 }, rest)
                | none => none
          else none
  | _ => none

/-- Check a standalone `.addLo12` instruction (`isStandaloneRelocOffset atom off = true`). -/
@[expose] def checkMuslAtomSingleAddLo12 (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym symAddend) [] :: _ =>
      match relocSiteAt atom.relocs off with
      | none => none
      | some r =>
          let w0 := word32OfBytesLE atom.bytes off
          let rd := Reg.fromSPBits (w0.extractLsb' 0 5)
          let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
          if (r.kind == .addLo12) &&
             isStandaloneRelocOffset atom off &&
             ((w0 &&& 0xffc00000#32) == 0x91000000#32) then
            match hints.dataRefs.find? fun d =>
                (d.sym == sym) && (d.symAddend == symAddend) &&
                (d.target == r.target) && (d.addend == r.addend) with
            | none => none
            | some _ =>
                match arm64GprLoc? rn with
                | none => none
                | some rnLoc =>
                    match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
                    | none => none
                    | some rnVar =>
                        match matchExactOpsPrefix (muslLo12AddrOps sym symAddend rnVar) remOps with
                        | none => none
                        | some rest =>
                            match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 4) 0 with
                            | some lm1 => some ({ st with locMap := lm1 }, rest)
                            | none => none
          else none
  | _ => none

/-- Check a standalone `.ld64GotLo12Nc` GOT load (`isStandaloneRelocOffset atom off = true`). -/
@[expose] def checkMuslAtomSingleGotLdr (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr gotPageSym 0) [] ::
    .pure (.cmp .eq .w64) [rnCmpVar, 0] ::
    .assert 0 ::
    .pure (.symAddr sym 0) [] :: rest =>
      match relocSiteAt atom.relocs off with
      | none => none
      | some r =>
          let w0 := word32OfBytesLE atom.bytes off
          let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
          let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
          if (r.kind == .ld64GotLo12Nc) &&
             isStandaloneRelocOffset atom off &&
             ((w0 &&& 0xffc00000#32) == 0xf9400000#32) then
            match hints.gotRefs.find? fun g =>
                (g.sym == sym) && (g.gotPageSym == gotPageSym) && (g.target == r.target) with
            | none => none
            | some _ =>
                match arm64GprLoc? rn with
                | none => none
                | some rnLoc =>
                    match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
                    | none => none
                    | some rnVar =>
                        if rnCmpVar == rnVar + 1 then
                          match checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 3) 0 with
                          | some lm1 => some ({ st with locMap := lm1 }, rest)
                          | none => none
                        else none
          else none
  | _ => none

/-- Check a standalone `.ldst{8,16,32,64}Lo12` relocated load or store instruction. -/
@[expose] def checkMuslAtomSingleLdstLo12 (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match remOps with
  | .pure (.symAddr sym symAddend) [] :: _ =>
      match relocSiteAt atom.relocs off with
      | none => none
      | some r =>
          match lo12RelocScale? r.kind with
          | none => none
          | some scale =>
              let w0 := word32OfBytesLE atom.bytes off
              match muslLo12MemOp? scale w0 with
              | none => none
              | some (isLoad, sz, rt, rn) =>
                  match hints.dataRefs.find? fun d =>
                      (d.sym == sym) && (d.symAddend == symAddend) &&
                      (d.target == r.target) && (d.addend == r.addend) with
                  | none => none
                  | some _ =>
                      match arm64GprLoc? rn with
                      | none => none
                      | some rnLoc =>
                          match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
                          | none => none
                          | some rnVar =>
                              let addrOps := muslLo12AddrOps sym symAddend rnVar
                              if isLoad then
                                let (tailOps, kTail) := muslLo12LoadTailOps sz
                                match matchExactOpsPrefix (addrOps ++ tailOps) remOps with
                                | none => none
                                | some rest =>
                                    match checkGprWriteUpdate cc st rt
                                        (LocMap.shift st.locMap (4 + kTail)) 0 with
                                    | some lm1 => some ({ st with locMap := lm1 }, rest)
                                    | none => none
                              else
                                match lookupRegOps (LocMap.shift st.locMap 4) rt with
                                | none => none
                                | some (vOps, kv, vVar) =>
                                    let (tailOps, kTail) := muslLo12StoreTailOps sz vOps kv vVar
                                    match matchExactOpsPrefix (addrOps ++ tailOps) remOps with
                                    | none => none
                                    | some rest =>
                                        some ({ st with locMap := LocMap.shift st.locMap (4 + kTail) }, rest)
  | _ => none

/-- Check a non-exiting `SVC #0` instruction against `hints.svcCalls`. -/
@[expose] def checkMuslAtomSvcCall (cc : CallConv Arm64Loc) (hints : MuslAtomHints)
    (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match remOps with
  | .call sym ccId argVars :: rest =>
      match hints.svcCalls.find? fun sv =>
          (sv.off == off) && (sv.sym == sym) && (sv.ccId == ccId) && !sv.exiting with
      | none => none
      | some desc =>
          if checkLocsVars st.locMap desc.argLocs argVars && canClobberLoc cc st Arm64Loc.x0 then
            let lm1 := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0
            some ({ st with locMap := lm1 }, rest)
          else none
  | _ => none

/-- Check an exiting `SVC #0` terminator against `hints.svcCalls`. -/
@[expose] def checkMuslAtomSvcExiting (hints : MuslAtomHints) (off : Nat)
    (st : Arm64StepState) (remOps : List Op) (term : Term) : Bool :=
  match remOps, term with
  | [.call sym ccId argVars], .unreachable =>
      match hints.svcCalls.find? fun sv =>
          (sv.off == off) && (sv.sym == sym) && (sv.ccId == ccId) && sv.exiting with
      | none => false
      | some desc => checkLocsVars st.locMap desc.argLocs argVars
  | _, _ => false

/-- Check a 4-instruction fused 32-bit LL/SC atomic-OR retry loop at `off` in `atom`,
    lowering it to `muslLlscOr32Ops` (`Op.rmwAtm .or .w32 ord`) and killing scratch
    registers `rd` and `rs` in `st.locMap`. -/
@[expose] def checkMuslLlscOr32Loop (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (off : Nat) (st : Arm64StepState) (remOps : List Op) :
    Option (Arm64StepState × List Op) :=
  match matchMuslLlscOr32LoopAt atom off with
  | none => none
  | some (acq, rel, rn, rm, rd, rs) =>
      match arm64GprLoc? rn, arm64GprLoc? rm, arm64GprLoc? rd, arm64GprLoc? rs with
      | some rnLoc, some rmLoc, some rdLoc, some rsLoc =>
          if canClobberLoc cc st rdLoc && canClobberLoc cc st rsLoc then
            match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc,
                  @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rmLoc with
            | some rnVar, some rmVar =>
                let pref := muslLlscOr32Ops rnVar rmVar (muslLlscOr32Ord acq rel)
                match matchExactOpsPrefix pref remOps with
                | none => none
                | some rest =>
                    let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq
                      (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 6) rdLoc) rsLoc
                    some ({ st with locMap := lm1 }, rest)
            | _, _ => none
          else none
      | _, _, _, _ => none

end -- public section

/-! ## 4. Private Helpers -/

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_sepExistsT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = ∃ₛ x, Φ x := rfl
private theorem v4_sepForallT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = ∀ₛ x, Φ x := rfl
private theorem v4_sepImp (P Q : SepProp) : arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl
private theorem v4_sepOr (P Q : SepProp) : arm64V4Arch.logic.sepOr P Q = (P ∨ₛ Q) := rfl
private theorem v4_bupd (P : SepProp) : arm64V4Arch.logic.bupd P = (|==> P) := rfl
private theorem v4_pers (P : SepProp) : arm64V4Arch.logic.pers P = (□ P) := rfl
private theorem l0_readLoc : arm64L0Machine.readLoc = Arm64Loc.readLoc := rfl
private theorem l0_readSp : arm64L0Machine.readSp = fun s => s.sp := rfl
private theorem l0_readTls : arm64L0Machine.readTls = fun s => s.tpidrEl0 := rfl
private theorem l0_stateOwn : arm64L0Machine.stateOwn = arm64StateOwn := rfl
private theorem v4_tlsBase (cfg : Arm64CallCfg) : arm64V4Arch.tlsBase cfg = cfg.tlsBase := rfl
private theorem v4_hasCall (envCtx : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCall envCtx sym cc spec = envCtx.calls sym cc spec := rfl
private theorem v4_ptsTo (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    arm64V4Arch.logic.ptsTo a dq bs = ptsTo a dq bs := rfl
private theorem v4_ptsToUninit (a : BitVec 64) (n : Nat) :
    arm64V4Arch.logic.ptsToUninit a n = ptsToUninit a n := rfl

private theorem matchExactOpsPrefix_sound {pref remOps rest : List Op}
    (h : matchExactOpsPrefix pref remOps = some rest) :
    remOps = pref ++ rest := by
  unfold matchExactOpsPrefix at h
  cases hEq : arm64OpsEq (remOps.take pref.length) pref with
  | false => simp [hEq] at h
  | true =>
      simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      have hTake : remOps.take pref.length = pref := (arm64OpsEq_iff _ _).mp hEq
      have hSplit : remOps = remOps.take pref.length ++ remOps.drop pref.length :=
        (List.take_append_drop pref.length remOps).symm
      rw [hTake, h] at hSplit
      exact hSplit

private theorem l1Ctx_extract_erased {ctx : SepProp} [SepPersistent ctx] :
    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗ effErased ∗ ctx) := by
  haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
    l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
  have hEC : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ (effErased ∗ ctx) := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _) (pers_elim _)
  exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEC)

private theorem envGet_shift (pushed env : List Val) (v : VarId) :
    envGet (pushed ++ env) (v + pushed.length) = envGet env v := by
  simp only [envGet, List.getD]
  rw [List.getElem?_append_right (Nat.le_add_left pushed.length v), Nat.add_sub_cancel]

private theorem envMatches_shift_list {lm : LocMap Arm64Loc} {pushed env : List Val}
    {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s) :
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift lm pushed.length) (pushed ++ env) s := by
  intro l v hLk
  rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hLk
  cases hOrig : @LocMap.lookup Arm64Loc arm64LocDecEq lm l with
  | none => simp [hOrig] at hLk
  | some v0 =>
      simp only [hOrig, Option.map_some, Option.some.injEq] at hLk
      rw [← hLk, envGet_shift]
      exact hMatch l v0 hOrig

private theorem envMatches_push1 {lm : LocMap Arm64Loc} {env : List Val}
    {s : _root_.Arm64.State} (val : Val)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s) :
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift lm 1) (val :: env) s :=
  envMatches_shift_list (pushed := [val]) hMatch

private theorem checkLocsVars_eval {lm : LocMap Arm64Loc} {env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s) :
    ∀ {locs : List Arm64Loc} {vars : List VarId},
      checkLocsVars lm locs vars = true →
      envGetList env vars = locs.map (Arm64Loc.readMachineRegs (MachineRegs.ofState s))
  | [], [], _ => rfl
  | l :: ls, v :: vs, h => by
      simp only [checkLocsVars, arm64Lookup, Bool.and_eq_true] at h
      cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq lm l with
      | none => simp [hLk] at h
      | some v0 =>
          simp only [hLk, beq_iff_eq] at h
          rcases h with ⟨hv, hRest⟩
          have hvEq : v0 = v := Option.some.inj hv
          subst hvEq
          simp only [envGetList, List.map_cons]
          congr 1
          · have hRd := hMatch l v0 hLk
            rw [← Arm64Loc.readMachineRegs_ofState] at hRd
            exact hRd.symm
          · exact checkLocsVars_eval hMatch hRest
  | [], _ :: _, h => by simp [checkLocsVars] at h
  | _ :: _, [], h => by simp [checkLocsVars] at h

private theorem readLoc_gpr_eq_readReg64 (s : _root_.Arm64.State) (r : Reg) (loc : Arm64Loc)
    (hGpr : arm64GprLoc? r = some loc) :
    Arm64Loc.readLoc s loc = .int .w64 ((MachineRegs.ofState s).readReg64 r) := by
  cases r with
  | gpr idx =>
      by_cases hlt : idx.toNat < 31
      · simp only [arm64GprLoc?, hlt, ↓reduceDIte, Option.some.injEq] at hGpr
        subst hGpr
        rw [← Arm64Loc.readMachineRegs_ofState]
        have hBv : BitVec.ofNat 5 idx.toNat = idx := by
          rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
        have h31 : idx ≠ 31#5 := by intro h; subst h; exact absurd hlt (by decide)
        simp [Arm64Loc.readMachineRegs, MachineRegs.readReg64, h31, hBv]
      · simp [arm64GprLoc?, hlt] at hGpr
  | sp => cases hGpr
  | xzr => cases hGpr

private theorem preservedMap_interp_congr {fs : FrameState Arm64Loc} {pm : PreservedMap Arm64Loc}
    {s1 s2 : _root_.Arm64.State}
    (hEq : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    PreservedMap.interp arm64L0Machine fs pm s1 = PreservedMap.interp arm64L0Machine fs pm s2 := by
  induction pm with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨l, st⟩
      cases st with
      | inReg =>
          simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, hEq l, ih]
      | spilled off w =>
          simp only [PreservedMap.interp, PreservedMap.entryRes, ih]

private theorem retAddrRes_congr {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {rs : SavedLocState} {s1 s2 : _root_.Arm64.State}
    (hEq : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    retAddrRes arm64L0Machine cc fs rs s1 = retAddrRes arm64L0Machine cc fs rs s2 := by
  cases rs with
  | inReg =>
      cases hSlot : cc.callerReturnSlot <;>
        simp [retAddrRes, hSlot, arm64L0Machine, hEq]
  | spilled off w => rfl

private theorem arm64ApplyRegs_writeReg64_gpr_readLoc (s : _root_.Arm64.State)
    (rd : Reg) (v : BitVec 64) (hNeSp : rd ≠ .sp) :
    ∀ l : Arm64Loc,
      Arm64Loc.readLoc (arm64ApplyRegs ((MachineRegs.ofState s).writeReg64 rd v) s) l =
        match arm64GprLoc? rd with
        | some loc => Arm64Loc.readLoc (Arm64Loc.writeLoc s loc (.int .w64 v)) l
        | none => Arm64Loc.readLoc s l := by
  intro l
  cases rd with
  | sp => exact absurd rfl hNeSp
  | xzr =>
      simp only [arm64GprLoc?, arm64ApplyRegs_readLoc, MachineRegs.writeReg64]
      exact Arm64Loc.readMachineRegs_ofState s l
  | gpr idx =>
      by_cases hlt : idx.toNat < 31
      · simp only [arm64GprLoc?, hlt, ↓reduceDIte]
        have h31 : idx ≠ 31#5 := by
          intro h; subst h; exact absurd hlt (by decide)
        rw [arm64ApplyRegs_readLoc]
        have hrb : (MachineRegs.ofState s).writeReg64 (.gpr idx) v =
            MachineRegs.ofState (s.writeReg64 (.gpr idx) v) := by
          rw [MachineRegs.ofState_writeReg64]
        rw [hrb, Arm64Loc.readMachineRegs_ofState]
        have hBv : BitVec.ofNat 5 idx.toNat = idx := by
          rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _
        have hStateEq : s.writeReg64 (.gpr idx) v =
            Arm64Loc.writeLoc s (.x ⟨idx.toNat, hlt⟩) (.int .w64 v) := by
          simp [Arm64Loc.writeLoc, Arm64.CpuState.writeReg64, h31, hBv]
        rw [hStateEq]
      · simp only [arm64GprLoc?, hlt, ↓reduceDIte]
        have h31 : idx = 31#5 := by
          have hLt32 : idx.toNat < 32 := idx.isLt
          have hEq31 : idx.toNat = 31 := by omega
          exact BitVec.eq_of_toNat_eq hEq31
        subst h31
        simp only [arm64ApplyRegs_readLoc, MachineRegs.writeReg64]
        exact Arm64Loc.readMachineRegs_ofState s l

private theorem writeReg_w32_eq_writeReg64_zeroExt (rb : MachineRegs) (rd : Reg) (v : BitVec 64) :
    rb.writeReg .W32 rd v = rb.writeReg64 rd ((v.truncate 32).zeroExtend 64) := by
  cases rd <;> rfl

private theorem l1StepRel_of_gprWrite
    {cc : CallConv Arm64Loc} {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {st : Arm64StepState} {rd : Reg} {v : BitVec 64}
    {pushedTail env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {lm1 : LocMap Arm64Loc}
    (hUpd : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap (pushedTail.length + 1)) 0 = some lm1)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSp : s.sp = (fs.withSpOffset st.spOffset).currentSp)
    (hTls : s.tpidrEl0 = tp) :
    let s' := arm64ApplyRegs ((MachineRegs.ofState s).writeReg64 rd v) s
    let env' := Val.int .w64 v :: (pushedTail ++ env)
    (regsOwn ((MachineRegs.ofState s).writeReg64 rd v) ∗
      tpidrOwn .discarded s.tpidrEl0 ∗
      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ⊢
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) lm1 st.savedMap st.retState env' tr s' := by
  intro s' env'
  have hNeSp : rd ≠ .sp := by
    intro h; subst h; simp [checkGprWriteUpdate] at hUpd
  have hRead := arm64ApplyRegs_writeReg64_gpr_readLoc s rd v hNeSp
  have hShiftEq : LocMap.shift st.locMap (pushedTail.length + 1) =
      LocMap.shift (LocMap.shift st.locMap pushedTail.length) 1 := by
    simp only [LocMap.shift, List.map_map]; congr 1
  have hMatchMid : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap pushedTail.length) (pushedTail ++ env) s :=
    envMatches_shift_list hMatch
  have hSpS' : s'.sp = (fs.withSpOffset st.spOffset).currentSp := by
    have h := hRead .sp
    cases hG : arm64GprLoc? rd with
    | none =>
        rw [hG] at h; dsimp only at h
        simp only [Arm64Loc.readLoc] at h; injection h with _ hsp'; rw [hsp', hSp]
    | some loc =>
        rw [hG] at h; dsimp only at h
        have hLocNeSp : loc ≠ .sp := by
          cases rd with
          | gpr idx =>
              by_cases hlt : idx.toNat < 31
              · simp only [arm64GprLoc?, hlt, ↓reduceDIte, Option.some.injEq] at hG
                rw [← hG]; intro hc; cases hc
              · simp [arm64GprLoc?, hlt] at hG
          | _ => cases hG
        rw [Arm64Loc.readLoc_writeLoc_other s hLocNeSp] at h
        simp only [Arm64Loc.readLoc] at h; injection h with _ hsp'; rw [hsp', hSp]
  have hMatchS' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm1 env' s' := by
    cases rd with
    | sp => exact absurd rfl hNeSp
    | xzr =>
        simp only [checkGprWriteUpdate, Option.some.injEq] at hUpd
        rw [← hUpd, hShiftEq]
        intro l idx hl
        have h0 := hRead l; simp only [arm64GprLoc?] at h0; rw [h0]
        exact envMatches_push1 (.int .w64 v) hMatchMid l idx hl
    | gpr idx =>
        cases hG : arm64GprLoc? (.gpr idx) with
        | none =>
            simp only [checkGprWriteUpdate, hG, Option.some.injEq] at hUpd
            rw [← hUpd, hShiftEq]
            intro l idx' hl
            have h0 := hRead l; rw [hG] at h0; dsimp only at h0; rw [h0]
            exact envMatches_push1 (.int .w64 v) hMatchMid l idx' hl
        | some loc =>
            simp only [checkGprWriteUpdate, hG] at hUpd
            cases hClob : canClobberLoc cc st loc with
            | false => simp [hClob] at hUpd
            | true =>
                simp only [hClob, ↓reduceIte, Option.some.injEq] at hUpd
                rw [← hUpd, hShiftEq]
                intro l idx' hl
                have h0 := hRead l; rw [hG] at h0; dsimp only at h0; rw [h0]
                have hTy : (Val.int .w64 v).ty = arm64L0Machine.locTy loc := by
                  by_cases hlt : idx.toNat < 31
                  · simp only [arm64GprLoc?, hlt, ↓reduceDIte, Option.some.injEq] at hG
                    rw [← hG]; rfl
                  · simp [arm64GprLoc?, hlt] at hG
                exact LocMap.envMatches_push_write arm64L0Machine hMatchMid loc (.int .w64 v) hTy l idx' hl
  have hPresS' : PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s =
      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s' := by
    cases rd with
    | sp => exact absurd rfl hNeSp
    | xzr =>
        exact preservedMap_interp_congr (fun l => by have h0 := hRead l; simp only [arm64GprLoc?] at h0; exact h0.symm)
    | gpr idx =>
        cases hG : arm64GprLoc? (.gpr idx) with
        | none =>
            exact preservedMap_interp_congr (fun l => by have h0 := hRead l; rw [hG] at h0; exact h0.symm)
        | some loc =>
            simp only [checkGprWriteUpdate, hG] at hUpd
            cases hClob : canClobberLoc cc st loc with
            | false => simp [hClob] at hUpd
            | true =>
                have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc = false := by
                  simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at hClob; exact hClob.1
                rw [preservedMap_interp_congr (s1 := s') (s2 := Arm64Loc.writeLoc s loc (.int .w64 v))
                  (fun l => by have h0 := hRead l; rw [hG] at h0; exact h0)]
                exact (PreservedMap.interp_writeLoc_eq arm64L0Machine (fs.withSpOffset st.spOffset)
                  st.savedMap s loc (.int .w64 v) hNotSaved).symm
  have hRetS' : retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s =
      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s' := by
    cases rd with
    | sp => exact absurd rfl hNeSp
    | xzr =>
        exact retAddrRes_congr (fun l => by have h0 := hRead l; simp only [arm64GprLoc?] at h0; exact h0.symm)
    | gpr idx =>
        cases hG : arm64GprLoc? (.gpr idx) with
        | none =>
            exact retAddrRes_congr (fun l => by have h0 := hRead l; rw [hG] at h0; exact h0.symm)
        | some loc =>
            simp only [checkGprWriteUpdate, hG] at hUpd
            cases hClob : canClobberLoc cc st loc with
            | false => simp [hClob] at hUpd
            | true =>
                have hDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [loc] = true := by
                  simp only [canClobberLoc, Bool.and_eq_true] at hClob; exact hClob.2
                rw [retAddrRes_congr (s1 := s') (s2 := Arm64Loc.writeLoc s loc (.int .w64 v))
                  (fun l => by have h0 := hRead l; rw [hG] at h0; exact h0)]
                exact (retAddrRes_writeLoc_eq arm64L0Machine cc (fs.withSpOffset st.spOffset)
                  st.retState s loc (.int .w64 v) hDisj).symm
  have hTlsS' : s'.tpidrEl0 = tp := by rw [arm64ApplyRegs_tpidr, hTls]
  change _ ⊢ (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm1 env' s' ∧
      s'.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
    (regsOwn (MachineRegs.ofState s') ∗ tpidrOwn .discarded s'.tpidrEl0) ∗ emp ∗
    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s' ∗
    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s')
  rw [arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, ← hPresS', ← hRetS']
  exact pure_sepConj_intro_left ⟨hMatchS', hSpS', hTlsS'⟩ (Entails.of_eq (by sep_perm))

private theorem l1StepRel_unpack {tp : BitVec 64} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {st : Arm64StepState} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State} :
    L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s =
      (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
        s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s) ∗ tpidrOwn .discarded s.tpidrEl0) ∗ emp ∗
      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) := rfl

private theorem wpAtEff_of_reaches_gprWrite
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {onExit : ProcessOutcome → Prop}
    {tp pc nextPc : BitVec 64} {fs : FrameState Arm64Loc}
    {st : Arm64StepState} {rd : Reg} {v : BitVec 64}
    {pushedTail env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {lm1 : LocMap Arm64Loc}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hUpd : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap (pushedTail.length + 1)) 0 = some lm1)
    (hStep : Reaches onExit pc (ctx ∗ regsOwn (MachineRegs.ofState s))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn ((MachineRegs.ofState s).writeReg64 rd v)))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st.spOffset) lm1 st.savedMap st.retState env' tr s' ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) nextPc cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      k (Val.int .w64 v :: (pushedTail ++ env))) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  have hWpStep : (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s)) ⊢
      WpAtEff (fun out _ => onExit out) pc
        (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn ((MachineRegs.ofState s).writeReg64 rd v)) :=
    wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hStep)
  rw [l1StepRel_unpack]
  refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_erased) ?_
  refine Entails.trans
    (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
        s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
      ((effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s)) ∗
        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
         tpidrOwn .discarded s.tpidrEl0 ∗
         PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
         retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
         k (Val.int .w64 v :: (pushedTail ++ env)))))
    (by sep_perm)
    (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
  let FrameR :=
    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
    tpidrOwn .discarded s.tpidrEl0 ∗
    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
    k (Val.int .w64 v :: (pushedTail ++ env))
  have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
  refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (sepConj_elim_right _ _) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hPc' => ?_
  subst hPc'
  have hRel := l1StepRel_of_gprWrite (tp := tp) (fs := fs) (v := v) (tr := tr) hUpd hMatch hSpEq hTlsEq
  refine Entails.trans ?_ (hCont (arm64ApplyRegs ((MachineRegs.ofState s).writeReg64 rd v) s)
    (Val.int .w64 v :: (pushedTail ++ env)))
  refine Entails.trans
    (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      (regsOwn ((MachineRegs.ofState s).writeReg64 rd v) ∗
        tpidrOwn .discarded s.tpidrEl0 ∗
        PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
      k (Val.int .w64 v :: (pushedTail ++ env)))
    (by dsimp only [FrameR]; sep_perm)
    (sepConj_mono_right _ (sepConj_mono_left _ hRel))

private theorem arm64_wpOp_pure_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → SepProp) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env args) :: env) :=
  wpOp_pure_erased_eq arm64V4Arch envCtx cfg ab onExit pop args env k

private theorem arm64_wpOp_load_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addr : VarId) (env : List Val) (k : List Val → SepProp) :
    let a := (envGet env addr).as64
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load w addr) env k =
      ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ ∗ ptsTo a dq bs ∗
            (ptsTo a dq bs -∗ k (Val.decodeLE w bs :: env))) ∨ₛ
       (ptsToUninit a w.bytes ∗
          ∀ₛ bs : List (BitVec 8),
            ⌜bs.length = w.bytes⌝ -∗ ptsTo a .full bs -∗ k (Val.decodeLE w bs :: env))) :=
  wpOp_load_erased_eq arm64V4Arch envCtx cfg ab onExit w addr env k

private theorem arm64_wpOp_store_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addr val : VarId) (env : List Val) (k : List Val → SepProp) :
    let a := (envGet env addr).as64
    let v := envGet env val
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addr val) env k =
      |==> (ptsToWritable a w.bytes ∗ (ptsTo a .full (Val.encodeLE w v) -∗ k env)) :=
  wpOp_store_erased_eq arm64V4Arch envCtx cfg ab onExit w addr val env k

private theorem arm64_wpOp_storeExcl_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addr val : VarId) (env : List Val) (k : List Val → SepProp) :
    let a := (envGet env addr).as64
    let newBs := Val.encodeLE w (envGet env val)
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.storeExcl w ord addr val) env k =
      ∃ₛ fuel : Nat, exclFuel fuel ∗
        ((ptsToUninit a w.bytes ∗
            ∀ₛ succeeded : Bool,
              if succeeded then
                ptsTo a .full newBs -∗ k (.bool true :: env)
              else
                ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsToUninit a w.bytes -∗
                  k (.bool false :: env)) ∨ₛ
         (∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = w.bytes⌝ ∗ ptsTo a .full oldBs ∗
            ∀ₛ succeeded : Bool,
              if succeeded then
                ptsTo a .full newBs -∗ k (.bool true :: env)
              else
                ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsTo a .full oldBs -∗
                  k (.bool false :: env))) :=
  wpOp_storeExcl_erased_eq arm64V4Arch envCtx cfg ab onExit w ord addr val env k

private theorem arm64_wpOp_assert_true (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (cond : VarId) (env : List Val) (k : List Val → SepProp)
    (hTrue : (envGet env cond).asBool = true) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.assert cond) env k = k env :=
  wpOp_assert_true_eq arm64V4Arch .erased envCtx cfg ab onExit cond env k hTrue

private theorem arm64_wpOp_assert_false (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (cond : VarId) (env : List Val) (k : List Val → SepProp)
    (hFalse : (envGet env cond).asBool = false) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.assert cond) env k ⊢ ⌜False⌝ :=
  wpOp_assert_false_eq arm64V4Arch .erased envCtx cfg ab onExit cond env k hFalse

private theorem arm64_wpOps_cons (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (o : Op) (os : List Op) (env : List Val) (k : List Val → SepProp) :
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (o :: os) env k =
      wpOp arm64V4Arch .erased envCtx cfg ab onExit o env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit os env' k) := rfl

private theorem arm64_wpOps_nil (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (env : List Val) (k : List Val → SepProp) :
    wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env k = k env := rfl

private theorem lookupRegOps_eval {lm : LocMap Arm64Loc} {r : Reg} {bOps : List Op}
    {kb : Nat} {bVar : VarId}
    (hLk : lookupRegOps lm r = some (bOps, kb, bVar))
    {env : List Val} {s : _root_.Arm64.State}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm env s) :
    ∃ pushed : List Val,
      pushed.length = kb ∧
      envGet (pushed ++ env) bVar = .int .w64 ((MachineRegs.ofState s).readReg64 r) ∧
      ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
        (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
        (k : List Val → SepProp),
        wpOps arm64V4Arch .erased envCtx cfg ab onExit bOps env k = k (pushed ++ env) := by
  unfold lookupRegOps at hLk
  cases r with
  | xzr =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hLk
      rcases hLk with ⟨rfl, rfl, rfl⟩
      refine ⟨[.int .w64 0#64], rfl, ?_, fun envCtx cfg ab onExit k => ?_⟩
      · simp [envGet, MachineRegs.readReg64]
      · rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
        rfl
  | sp =>
      simp only [arm64RegOrSpLoc?] at hLk
      cases hL : @LocMap.lookup Arm64Loc arm64LocDecEq lm .sp with
      | none => simp [hL] at hLk
      | some v =>
          simp only [hL, Option.some.injEq, Prod.mk.injEq] at hLk
          rcases hLk with ⟨rfl, rfl, rfl⟩
          refine ⟨[], rfl, ?_, fun _ _ _ _ _ => rfl⟩
          have hRd := hMatch .sp v hL
          simpa [Arm64Loc.readLoc, MachineRegs.readReg64, MachineRegs.ofState] using hRd.symm
  | gpr idx =>
      cases hLoc : arm64RegOrSpLoc? (.gpr idx) with
      | none => simp [hLoc] at hLk
      | some loc =>
          simp only [hLoc] at hLk
          cases hL : @LocMap.lookup Arm64Loc arm64LocDecEq lm loc with
          | none => simp [hL] at hLk
          | some v =>
              simp only [hL, Option.some.injEq, Prod.mk.injEq] at hLk
              rcases hLk with ⟨rfl, rfl, rfl⟩
              refine ⟨[], rfl, ?_, fun _ _ _ _ _ => rfl⟩
              have hGpr : arm64GprLoc? (.gpr idx) = some loc := by
                simpa [arm64RegOrSpLoc?, arm64GprLoc?] using hLoc
              have hRd := hMatch loc v hL
              rw [readLoc_gpr_eq_readReg64 s (.gpr idx) loc hGpr] at hRd
              simpa [MachineRegs.readReg64, MachineRegs.ofState] using hRd.symm

private theorem wpOps_append_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ops1 ops2 : List Op) (env : List Val) (k : List Val → SepProp) :
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (ops1 ++ ops2) env k =
      wpOps arm64V4Arch .erased envCtx cfg ab onExit ops1 env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit ops2 env' k) := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons o os ih =>
      simp only [List.cons_append, wpOps]
      congr 1; funext env'; exact ih env'

private theorem eval_lo12AddrOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {symAddend : Int} {rnVar : VarId} {rnVal : BitVec 64}
    {env : List Val} {k : List Val → SepProp}
    (hRn : envGet env rnVar = .int .w64 rnVal) :
    let addr := envCtx.symAddr sym + BitVec.ofInt 64 symAddend
    let lo12 := addr &&& 0xfff#64
    wpOps arm64V4Arch .erased envCtx cfg ab onExit (muslLo12AddrOps sym symAddend rnVar) env k =
      k (.int .w64 (rnVal + lo12) :: .int .w64 lo12 :: .int .w64 0xfff#64 :: .int .w64 addr :: env) := by
  intro addr lo12
  unfold muslLo12AddrOps
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  simp only [evalCorePureOp]
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  simp only [evalCorePureOp]
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  simp only [evalCorePureOp, envGetList, List.map, argAt, Val.asInt, evalBinOp, envGet,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  have hShift : envGet (.int .w64 lo12 :: .int .w64 0xfff#64 :: .int .w64 addr :: env) (rnVar + 3) =
      .int .w64 rnVal := by
    simpa using (envGet_shift [.int .w64 lo12, .int .w64 0xfff#64, .int .w64 addr] env rnVar).trans hRn
  change wpOps arm64V4Arch .erased envCtx cfg ab onExit []
    (evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.bin .add .w64)
      [envGet (.int .w64 lo12 :: .int .w64 0xfff#64 :: .int .w64 addr :: env) (rnVar + 3),
       .int .w64 lo12] :: .int .w64 lo12 :: .int .w64 0xfff#64 :: .int .w64 addr :: env) k = _
  rw [hShift, arm64_wpOps_nil]
  rfl

private def memWidthToRegWidth : MemWidth → RegWidth
  | .X64 => .W64
  | _ => .W32

private theorem mkLoadStoreInst_match_inv (scale opc : Nat) (rt : Reg) (rn0 : Reg) (off0 : BitVec 64)
    (target : BitVec 64) {isLoad : Bool} {sz : MemWidth} {rt' rn : Reg}
    (h : (match _root_.Arm64.mkLoadStoreInst scale opc rt (.Offset rn0 off0) with
          | some (.ldr rw sz0 false rt0 (.Offset rn1 _)) =>
              if rw == (match sz0 with | .X64 => .W64 | _ => .W32) then
                match rn1 with
                | .gpr _ => some (true, sz0, rt0, rn1)
                | _ => none
              else none
          | some (.str sz0 rt0 (.Offset rn1 _)) =>
              match rn1 with
              | .gpr _ => some (false, sz0, rt0, rn1)
              | _ => none
          | _ => none) = some (isLoad, sz, rt', rn)) :
    _root_.Arm64.mkLoadStoreInst scale opc rt (.Offset rn0 (target &&& 0xfff#64)) =
      some (if isLoad then .ldr (memWidthToRegWidth sz) sz false rt' (.Offset rn (target &&& 0xfff#64))
            else .str sz rt' (.Offset rn (target &&& 0xfff#64))) ∧
    (∃ idx : BitVec 5, rn = .gpr idx) := by
  match scale, opc with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 3, 0 | 3, 1 =>
      cases rn0 with
      | sp => cases h
      | xzr => cases h
      | gpr idx =>
          simp only [_root_.Arm64.mkLoadStoreInst, 
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨rfl, ⟨idx, rfl⟩⟩
  | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 2 | 2, 3 | 3, 2 | 3, 3 =>
      simp only [_root_.Arm64.mkLoadStoreInst] at h; cases h
  | _ + 4, _ | _, _ + 4 =>
      simp only [_root_.Arm64.mkLoadStoreInst] at h; cases h

private theorem muslLo12MemOp?_decode {scale : Nat} {w0 : BitVec 32}
    {isLoad : Bool} {sz : MemWidth} {rt rn : Reg}
    (h : muslLo12MemOp? scale w0 = some (isLoad, sz, rt, rn)) (target : BitVec 64) :
    decodeLo12MemWord? scale w0 target =
      some (if isLoad then .ldr (memWidthToRegWidth sz) sz false rt (.Offset rn (target &&& 0xfff#64))
            else .str sz rt (.Offset rn (target &&& 0xfff#64))) ∧
    (∃ idx : BitVec 5, rn = .gpr idx) := by
  unfold muslLo12MemOp? at h
  unfold decodeLo12MemWord? at h ⊢
  dsimp only at h ⊢
  by_cases h39 : ((w0 &&& 0xffc00000#32) &&& 0x3f000000#32 == 0x39000000#32) = true
  · simp only [h39, ↓reduceIte] at h ⊢
    by_cases hCond : (((w0 &&& 0xffc00000#32).extractLsb' 30 2).toNat == scale &&
        !((w0 &&& 0xffc00000#32) == 0xf9800000#32)) = true
    · simp only [hCond, ↓reduceIte] at h ⊢
      exact mkLoadStoreInst_match_inv scale ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat
        (Reg.fromZRBits (w0.extractLsb' 0 5)) (Reg.fromSPBits (w0.extractLsb' 5 5))
        (0#64 &&& 0xfff#64) target (by exact h)
    · simp only [hCond] at h; cases h
  · simp only [h39] at h
    by_cases h3d : ((w0 &&& 0xffc00000#32) &&& 0x3f000000#32 == 0x3d000000#32) = true
    · simp only [h3d, ↓reduceIte] at h
      cases hSimd : _root_.Arm64.decodeSimdLoadStoreType
          ((w0 &&& 0xffc00000#32).extractLsb' 30 2).toNat
          ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat with
      | none => rw [hSimd] at h; cases h
      | some t =>
          rcases t with ⟨il, ssz, sc⟩
          rw [hSimd] at h; dsimp only at h
          by_cases hsc : (sc == scale) = true
          · simp only [hsc, ↓reduceIte] at h
            cases il <;> simp at h
          · simp only [hsc] at h; cases h
    · simp only [h3d] at h; cases h

private theorem dcZva_bytes_eq :
    AtomSep.simdStoreRegsBytes .Q128 (fun _ => 0#128) 4 0#5 = List.replicate 64 0#8 := by
  decide

private theorem val_encodeLE_zero128 :
    Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by
  decide

private theorem wpWritable_to_uninit (a : BitVec 64) (n : Nat) :
    ptsToWritable a n ⊢ |==> ptsToUninit a n := by
  unfold ptsToWritable
  refine sepOr_elim (bupd_intro _) ?_
  refine sepExists_elim fun oldBs => pure_sepConj_elim_left fun hlen => ?_
  rw [← hlen]
  exact ptsTo_uninit_of_full a oldBs

private theorem ptsToWritable_combine (a : BitVec 64) (n m : Nat) (h : n + m ≤ 2 ^ 64) :
    (ptsToWritable a n ∗ ptsToWritable (a + BitVec.ofNat 64 n) m) ⊢
      |==> ptsToWritable a (n + m) := by
  refine Entails.trans (sepConj_mono (wpWritable_to_uninit a n)
    (wpWritable_to_uninit (a + BitVec.ofNat 64 n) m)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  rw [← ptsToUninit_add h]
  exact bupd_mono (sepOr_intro_left _ _)

private theorem wpAtEff_bupd_elim {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {P : SepProp} {Q : BitVec 64 → SepProp}
    (h : P ⊢ WpAtEff onExit pc Q) : (|==> P) ⊢ WpAtEff onExit pc Q :=
  Entails.trans (bupd_mono h) (L0Machine.wpAtEff_bupd arm64L0Machine (onExit := onExit) (pc := pc) (Q := Q))

private theorem wpAtEff_disjoint_merge_step
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc ea : BitVec 64} {n m : Nat} {bs1 bs2 : List (BitVec 8)}
    {Q R : SepProp} {post : BitVec 64 → SepProp}
    (hLen1 : bs1.length = n) (hLen2 : bs2.length = m) (hSum : n + m ≤ 2 ^ 64)
    (hStep : (ptsToWritable ea (n + m) ∗ (ptsTo ea .full (bs1 ++ bs2) -∗ |==> Q) ∗ R) ⊢
      WpAtEff onExit pc post) :
    (ptsToWritable ea n ∗
      (ptsTo ea .full bs1 -∗ |==> (ptsToWritable (ea + BitVec.ofNat 64 n) m ∗
        (ptsTo (ea + BitVec.ofNat 64 n) .full bs2 -∗ Q))) ∗ R) ⊢
      WpAtEff onExit pc post := by
  have hLe1 : n ≤ 2 ^ 64 := by omega
  have hLe2 : m ≤ 2 ^ 64 := by omega
  have hDisj : ∀ a : BitVec 64, (a - ea).toNat < n →
      ¬ (a - (ea + BitVec.ofNat 64 n)).toNat < m := by
    intro a h1 h2
    have hDiff : a - (ea + BitVec.ofNat 64 n) = (a - ea) - BitVec.ofNat 64 n := by bv_omega
    rw [hDiff] at h2
    have hMod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hMod] at h2
    have hWrap : (2 ^ 64 - n + (a - ea).toNat) % 2 ^ 64 = 2 ^ 64 - n + (a - ea).toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hWrap] at h2
    omega
  have hEx := wpAtEff_ptsToWritable_disjoint_wand_extract_bupd
    (onExit := onExit) (pc := pc) (ea1 := ea) (ea2 := ea + BitVec.ofNat 64 n)
    (len1 := n) (len2 := m) (newBs1 := bs1) (R2 := emp)
    (Q := ptsTo (ea + BitVec.ofNat 64 n) .full bs2 -∗ Q)
    (post := post) hLen1 hLe1 hLe2 hDisj
  refine Entails.trans ?_ hEx
  refine sepConj_mono_right _ (sepConj_mono ?_ (sepImp_intro ?_))
  · refine sepImp_mono (Entails.refl _) (Entails.of_eq (emp_sepConj _).symm)
  · refine Entails.trans
      (Q := ((ptsToWritable ea n ∗ ptsToWritable (ea + BitVec.ofNat 64 n) m) ∗
        ((ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + BitVec.ofNat 64 n) .full bs2 -∗ Q)) ∗ R)))
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsToWritable_combine ea n m hSum)) ?_
    refine Entails.trans (bupd_frame_r _ _) (wpAtEff_bupd_elim ?_)
    refine Entails.trans ?_ hStep
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    refine sepImp_intro ?_
    rw [ptsTo_append (by omega), hLen1]
    refine Entails.trans
      (Q := ((ptsTo ea .full bs1 -∗ |==> (ptsTo (ea + BitVec.ofNat 64 n) .full bs2 -∗ Q)) ∗
        ptsTo ea .full bs1) ∗ ptsTo (ea + BitVec.ofNat 64 n) .full bs2)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepImp_mp _ _))

private theorem wpOp_store_w128_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64}
    (ha : (envGet env addrVar).as64 = a)
    (hv : envGet env valVar = .v128 0#128) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store .w128 addrVar valVar) env k =
      |==> (ptsToWritable a 16 ∗ (ptsTo a .full (List.replicate 16 0#8) -∗ k env)) := by
  rw [arm64_wpOp_store_erased]
  simp only [ha, hv, MemW.bytes, val_encodeLE_zero128]

private theorem eval_spAlignAssertOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {spVar : VarId} {spVal : BitVec 64} {env : List Val} {k : List Val → SepProp}
    (hSp : envGet env spVar = .int .w64 spVal) :
    ∃ p : List Val, p.length = 4 ∧
      (wpOps arm64V4Arch .erased envCtx cfg ab onExit (spAlignAssertOps spVar) env k ⊢
        ⌜spVal &&& 15#64 = 0#64⌝ ∗ k (p ++ env)) := by
  let v1 := spVal &&& 15#64
  let b := (v1 == 0#64)
  refine ⟨[.bool b, .int .w64 0#64, .int .w64 v1, .int .w64 15#64], rfl, ?_⟩
  unfold spAlignAssertOps
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  simp only [evalCorePureOp]
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  have hS1 : envGet (.int .w64 15#64 :: env) (spVar + 1) = .int .w64 spVal := by
    simpa [envGet] using hSp
  simp only [evalCorePureOp, envGetList, List.map, hS1]
  simp only [argAt, Val.asInt, evalBinOp, envGet, List.getD, List.getElem?_cons_zero,
    Option.getD_some, ↓reduceDIte]
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  simp only [evalCorePureOp]
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  simp only [evalCorePureOp, envGetList, List.map, argAt, Val.asInt, evalCmpPred, envGet,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  rw [arm64_wpOps_cons]
  cases hb : b with
  | false =>
      refine Entails.trans (arm64_wpOp_assert_false envCtx cfg ab onExit 0 _ _
        (by simp [envGet, Val.asBool, b, v1, hb]))
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim))
  | true =>
      rw [arm64_wpOp_assert_true envCtx cfg ab onExit 0 _ _
        (by simp [envGet, Val.asBool, b, v1, hb]), arm64_wpOps_nil]
      have hList : [Val.bool true, .int .w64 0#64, .int .w64 v1, .int .w64 15#64] ++ env =
          .bool (spVal &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (spVal &&& 15#64) ::
          .int .w64 15#64 :: env := by simp [v1, ← hb, b]
      rw [hList]
      exact pure_sepConj_intro_left (beq_iff_eq.mp hb) (Entails.refl _)

private theorem eval_natAlignAssertOps_w32
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eaVar : VarId} {ea : BitVec 64} {env : List Val} {k : List Val → SepProp}
    (hEa : envGet env eaVar = .int .w64 ea) :
    ∃ p : List Val, p.length = 4 ∧
      (wpOps arm64V4Arch .erased envCtx cfg ab onExit (natAlignAssertOps eaVar .W32) env k ⊢
        ⌜MemWidth.W32.isAligned ea = true⌝ ∗ k (p ++ env)) := by
  let v1 := ea &&& 3#64
  let b := (v1 == 0#64)
  refine ⟨[.bool b, .int .w64 0#64, .int .w64 v1, .int .w64 3#64], rfl, ?_⟩
  unfold natAlignAssertOps
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  simp only [evalCorePureOp]
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  have hS1 : envGet (.int .w64 3#64 :: env) (eaVar + 1) = .int .w64 ea := by
    simpa [envGet] using hEa
  simp only [evalCorePureOp, envGetList, List.map, hS1]
  simp only [argAt, Val.asInt, evalBinOp, envGet, List.getD, List.getElem?_cons_zero,
    Option.getD_some, ↓reduceDIte]
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  simp only [evalCorePureOp]
  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
  simp only [evalCorePureOp, envGetList, List.map, argAt, Val.asInt, evalCmpPred, envGet,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  rw [arm64_wpOps_cons]
  cases hb : b with
  | false =>
      refine Entails.trans (arm64_wpOp_assert_false envCtx cfg ab onExit 0 _ _
        (by simp [envGet, Val.asBool, b, v1, hb]))
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim))
  | true =>
      rw [arm64_wpOp_assert_true envCtx cfg ab onExit 0 _ _
        (by simp [envGet, Val.asBool, b, v1, hb]), arm64_wpOps_nil]
      have hEq : ea &&& 3#64 = 0#64 := beq_iff_eq.mp hb
      have hAl : MemWidth.W32.isAligned ea = true := by
        simp only [MemWidth.isAligned]; bv_omega
      have hList : [Val.bool true, .int .w64 0#64, .int .w64 v1, .int .w64 3#64] ++ env =
          .bool (ea &&& 3#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (ea &&& 3#64) ::
          .int .w64 3#64 :: env := by simp [v1, ← hb, b]
      rw [hList]
      exact pure_sepConj_intro_left hAl (Entails.refl _)

private theorem eval_baseSpOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {rn : Reg} {bVar : VarId} {s : _root_.Arm64.State} {env : List Val} {k : List Val → SepProp}
    (hB : envGet env bVar = .int .w64 ((MachineRegs.ofState s).readReg64 rn)) :
    let spInfo := baseSpOps rn bVar
    ∃ p : List Val, p.length = spInfo.2.1 ∧
      envGet (p ++ env) spInfo.2.2 = .int .w64 ((MachineRegs.ofState s).readReg64 rn) ∧
      (wpOps arm64V4Arch .erased envCtx cfg ab onExit spInfo.1 env k ⊢
        ⌜(match rn with | .sp => (MachineRegs.ofState s).spAligned | _ => true) = true⌝ ∗
          k (p ++ env)) := by
  cases rn with
  | sp =>
      obtain ⟨p, hpLen, hpWp⟩ := eval_spAlignAssertOps (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (onExit := onExit) (k := k) hB
      refine ⟨p, hpLen, ?_, ?_⟩
      · simpa [baseSpOps, hpLen] using (envGet_shift p env bVar).trans hB
      · refine Entails.trans hpWp (pure_sepConj_elim_left fun hAl => ?_)
        have hSpAl : (MachineRegs.ofState s).spAligned = true := by
          simp only [MachineRegs.spAligned, MachineRegs.readReg64] at hAl ⊢
          exact beq_iff_eq.mpr hAl
        exact pure_sepConj_intro_left hSpAl (Entails.refl _)
  | xzr => refine ⟨[], rfl, hB, pure_sepConj_intro_left rfl (Entails.refl _)⟩
  | gpr idx => refine ⟨[], rfl, hB, pure_sepConj_intro_left rfl (Entails.refl _)⟩

private theorem val_encodeLE_w32_eq_encodeMemSizedPure (v : BitVec 64) :
    Val.encodeLE .w32 (.int .w32 (v.truncate 32)) = AtomSep.encodeMemSizedPure .W32 v := by
  simp [Val.encodeLE, Val.asInt, AtomSep.encodeMemSizedPure, AsmCore.leBytes32, BitVec.truncate]

private theorem val_decodeLE_zext_eq_decodeMemSizedPure (sz : MemWidth) (bs : List (BitVec 8))
    (_hlen : bs.length = sz.bytes) :
    let d := AtomSep.decodeMemSizedPure sz false bs 0
    match sz with
    | .X64 => Val.decodeLE .w64 bs = .int .w64 d
    | .W32 => Val.int .w64 (((Val.decodeLE .w32 bs).asInt .w32).zeroExtend 64) = .int .w64 d
    | .H16 => Val.int .w64 (((Val.decodeLE .w16 bs).asInt .w16).zeroExtend 64) = .int .w64 d
    | .B8  => Val.int .w64 (((Val.decodeLE .w8 bs).asInt .w8).zeroExtend 64) = .int .w64 d := by
  cases sz <;> rfl

private theorem val_encodeLE_trunc_eq_encodeMemSizedPure (sz : MemWidth) (v : BitVec 64) :
    (match sz with
     | .X64 => Val.encodeLE .w64 (.int .w64 v)
     | .W32 => Val.encodeLE .w32 (.int .w32 (v.truncate 32))
     | .H16 => Val.encodeLE .w16 (.int .w16 (v.truncate 16))
     | .B8  => Val.encodeLE .w8 (.int .w8 (v.truncate 8))) =
      AtomSep.encodeMemSizedPure sz v := by
  cases sz <;> simp [Val.encodeLE, Val.asInt, AtomSep.encodeMemSizedPure, AsmCore.leBytes64,
    AsmCore.leBytes32, AsmCore.leBytes16, BitVec.truncate] <;> bv_omega

private theorem ldr_writeReg_eq_writeReg64_unsigned (sz : MemWidth) (rb : MachineRegs)
    (rt : Reg) (bs : List (BitVec 8)) :
    rb.writeReg (memWidthToRegWidth sz) rt
      (AtomSep.decodeMemSizedPure sz false bs 0) =
      rb.writeReg64 rt (AtomSep.decodeMemSizedPure sz false bs 0) := by
  cases sz with
  | X64 => rfl
  | W32 => dsimp only [memWidthToRegWidth]; rw [writeReg_w32_eq_writeReg64_zeroExt]; congr 1; simp [AtomSep.decodeMemSizedPure]
  | H16 => dsimp only [memWidthToRegWidth]; rw [writeReg_w32_eq_writeReg64_zeroExt]; congr 1; simp [AtomSep.decodeMemSizedPure]
  | B8  => dsimp only [memWidthToRegWidth]; rw [writeReg_w32_eq_writeReg64_zeroExt]; congr 1; simp [AtomSep.decodeMemSizedPure]

private theorem lo12LoadTail_pull
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sz : MemWidth} {ea : BitVec 64} {pAddr rest_env : List Val}
    {rest : List Op} {k : List Val → SepProp}
    (hLenAddr : pAddr.length = 4) (hHd : envGet (pAddr ++ rest_env) 0 = .int .w64 ea) :
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ((muslLo12LoadTailOps sz).1 ++ rest) (pAddr ++ rest_env) k ⊢
    ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = sz.bytes⌝ ∗ ptsTo ea dq bs ∗
        (ptsTo ea dq bs -∗
          ∃ₛ pushedTail : List Val,
            ⌜pushedTail.length + 1 = 4 + (muslLo12LoadTailOps sz).2⌝ ∗
            wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
              (.int .w64 (AtomSep.decodeMemSizedPure sz false bs 0) :: (pushedTail ++ rest_env)) k)) ∨ₛ
     (ptsToUninit ea sz.bytes ∗
        ∀ₛ bs : List (BitVec 8),
          ⌜bs.length = sz.bytes⌝ -∗ ptsTo ea .full bs -∗
          ∃ₛ pushedTail : List Val,
            ⌜pushedTail.length + 1 = 4 + (muslLo12LoadTailOps sz).2⌝ ∗
            wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
              (.int .w64 (AtomSep.decodeMemSizedPure sz false bs 0) :: (pushedTail ++ rest_env)) k)) := by
  have hStep : ∀ {w : MemW} {k1 k2 : List (BitVec 8) → SepProp}
      (hw : w.bytes = sz.bytes)
      (hK : ∀ bs : List (BitVec 8), bs.length = sz.bytes → k1 bs ⊢ k2 bs),
      ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ k1 bs)) ∨ₛ
       (ptsToUninit ea w.bytes ∗
          ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗ ptsTo ea .full bs -∗ k1 bs)) ⊢
      ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = sz.bytes⌝ ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ k2 bs)) ∨ₛ
       (ptsToUninit ea sz.bytes ∗
          ∀ₛ bs : List (BitVec 8), ⌜bs.length = sz.bytes⌝ -∗ ptsTo ea .full bs -∗ k2 bs)) := by
    intro w k1 k2 hw hK
    rw [hw]
    refine sepOr_elim ?_ ?_
    · refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine sepExists_elim fun dq => sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_
      refine Entails.trans ?_ (sepExists_intro _ dq)
      refine Entails.trans ?_ (sepExists_intro _ bs)
      exact pure_sepConj_intro_left hlen
        (sepConj_mono_right _ (sepImp_mono (Entails.refl _) (hK bs hlen)))
    · refine Entails.trans ?_ (sepOr_intro_right _ _)
      refine sepConj_mono_right _ (sepForall_mono fun bs => ?_)
      refine sepImp_intro (Entails.trans (Entails.of_eq (by sep_perm))
        (pure_sepConj_elim_left fun hlen =>
          Entails.trans (pure_sepConj_intro_right hlen (Entails.refl _))
            (Entails.trans (sepImp_mp _ _) (sepImp_mono (Entails.refl _) (hK bs hlen)))))
  cases sz with
  | X64 =>
      dsimp only [muslLo12LoadTailOps, List.cons_append, List.nil_append]
      rw [arm64_wpOps_cons, arm64_wpOp_load_erased]
      simp only [hHd, Val.as64]
      refine hStep rfl fun bs hlen => ?_
      rw [val_decodeLE_zext_eq_decodeMemSizedPure .X64 bs hlen]
      refine Entails.trans (pure_sepConj_intro_left (by omega : pAddr.length + 1 = 4 + 1) (Entails.refl _))
        (sepExists_intro (fun pt => ⌜pt.length + 1 = 4 + 1⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
            (.int .w64 (AtomSep.decodeMemSizedPure .X64 false bs 0) :: (pt ++ rest_env)) k) pAddr)
  | W32 =>
      dsimp only [muslLo12LoadTailOps, List.cons_append, List.nil_append]
      rw [arm64_wpOps_cons, arm64_wpOp_load_erased]
      simp only [hHd, Val.as64]
      refine hStep rfl fun bs hlen => ?_
      rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
      simp only [evalCorePureOp, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_zero, Option.getD_some, argAt]
      rw [val_decodeLE_zext_eq_decodeMemSizedPure .W32 bs hlen]
      refine Entails.trans (pure_sepConj_intro_left (by simp [hLenAddr] : (Val.decodeLE .w32 bs :: pAddr).length + 1 = 4 + 2) (Entails.refl _))
        (sepExists_intro (fun pt => ⌜pt.length + 1 = 4 + 2⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
            (.int .w64 (AtomSep.decodeMemSizedPure .W32 false bs 0) :: (pt ++ rest_env)) k)
          (Val.decodeLE .w32 bs :: pAddr))
  | H16 =>
      dsimp only [muslLo12LoadTailOps, List.cons_append, List.nil_append]
      rw [arm64_wpOps_cons, arm64_wpOp_load_erased]
      simp only [hHd, Val.as64]
      refine hStep rfl fun bs hlen => ?_
      rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
      simp only [evalCorePureOp, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_zero, Option.getD_some, argAt]
      rw [val_decodeLE_zext_eq_decodeMemSizedPure .H16 bs hlen]
      refine Entails.trans (pure_sepConj_intro_left (by simp [hLenAddr] : (Val.decodeLE .w16 bs :: pAddr).length + 1 = 4 + 2) (Entails.refl _))
        (sepExists_intro (fun pt => ⌜pt.length + 1 = 4 + 2⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
            (.int .w64 (AtomSep.decodeMemSizedPure .H16 false bs 0) :: (pt ++ rest_env)) k)
          (Val.decodeLE .w16 bs :: pAddr))
  | B8 =>
      dsimp only [muslLo12LoadTailOps, List.cons_append, List.nil_append]
      rw [arm64_wpOps_cons, arm64_wpOp_load_erased]
      simp only [hHd, Val.as64]
      refine hStep rfl fun bs hlen => ?_
      rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
      simp only [evalCorePureOp, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_zero, Option.getD_some, argAt]
      rw [val_decodeLE_zext_eq_decodeMemSizedPure .B8 bs hlen]
      refine Entails.trans (pure_sepConj_intro_left (by simp [hLenAddr] : (Val.decodeLE .w8 bs :: pAddr).length + 1 = 4 + 2) (Entails.refl _))
        (sepExists_intro (fun pt => ⌜pt.length + 1 = 4 + 2⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
            (.int .w64 (AtomSep.decodeMemSizedPure .B8 false bs 0) :: (pt ++ rest_env)) k)
          (Val.decodeLE .w8 bs :: pAddr))

private theorem lo12StoreTail_pull
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sz : MemWidth} {ea rtVal : BitVec 64} {vOps rest : List Op} {kv : Nat} {vVar : VarId}
    {pAddr pV rest_env : List Val} {k : List Val → SepProp}
    (hLenAddr : pAddr.length = 4) (hHd : envGet (pAddr ++ rest_env) 0 = .int .w64 ea)
    (hLenV : pV.length = kv) (hEvV : envGet (pV ++ (pAddr ++ rest_env)) vVar = .int .w64 rtVal)
    (hWpV : ∀ k', wpOps arm64V4Arch .erased envCtx cfg ab onExit vOps (pAddr ++ rest_env) k' =
      k' (pV ++ (pAddr ++ rest_env))) :
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ((muslLo12StoreTailOps sz vOps kv vVar).1 ++ rest)
      (pAddr ++ rest_env) k ⊢
    |==> (ptsToWritable ea sz.bytes ∗
      (ptsTo ea .full (AtomSep.encodeMemSizedPure sz rtVal) -∗
        ∃ₛ pTail : List Val, ⌜pTail.length = 4 + (muslLo12StoreTailOps sz vOps kv vVar).2⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (pTail ++ rest_env) k)) := by
  have hEaKv : envGet (pV ++ (pAddr ++ rest_env)) kv = .int .w64 ea := by
    have h1 := envGet_shift pV (pAddr ++ rest_env) 0
    rw [hLenV, Nat.zero_add] at h1; exact h1.trans hHd
  cases sz with
  | X64 =>
      dsimp only [muslLo12StoreTailOps]
      rw [List.append_assoc, wpOps_append_erased, hWpV]
      simp only [List.cons_append, List.nil_append]
      rw [arm64_wpOps_cons, arm64_wpOp_store_erased]
      simp only [MemW.bytes, hEaKv, Val.as64, hEvV]
      have hEnc : Val.encodeLE .w64 (.int .w64 rtVal) = AtomSep.encodeMemSizedPure .X64 rtVal :=
        val_encodeLE_trunc_eq_encodeMemSizedPure .X64 rtVal
      rw [hEnc]
      refine bupd_mono (sepConj_mono_right _ (sepImp_mono (Entails.refl _) ?_))
      refine Entails.trans (pure_sepConj_intro_left (by simp only [List.length_append, hLenAddr, hLenV]; omega)
        (Entails.of_eq (by rw [List.append_assoc])))
        (sepExists_intro (fun pt => ⌜pt.length = 4 + kv⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (pt ++ rest_env) k) (pV ++ pAddr))
  | W32 =>
      dsimp only [muslLo12StoreTailOps]
      rw [List.append_assoc, wpOps_append_erased, hWpV]
      simp only [List.cons_append, List.nil_append]
      rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
      simp only [evalCorePureOp, envGetList, List.map, hEvV, argAt, List.getD,
        List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
      rw [arm64_wpOps_cons, arm64_wpOp_store_erased]
      simp only [MemW.bytes]
      have hEa1 : (envGet (.int .w32 (rtVal.truncate 32) :: (pV ++ (pAddr ++ rest_env))) (kv + 1)).as64 = ea := by
        change (envGet (pV ++ (pAddr ++ rest_env)) kv).as64 = ea
        rw [hEaKv]
      rw [hEa1]
      have hEnc : Val.encodeLE .w32 (envGet (.int .w32 (rtVal.truncate 32) :: (pV ++ (pAddr ++ rest_env))) 0) =
          AtomSep.encodeMemSizedPure .W32 rtVal := val_encodeLE_trunc_eq_encodeMemSizedPure .W32 rtVal
      rw [hEnc]
      refine bupd_mono (sepConj_mono_right _ (sepImp_mono (Entails.refl _) ?_))
      refine Entails.trans (pure_sepConj_intro_left (by simp only [List.length_cons, List.length_append, hLenAddr, hLenV]; omega)
        (Entails.of_eq (by rw [List.cons_append, List.append_assoc])))
        (sepExists_intro (fun pt => ⌜pt.length = 4 + (kv + 1)⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (pt ++ rest_env) k)
          (.int .w32 (rtVal.truncate 32) :: (pV ++ pAddr)))
  | H16 =>
      dsimp only [muslLo12StoreTailOps]
      rw [List.append_assoc, wpOps_append_erased, hWpV]
      simp only [List.cons_append, List.nil_append]
      rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
      simp only [evalCorePureOp, envGetList, List.map, hEvV, argAt, List.getD,
        List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
      rw [arm64_wpOps_cons, arm64_wpOp_store_erased]
      simp only [MemW.bytes]
      have hEa1 : (envGet (.int .w16 (rtVal.truncate 16) :: (pV ++ (pAddr ++ rest_env))) (kv + 1)).as64 = ea := by
        change (envGet (pV ++ (pAddr ++ rest_env)) kv).as64 = ea
        rw [hEaKv]
      rw [hEa1]
      have hEnc : Val.encodeLE .w16 (envGet (.int .w16 (rtVal.truncate 16) :: (pV ++ (pAddr ++ rest_env))) 0) =
          AtomSep.encodeMemSizedPure .H16 rtVal := val_encodeLE_trunc_eq_encodeMemSizedPure .H16 rtVal
      rw [hEnc]
      refine bupd_mono (sepConj_mono_right _ (sepImp_mono (Entails.refl _) ?_))
      refine Entails.trans (pure_sepConj_intro_left (by simp only [List.length_cons, List.length_append, hLenAddr, hLenV]; omega)
        (Entails.of_eq (by rw [List.cons_append, List.append_assoc])))
        (sepExists_intro (fun pt => ⌜pt.length = 4 + (kv + 1)⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (pt ++ rest_env) k)
          (.int .w16 (rtVal.truncate 16) :: (pV ++ pAddr)))
  | B8 =>
      dsimp only [muslLo12StoreTailOps]
      rw [List.append_assoc, wpOps_append_erased, hWpV]
      simp only [List.cons_append, List.nil_append]
      rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
      simp only [evalCorePureOp, envGetList, List.map, hEvV, argAt, List.getD,
        List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
      rw [arm64_wpOps_cons, arm64_wpOp_store_erased]
      simp only [MemW.bytes]
      have hEa1 : (envGet (.int .w8 (rtVal.truncate 8) :: (pV ++ (pAddr ++ rest_env))) (kv + 1)).as64 = ea := by
        change (envGet (pV ++ (pAddr ++ rest_env)) kv).as64 = ea
        rw [hEaKv]
      rw [hEa1]
      have hEnc : Val.encodeLE .w8 (envGet (.int .w8 (rtVal.truncate 8) :: (pV ++ (pAddr ++ rest_env))) 0) =
          AtomSep.encodeMemSizedPure .B8 rtVal := val_encodeLE_trunc_eq_encodeMemSizedPure .B8 rtVal
      rw [hEnc]
      refine bupd_mono (sepConj_mono_right _ (sepImp_mono (Entails.refl _) ?_))
      refine Entails.trans (pure_sepConj_intro_left (by simp only [List.length_cons, List.length_append, hLenAddr, hLenV]; omega)
        (Entails.of_eq (by rw [List.cons_append, List.append_assoc])))
        (sepExists_intro (fun pt => ⌜pt.length = 4 + (kv + 1)⌝ ∗
          wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (pt ++ rest_env) k)
          (.int .w8 (rtVal.truncate 8) :: (pV ++ pAddr)))

public section

/-! ## 5. Exported Step Soundness Theorems -/

/-- Soundness of `checkMuslMrsDczidInsn` (`MRS Xt, DCZID_EL0`). -/
theorem checkMuslMrsDczidInsn_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {off : Nat} {insn : Instr}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hOffAl : off % 4 = 0) (hOffBnd : off + 4 ≤ atom.bytes.length)
    (hNoReloc : relocSiteAt atom.relocs off = none)
    (hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some insn)
    (hChk : checkMuslMrsDczidInsn cc insn st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  cases insn with
  | sysReg isRead sysreg rt =>
      cases isRead with
      | false => simp [checkMuslMrsDczidInsn] at hChk
      | true =>
          simp only [checkMuslMrsDczidInsn] at hChk
          cases hSr : (sysreg == 0x5807#15) with
          | false => simp [hSr] at hChk
          | true =>
              simp only [hSr, ↓reduceIte] at hChk
              have hSrEq : sysreg = 0x5807#15 := beq_iff_eq.mp hSr
              subst hSrEq
              have hEv : evalPureInstr? pc (.sysReg true 0x5807#15 rt) (MachineRegs.ofState s) =
                  some (pc + 4#64, (MachineRegs.ofState s).writeReg64 rt 4#64) :=
                (fun _ : MachineRegs => rfl) (MachineRegs.ofState s)
              have hStep : Reaches onExit pc (ctx ∗ regsOwn (MachineRegs.ofState s))
                  (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn ((MachineRegs.ofState s).writeReg64 rt 4#64)) :=
                Reaches.mono_pre (Entails.of_eq (by sep_perm))
                  (step_atom_pure_noReloc hCode hOffAl hOffBnd hNoReloc hAlignAtom hDec hEv
                    (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                      (Reaches.refl onExit (pc + 4#64) _)))
              cases rt with
              | sp => cases hChk
              | xzr =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                  rcases hChk with ⟨rfl, rfl⟩
                  have hRbEq : (MachineRegs.ofState s).writeReg64 .xzr 4#64 = MachineRegs.ofState s := rfl
                  rw [hRbEq] at hStep
                  have hWpStep := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hStep)
                  rw [l1StepRel_unpack]
                  refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_erased) ?_
                  refine Entails.trans
                    (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                        s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                      ((effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s)) ∗
                        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                         tpidrOwn .discarded s.tpidrEl0 ∗
                         PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                         retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                         wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                           (fun out _ => onExit out) remOps env k)))
                    (by sep_perm)
                    (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                  let FrameR :=
                    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    tpidrOwn .discarded s.tpidrEl0 ∗
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                    wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                      (fun out _ => onExit out) remOps env k
                  have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
                  refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                    wpAtEff_bind
                  refine Entails.trans (sepConj_elim_right _ _) ?_
                  rw [sepConj_assoc]
                  refine pure_sepConj_elim_left fun hPc' => ?_
                  subst hPc'
                  refine Entails.trans ?_ (hCont s env)
                  rw [l1StepRel_unpack]
                  refine Entails.trans (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    (regsOwn (MachineRegs.ofState s) ∗ tpidrOwn .discarded s.tpidrEl0 ∗
                     PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                     retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                    wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                      (fun out _ => onExit out) remOps env k)
                    (by dsimp only [FrameR]; sep_perm) ?_
                  exact sepConj_mono_right _ (sepConj_mono_left _
                    (pure_sepConj_intro_left ⟨hMatch, hSpEq, hTlsEq⟩ (Entails.of_eq (by sep_perm))))
              | gpr idx =>
                  cases hPref : matchExactOpsPrefix [.pure (.const .w64 4#64) []] remOps with
                  | none => simp [hPref] at hChk
                  | some rest =>
                      simp only [hPref] at hChk
                      cases hUpd : checkGprWriteUpdate cc st (.gpr idx) (LocMap.shift st.locMap 1) 0 with
                      | none => simp [hUpd] at hChk
                      | some lm1 =>
                          simp only [hUpd, Option.some.injEq, Prod.mk.injEq] at hChk
                          rcases hChk with ⟨rfl, rfl⟩
                          rw [matchExactOpsPrefix_sound hPref]
                          simp only [List.cons_append, List.nil_append]
                          rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                          exact wpAtEff_of_reaches_gprWrite (pushedTail := []) hUpd hStep hCont
  | _ => simp [checkMuslMrsDczidInsn] at hChk

/-- Soundness of `checkMuslDcZvaInsn` (`DC ZVA, Xt`). -/
theorem checkMuslDcZvaInsn_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {off : Nat} {insn : Instr}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hOffAl : off % 4 = 0) (hOffBnd : off + 4 ≤ atom.bytes.length)
    (hNoReloc : relocSiteAt atom.relocs off = none)
    (hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some insn)
    (hChk : checkMuslDcZvaInsn insn st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  cases insn with
  | dcZva rt =>
      simp only [checkMuslDcZvaInsn] at hChk
      cases hLk : lookupRegOps st.locMap rt with
      | none => simp [hLk] at hChk
      | some triple =>
          rcases triple with ⟨bOps, kb, rtVar⟩
          simp only [hLk] at hChk
          cases hPref : matchExactOpsPrefix (muslDcZvaOps bOps rtVar) remOps with
          | none => simp [hPref] at hChk
          | some rest =>
              simp only [hPref, Option.some.injEq, Prod.mk.injEq] at hChk
              rcases hChk with ⟨rfl, rfl⟩
              rw [matchExactOpsPrefix_sound hPref, l1StepRel_unpack]
              refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_erased) ?_
              refine Entails.trans
                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                  (wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                      (fun out _ => onExit out) (muslDcZvaOps bOps rtVar ++ rest) env k ∗
                    (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                      tpidrOwn .discarded s.tpidrEl0 ∗
                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
                (by sep_perm)
                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
              obtain ⟨pBase, hLenBase, hRtVal, hWpBase⟩ := lookupRegOps_eval hLk hMatch
              let rb := MachineRegs.ofState s
              let rtVal := rb.readReg64 rt
              let ea := rtVal &&& ~~~63#64
              let z128 := Val.v128 0#128
              let z16 := List.replicate 16 (0#8)
              let z32 := z16 ++ z16
              let z48 := z32 ++ z16
              let z64 := z48 ++ z16
              let pExtra : List Val :=
                [.int .w64 (ea + 48#64), .int .w64 48#64, .int .w64 (ea + 32#64), .int .w64 32#64,
                 .int .w64 (ea + 16#64), .int .w64 16#64, z128, .int .w64 ea, .int .w64 (~~~63#64)]
              let e9 := pExtra ++ (pBase ++ env)
              let K := wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                (fun out _ => onExit out) rest e9 k
              let R0 := effErased ∗ ctx ∗ regsOwn rb ∗
                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                tpidrOwn .discarded s.tpidrEl0 ∗
                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s
              have hTail :
                  wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                    (fun out _ => onExit out) (muslDcZvaOps bOps rtVar ++ rest) env k =
                  |==> (ptsToWritable ea 16 ∗
                    (ptsTo ea .full z16 -∗
                      |==> (ptsToWritable (ea + BitVec.ofNat 64 16) 16 ∗
                        (ptsTo (ea + BitVec.ofNat 64 16) .full z16 -∗
                          |==> (ptsToWritable (ea + BitVec.ofNat 64 32) 16 ∗
                            (ptsTo (ea + BitVec.ofNat 64 32) .full z16 -∗
                              |==> (ptsToWritable (ea + BitVec.ofNat 64 48) 16 ∗
                                (ptsTo (ea + BitVec.ofNat 64 48) .full z16 -∗ K)))))))) := by
                unfold muslDcZvaOps
                rw [List.append_assoc, wpOps_append_erased, hWpBase]
                simp only [List.cons_append, List.nil_append]
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp]
                have hRt1 : envGet (.int .w64 (~~~63#64) :: (pBase ++ env)) (rtVar + 1) =
                    .int .w64 rtVal := by
                  change envGet (pBase ++ env) rtVar = .int .w64 rtVal; exact hRtVal
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp, envGetList, List.map, hRt1]
                simp only [argAt, Val.asInt, evalBinOp, envGet, List.getD,
                  List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp]
                rw [arm64_wpOps_cons, wpOp_store_w128_step (a := ea) rfl rfl]
                congr 1; congr 1; congr 1; funext
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp]
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp, envGetList, List.map, argAt, Val.asInt, evalBinOp,
                  envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, ↓reduceDIte]
                rw [arm64_wpOps_cons, wpOp_store_w128_step (a := ea + BitVec.ofNat 64 16) rfl rfl]
                congr 1; congr 1; congr 1; funext
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp]
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp, envGetList, List.map, argAt, Val.asInt, evalBinOp,
                  envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, ↓reduceDIte]
                rw [arm64_wpOps_cons, wpOp_store_w128_step (a := ea + BitVec.ofNat 64 32) rfl rfl]
                congr 1; congr 1; congr 1; funext
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp]
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp, envGetList, List.map, argAt, Val.asInt, evalBinOp,
                  envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, ↓reduceDIte]
                rw [arm64_wpOps_cons, wpOp_store_w128_step (a := ea + BitVec.ofNat 64 48) rfl rfl]
                dsimp only [K, e9, pExtra]
                rfl
              rw [hTail]
              refine Entails.trans (bupd_frame_r _ _) (wpAtEff_bupd_elim ?_)
              refine Entails.trans
                (Q := ptsToWritable ea 16 ∗
                  (ptsTo ea .full z16 -∗
                    |==> (ptsToWritable (ea + BitVec.ofNat 64 16) 16 ∗
                      (ptsTo (ea + BitVec.ofNat 64 16) .full z16 -∗
                        |==> (ptsToWritable (ea + BitVec.ofNat 64 32) 16 ∗
                          (ptsTo (ea + BitVec.ofNat 64 32) .full z16 -∗
                            |==> (ptsToWritable (ea + BitVec.ofNat 64 48) 16 ∗
                              (ptsTo (ea + BitVec.ofNat 64 48) .full z16 -∗ K))))))) ∗ R0)
                (by dsimp only [R0, rb]; sep_perm) ?_
              refine wpAtEff_disjoint_merge_step (n := 16) (m := 16) (bs1 := z16) (bs2 := z16)
                (R := R0) (by decide) (by decide) (by decide) ?_
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                (sepImp_mono (Entails.refl _) (Entails.of_eq (bupd_trans _))))) ?_
              refine wpAtEff_disjoint_merge_step (n := 32) (m := 16) (bs1 := z32) (bs2 := z16)
                (R := R0) (by decide) (by decide) (by decide) ?_
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                (sepImp_mono (Entails.refl _) (Entails.of_eq (bupd_trans _))))) ?_
              refine wpAtEff_disjoint_merge_step (n := 48) (m := 16) (bs1 := z48) (bs2 := z16)
                (R := R0) (by decide) (by decide) (by decide) ?_
              refine Entails.trans (sepConj_mono_left _ (wpWritable_to_uninit ea 64)) ?_
              refine Entails.trans (bupd_frame_r _ _) (wpAtEff_bupd_elim ?_)
              have hz64Eq : z64 = AtomSep.simdStoreRegsBytes .Q128 (fun _ => 0#128) 4 0#5 := by
                rw [dcZva_bytes_eq]; decide
              have hCodeWord : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ ∗
                  codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) :=
                Entails.trans hCode (codeAtomLoaded_word_noReloc hOffAl hOffBnd hNoReloc hAlignAtom)
              have hStepDc : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit ea 64)
                  (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb ∗ ptsTo ea .full z64) := by
                refine Reaches.mono_pre
                  (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx))
                    (sepConj_mono_left _ hCodeWord))) ?_
                refine Reaches.mono_pre
                  (P' := ⌜pc.toNat % 4 = 0⌝ ∗
                    (codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) ∗
                      regsOwn rb ∗ ptsToUninit ea 64 ∗ ctx))
                  (by sep_perm) (Reaches.pure_left fun hAlPc => ?_)
                have hWr : evalMemWrite? pc (.dcZva rt) rb = some (ea, z64, pc + 4#64, rb) := by
                  simp only [evalMemWrite?, hz64Eq, ea, rtVal]
                have hLenZ64 : z64.length = 64 := by decide
                have hR := Reaches.step_evalMemWrite_uninit (onExit := onExit) (pc := pc)
                  (word := word32OfBytesLE atom.bytes off) (inst := .dcZva rt) (rb := rb)
                  (rb' := rb) (addr := ea) (newBs := z64) (nextPc := pc + 4#64)
                  hAlPc hDec rfl hWr
                rw [hLenZ64] at hR
                refine Reaches.conseq (by sep_perm) (fun pc' => ?_) (Reaches.frame ctx hR)
                exact Entails.trans (Q := (⌜pc' = pc + 4#64⌝ ∗ regsOwn rb ∗ ptsTo ea .full z64) ∗ ctx)
                  (by sep_perm) (sepConj_elim_left _ ctx)
              have hWpDc := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hStepDc)
              let FrameR :=
                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                tpidrOwn .discarded s.tpidrEl0 ∗
                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                (ptsTo ea .full z64 -∗ |==> K)
              refine Entails.trans
                (Q := (effErased ∗ ctx ∗ regsOwn rb ∗ ptsToUninit ea 64) ∗ FrameR)
                (by dsimp only [R0, FrameR]; sep_perm) ?_
              have hFramed := Entails.trans (sepConj_mono_left FrameR hWpDc) (wpAtEff_frame FrameR)
              refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
              refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                wpAtEff_bind
              refine Entails.trans (sepConj_elim_right _ _) ?_
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hPc' => ?_
              subst hPc'
              refine Entails.trans
                (Q := ((ptsTo ea .full z64 -∗ |==> K) ∗ ptsTo ea .full z64) ∗
                  (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    regsOwn rb ∗ tpidrOwn .discarded s.tpidrEl0 ∗
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s))
                (by dsimp only [FrameR]; sep_perm) ?_
              refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
              refine Entails.trans (bupd_frame_r _ _) (wpAtEff_bupd_elim ?_)
              have hMatchE9 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (LocMap.shift st.locMap (kb + 9)) e9 s := by
                have hLenAll : (pExtra ++ pBase).length = kb + 9 := by
                  simp only [List.length_append, pExtra, List.length_cons, List.length_nil, hLenBase]
                  omega
                have hEqE9 : e9 = (pExtra ++ pBase) ++ env := by simp [e9, List.append_assoc]
                rw [hEqE9, ← hLenAll]
                exact envMatches_shift_list hMatch
              refine Entails.trans ?_ (hCont s e9)
              rw [l1StepRel_unpack]
              refine Entails.trans
                (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                  (regsOwn rb ∗ tpidrOwn .discarded s.tpidrEl0 ∗
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗ K)
                (by sep_perm) ?_
              exact sepConj_mono_right _ (sepConj_mono_left _
                (pure_sepConj_intro_left ⟨hMatchE9, hSpEq, hTlsEq⟩ (Entails.of_eq (by dsimp only [rb]; sep_perm))))
  | _ => simp [checkMuslDcZvaInsn] at hChk

/-- Soundness of `checkMuslStxr32Insn` (32-bit `STXR`/`STLXR`). -/
theorem checkMuslStxr32Insn_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {off : Nat} {insn : Instr}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hOffAl : off % 4 = 0) (hOffBnd : off + 4 ≤ atom.bytes.length)
    (hNoReloc : relocSiteAt atom.relocs off = none)
    (hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some insn)
    (hChk : checkMuslStxr32Insn cc insn st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  cases insn with
  | stxr sz rel rs rn rt =>
      cases sz with
      | B8 | H16 | X64 => simp [checkMuslStxr32Insn] at hChk
      | W32 =>
          simp only [checkMuslStxr32Insn] at hChk
          cases hLkB : lookupRegOps st.locMap rn with
          | none => simp [hLkB] at hChk
          | some tB =>
              rcases tB with ⟨bOps, kb, bVar⟩
              simp only [hLkB] at hChk
              let spInfo := baseSpOps rn bVar
              let alOps := natAlignAssertOps spInfo.2.2 .W32
              let bVar2 := spInfo.2.2 + 4
              cases hLkV : lookupRegOps (LocMap.shift st.locMap (kb + spInfo.2.1 + 4)) rt with
              | none => simp [spInfo, hLkV] at hChk
              | some tV =>
                  rcases tV with ⟨vOps, kv, vVar⟩
                  simp only [spInfo, hLkV] at hChk
                  let ord : AtomOrd := if rel then .release else .relaxed
                  let eaVar := bVar2 + kv
                  let pref := muslStxr32Ops bOps spInfo.1 alOps vOps ord eaVar vVar
                  cases hPref : matchExactOpsPrefix pref remOps with
                  | none => simp [pref, ord, eaVar, bVar2, alOps, spInfo, hPref] at hChk
                  | some rest =>
                      simp only [pref, ord, eaVar, bVar2, alOps, spInfo, hPref] at hChk
                      let totalShift := kb + spInfo.2.1 + 4 + kv + 5
                      cases hUpd : checkGprWriteUpdate cc st rs (LocMap.shift st.locMap totalShift) 0 with
                      | none => simp [totalShift, spInfo, hUpd] at hChk
                      | some lm1 =>
                          simp only [totalShift, spInfo, hUpd, Option.some.injEq, Prod.mk.injEq] at hChk
                          rcases hChk with ⟨rfl, rfl⟩
                          rw [matchExactOpsPrefix_sound hPref, l1StepRel_unpack]
                          refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_erased) ?_
                          refine Entails.trans
                            (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                              (wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                  (fun out _ => onExit out) (pref ++ rest) env k ∗
                                (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                                  l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  tpidrOwn .discarded s.tpidrEl0 ∗
                                  PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                  retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
                            (by sep_perm)
                            (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                          let rb := MachineRegs.ofState s
                          let ea := rb.readReg64 rn
                          let rtVal := rb.readReg64 rt
                          let newBs := AtomSep.encodeMemSizedPure .W32 rtVal
                          obtain ⟨pB, hLenB, hEvB, hWpB⟩ := lookupRegOps_eval hLkB hMatch
                          obtain ⟨pSp, hLenSp, hEvSp, hWpSp⟩ :=
                            eval_baseSpOps (envCtx := envCtx) (cfg := { tlsBase := tp }) (ab := fs.ab)
                              (onExit := fun out _ => onExit out)
                              (k := fun e1 => wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                (fun out _ => onExit out)
                                (alOps ++ vOps ++
                                  [.pure (.trunc .w64 .w32) [vVar],
                                   .storeExcl .w32 ord (eaVar + 1) 0,
                                   .pure (.const .w64 0#64) [],
                                   .pure (.const .w64 1#64) [],
                                   .pure (.select (.int .w64)) [2, 1, 0]] ++ rest) e1 k)
                              hEvB
                          obtain ⟨pAl, hLenAl, hWpAl⟩ :=
                            eval_natAlignAssertOps_w32 (envCtx := envCtx) (cfg := { tlsBase := tp }) (ab := fs.ab)
                              (onExit := fun out _ => onExit out)
                              (k := fun e2 => wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                (fun out _ => onExit out)
                                (vOps ++
                                  [.pure (.trunc .w64 .w32) [vVar],
                                   .storeExcl .w32 ord (eaVar + 1) 0,
                                   .pure (.const .w64 0#64) [],
                                   .pure (.const .w64 1#64) [],
                                   .pure (.select (.int .w64)) [2, 1, 0]] ++ rest) e2 k)
                              hEvSp
                          have hMatchMid : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                              (LocMap.shift st.locMap (kb + spInfo.2.1 + 4)) ((pAl ++ pSp ++ pB) ++ env) s := by
                            have hLen : (pAl ++ pSp ++ pB).length = kb + spInfo.2.1 + 4 := by
                              simp only [spInfo, List.length_append, hLenAl, hLenSp, hLenB]; omega
                            rw [← hLen]; exact envMatches_shift_list hMatch
                          obtain ⟨pV, hLenV, hEvV, hWpV⟩ := lookupRegOps_eval hLkV hMatchMid
                          let pPre := pV ++ pAl ++ pSp ++ pB
                          have hLenPre : pPre.length = kb + spInfo.2.1 + 4 + kv := by
                            dsimp only [pPre, spInfo]
                            have h1 : (pV ++ pAl ++ pSp ++ pB).length = pV.length + pAl.length + pSp.length + pB.length := by
                              simp only [List.length_append]
                            rw [h1, hLenV, hLenAl, hLenSp, hLenB]
                            omega
                          have hEaPre : envGet (pPre ++ env) eaVar = .int .w64 ea := by
                            have h1 := envGet_shift (pV ++ pAl) (pSp ++ pB ++ env) spInfo.2.2
                            have hIdx : spInfo.2.2 + (pV ++ pAl).length = eaVar := by
                              dsimp only [eaVar, bVar2]
                              rw [List.length_append, hLenV, hLenAl, Nat.add_comm kv 4, ← Nat.add_assoc]
                            rw [hIdx] at h1
                            simpa [pPre, List.append_assoc, ea, rb] using h1.trans (by simpa [List.append_assoc] using hEvSp)
                          have hValPre : envGet (pPre ++ env) vVar = .int .w64 rtVal := by
                            simpa [pPre, List.append_assoc, rtVal, rb] using hEvV
                          let kTail (succeeded : Bool) : SepProp :=
                            wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                              (fun out _ => onExit out) rest
                              (.int .w64 (if succeeded then 0#64 else 1#64) ::
                               .int .w64 1#64 :: .int .w64 0#64 :: .bool succeeded ::
                               .int .w32 (rtVal.truncate 32) :: (pPre ++ env)) k
                          have hPrefWp :
                              wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                (fun out _ => onExit out) (pref ++ rest) env k ⊢
                              ⌜(match rn with | .sp => rb.spAligned | _ => true) = true ∧
                                MemWidth.W32.isAligned ea = true⌝ ∗
                              (∃ₛ fuel : Nat, exclFuel fuel ∗
                                ((ptsToUninit ea 4 ∗
                                    ∀ₛ ok : Bool,
                                      if ok then ptsTo ea .full newBs -∗ kTail true
                                      else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsToUninit ea 4 -∗ kTail false) ∨ₛ
                                 (∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = 4⌝ ∗ ptsTo ea .full oldBs ∗
                                    ∀ₛ ok : Bool,
                                      if ok then ptsTo ea .full newBs -∗ kTail true
                                      else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsTo ea .full oldBs -∗ kTail false))) := by
                            dsimp only [pref, muslStxr32Ops]
                            simp only [List.append_assoc]
                            rw [wpOps_append_erased, hWpB, wpOps_append_erased]
                            refine Entails.trans (by simpa only [List.append_assoc] using hWpSp)
                              (pure_sepConj_elim_left fun hSpOk => ?_)
                            rw [wpOps_append_erased]
                            refine Entails.trans (by simpa only [List.append_assoc] using hWpAl)
                              (pure_sepConj_elim_left fun hAlOk => ?_)
                            refine pure_sepConj_intro_left ⟨by cases rn <;> exact hSpOk, hAlOk⟩ ?_
                            have hEqApp : pAl ++ (pSp ++ (pB ++ env)) = (pAl ++ pSp ++ pB) ++ env := by
                              simp [List.append_assoc]
                            rw [hEqApp, wpOps_append_erased, hWpV]
                            have hEqPre : pV ++ ((pAl ++ pSp ++ pB) ++ env) = pPre ++ env := by
                              simp [pPre, List.append_assoc]
                            rw [hEqPre]
                            simp only [List.cons_append, List.nil_append]
                            rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                            simp only [evalCorePureOp, envGetList, List.map, hValPre, argAt,
                              List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
                            rw [arm64_wpOps_cons, arm64_wpOp_storeExcl_erased]
                            have hEaShift : (envGet (.int .w32 (rtVal.truncate 32) :: (pPre ++ env)) (eaVar + 1)).as64 = ea := by
                              change (envGet (pPre ++ env) eaVar).as64 = ea
                              rw [hEaPre]
                            have hEnc : Val.encodeLE .w32 (envGet (.int .w32 (rtVal.truncate 32) :: (pPre ++ env)) 0) = newBs := by
                              simpa [envGet, newBs] using val_encodeLE_w32_eq_encodeMemSizedPure rtVal
                            simp only [hEaShift, hEnc, MemW.bytes]
                            have hStat : ∀ ok : Bool,
                                wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                  (fun out _ => onExit out)
                                  (.pure (.const .w64 0#64) [] :: .pure (.const .w64 1#64) [] ::
                                   .pure (.select (.int .w64)) [2, 1, 0] :: rest)
                                  (.bool ok :: .int .w32 (rtVal.truncate 32) :: (pPre ++ env)) k = kTail ok := by
                              intro ok
                              rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                              simp only [evalCorePureOp]
                              rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                              simp only [evalCorePureOp]
                              rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                              simp only [evalCorePureOp, envGetList, List.map, argAt, Val.asBool,
                                envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                                Option.getD_some, kTail]
                              cases ok <;> simp [Val.ty]
                            refine sepExists_mono fun fuel => sepConj_mono_right _ (sepOr_elim ?_ ?_)
                            · refine Entails.trans (sepConj_mono_right _ (sepForall_mono fun ok => ?_))
                                (sepOr_intro_left _ _)
                              cases ok <;> simp only [↓reduceIte, Bool.false_eq_true, hStat] <;> exact Entails.refl _
                            · refine Entails.trans (sepExists_mono fun oldBs =>
                                sepConj_mono_right _ (sepConj_mono_right _ (sepForall_mono fun ok => ?_)))
                                (sepOr_intro_right _ _)
                              cases ok <;> simp only [↓reduceIte, Bool.false_eq_true, hStat] <;> exact Entails.refl _
                          refine Entails.trans (sepConj_mono_left _ hPrefWp) ?_
                          let StxrBody (fuel : Nat) := exclFuel fuel ∗
                            ((ptsToUninit ea 4 ∗
                                ∀ₛ ok : Bool,
                                  if ok then ptsTo ea .full newBs -∗ kTail true
                                  else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsToUninit ea 4 -∗ kTail false) ∨ₛ
                             (∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = 4⌝ ∗ ptsTo ea .full oldBs ∗
                                ∀ₛ ok : Bool,
                                  if ok then ptsTo ea .full newBs -∗ kTail true
                                  else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsTo ea .full oldBs -∗ kTail false))
                          refine Entails.trans
                            (Q := ⌜(match rn with | .sp => rb.spAligned | _ => true) = true ∧
                                MemWidth.W32.isAligned ea = true⌝ ∗
                              ((∃ₛ fuel : Nat, StxrBody fuel) ∗
                                (effErased ∗ ctx ∗ regsOwn rb ∗
                                  l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  tpidrOwn .discarded s.tpidrEl0 ∗
                                  PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                  retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
                            (by dsimp only [StxrBody, rb]; sep_perm)
                            (pure_sepConj_elim_left fun ⟨hSpOk, hAlOk⟩ => ?_)
                          refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
                            (sepExists_elim fun fuel => ?_)
                          refine Entails.trans
                            (Q := (effErased ∗ ctx ∗ StxrBody fuel ∗ regsOwn rb) ∗
                              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                tpidrOwn .discarded s.tpidrEl0 ∗
                                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s))
                            (by dsimp only [StxrBody, rb]; sep_perm) ?_
                          have hCodeWord : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ ∗
                              codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) :=
                            Entails.trans hCode (codeAtomLoaded_word_noReloc hOffAl hOffBnd hNoReloc hAlignAtom)
                          have hMp3 : ∀ {A B C D : SepProp}, ((A -∗ B -∗ C -∗ D) ∗ A ∗ B ∗ C) ⊢ D := fun {A B C D} =>
                            Entails.trans (Entails.of_eq (by sep_perm :
                              ((A -∗ B -∗ C -∗ D) ∗ A ∗ B ∗ C) = (((A -∗ B -∗ C -∗ D) ∗ A) ∗ B) ∗ C))
                              (Entails.trans
                                (sepConj_mono_left C (Entails.trans (sepConj_mono_left B (sepImp_mp _ _)) (sepImp_mp _ _)))
                                (sepImp_mp _ _))
                          have hStepReach :
                              Reaches onExit pc (ctx ∗ StxrBody fuel ∗ regsOwn rb)
                                (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
                                  ∃ₛ ok : Bool,
                                    regsOwn (rb.writeReg64 rs (if ok then 0#64 else 1#64)) ∗ kTail ok) := by
                            refine Reaches.mono_pre
                              (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx))
                                (sepConj_mono_left _ hCodeWord))) ?_
                            refine Reaches.mono_pre
                              (P' := ⌜pc.toNat % 4 = 0⌝ ∗
                                (((ptsToUninit ea 4 ∗
                                    ∀ₛ ok : Bool,
                                      if ok then ptsTo ea .full newBs -∗ kTail true
                                      else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsToUninit ea 4 -∗ kTail false) ∨ₛ
                                  (∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = 4⌝ ∗ ptsTo ea .full oldBs ∗
                                    ∀ₛ ok : Bool,
                                      if ok then ptsTo ea .full newBs -∗ kTail true
                                      else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsTo ea .full oldBs -∗ kTail false)) ∗
                                 (codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) ∗
                                  regsOwn rb ∗ exclFuel fuel ∗ ctx)))
                              (by dsimp only [StxrBody]; sep_perm)
                              (Reaches.pure_left fun hAlPc => ?_)
                            have hLenNew : newBs.length = MemWidth.W32.bytes := by
                              simp [newBs, AtomSep.encodeMemSizedPure, AsmCore.leBytes32, MemWidth.bytes]
                            have hWrite : ∀ m : AsmCore.Memory,
                                m.writeSized .W32 ea (rb.readReg64 rt) = m.writeBytes ea newBs :=
                              fun m => AtomSep.mem_writeSized_eq_writeBytes m ea .W32 (rb.readReg64 rt)
                            have hW32Zero : rb.writeReg .W32 rs 0#64 = rb.writeReg64 rs 0#64 := by
                              rw [writeReg_w32_eq_writeReg64_zeroExt]; rfl
                            have hW32One : rb.writeReg .W32 rs 1#64 = rb.writeReg64 rs 1#64 := by
                              rw [writeReg_w32_eq_writeReg64_zeroExt]; rfl
                            refine Reaches.mono_pre (by rw [sepOr_sepConj_left]; exact Entails.refl _)
                              (Reaches.or_left ?_ ?_)
                            · have hSt := Reaches.step_stxr_uninit (onExit := onExit) (pc := pc) (ea := ea)
                                (word := word32OfBytesLE atom.bytes off) (sz := .W32) (rel := rel)
                                (rs := rs) (rn := rn) (rt := rt) (rb := rb) (newBs := newBs) (k := fuel)
                                hAlPc hDec rfl (by cases rn <;> exact hSpOk) hAlOk hLenNew hWrite
                              refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
                                (Reaches.frame (ctx ∗ ∀ₛ ok : Bool,
                                  if ok then ptsTo ea .full newBs -∗ kTail true
                                  else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsToUninit ea 4 -∗ kTail false) hSt)
                              refine Entails.trans
                                (Q := ⌜pc' = pc + 4#64⌝ ∗
                                  (((regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel fuel) ∨ₛ
                                    (⌜0 < fuel⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗ ptsToUninit ea 4 ∗ exclFuel (fuel - 1))) ∗
                                   (ctx ∗ ∀ₛ ok : Bool,
                                     if ok then ptsTo ea .full newBs -∗ kTail true
                                     else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsToUninit ea 4 -∗ kTail false)))
                                (by sep_perm) (sepConj_mono_right _ ?_)
                              refine Entails.trans (by rw [sepOr_sepConj_left]; exact Entails.refl _) (sepOr_elim ?_ ?_)
                              · rw [hW32Zero]
                                refine Entails.trans ?_ (sepExists_intro _ true)
                                refine Entails.trans
                                  (Q := regsOwn (rb.writeReg64 rs 0#64) ∗
                                    (((∀ₛ ok : Bool,
                                        if ok then ptsTo ea .full newBs -∗ kTail true
                                        else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsToUninit ea 4 -∗ kTail false) ∗
                                      ptsTo ea .full newBs) ∗ (exclFuel fuel ∗ ctx)))
                                  (by sep_perm) ?_
                                refine sepConj_mono_right _ (Entails.trans (sepConj_elim_left _ _) ?_)
                                exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ true)) (sepImp_mp _ _)
                              · rw [hW32One]
                                refine Entails.trans ?_ (sepExists_intro _ false)
                                refine Entails.trans
                                  (Q := regsOwn (rb.writeReg64 rs 1#64) ∗
                                    (((∀ₛ ok : Bool,
                                        if ok then ptsTo ea .full newBs -∗ kTail true
                                        else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsToUninit ea 4 -∗ kTail false) ∗
                                      ⌜0 < fuel⌝ ∗ exclFuel (fuel - 1) ∗ ptsToUninit ea 4) ∗ ctx))
                                  (by sep_perm) ?_
                                refine sepConj_mono_right _ (Entails.trans (sepConj_elim_left _ _) ?_)
                                exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ false)) hMp3
                            · refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
                                (Reaches.exists_left fun oldBs => ?_)
                              refine Reaches.mono_pre
                                (P' := ⌜oldBs.length = 4⌝ ∗
                                  ((codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) ∗
                                    (regsOwn rb ∗ ptsTo ea .full oldBs ∗ exclFuel fuel)) ∗
                                   (ctx ∗ ∀ₛ ok : Bool,
                                     if ok then ptsTo ea .full newBs -∗ kTail true
                                     else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsTo ea .full oldBs -∗ kTail false)))
                                (by sep_perm) (Reaches.pure_left fun hLenOld => ?_)
                              have hSt := Reaches.step_stxr_ptsTo (onExit := onExit) (pc := pc) (ea := ea)
                                (word := word32OfBytesLE atom.bytes off) (sz := .W32) (rel := rel)
                                (rs := rs) (rn := rn) (rt := rt) (rb := rb) (oldBs := oldBs) (newBs := newBs) (k := fuel)
                                hAlPc hDec rfl (by cases rn <;> exact hSpOk) hAlOk hLenOld hLenNew hWrite
                              refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
                                (Reaches.frame (ctx ∗ ∀ₛ ok : Bool,
                                  if ok then ptsTo ea .full newBs -∗ kTail true
                                  else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsTo ea .full oldBs -∗ kTail false) hSt)
                              refine Entails.trans
                                (Q := ⌜pc' = pc + 4#64⌝ ∗
                                  (((regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel fuel) ∨ₛ
                                    (⌜0 < fuel⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗ ptsTo ea .full oldBs ∗ exclFuel (fuel - 1))) ∗
                                   (ctx ∗ ∀ₛ ok : Bool,
                                     if ok then ptsTo ea .full newBs -∗ kTail true
                                     else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsTo ea .full oldBs -∗ kTail false)))
                                (by sep_perm) (sepConj_mono_right _ ?_)
                              refine Entails.trans (by rw [sepOr_sepConj_left]; exact Entails.refl _) (sepOr_elim ?_ ?_)
                              · rw [hW32Zero]
                                refine Entails.trans ?_ (sepExists_intro _ true)
                                refine Entails.trans
                                  (Q := regsOwn (rb.writeReg64 rs 0#64) ∗
                                    (((∀ₛ ok : Bool,
                                        if ok then ptsTo ea .full newBs -∗ kTail true
                                        else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsTo ea .full oldBs -∗ kTail false) ∗
                                      ptsTo ea .full newBs) ∗ (exclFuel fuel ∗ ctx)))
                                  (by sep_perm) ?_
                                refine sepConj_mono_right _ (Entails.trans (sepConj_elim_left _ _) ?_)
                                exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ true)) (sepImp_mp _ _)
                              · rw [hW32One]
                                refine Entails.trans ?_ (sepExists_intro _ false)
                                refine Entails.trans
                                  (Q := regsOwn (rb.writeReg64 rs 1#64) ∗
                                    (((∀ₛ ok : Bool,
                                        if ok then ptsTo ea .full newBs -∗ kTail true
                                        else ⌜0 < fuel⌝ -∗ exclFuel (fuel - 1) -∗ ptsTo ea .full oldBs -∗ kTail false) ∗
                                      ⌜0 < fuel⌝ ∗ exclFuel (fuel - 1) ∗ ptsTo ea .full oldBs) ∗ ctx))
                                  (by sep_perm) ?_
                                refine sepConj_mono_right _ (Entails.trans (sepConj_elim_left _ _) ?_)
                                exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ false)) hMp3
                          have hWpStxr := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hStepReach)
                          let FrameR :=
                            l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                            tpidrOwn .discarded s.tpidrEl0 ∗
                            PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                            retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s
                          have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStxr) (wpAtEff_frame FrameR)
                          refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                          refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                            wpAtEff_bind
                          refine Entails.trans (sepConj_elim_right _ _) ?_
                          rw [sepConj_assoc]
                          refine pure_sepConj_elim_left fun hPc' => ?_
                          subst hPc'
                          refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
                            (sepExists_elim fun ok => ?_)
                          let pushedTail : List Val :=
                            [.int .w64 1#64, .int .w64 0#64, .bool ok, .int .w32 (rtVal.truncate 32)] ++ pPre
                          have hTailLen : pushedTail.length + 1 = totalShift := by
                            simp only [pushedTail, List.length_append, List.length_cons, List.length_nil,
                              totalShift, hLenPre]
                            omega
                          have hUpd' : checkGprWriteUpdate cc st rs
                              (LocMap.shift st.locMap (pushedTail.length + 1)) 0 = some lm1 := by
                            rw [hTailLen]; exact hUpd
                          have hRel := l1StepRel_of_gprWrite (tp := tp) (fs := fs) (tr := tr)
                            (v := if ok then 0#64 else 1#64) (pushedTail := pushedTail) hUpd' hMatch hSpEq hTlsEq
                          refine Entails.trans ?_ (hCont
                            (arm64ApplyRegs (rb.writeReg64 rs (if ok then 0#64 else 1#64)) s)
                            (.int .w64 (if ok then 0#64 else 1#64) :: (pushedTail ++ env)))
                          refine Entails.trans
                            (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                              (regsOwn (rb.writeReg64 rs (if ok then 0#64 else 1#64)) ∗
                                tpidrOwn .discarded s.tpidrEl0 ∗
                                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                              kTail ok)
                            (by dsimp only [FrameR]; sep_perm) ?_
                          refine sepConj_mono_right _ (sepConj_mono hRel ?_)
                          simp only [kTail, pushedTail, List.cons_append, List.nil_append]
                          exact Entails.refl _
  | _ => simp [checkMuslStxr32Insn] at hChk

/-- Soundness of `checkMuslAtomGotPair` (adjacent `relaxableGotPairAt`). -/
theorem checkMuslAtomGotPair_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hChk : checkMuslAtomGotPair atom cc hints off st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 8#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomGotPair at hChk
  split at hChk
  · rename_i sym rest
    cases hPair : relaxableGotPairAt atom off with
    | none => simp [hPair] at hChk
    | some p =>
        rcases p with ⟨rdBits, r1⟩
        simp only [hPair] at hChk
        cases hFind : hints.gotRefs.find? (fun g => (g.sym == sym) && (g.target == r1.target)) with
        | none => simp [hFind] at hChk
        | some desc =>
            simp only [hFind] at hChk
            let rd := Reg.fromZRBits (rdBits.setWidth 5)
            cases hUpd : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
            | none => simp [rd, hUpd] at hChk
            | some lm1 =>
                simp only [rd, hUpd, Option.some.injEq, Prod.mk.injEq] at hChk
                rcases hChk with ⟨rfl, rfl⟩
                have hMem := List.mem_of_find?_eq_some hFind
                have hPred := List.find?_some hFind
                simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                rcases hPred with ⟨hSymEq, hTgtEq⟩
                obtain ⟨hBase, _, hGot⟩ := hGotRefs desc hMem
                rw [hSymEq, hTgtEq] at hBase
                rw [hTgtEq] at hGot
                have hStep : Reaches onExit pc (ctx ∗ regsOwn (MachineRegs.ofState s))
                    (fun pc' => ⌜pc' = pc + 8#64⌝ ∗
                      regsOwn ((MachineRegs.ofState s).writeReg64 rd (pl.targetBase r1.target))) :=
                  Reaches.mono_pre (Entails.of_eq (by sep_perm))
                    (step_atom_gotPair hCode hGot hPair hAlignAtom
                      (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                        (Reaches.refl onExit (pc + 8#64) _)))
                have hWpEq : wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                    (fun out _ => onExit out) (.pure (.symAddr sym 0) [] :: rest) env k =
                    wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                      (fun out _ => onExit out) rest (.int .w64 (pl.targetBase r1.target) :: env) k := by
                  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                  have hZero : BitVec.ofInt 64 0 = 0#64 := rfl
                  simp only [evalCorePureOp, hZero, BitVec.add_zero, hBase]
                rw [hWpEq]
                exact wpAtEff_of_reaches_gprWrite (pushedTail := []) hUpd hStep hCont
  · cases hChk

/-- Soundness of `checkMuslAtomSingleAdrp` (standalone `.adrpHi21`). -/
theorem checkMuslAtomSingleAdrp_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hChk : checkMuslAtomSingleAdrp atom cc hints off st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomSingleAdrp at hChk
  split at hChk
  · rename_i sym symAddend mask rest
    split at hChk
    · rename_i hMask
      have hMaskEq : mask = ~~~0xfff#64 := beq_iff_eq.mp hMask
      subst hMaskEq
      cases hRel : relocSiteAt atom.relocs off with
      | none => simp [hRel] at hChk
      | some r =>
          simp only [hRel] at hChk
          let w0 := word32OfBytesLE atom.bytes off
          cases hCond : ((r.kind == .adrpHi21) && isStandaloneRelocOffset atom off &&
              ((w0 &&& 0x9f000000#32) == 0x90000000#32)) with
          | false => simp [w0, hCond] at hChk
          | true =>
              simp only [w0, hCond, ↓reduceIte] at hChk
              simp only [Bool.and_eq_true, beq_iff_eq] at hCond
              rcases hCond with ⟨⟨hKind, hStand⟩, hHdr⟩
              cases hFind : hints.dataRefs.find? (fun d =>
                  (d.sym == sym) && (d.symAddend == symAddend) &&
                  (d.target == r.target) && (d.addend == r.addend)) with
              | none => simp [hFind] at hChk
              | some desc =>
                  simp only [hFind] at hChk
                  let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
                  cases hUpd : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 0 with
                  | none => simp [rd, w0, hUpd] at hChk
                  | some lm1 =>
                      simp only [rd, w0, hUpd, Option.some.injEq, Prod.mk.injEq] at hChk
                      rcases hChk with ⟨rfl, rfl⟩
                      have hMem := List.mem_of_find?_eq_some hFind
                      have hPred := List.find?_some hFind
                      simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                      rcases hPred with ⟨⟨⟨hSymEq, hSymAddEq⟩, hTgtEq⟩, hAddEq⟩
                      have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend =
                          pl.resolveTarget r.target r.addend := by
                        rw [← hSymEq, ← hSymAddEq, ← hTgtEq, ← hAddEq]; exact hDataRefs desc hMem
                      have hStep : Reaches onExit pc (ctx ∗ regsOwn (MachineRegs.ofState s))
                          (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
                            regsOwn ((MachineRegs.ofState s).writeReg64 rd
                              (Arm64.Obj.pageOf (pl.resolveTarget r.target r.addend)))) :=
                        Reaches.mono_pre (Entails.of_eq (by sep_perm))
                          (step_atom_single_adrp hCode hRel hKind hStand hHdr hAlignAtom
                            (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                              (Reaches.refl onExit (pc + 4#64) _)))
                      have hWpEq :
                          wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                            (fun out _ => onExit out)
                            (.pure (.symAddr sym symAddend) [] ::
                             .pure (.const .w64 (~~~0xfff#64)) [] ::
                             .pure (.bin .and .w64) [1, 0] :: rest) env k =
                          wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                            (fun out _ => onExit out) rest
                            (.int .w64 (Arm64.Obj.pageOf (pl.resolveTarget r.target r.addend)) ::
                             .int .w64 (~~~0xfff#64) :: .int .w64 (pl.resolveTarget r.target r.addend) :: env) k := by
                        rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                        simp only [evalCorePureOp, hAddrEq]
                        rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                        simp only [evalCorePureOp]
                        rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                        rfl
                      rw [hWpEq]
                      exact wpAtEff_of_reaches_gprWrite
                        (pushedTail := [.int .w64 (~~~0xfff#64), .int .w64 (pl.resolveTarget r.target r.addend)])
                        hUpd hStep hCont
    · cases hChk
  · cases hChk

/-- Soundness of `checkMuslAtomSingleAdrpGot` (standalone `.adrGotPage`). -/
theorem checkMuslAtomSingleAdrpGot_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hChk : checkMuslAtomSingleAdrpGot atom cc hints off st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomSingleAdrpGot at hChk
  split at hChk
  · rename_i gotPageSym rest
    cases hRel : relocSiteAt atom.relocs off with
    | none => simp [hRel] at hChk
    | some r =>
        simp only [hRel] at hChk
        let w0 := word32OfBytesLE atom.bytes off
        cases hCond : ((r.kind == .adrGotPage) && isStandaloneRelocOffset atom off &&
            ((w0 &&& 0x9f000000#32) == 0x90000000#32)) with
        | false => simp [w0, hCond] at hChk
        | true =>
            simp only [w0, hCond, ↓reduceIte] at hChk
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨hKind, hStand⟩, hHdr⟩
            cases hFind : hints.gotRefs.find? (fun g =>
                (g.gotPageSym == gotPageSym) && (g.target == r.target)) with
            | none => simp [hFind] at hChk
            | some desc =>
                simp only [hFind] at hChk
                let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
                cases hUpd : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
                | none => simp [rd, w0, hUpd] at hChk
                | some lm1 =>
                    simp only [rd, w0, hUpd, Option.some.injEq, Prod.mk.injEq] at hChk
                    rcases hChk with ⟨rfl, rfl⟩
                    have hMem := List.mem_of_find?_eq_some hFind
                    have hPred := List.find?_some hFind
                    simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                    rcases hPred with ⟨hGpEq, hTgtEq⟩
                    obtain ⟨_, hPage, _⟩ := hGotRefs desc hMem
                    rw [hGpEq, hTgtEq] at hPage
                    have hStep : Reaches onExit pc (ctx ∗ regsOwn (MachineRegs.ofState s))
                        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
                          regsOwn ((MachineRegs.ofState s).writeReg64 rd
                            (Arm64.Obj.pageOf (pl.gotSlot r.target)))) :=
                      Reaches.mono_pre (Entails.of_eq (by sep_perm))
                        (step_atom_single_adrpGot hCode hRel hKind hStand hHdr hAlignAtom
                          (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                            (Reaches.refl onExit (pc + 4#64) _)))
                    have hWpEq : wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                        (fun out _ => onExit out) (.pure (.symAddr gotPageSym 0) [] :: rest) env k =
                        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                          (fun out _ => onExit out) rest
                          (.int .w64 (Arm64.Obj.pageOf (pl.gotSlot r.target)) :: env) k := by
                      rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                      have hZero : BitVec.ofInt 64 0 = 0#64 := rfl
                      simp only [evalCorePureOp, hZero, BitVec.add_zero, hPage]
                    rw [hWpEq]
                    exact wpAtEff_of_reaches_gprWrite (pushedTail := []) hUpd hStep hCont
  · cases hChk

/-- Soundness of `checkMuslAtomSingleAddLo12` (standalone `.addLo12`). -/
theorem checkMuslAtomSingleAddLo12_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hChk : checkMuslAtomSingleAddLo12 atom cc hints off st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomSingleAddLo12 at hChk
  split at hChk
  · rename_i sym symAddend more
    cases hRel : relocSiteAt atom.relocs off with
    | none => simp [hRel] at hChk
    | some r =>
        simp only [hRel] at hChk
        let w0 := word32OfBytesLE atom.bytes off
        let rd := Reg.fromSPBits (w0.extractLsb' 0 5)
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        cases hCond : ((r.kind == .addLo12) && isStandaloneRelocOffset atom off &&
            ((w0 &&& 0xffc00000#32) == 0x91000000#32)) with
        | false => simp [w0, hCond] at hChk
        | true =>
            simp only [w0, hCond, ↓reduceIte] at hChk
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨hKind, hStand⟩, hHdr⟩
            cases hFind : hints.dataRefs.find? (fun d =>
                (d.sym == sym) && (d.symAddend == symAddend) &&
                (d.target == r.target) && (d.addend == r.addend)) with
            | none => simp [hFind] at hChk
            | some desc =>
                simp only [hFind] at hChk
                cases hRnGpr : arm64GprLoc? rn with
                | none => simp [rn, w0, hRnGpr] at hChk
                | some rnLoc =>
                    simp only [rn, w0, hRnGpr] at hChk
                    cases hRnLk : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
                    | none => simp [hRnLk] at hChk
                    | some rnVar =>
                        simp only [hRnLk] at hChk
                        cases hPref : matchExactOpsPrefix (muslLo12AddrOps sym symAddend rnVar)
                            (.pure (.symAddr sym symAddend) [] :: more) with
                        | none => simp [hPref] at hChk
                        | some rest =>
                            simp only [hPref] at hChk
                            cases hUpd : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 4) 0 with
                            | none => simp [rd, w0, hUpd] at hChk
                            | some lm1 =>
                                simp only [rd, w0, hUpd, Option.some.injEq, Prod.mk.injEq] at hChk
                                rcases hChk with ⟨rfl, rfl⟩
                                have hMem := List.mem_of_find?_eq_some hFind
                                have hPred := List.find?_some hFind
                                simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                                rcases hPred with ⟨⟨⟨hSymEq, hSymAddEq⟩, hTgtEq⟩, hAddEq⟩
                                have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend =
                                    pl.resolveTarget r.target r.addend := by
                                  rw [← hSymEq, ← hSymAddEq, ← hTgtEq, ← hAddEq]; exact hDataRefs desc hMem
                                rw [matchExactOpsPrefix_sound hPref, wpOps_append_erased]
                                have hStep : Reaches onExit pc (ctx ∗ regsOwn (MachineRegs.ofState s))
                                    (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
                                      regsOwn ((MachineRegs.ofState s).writeReg64 rd
                                        ((MachineRegs.ofState s).readReg64 rn +
                                          Arm64.Obj.lo12Of (pl.resolveTarget r.target r.addend)))) :=
                                  Reaches.mono_pre (Entails.of_eq (by sep_perm))
                                    (step_atom_single_addLo12 hCode hRel hKind hStand hHdr hAlignAtom
                                      (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                                        (Reaches.refl onExit (pc + 4#64) _)))
                                have hMatchPull :
                                    L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
                                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ⊢
                                    ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s⌝ ∗
                                    L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
                                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s := by
                                  rw [l1StepRel_unpack]
                                  exact pure_sepConj_elim_left fun hAll =>
                                    pure_sepConj_intro_left hAll.1 (pure_sepConj_intro_left hAll (Entails.refl _))
                                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hMatchPull)) ?_
                                refine Entails.trans
                                  (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s⌝ ∗
                                    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
                                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                                      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                        (fun out _ => onExit out) (muslLo12AddrOps sym symAddend rnVar) env
                                        (fun env' => wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                          (fun out _ => onExit out) rest env' k)))
                                  (by sep_perm) (pure_sepConj_elim_left fun hMatch => ?_)
                                have hRnEnv : envGet env rnVar = .int .w64 ((MachineRegs.ofState s).readReg64 rn) := by
                                  have h0 := hMatch rnLoc rnVar hRnLk
                                  rw [readLoc_gpr_eq_readReg64 s rn rnLoc hRnGpr] at h0; exact h0.symm
                                rw [eval_lo12AddrOps hRnEnv, hAddrEq]
                                have hLo12 : pl.resolveTarget r.target r.addend &&& 0xfff#64 =
                                    Arm64.Obj.lo12Of (pl.resolveTarget r.target r.addend) := rfl
                                rw [hLo12]
                                exact wpAtEff_of_reaches_gprWrite
                                  (pushedTail := [.int .w64 (Arm64.Obj.lo12Of (pl.resolveTarget r.target r.addend)),
                                    .int .w64 0xfff#64, .int .w64 (pl.resolveTarget r.target r.addend)])
                                  hUpd hStep hCont
  · cases hChk

/-- Soundness of `checkMuslAtomSingleGotLdr` (standalone `.ld64GotLo12Nc`). -/
theorem checkMuslAtomSingleGotLdr_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hGotRefs : ∀ (desc : MuslGotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hChk : checkMuslAtomSingleGotLdr atom cc hints off st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomSingleGotLdr at hChk
  split at hChk
  · rename_i gotPageSym rnCmpVar sym rest
    cases hRel : relocSiteAt atom.relocs off with
    | none => simp [hRel] at hChk
    | some r =>
        simp only [hRel] at hChk
        let w0 := word32OfBytesLE atom.bytes off
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
        cases hCond : ((r.kind == .ld64GotLo12Nc) && isStandaloneRelocOffset atom off &&
            ((w0 &&& 0xffc00000#32) == 0xf9400000#32)) with
        | false => simp [w0, hCond] at hChk
        | true =>
            simp only [w0, hCond, ↓reduceIte] at hChk
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨hKind, hStand⟩, hHdr⟩
            cases hFind : hints.gotRefs.find? (fun g =>
                (g.sym == sym) && (g.gotPageSym == gotPageSym) && (g.target == r.target)) with
            | none => simp [hFind] at hChk
            | some desc =>
                simp only [hFind] at hChk
                cases hRnGpr : arm64GprLoc? rn with
                | none => simp [rn, w0, hRnGpr] at hChk
                | some rnLoc =>
                    simp only [rn, w0, hRnGpr] at hChk
                    cases hRnLk : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
                    | none => simp [hRnLk] at hChk
                    | some rnVar =>
                        simp only [hRnLk] at hChk
                        cases hCmpEq : (rnCmpVar == rnVar + 1) with
                        | false => simp [hCmpEq] at hChk
                        | true =>
                            simp only [hCmpEq, ↓reduceIte] at hChk
                            have hCmp : rnCmpVar = rnVar + 1 := beq_iff_eq.mp hCmpEq
                            subst hCmp
                            cases hUpd : checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 3) 0 with
                            | none => simp [rt, w0, hUpd] at hChk
                            | some lm1 =>
                                simp only [rt, w0, hUpd, Option.some.injEq, Prod.mk.injEq] at hChk
                                rcases hChk with ⟨rfl, rfl⟩
                                have hMem := List.mem_of_find?_eq_some hFind
                                have hPred := List.find?_some hFind
                                simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                                rcases hPred with ⟨⟨hSymEq, hGpEq⟩, hTgtEq⟩
                                obtain ⟨hBase, hPage, hGot⟩ := hGotRefs desc hMem
                                rw [hSymEq, hTgtEq] at hBase
                                rw [hGpEq, hTgtEq] at hPage
                                rw [hTgtEq] at hGot
                                have hRnNeSp : rn ≠ .sp := by
                                  intro hc; rw [hc] at hRnGpr; simp [arm64GprLoc?] at hRnGpr
                                have hMatchPull :
                                    L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
                                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ⊢
                                    ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s⌝ ∗
                                    L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
                                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s := by
                                  rw [l1StepRel_unpack]
                                  exact pure_sepConj_elim_left fun hAll =>
                                    pure_sepConj_intro_left hAll.1 (pure_sepConj_intro_left hAll (Entails.refl _))
                                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hMatchPull)) ?_
                                refine Entails.trans
                                  (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s⌝ ∗
                                    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
                                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                                      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                        (fun out _ => onExit out)
                                        (.pure (.symAddr gotPageSym 0) [] ::
                                         .pure (.cmp .eq .w64) [rnVar + 1, 0] ::
                                         .assert 0 ::
                                         .pure (.symAddr sym 0) [] :: rest) env k))
                                  (by sep_perm) (pure_sepConj_elim_left fun hMatch => ?_)
                                have hRnEnv : envGet env rnVar = .int .w64 ((MachineRegs.ofState s).readReg64 rn) := by
                                  have h0 := hMatch rnLoc rnVar hRnLk
                                  rw [readLoc_gpr_eq_readReg64 s rn rnLoc hRnGpr] at h0; exact h0.symm
                                let gpAddr := Arm64.Obj.pageOf (pl.gotSlot r.target)
                                let b := ((MachineRegs.ofState s).readReg64 rn == gpAddr)
                                have hZero : BitVec.ofInt 64 0 = 0#64 := rfl
                                have hGpVal : envCtx.symAddr gotPageSym + BitVec.ofInt 64 0 = gpAddr := by
                                  simp only [hZero, BitVec.add_zero, hPage, gpAddr]
                                have hSymVal : envCtx.symAddr sym + BitVec.ofInt 64 0 =
                                    pl.targetBase r.target := by
                                  simp only [hZero, BitVec.add_zero, hBase]
                                have hRnShift : envGet (.int .w64 gpAddr :: env) (rnVar + 1) =
                                    .int .w64 ((MachineRegs.ofState s).readReg64 rn) := by
                                  simpa [envGet] using hRnEnv
                                have hWp2 :
                                    wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                      (fun out _ => onExit out)
                                      (.pure (.symAddr gotPageSym 0) [] ::
                                       .pure (.cmp .eq .w64) [rnVar + 1, 0] ::
                                       .assert 0 ::
                                       .pure (.symAddr sym 0) [] :: rest) env k =
                                    wpOp arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                      (fun out _ => onExit out) (.assert 0)
                                      (.bool b :: .int .w64 gpAddr :: env)
                                      (fun env' => wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                        (fun out _ => onExit out) (.pure (.symAddr sym 0) [] :: rest) env' k) := by
                                  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                                  simp only [evalCorePureOp, hGpVal]
                                  rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                                  simp only [evalCorePureOp, envGetList, List.map, hRnShift]
                                  simp only [argAt, Val.asInt, evalCmpPred, envGet, List.getD,
                                    List.getElem?_cons_zero, List.getElem?_cons_succ,
                                    Option.getD_some, ↓reduceDIte, b]
                                  rfl
                                rw [hWp2]
                                cases hb : b with
                                | false =>
                                    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                                      (arm64_wpOp_assert_false envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                        (fun out _ => onExit out) 0 _ _ (by simp [envGet, Val.asBool])))) ?_
                                    refine Entails.trans
                                      (Q := ⌜False⌝ ∗ (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
                                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s))
                                      (by sep_perm) (pure_sepConj_elim_left False.elim)
                                | true =>
                                    rw [arm64_wpOp_assert_true envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                      (fun out _ => onExit out) 0 _ _ (by simp [envGet, Val.asBool])]
                                    have hBaseReg : (MachineRegs.ofState s).readReg64 rn = gpAddr :=
                                      beq_iff_eq.mp hb
                                    have hWp3 :
                                        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                          (fun out _ => onExit out) (.pure (.symAddr sym 0) [] :: rest)
                                          (.bool true :: .int .w64 gpAddr :: env) k =
                                        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                          (fun out _ => onExit out) rest
                                          (.int .w64 (pl.targetBase r.target) :: .bool true :: .int .w64 gpAddr :: env) k := by
                                      rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                                      simp only [evalCorePureOp, hSymVal]
                                    rw [hWp3]
                                    have hStep : Reaches onExit pc (ctx ∗ regsOwn (MachineRegs.ofState s))
                                        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
                                          regsOwn ((MachineRegs.ofState s).writeReg64 rt (pl.targetBase r.target))) :=
                                      Reaches.mono_pre (Entails.of_eq (by sep_perm))
                                        (step_atom_single_gotLdr hCode hGot hRel hKind hStand hHdr
                                          hRnNeSp hBaseReg hAlignAtom
                                          (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                                            (Reaches.refl onExit (pc + 4#64) _)))
                                    exact wpAtEff_of_reaches_gprWrite
                                      (pushedTail := [.bool true, .int .w64 gpAddr])
                                      hUpd hStep hCont
  · cases hChk

/-- Soundness of `checkMuslAtomSingleLdstLo12` (standalone `.ldst{8,16,32,64}Lo12`). -/
theorem checkMuslAtomSingleLdstLo12_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hChk : checkMuslAtomSingleLdstLo12 atom cc hints off st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomSingleLdstLo12 at hChk
  split at hChk
  · rename_i sym symAddend more
    cases hRel : relocSiteAt atom.relocs off with
    | none => simp [hRel] at hChk
    | some r =>
        simp only [hRel] at hChk
        cases hScale : lo12RelocScale? r.kind with
        | none => simp [hScale] at hChk
        | some scale =>
            simp only [hScale] at hChk
            let w0 := word32OfBytesLE atom.bytes off
            cases hMemOp : muslLo12MemOp? scale w0 with
            | none => simp [w0, hMemOp] at hChk
            | some quad =>
                rcases quad with ⟨isLoad, sz, rt, rn⟩
                simp only [w0, hMemOp] at hChk
                cases hFind : hints.dataRefs.find? (fun d =>
                    (d.sym == sym) && (d.symAddend == symAddend) &&
                    (d.target == r.target) && (d.addend == r.addend)) with
                | none => simp [hFind] at hChk
                | some desc =>
                    simp only [hFind] at hChk
                    cases hRnGpr : arm64GprLoc? rn with
                    | none => simp [hRnGpr] at hChk
                    | some rnLoc =>
                        simp only [hRnGpr] at hChk
                        cases hRnLk : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
                        | none => simp [hRnLk] at hChk
                        | some rnVar =>
                            simp only [hRnLk] at hChk
                            have hMem := List.mem_of_find?_eq_some hFind
                            have hPred := List.find?_some hFind
                            simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                            rcases hPred with ⟨⟨⟨hSymEq, hSymAddEq⟩, hTgtEq⟩, hAddEq⟩
                            have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend =
                                pl.resolveTarget r.target r.addend := by
                              rw [← hSymEq, ← hSymAddEq, ← hTgtEq, ← hAddEq]; exact hDataRefs desc hMem
                            let target := pl.resolveTarget r.target r.addend
                            obtain ⟨hDecLo12, ⟨rnIdx, hRnEq⟩⟩ := muslLo12MemOp?_decode hMemOp target
                            let addrOps := muslLo12AddrOps sym symAddend rnVar
                            cases isLoad with
                            | true =>
                                simp only [↓reduceIte] at hChk hDecLo12
                                cases hPref : matchExactOpsPrefix (addrOps ++ (muslLo12LoadTailOps sz).1)
                                    (.pure (.symAddr sym symAddend) [] :: more) with
                                | none => simp [addrOps, hPref] at hChk
                                | some rest =>
                                    simp only [addrOps, hPref] at hChk
                                    cases hUpd : checkGprWriteUpdate cc st rt
                                        (LocMap.shift st.locMap (4 + (muslLo12LoadTailOps sz).2)) 0 with
                                    | none => simp [hUpd] at hChk
                                    | some lm1 =>
                                        simp only [hUpd, Option.some.injEq, Prod.mk.injEq] at hChk
                                        rcases hChk with ⟨rfl, rfl⟩
                                        rw [matchExactOpsPrefix_sound hPref, List.append_assoc, wpOps_append_erased,
                                          l1StepRel_unpack]
                                        refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_erased) ?_
                                        refine Entails.trans
                                          (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                              s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                            (wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                                (fun out _ => onExit out) addrOps env
                                                (fun e1 => wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                                  (fun out _ => onExit out) ((muslLo12LoadTailOps sz).1 ++ rest) e1 k) ∗
                                              (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                                                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                                tpidrOwn .discarded s.tpidrEl0 ∗
                                                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
                                          (by sep_perm)
                                          (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                                        let rb := MachineRegs.ofState s
                                        have hRnEnv : envGet env rnVar = .int .w64 (rb.readReg64 rn) := by
                                          have h0 := hMatch rnLoc rnVar hRnLk
                                          rw [readLoc_gpr_eq_readReg64 s rn rnLoc hRnGpr] at h0; exact h0.symm
                                        rw [eval_lo12AddrOps hRnEnv, hAddrEq]
                                        let lo12 := target &&& 0xfff#64
                                        let ea := rb.readReg64 rn + lo12
                                        let pAddr : List Val := [.int .w64 ea, .int .w64 lo12, .int .w64 0xfff#64, .int .w64 target]
                                        have hPull := lo12LoadTail_pull (envCtx := envCtx)
                                          (cfg := { tlsBase := tp }) (ab := fs.ab)
                                          (onExit := fun out _ => onExit out) (sz := sz) (ea := ea)
                                          (pAddr := pAddr) (rest_env := env) (rest := rest) (k := k) rfl rfl
                                        let BaseR :=
                                          effErased ∗ ctx ∗ regsOwn rb ∗
                                          l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                          tpidrOwn .discarded s.tpidrEl0 ∗
                                          PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                          retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s
                                        let kPost (bs : List (BitVec 8)) : SepProp :=
                                          ∃ₛ pushedTail : List Val,
                                            ⌜pushedTail.length + 1 = 4 + (muslLo12LoadTailOps sz).2⌝ ∗
                                            wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                              (fun out _ => onExit out) rest
                                              (.int .w64 (AtomSep.decodeMemSizedPure sz false bs 0) :: (pushedTail ++ env)) k
                                        have hPts : ∀ (dq : Dfrac) (bs : List (BitVec 8)), bs.length = sz.bytes →
                                            (BaseR ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ kPost bs)) ⊢
                                              WpAtEff (fun out _ => onExit out) pc cont := by
                                          intro dq bs hLenBs
                                          let loadVal := AtomSep.decodeMemSizedPure sz false bs 0
                                          let Kwand := ptsTo ea dq bs -∗ kPost bs
                                          let FrameR :=
                                            l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                            tpidrOwn .discarded s.tpidrEl0 ∗
                                            PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                            retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                            Kwand
                                          refine Entails.trans
                                            (Q := (effErased ∗ ctx ∗ regsOwn rb ∗ ptsTo ea dq bs) ∗ FrameR)
                                            (by dsimp only [BaseR, FrameR, Kwand, kPost, loadVal, rb]; sep_perm) ?_
                                          let inst := Instr.ldr (memWidthToRegWidth sz) sz false rt (.Offset rn lo12)
                                          have hSpAl : checkMemSPAligned inst rb = true := by
                                            simp only [inst, checkMemSPAligned, checkAddrSPAlignedPure,
                                              _root_.Arm64.AddrMode.baseReg, checkRegSPAlignedPure, hRnEq]
                                          have hAddr : evalMemReadAddr? pc inst rb = some (ea, sz.bytes) := by
                                            simp only [inst, evalMemReadAddr?, evalAddrModePure, ea, lo12]
                                          have hFin : evalMemReadFinish? pc inst rb bs =
                                              some (pc + 4#64, rb.writeReg64 rt loadVal) := by
                                            have hW := ldr_writeReg_eq_writeReg64_unsigned sz rb rt bs
                                            cases sz <;>
                                              (dsimp only [inst, evalMemReadFinish?, evalAddrModePure,
                                                applyAddrWritebackPure, loadVal]; rw [hW])
                                          have hStep : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo ea dq bs)
                                              (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn (rb.writeReg64 rt loadVal) ∗ ptsTo ea dq bs) :=
                                            Reaches.mono_pre (Entails.of_eq (by sep_perm))
                                              (step_atom_ldstLo12_memRead (R := emp) (dq := dq)
                                                hCode hRel hScale hAlignAtom hDecLo12
                                                hSpAl hAddr hLenBs hFin
                                                (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _)
                                                  (Entails.of_eq (by sep_perm)))
                                                  (Reaches.refl onExit (pc + 4#64) _)))
                                          have hWpStep := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hStep)
                                          have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
                                          refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                                          refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                                            wpAtEff_bind
                                          refine Entails.trans (sepConj_elim_right _ _) ?_
                                          rw [sepConj_assoc]
                                          refine pure_sepConj_elim_left fun hPc' => ?_
                                          subst hPc'
                                          refine Entails.trans
                                            (Q := (Kwand ∗ ptsTo ea dq bs) ∗
                                              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                                regsOwn (rb.writeReg64 rt loadVal) ∗
                                                tpidrOwn .discarded s.tpidrEl0 ∗
                                                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s))
                                            (by dsimp only [FrameR]; sep_perm) ?_
                                          refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
                                          refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
                                            (sepExists_elim fun pushedTail => ?_)
                                          refine Entails.trans
                                            (Q := ⌜pushedTail.length + 1 = 4 + (muslLo12LoadTailOps sz).2⌝ ∗
                                              (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                                (regsOwn (rb.writeReg64 rt loadVal) ∗
                                                  tpidrOwn .discarded s.tpidrEl0 ∗
                                                  PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                  retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                                wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                                  (fun out _ => onExit out) rest (.int .w64 loadVal :: (pushedTail ++ env)) k))
                                            (by dsimp only [kPost, loadVal]; sep_perm) (pure_sepConj_elim_left fun hLenTail => ?_)
                                          have hUpd' : checkGprWriteUpdate cc st rt
                                              (LocMap.shift st.locMap (pushedTail.length + 1)) 0 = some lm1 := by
                                            rw [hLenTail]; exact hUpd
                                          have hRel' := l1StepRel_of_gprWrite (tp := tp) (fs := fs) (tr := tr)
                                            (v := loadVal) (pushedTail := pushedTail) hUpd' hMatch hSpEq hTlsEq
                                          refine Entails.trans ?_ (hCont (arm64ApplyRegs (rb.writeReg64 rt loadVal) s)
                                            (.int .w64 loadVal :: (pushedTail ++ env)))
                                          exact sepConj_mono_right _ (sepConj_mono_left _ hRel')
                                        refine Entails.trans (sepConj_mono_left _ hPull) ?_
                                        refine Entails.trans (by rw [sepOr_sepConj_left]; exact Entails.refl _)
                                          (sepOr_elim ?_ ?_)
                                        · refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
                                            (sepExists_elim fun dq => ?_)
                                          refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
                                            (sepExists_elim fun bs => ?_)
                                          refine Entails.trans
                                            (Q := ⌜bs.length = sz.bytes⌝ ∗ (BaseR ∗ ptsTo ea dq bs ∗ (ptsTo ea dq bs -∗ kPost bs)))
                                            (by dsimp only [BaseR, kPost, rb]; sep_perm)
                                            (pure_sepConj_elim_left fun hLenBs => hPts dq bs hLenBs)
                                        · refine Entails.trans
                                            (Q := ptsToUninit ea sz.bytes ∗
                                              (BaseR ∗ ∀ₛ bs : List (BitVec 8),
                                                ⌜bs.length = sz.bytes⌝ -∗ ptsTo ea .full bs -∗ kPost bs))
                                            (by dsimp only [BaseR, kPost, rb]; sep_perm) ?_
                                          refine AtomSep.Effects.WpAtEff.materialize_uninit ea sz.bytes fun bs hLenBs => ?_
                                          have hInst := sepForall_elim
                                            (fun bs' : List (BitVec 8) => ⌜bs'.length = sz.bytes⌝ -∗ ptsTo ea .full bs' -∗ kPost bs') bs
                                          have hWand :
                                              (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = sz.bytes⌝ -∗ ptsTo ea .full bs' -∗ kPost bs') ⊢
                                                (ptsTo ea .full bs -∗ kPost bs) :=
                                            Entails.trans (pure_sepConj_intro_right hLenBs hInst) (sepImp_mp _ _)
                                          refine Entails.trans
                                            (Q := BaseR ∗ ptsTo ea .full bs ∗
                                              (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = sz.bytes⌝ -∗ ptsTo ea .full bs' -∗ kPost bs'))
                                            (by sep_perm) ?_
                                          exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hWand))
                                            (hPts .full bs hLenBs)
                            | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hChk hDecLo12
                                cases hLkV : lookupRegOps (LocMap.shift st.locMap 4) rt with
                                | none => simp [hLkV] at hChk
                                | some tV =>
                                    rcases tV with ⟨vOps, kv, vVar⟩
                                    simp only [hLkV] at hChk
                                    cases hPref : matchExactOpsPrefix (addrOps ++ (muslLo12StoreTailOps sz vOps kv vVar).1)
                                        (.pure (.symAddr sym symAddend) [] :: more) with
                                    | none => simp [addrOps, hPref] at hChk
                                    | some rest =>
                                        simp only [addrOps, hPref, Option.some.injEq, Prod.mk.injEq] at hChk
                                        rcases hChk with ⟨rfl, rfl⟩
                                        rw [matchExactOpsPrefix_sound hPref, List.append_assoc, wpOps_append_erased,
                                          l1StepRel_unpack]
                                        refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_erased) ?_
                                        refine Entails.trans
                                          (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                              s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                            (wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                                (fun out _ => onExit out) addrOps env
                                                (fun e1 => wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                                  (fun out _ => onExit out)
                                                  ((muslLo12StoreTailOps sz vOps kv vVar).1 ++ rest) e1 k) ∗
                                              (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                                                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                                tpidrOwn .discarded s.tpidrEl0 ∗
                                                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
                                          (by sep_perm)
                                          (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                                        let rb := MachineRegs.ofState s
                                        have hRnEnv : envGet env rnVar = .int .w64 (rb.readReg64 rn) := by
                                          have h0 := hMatch rnLoc rnVar hRnLk
                                          rw [readLoc_gpr_eq_readReg64 s rn rnLoc hRnGpr] at h0; exact h0.symm
                                        rw [eval_lo12AddrOps hRnEnv, hAddrEq]
                                        let lo12 := target &&& 0xfff#64
                                        let ea := rb.readReg64 rn + lo12
                                        let pAddr : List Val := [.int .w64 ea, .int .w64 lo12, .int .w64 0xfff#64, .int .w64 target]
                                        have hMatch4 := envMatches_shift_list (pushed := pAddr) hMatch
                                        obtain ⟨pV, hLenV, hEvV, hWpVAll⟩ := lookupRegOps_eval hLkV hMatch4
                                        have hPull := lo12StoreTail_pull (envCtx := envCtx)
                                          (cfg := { tlsBase := tp }) (ab := fs.ab)
                                          (onExit := fun out _ => onExit out) (sz := sz) (ea := ea)
                                          (rtVal := rb.readReg64 rt) (pAddr := pAddr) (pV := pV)
                                          (rest_env := env) (rest := rest) (k := k) rfl rfl hLenV hEvV
                                          (hWpVAll envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out))
                                        refine Entails.trans (sepConj_mono_left _ hPull) ?_
                                        refine Entails.trans (bupd_frame_r _ _) (wpAtEff_bupd_elim ?_)
                                        refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _
                                          (wpWritable_to_uninit ea sz.bytes))) ?_
                                        refine Entails.trans (sepConj_mono_left _ (bupd_frame_r _ _)) ?_
                                        refine Entails.trans (bupd_frame_r _ _) (wpAtEff_bupd_elim ?_)
                                        let newBs := AtomSep.encodeMemSizedPure sz (rb.readReg64 rt)
                                        let inst := Instr.str sz rt (.Offset rn lo12)
                                        have hSpAl : checkMemSPAligned inst rb = true := by
                                          simp only [inst, checkMemSPAligned, checkAddrSPAlignedPure,
                                            _root_.Arm64.AddrMode.baseReg, checkRegSPAlignedPure, hRnEq]
                                        have hWr : evalMemWrite? pc inst rb = some (ea, newBs, pc + 4#64, rb) := by
                                          simp only [inst, evalMemWrite?, evalAddrModePure,
                                            applyAddrWritebackPure, ea, lo12, newBs]
                                        have hLenNew : newBs.length = sz.bytes := by
                                          cases sz <;> simp [newBs, AtomSep.encodeMemSizedPure, AsmCore.leBytes64,
                                            AsmCore.leBytes32, AsmCore.leBytes16, MemWidth.bytes]
                                        have hStep : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit ea sz.bytes)
                                            (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb ∗ ptsTo ea .full newBs) := by
                                          rw [← hLenNew]
                                          exact Reaches.mono_pre (Entails.of_eq (by sep_perm))
                                            (step_atom_ldstLo12_memWrite_uninit (R := emp) hCode hRel hScale hAlignAtom
                                              hDecLo12 hSpAl hWr
                                              (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _)
                                                (Entails.of_eq (by sep_perm)))
                                                (Reaches.refl onExit (pc + 4#64) _)))
                                        have hWpStep := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hStep)
                                        let Kwand := ptsTo ea .full newBs -∗ ∃ₛ pTail : List Val,
                                          ⌜pTail.length = 4 + (muslLo12StoreTailOps sz vOps kv vVar).2⌝ ∗
                                          wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                            (fun out _ => onExit out) rest (pTail ++ env) k
                                        let FrameR :=
                                          l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                          tpidrOwn .discarded s.tpidrEl0 ∗
                                          PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                          retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                          Kwand
                                        refine Entails.trans
                                          (Q := (effErased ∗ ctx ∗ regsOwn rb ∗ ptsToUninit ea sz.bytes) ∗ FrameR)
                                          (by dsimp only [FrameR, Kwand, newBs, rb]; sep_perm) ?_
                                        have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
                                        refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                                        refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                                          wpAtEff_bind
                                        refine Entails.trans (sepConj_elim_right _ _) ?_
                                        rw [sepConj_assoc]
                                        refine pure_sepConj_elim_left fun hPc' => ?_
                                        subst hPc'
                                        refine Entails.trans
                                          (Q := (Kwand ∗ ptsTo ea .full newBs) ∗
                                            (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                              regsOwn rb ∗ tpidrOwn .discarded s.tpidrEl0 ∗
                                              PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                              retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s))
                                          (by dsimp only [FrameR]; sep_perm) ?_
                                        refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
                                        refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
                                          (sepExists_elim fun pTail => ?_)
                                        refine Entails.trans
                                          (Q := ⌜pTail.length = 4 + (muslLo12StoreTailOps sz vOps kv vVar).2⌝ ∗
                                            (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                              (regsOwn rb ∗ tpidrOwn .discarded s.tpidrEl0 ∗
                                                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                              wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                                                (fun out _ => onExit out) rest (pTail ++ env) k))
                                          (by sep_perm) (pure_sepConj_elim_left fun hLenTail => ?_)
                                        have hMatchTail : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                            (LocMap.shift st.locMap (4 + (muslLo12StoreTailOps sz vOps kv vVar).2))
                                            (pTail ++ env) s := by
                                          rw [← hLenTail]; exact envMatches_shift_list hMatch
                                        refine Entails.trans ?_ (hCont s (pTail ++ env))
                                        rw [l1StepRel_unpack]
                                        exact sepConj_mono_right _ (sepConj_mono_left _
                                          (pure_sepConj_intro_left ⟨hMatchTail, hSpEq, hTlsEq⟩
                                            (Entails.of_eq (by dsimp only [rb]; sep_perm))))
  · cases hChk

/-- Soundness of `checkMuslAtomSvcCall` (returning `SVC #0` for arbitrary `onExit`). -/
theorem checkMuslAtomSvcCall_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hOffAl : off % 4 = 0) (hOffBnd : off + 4 ≤ atom.bytes.length)
    (hNoReloc : relocSiteAt atom.relocs off = none)
    (hSvcWord : word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord)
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
    (hChk : checkMuslAtomSvcCall cc hints off st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomSvcCall at hChk
  split at hChk
  · rename_i sym ccId argVars rest
    cases hFind : hints.svcCalls.find? (fun sv =>
        (sv.off == off) && (sv.sym == sym) && (sv.ccId == ccId) && !sv.exiting) with
    | none => simp [hFind] at hChk
    | some desc =>
        simp only [hFind] at hChk
        cases hCond : (checkLocsVars st.locMap desc.argLocs argVars && canClobberLoc cc st Arm64Loc.x0) with
        | false => simp [hCond] at hChk
        | true =>
            simp only [hCond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
            rcases hChk with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true] at hCond
            rcases hCond with ⟨hLocsChk, hClob⟩
            have hMem := List.mem_of_find?_eq_some hFind
            have hPred := List.find?_some hFind
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hPred
            rcases hPred with ⟨⟨⟨_, hSymEq⟩, hCcEq⟩, hNonExit⟩
            have hCallWp :
                wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                  (fun out _ => onExit out) (.call sym ccId argVars :: rest) env k =
                ∃ₛ spec : V4CallSpec SepProp, ⌜envCtx.calls sym ccId spec⌝ ∗
                  spec.pre (envGetList env argVars) ∗
                  (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                    wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                      (fun out _ => onExit out) rest (retVals.reverse ++ env) k) := by
              simp only [wpOps, wpOp, v4_sepConj, v4_sepExistsT,
                v4_sepForallT, v4_sepImp, v4_pure, v4_hasCall]
            rw [hCallWp, l1StepRel_unpack]
            refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_erased) ?_
            refine Entails.trans
              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                  s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                ((∃ₛ spec : V4CallSpec SepProp, ⌜envCtx.calls sym ccId spec⌝ ∗
                    spec.pre (envGetList env argVars) ∗
                    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                        (fun out _ => onExit out) rest (retVals.reverse ++ env) k)) ∗
                  (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                    tpidrOwn .discarded s.tpidrEl0 ∗
                    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
              (by sep_perm)
              (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
            refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
              (sepExists_elim fun spec => ?_)
            let rb := MachineRegs.ofState s
            let Kpost := ∀ₛ retVals : List Val,
              spec.post (envGetList env argVars) retVals -∗
              wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                (fun out _ => onExit out) rest (retVals.reverse ++ env) k
            let FrameR :=
              l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
              PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
              Kpost
            refine Entails.trans
              (Q := ⌜envCtx.calls sym ccId spec⌝ ∗
                ((effErased ∗ ctx ∗ regsOwn rb ∗ tpidrOwn .discarded s.tpidrEl0 ∗
                  spec.pre (envGetList env argVars)) ∗ FrameR))
              (by dsimp only [FrameR, Kpost, rb]; sep_perm)
              (pure_sepConj_elim_left fun hCallSpec => ?_)
            rw [← hSymEq, ← hCcEq] at hCallSpec
            have hArgsEq : envGetList env argVars =
                desc.argLocs.map (Arm64Loc.readMachineRegs rb) :=
              checkLocsVars_eval hMatch hLocsChk
            rw [hArgsEq, hTlsEq]
            have hCodeWord : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 AtomSep.svc0InstrWord) := by
              rw [← hSvcWord]
              exact Entails.trans hCode (codeAtomLoaded_word_noReloc hOffAl hOffBnd hNoReloc hAlignAtom)
            have hStep : Reaches onExit pc
                (ctx ∗ regsOwn rb ∗ tpidrOwn .discarded tp ∗
                  spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
                (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ tpidrOwn .discarded tp ∗
                  ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
                    spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]) := by
              refine Reaches.mono_pre
                (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx))
                  (sepConj_mono_left _ hCodeWord))) ?_
              refine Reaches.mono_pre
                (P' := ⌜pc.toNat % 4 = 0⌝ ∗
                  (ctx ∗ codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗
                    regsOwn rb ∗ tpidrOwn .discarded tp ∗
                    spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))))
                (by sep_perm) (Reaches.pure_left fun hAlPc => ?_)
              exact hSvcCalls desc spec hMem hNonExit hCallSpec pc rb tp hAlPc
            have hWpStep := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hStep)
            have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
            refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
            refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
              wpAtEff_bind
            refine Entails.trans (sepConj_elim_right _ _) ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hPc' => ?_
            subst hPc'
            refine Entails.trans
              (Q := (∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
                  spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]) ∗
                (tpidrOwn .discarded tp ∗ FrameR))
              (by sep_perm) ?_
            refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
              (sepExists_elim fun r => ?_)
            have hUpdX0 : checkGprWriteUpdate cc st (.gpr 0#5) (LocMap.shift st.locMap 1) 0 =
                some (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0) := by
              have hG : arm64GprLoc? (.gpr 0#5) = some Arm64Loc.x0 := rfl
              simp [checkGprWriteUpdate, hG, hClob]
            have hRbX0 : { rb with x0 := r } = rb.writeReg64 (.gpr 0#5) r := rfl
            rw [hRbX0]
            have hRel := l1StepRel_of_gprWrite (tp := tp) (fs := fs) (tr := tr)
              (rd := .gpr 0#5) (v := r) (pushedTail := []) hUpdX0 hMatch hSpEq hTlsEq
            refine Entails.trans ?_ (hCont (arm64ApplyRegs (rb.writeReg64 (.gpr 0#5) r) s)
              (.int .w64 r :: env))
            refine Entails.trans
              (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                (regsOwn (rb.writeReg64 (.gpr 0#5) r) ∗
                  tpidrOwn .discarded s.tpidrEl0 ∗
                  PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                  retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                (Kpost ∗ spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]))
              (by dsimp only [FrameR]; rw [hTlsEq]; sep_perm) ?_
            refine sepConj_mono_right _ (sepConj_mono hRel ?_)
            dsimp only [Kpost]; rw [hArgsEq]
            refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ [.int .w64 r])) ?_
            have hRev : ([Val.int .w64 r]).reverse ++ env = .int .w64 r :: env := rfl
            rw [hRev]
            exact sepImp_mp
              (spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r])
              (wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                (fun out _ => onExit out) rest (.int .w64 r :: env) k)
  · cases hChk

/-- Soundness of `checkMuslAtomSvcExiting` (exiting `SVC #0` terminator for arbitrary `onExit`). -/
theorem checkMuslAtomSvcExiting_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : MuslAtomHints}
    {off : Nat} {st : Arm64StepState} {remOps : List Op} {term : Term}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hOffAl : off % 4 = 0) (hOffBnd : off + 4 ≤ atom.bytes.length)
    (hNoReloc : relocSiteAt atom.relocs off = none)
    (hSvcWord : word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord)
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
    (hChk : checkMuslAtomSvcExiting hints off st remOps term = true) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslAtomSvcExiting at hChk
  split at hChk
  · rename_i sym ccId argVars
    cases hFind : hints.svcCalls.find? (fun sv =>
        (sv.off == off) && (sv.sym == sym) && (sv.ccId == ccId) && sv.exiting) with
    | none => simp [hFind] at hChk
    | some desc =>
        simp only [hFind] at hChk
        have hMem := List.mem_of_find?_eq_some hFind
        have hPred := List.find?_some hFind
        simp only [Bool.and_eq_true, beq_iff_eq] at hPred
        rcases hPred with ⟨⟨⟨_, hSymEq⟩, hCcEq⟩, hExit⟩
        have hCallWp :
            wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
              (fun out _ => onExit out) [.call sym ccId argVars] env k =
            ∃ₛ spec : V4CallSpec SepProp, ⌜envCtx.calls sym ccId spec⌝ ∗
              spec.pre (envGetList env argVars) ∗
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                k (retVals.reverse ++ env)) := by
          simp only [wpOps, wpOp, v4_sepConj, v4_sepExistsT,
            v4_sepForallT, v4_sepImp, v4_pure, v4_hasCall]
        rw [hCallWp, l1StepRel_unpack]
        refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_erased) ?_
        refine Entails.trans
          (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
              s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
            ((∃ₛ spec : V4CallSpec SepProp, ⌜envCtx.calls sym ccId spec⌝ ∗
                spec.pre (envGetList env argVars) ∗
                (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                  k (retVals.reverse ++ env))) ∗
              (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                tpidrOwn .discarded s.tpidrEl0 ∗
                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
          (by sep_perm)
          (pure_sepConj_elim_left fun ⟨hMatch, _, hTlsEq⟩ => ?_)
        refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
          (sepExists_elim fun spec => ?_)
        let rb := MachineRegs.ofState s
        refine Entails.trans
          (Q := ⌜envCtx.calls sym ccId spec⌝ ∗
            ((effErased ∗ ctx ∗ regsOwn rb ∗ tpidrOwn .discarded s.tpidrEl0 ∗
              spec.pre (envGetList env argVars)) ∗
             ((∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                k (retVals.reverse ++ env)) ∗
              l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
              PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
          (by dsimp only [rb]; sep_perm)
          (pure_sepConj_elim_left fun hCallSpec => ?_)
        rw [← hSymEq, ← hCcEq] at hCallSpec
        have hArgsEq : envGetList env argVars =
            desc.argLocs.map (Arm64Loc.readMachineRegs rb) :=
          checkLocsVars_eval hMatch hChk
        rw [hArgsEq, hTlsEq]
        have hCodeWord : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 AtomSep.svc0InstrWord) := by
          rw [← hSvcWord]
          exact Entails.trans hCode (codeAtomLoaded_word_noReloc hOffAl hOffBnd hNoReloc hAlignAtom)
        have hExec : (effErased ∗ ctx ∗ regsOwn rb ∗ tpidrOwn .discarded tp ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb))) ⊢
            ExecAtEff (fun out _ => onExit out) pc := by
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
            (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ hCodeWord)))) ?_
          refine Entails.trans
            (Q := ⌜pc.toNat % 4 = 0⌝ ∗
              (effErased ∗ (ctx ∗ codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗
                regsOwn rb ∗ tpidrOwn .discarded tp ∗
                spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))))
            (by sep_perm) (pure_sepConj_elim_left fun hAlPc => ?_)
          exact Entails.trans (sepConj_mono_right _ (hSvcExiting desc spec hMem hExit hCallSpec pc rb tp hAlPc))
            (effErased_execAt_to_execAtEff (onExit := onExit) (pc := pc))
        refine Entails.trans (sepConj_elim_left _ _) ?_
        exact wpAtEff_of_reachesEff (ReachesEff.of_exec hExec)
  · cases hChk

end -- public section

private theorem arm64_wpOp_rmwAtm_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (rop : RmwOp) (w : MemW) (ord : AtomOrd) (addr val : VarId)
    (env : List Val) (k : List Val → SepProp) :
    let a := (envGet env addr).as64
    let v := envGet env val
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.rmwAtm rop w ord addr val) env k =
      ∃ₛ bs : List (BitVec 8),
        let old := Val.decodeLE w bs
        let next := evalRmwVal rop w old v
        ⌜bs.length = w.bytes⌝ ∗ ptsTo a .full bs ∗
          (ptsTo a .full (Val.encodeLE w next) -∗ k (old :: env)) :=
  wpOp_rmwAtm_erased_eq arm64V4Arch envCtx cfg ab onExit rop w ord addr val env k

private theorem arm64GprLoc?_some_elim {r : Reg} {loc : Arm64Loc}
    (h : arm64GprLoc? r = some loc) :
    ∃ (idx : BitVec 5) (hlt : idx.toNat < 31),
      r = .gpr idx ∧ loc = .x ⟨idx.toNat, hlt⟩ ∧ idx ≠ 31#5 := by
  cases r with
  | sp | xzr => cases h
  | gpr idx =>
      by_cases hlt : idx.toNat < 31
      · simp only [arm64GprLoc?, hlt, ↓reduceDIte, Option.some.injEq] at h
        refine ⟨idx, hlt, rfl, h.symm, ?_⟩
        intro h31; subst h31; exact absurd hlt (by decide)
      · simp [arm64GprLoc?, hlt] at h

private theorem readReg64_writeReg64_gpr_same (rb : MachineRegs) {idx : BitVec 5}
    (h31 : idx ≠ 31#5) (v : BitVec 64) :
    (rb.writeReg64 (.gpr idx) v).readReg64 (.gpr idx) = v := by
  have hb : (idx == 31#5) = false := beq_false_of_ne h31
  simp only [MachineRegs.writeReg64, MachineRegs.readReg64, ↓reduceIte,
    MachineRegs.readGpr_writeGpr, hb, Bool.false_eq_true]

private theorem readReg64_writeReg64_gpr_other (rb : MachineRegs) {i1 i2 : BitVec 5}
    (h31 : i1 ≠ 31#5) (hne : i2 ≠ i1) (v : BitVec 64) :
    (rb.writeReg64 (.gpr i1) v).readReg64 (.gpr i2) = rb.readReg64 (.gpr i2) := by
  have hb : (i1 == 31#5) = false := beq_false_of_ne h31
  simp only [MachineRegs.writeReg64, MachineRegs.readReg64, ↓reduceIte,
    MachineRegs.readGpr_writeGpr, hb, Bool.false_eq_true, hne]

private theorem readMachineRegs_writeReg64_gpr_other (rb : MachineRegs) {idx : BitVec 5}
    (hlt : idx.toNat < 31) (v : BitVec 64) {l : Arm64Loc}
    (hne : l ≠ .x ⟨idx.toNat, hlt⟩) :
    Arm64Loc.readMachineRegs (rb.writeReg64 (.gpr idx) v) l = Arm64Loc.readMachineRegs rb l := by
  let s : _root_.Arm64.State := rb.applyToState default
  have hrb : MachineRegs.ofState s = rb := MachineRegs.ofState_applyToState rb default
  have h1 := arm64ApplyRegs_writeReg64_gpr_readLoc s (.gpr idx) v (by intro h; cases h) l
  rw [hrb, arm64ApplyRegs_readLoc] at h1
  have hG : arm64GprLoc? (.gpr idx) = some (.x ⟨idx.toNat, hlt⟩) := by
    simp [arm64GprLoc?, hlt]
  rw [hG] at h1
  dsimp only at h1
  rw [h1, Arm64Loc.readLoc_writeLoc_other s hne.symm, ← Arm64Loc.readMachineRegs_ofState, hrb]

private theorem preservedMap_interp_congr_kill2 {fs : FrameState Arm64Loc}
    {pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State} {loc1 loc2 : Arm64Loc}
    (h1 : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm loc1 = false)
    (h2 : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm loc2 = false)
    (hEq : ∀ l, l ≠ loc1 → l ≠ loc2 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    PreservedMap.interp arm64L0Machine fs pm s1 = PreservedMap.interp arm64L0Machine fs pm s2 := by
  induction pm with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨l, st⟩
      cases st with
      | inReg =>
          simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at h1 h2
          simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc,
            hEq l h1.1 h2.1, ih h1.2 h2.2]
      | spilled off w =>
          simp only [PreservedMap.hasInReg, List.any_cons, Bool.false_or] at h1 h2
          simp only [PreservedMap.interp, PreservedMap.entryRes, ih h1 h2]

private theorem retAddrRes_congr_kill2 {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {rs : SavedLocState} {s1 s2 : _root_.Arm64.State} {loc1 loc2 : Arm64Loc}
    (h1 : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc rs [loc1] = true)
    (h2 : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc rs [loc2] = true)
    (hEq : ∀ l, l ≠ loc1 → l ≠ loc2 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    retAddrRes arm64L0Machine cc fs rs s1 = retAddrRes arm64L0Machine cc fs rs s2 := by
  cases rs with
  | spilled off w => rfl
  | inReg =>
      cases hSlot : cc.callerReturnSlot with
      | true => simp [retAddrRes, hSlot]
      | false =>
          have hne1 : Arm64Loc.x30 ≠ loc1 := fun heq => by
            subst heq; simp [retAddrDisjoint, hSlot] at h1
          have hne2 : Arm64Loc.x30 ≠ loc2 := fun heq => by
            subst heq; simp [retAddrDisjoint, hSlot] at h2
          simp only [retAddrRes, hSlot, arm64L0Machine, hEq Arm64Loc.x30 hne1 hne2]

private theorem readReg32_eq_truncate (rb : MachineRegs) (r : Reg) :
    rb.readReg32 r = (rb.readReg64 r).truncate 32 := by
  cases r <;> rfl

private theorem eval_orr_w32_zext (a b : BitVec 32) :
    ((a.zeroExtend 64 ||| b.zeroExtend 64).truncate 32).zeroExtend 64 =
      (a ||| b).zeroExtend 64 := by
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem evalPureInstr?_orr_w32 (pc : BitVec 64) (rb : MachineRegs)
    {iRd iRm : BitVec 5} {op1 op2 : Reg} {old32 : BitVec 32} {rmVal : BitVec 64}
    (hOp : (op1 = .gpr iRm ∧ op2 = .gpr iRd) ∨ (op1 = .gpr iRd ∧ op2 = .gpr iRm))
    (hRd : rb.readReg64 (.gpr iRd) = old32.zeroExtend 64)
    (hRm : rb.readReg64 (.gpr iRm) = rmVal) :
    evalPureInstr? pc (.logicalShift .W32 .ORR (.gpr iRd) op1 op2 .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 (.gpr iRd) ((old32 ||| rmVal.truncate 32).zeroExtend 64)) := by
  have hRd32 : rb.readReg32 (.gpr iRd) = old32 := by
    rw [readReg32_eq_truncate, hRd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hRm32 : rb.readReg32 (.gpr iRm) = rmVal.truncate 32 := by
    rw [readReg32_eq_truncate, hRm]
  have hShift : ∀ x : BitVec 32, Arm64.shiftVal .W32 (x.zeroExtend 64) .LSL 0 = x.zeroExtend 64 := by
    intro x
    simp only [Arm64.shiftVal, Arm64.shift32]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hZext : ∀ x y : BitVec 32,
      BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32
        (BitVec.zeroExtend 64 x ||| BitVec.zeroExtend 64 y)))) = (x ||| y).zeroExtend 64 := by
    intro x y; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi]
  rcases hOp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change some (evalLogicalShiftPure pc .W32 .ORR (.gpr iRd) (.gpr iRm) (.gpr iRd) .LSL 0 rb) = _
    simp only [evalLogicalShiftPure, evalLogicalPure, MachineRegs.readReg, hRd32, hRm32,
      hShift, writeReg_w32_eq_writeReg64_zeroExt, applyOptPState, BitVec.truncate,
      Bool.false_eq_true, ↓reduceIte]
    congr 2; congr 1
    rw [hZext, BitVec.or_comm]
  · change some (evalLogicalShiftPure pc .W32 .ORR (.gpr iRd) (.gpr iRd) (.gpr iRm) .LSL 0 rb) = _
    simp only [evalLogicalShiftPure, evalLogicalPure, MachineRegs.readReg, hRd32, hRm32,
      hShift, writeReg_w32_eq_writeReg64_zeroExt, applyOptPState, BitVec.truncate,
      Bool.false_eq_true, ↓reduceIte]
    congr 2; congr 1
    rw [hZext]

private theorem evalPureInstr?_cbnz_w32 (pc offCbz : BitVec 64) (rb : MachineRegs)
    {iRs : BitVec 5} {v : BitVec 32} (hRs : rb.readReg64 (.gpr iRs) = v.zeroExtend 64) :
    evalPureInstr? pc (.cbz .W32 true (.gpr iRs) offCbz) rb =
      some (if v != 0#32 then pc + offCbz else pc + 4#64, rb) := by
  have hRs32 : rb.readReg32 (.gpr iRs) = v := by
    rw [readReg32_eq_truncate, hRs]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  change some (if (rb.readReg .W32 (.gpr iRs) == 0#64) != true then pc + offCbz else pc + 4#64, rb) = _
  simp only [MachineRegs.readReg, hRs32]
  have hIff : (v.zeroExtend 64 == 0#64) = (v == 0#32) := by
    by_cases hv : v = 0#32
    · subst hv; rfl
    · have hne : v.zeroExtend 64 ≠ 0#64 := fun h => hv (by
        have ht := congrArg (BitVec.truncate 32) h
        have h1 : (v.zeroExtend 64).truncate 32 = v := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
        rw [h1] at ht; exact ht)
      rw [beq_false_of_ne hne, beq_false_of_ne hv]
  rw [hIff]
  cases hb : (v == 0#32) <;> simp [bne, hb]

private theorem llscOr32_loop_reaches
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {onExit : ProcessOutcome → Prop} {off : Nat}
    {acq rel : Bool} {iRn iRm iRd iRs : BitVec 5}
    (hLtRn : iRn.toNat < 31) (hLtRm : iRm.toNat < 31)
    (hLtRd : iRd.toNat < 31) (hLtRs : iRs.toNat < 31)
    (hRdRn : iRd ≠ iRn) (hRsRn : iRs ≠ iRn)
    (hRdRm : iRd ≠ iRm) (hRsRm : iRs ≠ iRm) (hRsRd : iRs ≠ iRd)
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hOffAl : off % 4 = 0) (hOffBnd : off + 16 ≤ atom.bytes.length)
    (hNoRel0 : relocSiteAt atom.relocs off = none)
    (hNoRel4 : relocSiteAt atom.relocs (off + 4) = none)
    (hNoRel8 : relocSiteAt atom.relocs (off + 8) = none)
    (hNoRel12 : relocSiteAt atom.relocs (off + 12) = none)
    (hDec0 : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) =
        some (.ldxr .W32 acq (.gpr iRn) (.gpr iRd)))
    {op1 op2 : Reg}
    (hOp : (op1 = .gpr iRm ∧ op2 = .gpr iRd) ∨ (op1 = .gpr iRd ∧ op2 = .gpr iRm))
    (hDec4 : _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 4)) =
        some (.logicalShift .W32 .ORR (.gpr iRd) op1 op2 .LSL 0))
    (hDec8 : _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 8)) =
        some (.stxr .W32 rel (.gpr iRs) (.gpr iRn) (.gpr iRd)))
    (hDec12 : _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 12)) =
        some (.cbz .W32 true (.gpr iRs) (BitVec.ofInt 64 (-12))))
    {rb : MachineRegs} {oldBs : List (BitVec 8)}
    (hLenOld : oldBs.length = 4)
    (hAlEa : MemWidth.W32.isAligned (rb.readReg64 (.gpr iRn)) = true) :
    let ea := rb.readReg64 (.gpr iRn)
    let rmVal := rb.readReg64 (.gpr iRm)
    let old32 := (Val.decodeLE .w32 oldBs).asInt .w32
    let newBs := Val.encodeLE .w32 (.int .w32 (old32 ||| rmVal.truncate 32))
    let rdLoc : Arm64Loc := .x ⟨iRd.toNat, hLtRd⟩
    let rsLoc : Arm64Loc := .x ⟨iRs.toNat, hLtRs⟩
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo ea .full oldBs)
      (fun pc' => ⌜pc' = (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 16#64⌝ ∗
        ∃ₛ rbEnd : MachineRegs,
          ⌜∀ l : Arm64Loc, l ≠ rdLoc → l ≠ rsLoc →
              Arm64Loc.readMachineRegs rbEnd l = Arm64Loc.readMachineRegs rb l⌝ ∗
          regsOwn rbEnd ∗ ptsTo ea .full newBs) := by
  intro ea rmVal old32 newBs rdLoc rsLoc
  have h31Rn : iRn ≠ 31#5 := by intro h; subst h; exact absurd hLtRn (by decide)
  have h31Rm : iRm ≠ 31#5 := by intro h; subst h; exact absurd hLtRm (by decide)
  have h31Rd : iRd ≠ 31#5 := by intro h; subst h; exact absurd hLtRd (by decide)
  have h31Rs : iRs ≠ 31#5 := by intro h; subst h; exact absurd hLtRs (by decide)
  let base := pl.atomAddr atom.id
  let pc0 := base + BitVec.ofNat 64 off
  have hPc4 : base + BitVec.ofNat 64 (off + 4) = pc0 + 4#64 := by
    simp only [pc0, BitVec.ofNat_add, BitVec.add_assoc]
  have hPc8 : base + BitVec.ofNat 64 (off + 8) = pc0 + 8#64 := by
    simp only [pc0, BitVec.ofNat_add, BitVec.add_assoc]
  have hPc12 : base + BitVec.ofNat 64 (off + 12) = pc0 + 12#64 := by
    simp only [pc0, BitVec.ofNat_add, BitVec.add_assoc]
  have hPcBack : (pc0 + 12#64) + BitVec.ofInt 64 (-12) = pc0 := by
    rw [BitVec.add_assoc]; simp
  have hPcNext : (pc0 + 12#64) + 4#64 = pc0 + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have hOffAl4 : (off + 4) % 4 = 0 := by omega
  have hOffAl8 : (off + 8) % 4 = 0 := by omega
  have hOffAl12 : (off + 12) % 4 = 0 := by omega
  have hOldDec : AtomSep.decodeMemSizedPure .W32 false oldBs 0 = old32.zeroExtend 64 := rfl
  have hNewVal : newBs = AtomSep.encodeMemSizedPure .W32 ((old32 ||| rmVal.truncate 32).zeroExtend 64) := by
    have hTr : ((old32 ||| rmVal.truncate 32).zeroExtend 64).truncate 32 = old32 ||| rmVal.truncate 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
    rw [← val_encodeLE_w32_eq_encodeMemSizedPure, hTr]
  have hLenNew : newBs.length = 4 := by
    rw [hNewVal]; simp [AtomSep.encodeMemSizedPure, AsmCore.leBytes32]
  have hCode0 : ctx ⊢ ⌜pc0.toNat % 4 = 0⌝ ∗
      codeAt pc0 (leBytes32 (word32OfBytesLE atom.bytes off)) :=
    Entails.trans hCode (codeAtomLoaded_word_noReloc hOffAl (by omega) hNoRel0 hAlignAtom)
  have hCode8 : ctx ⊢ ⌜(pc0 + 8#64).toNat % 4 = 0⌝ ∗
      codeAt (pc0 + 8#64) (leBytes32 (word32OfBytesLE atom.bytes (off + 8))) := by
    rw [← hPc8]
    exact Entails.trans hCode (codeAtomLoaded_word_noReloc hOffAl8 (by omega) hNoRel8 hAlignAtom)
  have hTrOld : (old32.zeroExtend 64).truncate 32 = old32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  apply Reaches.intro_exclFuel
  intro k
  suffices hInd : ∀ (k : Nat) (rbCur : MachineRegs),
      rbCur.readReg64 (.gpr iRn) = ea →
      rbCur.readReg64 (.gpr iRm) = rmVal →
      (∀ l : Arm64Loc, l ≠ rdLoc → l ≠ rsLoc →
          Arm64Loc.readMachineRegs rbCur l = Arm64Loc.readMachineRegs rb l) →
      Reaches onExit pc0
        (exclFuel k ∗ (ctx ∗ regsOwn rbCur ∗ ptsTo ea .full oldBs))
        (fun pc' => ⌜pc' = pc0 + 16#64⌝ ∗
          ∃ₛ rbEnd : MachineRegs,
            ⌜∀ l : Arm64Loc, l ≠ rdLoc → l ≠ rsLoc →
                Arm64Loc.readMachineRegs rbEnd l = Arm64Loc.readMachineRegs rb l⌝ ∗
            regsOwn rbEnd ∗ ptsTo ea .full newBs) by
    exact hInd k rb rfl rfl (fun _ _ _ => rfl)
  intro k
  induction k with
  | zero =>
      intro rbCur hRn hRm hOther
      -- Step 1: `ldxr .W32 acq rn rd`
      let rb1 := rbCur.writeReg64 (.gpr iRd) (old32.zeroExtend 64)
      have hFin0 : evalMemReadFinish? pc0 (.ldxr .W32 acq (.gpr iRn) (.gpr iRd)) rbCur oldBs =
          some (pc0 + 4#64, rb1) := by
        change some (pc0 + 4#64, rbCur.writeReg .W32 (.gpr iRd) (AtomSep.decodeMemSizedPure .W32 false oldBs 0)) =
          some (pc0 + 4#64, rb1)
        rw [hOldDec, writeReg_w32_eq_writeReg64_zeroExt, hTrOld]
      refine Reaches.mono_pre
        (sepConj_mono_right _ (sepConj_mono_left _
          (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ hCode0)))) ?_
      refine Reaches.mono_pre
        (P' := ⌜pc0.toNat % 4 = 0⌝ ∗
          ((codeAt pc0 (leBytes32 (word32OfBytesLE atom.bytes off)) ∗
            regsOwn rbCur ∗ ptsTo ea .full oldBs) ∗ (ctx ∗ exclFuel 0)))
        (by sep_perm) (Reaches.pure_left fun hAl0 => ?_)
      have hLd0 := Reaches.step_evalMemRead (onExit := onExit) (pc := pc0) (nextPc := pc0 + 4#64)
        (addr := ea) (word := word32OfBytesLE atom.bytes off)
        (inst := .ldxr .W32 acq (.gpr iRn) (.gpr iRd)) (rb := rbCur) (rb' := rb1)
        (dq := .full) (bs := oldBs) (width := 4)
        hAl0 hDec0
        (by change (true && MemWidth.W32.isAligned (rbCur.readReg64 (.gpr iRn))) = true; rw [hRn, hAlEa]; rfl)
        (by change some (rbCur.readReg64 (.gpr iRn), 4) = some (ea, 4); rw [hRn])
        hLenOld hFin0
      refine Reaches.bind (Reaches.frame (ctx ∗ exclFuel 0) hLd0) fun pc1 => ?_
      refine Reaches.mono_pre
        (P' := ⌜pc1 = pc0 + 4#64⌝ ∗ (ctx ∗ regsOwn rb1 ∗ (ptsTo ea .full oldBs ∗ exclFuel 0)))
        (by sep_perm) (Reaches.pure_left fun hPc1 => ?_)
      subst hPc1
      -- Step 2: `orr w_rd, op1, op2`
      let new32 := old32 ||| rmVal.truncate 32
      let rb2 := rb1.writeReg64 (.gpr iRd) (new32.zeroExtend 64)
      have hRb1Rd : rb1.readReg64 (.gpr iRd) = old32.zeroExtend 64 :=
        readReg64_writeReg64_gpr_same rbCur h31Rd _
      have hRb1Rm : rb1.readReg64 (.gpr iRm) = rmVal := by
        rw [readReg64_writeReg64_gpr_other rbCur h31Rd hRdRm.symm, hRm]
      have hRb1Rn : rb1.readReg64 (.gpr iRn) = ea := by
        rw [readReg64_writeReg64_gpr_other rbCur h31Rd hRdRn.symm, hRn]
      have hEv4 : evalPureInstr? (pc0 + 4#64) (.logicalShift .W32 .ORR (.gpr iRd) op1 op2 .LSL 0) rb1 =
          some (pc0 + 8#64, rb2) := by
        have hPc44 : (pc0 + 4#64) + 4#64 = pc0 + 8#64 := by rw [BitVec.add_assoc]; rfl
        rw [← hPc44]
        exact evalPureInstr?_orr_w32 (pc0 + 4#64) rb1 hOp hRb1Rd hRb1Rm
      rw [← hPc4]
      refine step_atom_pure_noReloc (ctx := ctx) (atom := atom) (pl := pl) (off := off + 4)
        (inst := .logicalShift .W32 .ORR (.gpr iRd) op1 op2 .LSL 0) (rb := rb1) (rb' := rb2)
        (nextPc := pc0 + 8#64) hCode hOffAl4 (by omega) hNoRel4 hAlignAtom hDec4
        (by rw [hPc4]; exact hEv4) ?_
      -- Step 3: `stxr .W32 rel rs rn rd` with `k = 0` (must succeed!)
      have hRb2Rn : rb2.readReg64 (.gpr iRn) = ea := by
        rw [readReg64_writeReg64_gpr_other rb1 h31Rd hRdRn.symm, hRb1Rn]
      have hRb2Rd : rb2.readReg64 (.gpr iRd) = new32.zeroExtend 64 :=
        readReg64_writeReg64_gpr_same rb1 h31Rd _
      have hWrite : ∀ m : AsmCore.Memory,
          m.writeSized .W32 ea (rb2.readReg64 (.gpr iRd)) = m.writeBytes ea newBs := by
        intro m; rw [hRb2Rd, hNewVal, mem_writeSized_eq_writeBytes]
      refine Reaches.mono_pre
        (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx))
          (sepConj_mono_left _ hCode8))) ?_
      refine Reaches.mono_pre
        (P' := ⌜(pc0 + 8#64).toNat % 4 = 0⌝ ∗
          ((codeAt (pc0 + 8#64) (leBytes32 (word32OfBytesLE atom.bytes (off + 8))) ∗
            (regsOwn rb2 ∗ ptsTo ea .full oldBs ∗ exclFuel 0)) ∗ ctx))
        (by sep_perm) (Reaches.pure_left fun hAl8 => ?_)
      have hSt := Reaches.step_stxr_ptsTo (onExit := onExit) (pc := pc0 + 8#64) (ea := ea)
        (word := word32OfBytesLE atom.bytes (off + 8)) (sz := .W32) (rel := rel)
        (rs := .gpr iRs) (rn := .gpr iRn) (rt := .gpr iRd) (rb := rb2)
        (oldBs := oldBs) (newBs := newBs) (k := 0)
        hAl8 hDec8 hRb2Rn rfl hAlEa hLenOld hLenNew hWrite
      refine Reaches.bind (Reaches.frame ctx hSt) fun pc' => ?_
      refine Reaches.mono_pre
        (P' := ⌜pc' = (pc0 + 8#64) + 4#64⌝ ∗
          (((regsOwn (rb2.writeReg .W32 (.gpr iRs) 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel 0) ∨ₛ
            (⌜0 < 0⌝ ∗ regsOwn (rb2.writeReg .W32 (.gpr iRs) 1#64) ∗ ptsTo ea .full oldBs ∗ exclFuel (0 - 1))) ∗ ctx))
        (by sep_perm) (Reaches.pure_left fun hPc' => ?_)
      subst hPc'
      have hPc84 : (pc0 + 8#64) + 4#64 = pc0 + 12#64 := by rw [BitVec.add_assoc]; rfl
      rw [hPc84]
      refine Reaches.mono_pre (by rw [sepOr_sepConj_left]; exact Entails.refl _)
        (Reaches.or_left ?_ ?_)
      · -- Success (`Ws = 0`): Step 4 `cbnz w_rs, -12` falls through to `pc0 + 16#64`
        let rb3 := rb2.writeReg64 (.gpr iRs) 0#64
        have hW32Z : rb2.writeReg .W32 (.gpr iRs) 0#64 = rb3 := by
          rw [writeReg_w32_eq_writeReg64_zeroExt]; rfl
        rw [hW32Z]
        have hRb3Rs : rb3.readReg64 (.gpr iRs) = (0#32).zeroExtend 64 :=
          readReg64_writeReg64_gpr_same rb2 h31Rs 0#64
        have hEv12 : evalPureInstr? (pc0 + 12#64) (.cbz .W32 true (.gpr iRs) (BitVec.ofInt 64 (-12))) rb3 =
            some (pc0 + 16#64, rb3) := by
          rw [evalPureInstr?_cbnz_w32 (pc0 + 12#64) (BitVec.ofInt 64 (-12)) rb3 hRb3Rs, hPcNext]; rfl
        rw [← hPc12]
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn rb3 ∗ (ptsTo ea .full newBs ∗ exclFuel 0)) (by sep_perm) ?_
        refine step_atom_pure_noReloc (ctx := ctx) (atom := atom) (pl := pl) (off := off + 12)
          (inst := .cbz .W32 true (.gpr iRs) (BitVec.ofInt 64 (-12))) (rb := rb3) (rb' := rb3)
          (nextPc := pc0 + 16#64) hCode hOffAl12 (by omega) hNoRel12 hAlignAtom hDec12
          (by rw [hPc12]; exact hEv12) ?_
        have hOtherEnd : ∀ l : Arm64Loc, l ≠ rdLoc → l ≠ rsLoc →
            Arm64Loc.readMachineRegs rb3 l = Arm64Loc.readMachineRegs rb l := by
          intro l hneRd hneRs
          calc Arm64Loc.readMachineRegs rb3 l
              = Arm64Loc.readMachineRegs rb2 l := readMachineRegs_writeReg64_gpr_other rb2 hLtRs 0#64 hneRs
            _ = Arm64Loc.readMachineRegs rb1 l := readMachineRegs_writeReg64_gpr_other rb1 hLtRd _ hneRd
            _ = Arm64Loc.readMachineRegs rbCur l := readMachineRegs_writeReg64_gpr_other rbCur hLtRd _ hneRd
            _ = Arm64Loc.readMachineRegs rb l := hOther l hneRd hneRs
        refine Reaches.mono_pre ?_ (Reaches.refl onExit (pc0 + 16#64) _)
        refine Entails.trans
          (Q := (regsOwn rb3 ∗ ptsTo ea .full newBs) ∗ (ctx ∗ exclFuel 0)) (by sep_perm)
          (Entails.trans (sepConj_elim_left _ _) ?_)
        refine Entails.trans ?_ (sepExists_intro _ rb3)
        exact pure_sepConj_intro_left hOtherEnd (Entails.refl _)
      · refine Reaches.mono_pre (P' := ⌜0 < 0⌝ ∗ _) (by sep_perm) (Reaches.pure_left fun h => by omega)
  | succ k' ih =>
      intro rbCur hRn hRm hOther
      -- Step 1: `ldxr .W32 acq rn rd`
      let rb1 := rbCur.writeReg64 (.gpr iRd) (old32.zeroExtend 64)
      have hFin0 : evalMemReadFinish? pc0 (.ldxr .W32 acq (.gpr iRn) (.gpr iRd)) rbCur oldBs =
          some (pc0 + 4#64, rb1) := by
        change some (pc0 + 4#64, rbCur.writeReg .W32 (.gpr iRd) (AtomSep.decodeMemSizedPure .W32 false oldBs 0)) =
          some (pc0 + 4#64, rb1)
        rw [hOldDec, writeReg_w32_eq_writeReg64_zeroExt, hTrOld]
      refine Reaches.mono_pre
        (sepConj_mono_right _ (sepConj_mono_left _
          (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ hCode0)))) ?_
      refine Reaches.mono_pre
        (P' := ⌜pc0.toNat % 4 = 0⌝ ∗
          ((codeAt pc0 (leBytes32 (word32OfBytesLE atom.bytes off)) ∗
            regsOwn rbCur ∗ ptsTo ea .full oldBs) ∗ (ctx ∗ exclFuel (k' + 1))))
        (by sep_perm) (Reaches.pure_left fun hAl0 => ?_)
      have hLd0 := Reaches.step_evalMemRead (onExit := onExit) (pc := pc0) (nextPc := pc0 + 4#64)
        (addr := ea) (word := word32OfBytesLE atom.bytes off)
        (inst := .ldxr .W32 acq (.gpr iRn) (.gpr iRd)) (rb := rbCur) (rb' := rb1)
        (dq := .full) (bs := oldBs) (width := 4)
        hAl0 hDec0
        (by change (true && MemWidth.W32.isAligned (rbCur.readReg64 (.gpr iRn))) = true; rw [hRn, hAlEa]; rfl)
        (by change some (rbCur.readReg64 (.gpr iRn), 4) = some (ea, 4); rw [hRn])
        hLenOld hFin0
      refine Reaches.bind (Reaches.frame (ctx ∗ exclFuel (k' + 1)) hLd0) fun pc1 => ?_
      refine Reaches.mono_pre
        (P' := ⌜pc1 = pc0 + 4#64⌝ ∗ (ctx ∗ regsOwn rb1 ∗ (ptsTo ea .full oldBs ∗ exclFuel (k' + 1))))
        (by sep_perm) (Reaches.pure_left fun hPc1 => ?_)
      subst hPc1
      -- Step 2: `orr w_rd, op1, op2`
      let new32 := old32 ||| rmVal.truncate 32
      let rb2 := rb1.writeReg64 (.gpr iRd) (new32.zeroExtend 64)
      have hRb1Rd : rb1.readReg64 (.gpr iRd) = old32.zeroExtend 64 :=
        readReg64_writeReg64_gpr_same rbCur h31Rd _
      have hRb1Rm : rb1.readReg64 (.gpr iRm) = rmVal := by
        rw [readReg64_writeReg64_gpr_other rbCur h31Rd hRdRm.symm, hRm]
      have hRb1Rn : rb1.readReg64 (.gpr iRn) = ea := by
        rw [readReg64_writeReg64_gpr_other rbCur h31Rd hRdRn.symm, hRn]
      have hEv4 : evalPureInstr? (pc0 + 4#64) (.logicalShift .W32 .ORR (.gpr iRd) op1 op2 .LSL 0) rb1 =
          some (pc0 + 8#64, rb2) := by
        have hPc44 : (pc0 + 4#64) + 4#64 = pc0 + 8#64 := by rw [BitVec.add_assoc]; rfl
        rw [← hPc44]
        exact evalPureInstr?_orr_w32 (pc0 + 4#64) rb1 hOp hRb1Rd hRb1Rm
      rw [← hPc4]
      refine step_atom_pure_noReloc (ctx := ctx) (atom := atom) (pl := pl) (off := off + 4)
        (inst := .logicalShift .W32 .ORR (.gpr iRd) op1 op2 .LSL 0) (rb := rb1) (rb' := rb2)
        (nextPc := pc0 + 8#64) hCode hOffAl4 (by omega) hNoRel4 hAlignAtom hDec4
        (by rw [hPc4]; exact hEv4) ?_
      -- Step 3: `stxr .W32 rel rs rn rd` with `k' + 1`
      have hRb2Rn : rb2.readReg64 (.gpr iRn) = ea := by
        rw [readReg64_writeReg64_gpr_other rb1 h31Rd hRdRn.symm, hRb1Rn]
      have hRb2Rm : rb2.readReg64 (.gpr iRm) = rmVal := by
        rw [readReg64_writeReg64_gpr_other rb1 h31Rd hRdRm.symm, hRb1Rm]
      have hRb2Rd : rb2.readReg64 (.gpr iRd) = new32.zeroExtend 64 :=
        readReg64_writeReg64_gpr_same rb1 h31Rd _
      have hWrite : ∀ m : AsmCore.Memory,
          m.writeSized .W32 ea (rb2.readReg64 (.gpr iRd)) = m.writeBytes ea newBs := by
        intro m; rw [hRb2Rd, hNewVal, mem_writeSized_eq_writeBytes]
      refine Reaches.mono_pre
        (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx))
          (sepConj_mono_left _ hCode8))) ?_
      refine Reaches.mono_pre
        (P' := ⌜(pc0 + 8#64).toNat % 4 = 0⌝ ∗
          ((codeAt (pc0 + 8#64) (leBytes32 (word32OfBytesLE atom.bytes (off + 8))) ∗
            (regsOwn rb2 ∗ ptsTo ea .full oldBs ∗ exclFuel (k' + 1))) ∗ ctx))
        (by sep_perm) (Reaches.pure_left fun hAl8 => ?_)
      have hSt := Reaches.step_stxr_ptsTo (onExit := onExit) (pc := pc0 + 8#64) (ea := ea)
        (word := word32OfBytesLE atom.bytes (off + 8)) (sz := .W32) (rel := rel)
        (rs := .gpr iRs) (rn := .gpr iRn) (rt := .gpr iRd) (rb := rb2)
        (oldBs := oldBs) (newBs := newBs) (k := k' + 1)
        hAl8 hDec8 hRb2Rn rfl hAlEa hLenOld hLenNew hWrite
      refine Reaches.bind (Reaches.frame ctx hSt) fun pc' => ?_
      refine Reaches.mono_pre
        (P' := ⌜pc' = (pc0 + 8#64) + 4#64⌝ ∗
          (((regsOwn (rb2.writeReg .W32 (.gpr iRs) 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel (k' + 1)) ∨ₛ
            (⌜0 < k' + 1⌝ ∗ regsOwn (rb2.writeReg .W32 (.gpr iRs) 1#64) ∗ ptsTo ea .full oldBs ∗ exclFuel (k' + 1 - 1))) ∗ ctx))
        (by sep_perm) (Reaches.pure_left fun hPc' => ?_)
      subst hPc'
      have hPc84 : (pc0 + 8#64) + 4#64 = pc0 + 12#64 := by rw [BitVec.add_assoc]; rfl
      rw [hPc84]
      refine Reaches.mono_pre (by rw [sepOr_sepConj_left]; exact Entails.refl _)
        (Reaches.or_left ?_ ?_)
      · -- Success (`Ws = 0`)
        let rb3 := rb2.writeReg64 (.gpr iRs) 0#64
        have hW32Z : rb2.writeReg .W32 (.gpr iRs) 0#64 = rb3 := by
          rw [writeReg_w32_eq_writeReg64_zeroExt]; rfl
        rw [hW32Z]
        have hRb3Rs : rb3.readReg64 (.gpr iRs) = (0#32).zeroExtend 64 :=
          readReg64_writeReg64_gpr_same rb2 h31Rs 0#64
        have hEv12 : evalPureInstr? (pc0 + 12#64) (.cbz .W32 true (.gpr iRs) (BitVec.ofInt 64 (-12))) rb3 =
            some (pc0 + 16#64, rb3) := by
          rw [evalPureInstr?_cbnz_w32 (pc0 + 12#64) (BitVec.ofInt 64 (-12)) rb3 hRb3Rs, hPcNext]; rfl
        rw [← hPc12]
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn rb3 ∗ (ptsTo ea .full newBs ∗ exclFuel (k' + 1))) (by sep_perm) ?_
        refine step_atom_pure_noReloc (ctx := ctx) (atom := atom) (pl := pl) (off := off + 12)
          (inst := .cbz .W32 true (.gpr iRs) (BitVec.ofInt 64 (-12))) (rb := rb3) (rb' := rb3)
          (nextPc := pc0 + 16#64) hCode hOffAl12 (by omega) hNoRel12 hAlignAtom hDec12
          (by rw [hPc12]; exact hEv12) ?_
        have hOtherEnd : ∀ l : Arm64Loc, l ≠ rdLoc → l ≠ rsLoc →
            Arm64Loc.readMachineRegs rb3 l = Arm64Loc.readMachineRegs rb l := by
          intro l hneRd hneRs
          calc Arm64Loc.readMachineRegs rb3 l
              = Arm64Loc.readMachineRegs rb2 l := readMachineRegs_writeReg64_gpr_other rb2 hLtRs 0#64 hneRs
            _ = Arm64Loc.readMachineRegs rb1 l := readMachineRegs_writeReg64_gpr_other rb1 hLtRd _ hneRd
            _ = Arm64Loc.readMachineRegs rbCur l := readMachineRegs_writeReg64_gpr_other rbCur hLtRd _ hneRd
            _ = Arm64Loc.readMachineRegs rb l := hOther l hneRd hneRs
        refine Reaches.mono_pre ?_ (Reaches.refl onExit (pc0 + 16#64) _)
        refine Entails.trans
          (Q := (regsOwn rb3 ∗ ptsTo ea .full newBs) ∗ (ctx ∗ exclFuel (k' + 1))) (by sep_perm)
          (Entails.trans (sepConj_elim_left _ _) ?_)
        refine Entails.trans ?_ (sepExists_intro _ rb3)
        exact pure_sepConj_intro_left hOtherEnd (Entails.refl _)
      · -- Failure (`Ws = 1`): `cbnz w_rs, -12` branches back to `pc0` with `exclFuel k'`
        refine Reaches.mono_pre (P' := ⌜0 < k' + 1⌝ ∗ _) (by sep_perm) (Reaches.pure_left fun _ => ?_)
        rw [Nat.add_sub_cancel]
        let rb3 := rb2.writeReg64 (.gpr iRs) 1#64
        have hW32O : rb2.writeReg .W32 (.gpr iRs) 1#64 = rb3 := by
          rw [writeReg_w32_eq_writeReg64_zeroExt]; rfl
        rw [hW32O]
        have hRb3Rs : rb3.readReg64 (.gpr iRs) = (1#32).zeroExtend 64 :=
          readReg64_writeReg64_gpr_same rb2 h31Rs 1#64
        have hEv12 : evalPureInstr? (pc0 + 12#64) (.cbz .W32 true (.gpr iRs) (BitVec.ofInt 64 (-12))) rb3 =
            some (pc0, rb3) := by
          rw [evalPureInstr?_cbnz_w32 (pc0 + 12#64) (BitVec.ofInt 64 (-12)) rb3 hRb3Rs, hPcBack]; rfl
        rw [← hPc12]
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn rb3 ∗ (ptsTo ea .full oldBs ∗ exclFuel k')) (by sep_perm) ?_
        refine step_atom_pure_noReloc (ctx := ctx) (atom := atom) (pl := pl) (off := off + 12)
          (inst := .cbz .W32 true (.gpr iRs) (BitVec.ofInt 64 (-12))) (rb := rb3) (rb' := rb3)
          (nextPc := pc0) hCode hOffAl12 (by omega) hNoRel12 hAlignAtom hDec12
          (by rw [hPc12]; exact hEv12) ?_
        have hRb3Rn : rb3.readReg64 (.gpr iRn) = ea := by
          rw [readReg64_writeReg64_gpr_other rb2 h31Rs hRsRn.symm, hRb2Rn]
        have hRb3Rm : rb3.readReg64 (.gpr iRm) = rmVal := by
          rw [readReg64_writeReg64_gpr_other rb2 h31Rs hRsRm.symm, hRb2Rm]
        have hOtherNext : ∀ l : Arm64Loc, l ≠ rdLoc → l ≠ rsLoc →
            Arm64Loc.readMachineRegs rb3 l = Arm64Loc.readMachineRegs rb l := by
          intro l hneRd hneRs
          calc Arm64Loc.readMachineRegs rb3 l
              = Arm64Loc.readMachineRegs rb2 l := readMachineRegs_writeReg64_gpr_other rb2 hLtRs 1#64 hneRs
            _ = Arm64Loc.readMachineRegs rb1 l := readMachineRegs_writeReg64_gpr_other rb1 hLtRd _ hneRd
            _ = Arm64Loc.readMachineRegs rbCur l := readMachineRegs_writeReg64_gpr_other rbCur hLtRd _ hneRd
            _ = Arm64Loc.readMachineRegs rb l := hOther l hneRd hneRs
        refine Reaches.mono_pre (by sep_perm) (ih rb3 hRb3Rn hRb3Rm hOtherNext)

private theorem matchMuslLlscOr32LoopAt_sound {atom : CodeAtom} {off : Nat}
    {acq rel : Bool} {rn rm rd rs : Reg}
    (h : matchMuslLlscOr32LoopAt atom off = some (acq, rel, rn, rm, rd, rs)) :
    off % 4 = 0 ∧ off + 16 ≤ atom.bytes.length ∧
    relocSiteAt atom.relocs off = none ∧
    relocSiteAt atom.relocs (off + 4) = none ∧
    relocSiteAt atom.relocs (off + 8) = none ∧
    relocSiteAt atom.relocs (off + 12) = none ∧
    _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldxr .W32 acq rn rd) ∧
    (∃ op1 op2 : Reg, ((op1 = rm ∧ op2 = rd) ∨ (op1 = rd ∧ op2 = rm)) ∧
      _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 4)) =
        some (.logicalShift .W32 .ORR rd op1 op2 .LSL 0)) ∧
    _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 8)) = some (.stxr .W32 rel rs rn rd) ∧
    _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 12)) =
      some (.cbz .W32 true rs (BitVec.ofInt 64 (-12))) ∧
    rd ≠ rn ∧ rs ≠ rn ∧ rd ≠ rm ∧ rs ≠ rm ∧ rs ≠ rd := by
  unfold matchMuslLlscOr32LoopAt at h
  split at h
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hCond
    rcases hCond with ⟨⟨⟨⟨⟨hOffAl, hOffBnd⟩, hNoRel0⟩, hNoRel4⟩, hNoRel8⟩, hNoRel12⟩
    split at h
    · rename_i acq0 rn0 rd0 rd1 op1 op2 rel8 rs8 rn2 rd2 rs2 offCbz hDec0 hDec4 hDec8 hDec12
      split at h
      · rename_i hRegEq
        have hRegBeq : ∀ {a b : Reg}, (a == b) = true → a = b := fun {a b} hab => by
          cases a <;> cases b <;> first | rfl | cases hab | (congr 1; exact beq_iff_eq.mp hab)
        have hRegBne : ∀ {a b : Reg}, (a != b) = true → a ≠ b := fun {a b} hab heq => by
          subst heq; cases a with
          | sp | xzr => cases hab
          | gpr i =>
              have h1 : (Reg.gpr i == Reg.gpr i) = true := by
                change (i == i) = true; exact beq_self_eq_true i
              simp [bne, h1] at hab
        simp only [Bool.and_eq_true] at hRegEq
        rcases hRegEq with ⟨⟨⟨⟨hR1, hR2⟩, hR3⟩, hR4⟩, hR5⟩
        rw [hRegBeq hR1] at hDec4
        rw [hRegBeq hR2, hRegBeq hR3] at hDec8
        rw [hRegBeq hR4, beq_iff_eq.mp hR5] at hDec12
        dsimp only at h
        split at h
        · cases h
        · rename_i rm' hRm
          have hOp : (op1 = rm' ∧ op2 = rd0) ∨ (op1 = rd0 ∧ op2 = rm') := by
            by_cases h2 : (op2 == rd0) = true
            · simp only [h2, ↓reduceIte, Option.some.injEq] at hRm
              exact Or.inl ⟨hRm, hRegBeq h2⟩
            · have h2f : (op2 == rd0) = false := Bool.eq_false_iff.mpr h2
              simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hRm
              by_cases h1 : (op1 == rd0) = true
              · simp only [h1, ↓reduceIte, Option.some.injEq] at hRm
                exact Or.inr ⟨hRegBeq h1, hRm⟩
              · have h1f : (op1 == rd0) = false := Bool.eq_false_iff.mpr h1
                simp [h1f] at hRm
          split at h
          · split at h
            · rename_i hNe
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true] at hNe
              exact ⟨hOffAl, hOffBnd, hNoRel0, hNoRel4, hNoRel8, hNoRel12,
                hDec0, ⟨op1, op2, hOp, hDec4⟩, hDec8, hDec12,
                hRegBne hNe.1.1.1.1, hRegBne hNe.1.1.1.2, hRegBne hNe.1.1.2,
                hRegBne hNe.1.2, hRegBne hNe.2⟩
            · cases h
          · cases h
      · cases h
    · cases h
  · cases h

public section

/-- Soundness of `checkMuslLlscOr32Loop` (fused 4-instruction 32-bit LL/SC atomic-OR loop
    lowered to `Op.rmwAtm .or .w32 ord`, discharging `exclFuel` internally). -/
theorem checkMuslLlscOr32Loop_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {off : Nat}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkMuslLlscOr32Loop atom cc off st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
          (fun out _ => onExit out) opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 16#64) cont) :
    (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) cc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
        (fun out _ => onExit out) remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc0 := pl.atomAddr atom.id + BitVec.ofNat 64 off
  unfold checkMuslLlscOr32Loop at hChk
  cases hMatchLoop : matchMuslLlscOr32LoopAt atom off with
  | none => rw [hMatchLoop] at hChk; cases hChk
  | some tup =>
      rcases tup with ⟨acq, rel, rn, rm, rd, rs⟩
      rw [hMatchLoop] at hChk
      dsimp only at hChk
      cases hGprRn : arm64GprLoc? rn with
      | none => simp [hGprRn] at hChk
      | some rnLoc =>
      cases hGprRm : arm64GprLoc? rm with
      | none => simp [hGprRn, hGprRm] at hChk
      | some rmLoc =>
      cases hGprRd : arm64GprLoc? rd with
      | none => simp [hGprRn, hGprRm, hGprRd] at hChk
      | some rdLoc =>
      cases hGprRs : arm64GprLoc? rs with
      | none => simp [hGprRn, hGprRm, hGprRd, hGprRs] at hChk
      | some rsLoc =>
      simp only [hGprRn, hGprRm, hGprRd, hGprRs] at hChk
      cases hClob : (canClobberLoc cc st rdLoc && canClobberLoc cc st rsLoc) with
      | false => simp [hClob] at hChk
      | true =>
          simp only [hClob, ↓reduceIte] at hChk
          cases hLkRn : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
          | none => simp [hLkRn] at hChk
          | some rnVar =>
          cases hLkRm : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rmLoc with
          | none => simp [hLkRn, hLkRm] at hChk
          | some rmVar =>
          simp only [hLkRn, hLkRm] at hChk
          let ord := muslLlscOr32Ord acq rel
          let pref := muslLlscOr32Ops rnVar rmVar ord
          cases hPref : matchExactOpsPrefix pref remOps with
          | none => simp [pref, ord, hPref] at hChk
          | some rest =>
              simp only [pref, ord, hPref, Option.some.injEq, Prod.mk.injEq] at hChk
              rcases hChk with ⟨rfl, rfl⟩
              obtain ⟨hOffAl, hOffBnd, hNoRel0, hNoRel4, hNoRel8, hNoRel12,
                hDec0, ⟨op1, op2, hOpRm, hDec4⟩, hDec8, hDec12,
                hRdRn, hRsRn, hRdRm, hRsRm, hRsRd⟩ := matchMuslLlscOr32LoopAt_sound hMatchLoop
              obtain ⟨iRn, hLtRn, rfl, rfl, _⟩ := arm64GprLoc?_some_elim hGprRn
              obtain ⟨iRm, hLtRm, rfl, rfl, _⟩ := arm64GprLoc?_some_elim hGprRm
              obtain ⟨iRd, hLtRd, rfl, rfl, _⟩ := arm64GprLoc?_some_elim hGprRd
              obtain ⟨iRs, hLtRs, rfl, rfl, _⟩ := arm64GprLoc?_some_elim hGprRs
              have hRdRn' : iRd ≠ iRn := fun h => hRdRn (by rw [h])
              have hRsRn' : iRs ≠ iRn := fun h => hRsRn (by rw [h])
              have hRdRm' : iRd ≠ iRm := fun h => hRdRm (by rw [h])
              have hRsRm' : iRs ≠ iRm := fun h => hRsRm (by rw [h])
              have hRsRd' : iRs ≠ iRd := fun h => hRsRd (by rw [h])
              rw [matchExactOpsPrefix_sound hPref, l1StepRel_unpack]
              refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_erased) ?_
              refine Entails.trans
                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                  (wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                      (fun out _ => onExit out) (pref ++ rest) env k ∗
                    (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                      tpidrOwn .discarded s.tpidrEl0 ∗
                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
                (by sep_perm)
                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
              let rb := MachineRegs.ofState s
              let ea := rb.readReg64 (.gpr iRn)
              let rmVal := rb.readReg64 (.gpr iRm)
              have hEvRn : envGet env rnVar = .int .w64 ea := by
                have h1 := hMatch _ _ hLkRn
                rw [readLoc_gpr_eq_readReg64 s (.gpr iRn) _ hGprRn] at h1
                exact h1.symm
              have hEvRm : envGet env rmVar = .int .w64 rmVal := by
                have h1 := hMatch _ _ hLkRm
                rw [readLoc_gpr_eq_readReg64 s (.gpr iRm) _ hGprRm] at h1
                exact h1.symm
              obtain ⟨pAl, hLenAl, hWpAl⟩ :=
                eval_natAlignAssertOps_w32 (envCtx := envCtx) (cfg := { tlsBase := tp })
                  (ab := fs.ab) (onExit := fun out _ => onExit out)
                  (k := fun e1 => wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                    (fun out _ => onExit out)
                    ([.pure (.trunc .w64 .w32) [rmVar + 4],
                      .rmwAtm .or .w32 ord (rnVar + 5) 0] ++ rest) e1 k)
                  hEvRn
              have hEvRm4 : envGet (pAl ++ env) (rmVar + 4) = .int .w64 rmVal := by
                rw [← hLenAl, envGet_shift, hEvRm]
              have hEvRn5 : (envGet (.int .w32 (BitVec.truncate W.w32.bits rmVal) :: (pAl ++ env)) (rnVar + 5)).as64 = ea := by
                change (envGet (pAl ++ env) (rnVar + 4)).as64 = ea
                rw [← hLenAl, envGet_shift, hEvRn]
              have hPrefWp :
                  wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                    (fun out _ => onExit out) (pref ++ rest) env k ⊢
                  ⌜MemWidth.W32.isAligned ea = true⌝ ∗
                    ∃ₛ oldBs : List (BitVec 8),
                      let old := Val.decodeLE .w32 oldBs
                      let newBs := Val.encodeLE .w32 (.int .w32 (old.asInt .w32 ||| rmVal.truncate 32))
                      ⌜oldBs.length = 4⌝ ∗ ptsTo ea .full oldBs ∗
                        (ptsTo ea .full newBs -∗
                          wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                            (fun out _ => onExit out) rest
                            (old :: .int .w32 (rmVal.truncate 32) :: (pAl ++ env)) k) := by
                dsimp only [pref, muslLlscOr32Ops]
                rw [List.append_assoc, wpOps_append_erased]
                refine Entails.trans hWpAl (sepConj_mono_right _ ?_)
                simp only [List.cons_append, List.nil_append]
                rw [arm64_wpOps_cons, arm64_wpOp_pure_erased]
                simp only [evalCorePureOp, envGetList, List.map, hEvRm4, argAt,
                  List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
                rw [arm64_wpOps_cons, arm64_wpOp_rmwAtm_erased]
                rw [hEvRn5]
                simp only [MemW.bytes, envGet, List.getD,
                  List.getElem?_cons_zero, Option.getD_some, evalRmwVal, evalRmwBv, Val.asInt]
                exact Entails.refl _
              refine Entails.trans (sepConj_mono_left _ hPrefWp) ?_
              refine Entails.trans
                (Q := ⌜MemWidth.W32.isAligned ea = true⌝ ∗
                  ((∃ₛ oldBs : List (BitVec 8),
                      let old := Val.decodeLE .w32 oldBs
                      let newBs := Val.encodeLE .w32 (.int .w32 (old.asInt .w32 ||| rmVal.truncate 32))
                      ⌜oldBs.length = 4⌝ ∗ ptsTo ea .full oldBs ∗
                        (ptsTo ea .full newBs -∗
                          wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                            (fun out _ => onExit out) rest
                            (old :: .int .w32 (rmVal.truncate 32) :: (pAl ++ env)) k)) ∗
                    (effErased ∗ ctx ∗ regsOwn rb ∗
                      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                      tpidrOwn .discarded s.tpidrEl0 ∗
                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                      retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s)))
                (by dsimp only [rb]; sep_perm)
                (pure_sepConj_elim_left fun hAlEa => ?_)
              refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
                (sepExists_elim fun oldBs => ?_)
              let old := Val.decodeLE .w32 oldBs
              let newBs := Val.encodeLE .w32 (.int .w32 (old.asInt .w32 ||| rmVal.truncate 32))
              let env' := old :: .int .w32 (rmVal.truncate 32) :: (pAl ++ env)
              let FrameR :=
                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                tpidrOwn .discarded s.tpidrEl0 ∗
                PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s ∗
                (ptsTo ea .full newBs -∗
                  wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                    (fun out _ => onExit out) rest env' k)
              refine Entails.trans
                (Q := ⌜oldBs.length = 4⌝ ∗
                  ((effErased ∗ ctx ∗ regsOwn rb ∗ ptsTo ea .full oldBs) ∗ FrameR))
                (by dsimp only [FrameR, old, newBs, env']; sep_perm)
                (pure_sepConj_elim_left fun hLenOld => ?_)
              have hReach := llscOr32_loop_reaches (onExit := onExit)
                hLtRn hLtRm hLtRd hLtRs hRdRn' hRsRn' hRdRm' hRsRm' hRsRd'
                hAlignAtom hCode hOffAl hOffBnd hNoRel0 hNoRel4 hNoRel8 hNoRel12
                hDec0 hOpRm hDec4 hDec8 hDec12 hLenOld hAlEa
              have hWpLoop := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
              have hFramed := Entails.trans (sepConj_mono_left FrameR hWpLoop) (wpAtEff_frame FrameR)
              refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
              refine Entails.trans
                (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                wpAtEff_bind
              refine Entails.trans (sepConj_elim_right _ _) ?_
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hPc' => ?_
              subst hPc'
              refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.refl _)
                (sepExists_elim fun rbEnd => ?_)
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hOtherEnd => ?_
              let s' := arm64ApplyRegs rbEnd s
              have hReadOther : ∀ l : Arm64Loc,
                  l ≠ .x ⟨iRd.toNat, hLtRd⟩ → l ≠ .x ⟨iRs.toNat, hLtRs⟩ →
                  Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
                intro l hne1 hne2
                rw [arm64ApplyRegs_readLoc, hOtherEnd l hne1 hne2,
                  Arm64Loc.readMachineRegs_ofState]
              have hSpS' : s'.sp = (fs.withSpOffset st.spOffset).currentSp := by
                have hSpR := hReadOther .sp (by intro h; cases h) (by intro h; cases h)
                simp only [Arm64Loc.readLoc] at hSpR
                injection hSpR with _ hsp'; rw [hsp', hSpEq]
              have hTlsS' : s'.tpidrEl0 = tp := by rw [arm64ApplyRegs_tpidr, hTlsEq]
              simp only [Bool.and_eq_true, canClobberLoc] at hClob
              rcases hClob with ⟨⟨hNotSavRd, hDisjRd⟩, ⟨hNotSavRs, hDisjRs⟩⟩
              have hNotSavRd' : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap
                  (.x ⟨iRd.toNat, hLtRd⟩) = false := Bool.eq_false_iff.mpr (by simpa using hNotSavRd)
              have hNotSavRs' : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap
                  (.x ⟨iRs.toNat, hLtRs⟩) = false := Bool.eq_false_iff.mpr (by simpa using hNotSavRs)
              have hPresS' := preservedMap_interp_congr_kill2 (fs := fs.withSpOffset st.spOffset)
                hNotSavRd' hNotSavRs' hReadOther
              have hRetS' := retAddrRes_congr_kill2 (cc := cc) (fs := fs.withSpOffset st.spOffset)
                hDisjRd hDisjRs hReadOther
              have hMatchS' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                  (@LocMap.kill Arm64Loc arm64LocDecEq
                    (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 6)
                      (.x ⟨iRd.toNat, hLtRd⟩)) (.x ⟨iRs.toNat, hLtRs⟩)) env' s' := by
                intro l v hl
                have hneRs : l ≠ .x ⟨iRs.toNat, hLtRs⟩ := by
                  intro h; subst h; rw [@LocMap.lookup_kill_self _ arm64LocDecEq] at hl; cases hl
                have hl1 : @LocMap.lookup Arm64Loc arm64LocDecEq
                    (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 6)
                      (.x ⟨iRd.toNat, hLtRd⟩)) l = some v := by
                  simpa [@LocMap.lookup_kill_ne _ arm64LocDecEq _ _ _ hneRs] using hl
                have hneRd : l ≠ .x ⟨iRd.toNat, hLtRd⟩ := by
                  intro h; subst h; rw [@LocMap.lookup_kill_self _ arm64LocDecEq] at hl1; cases hl1
                have hl2 : @LocMap.lookup Arm64Loc arm64LocDecEq
                    (LocMap.shift st.locMap 6) l = some v := by
                  simpa [@LocMap.lookup_kill_ne _ arm64LocDecEq _ _ _ hneRd] using hl1
                have hLen6 : ([old, .int .w32 (rmVal.truncate 32)] ++ pAl).length = 6 := by
                  simp [hLenAl]
                have hEnvEq : env' = ([old, .int .w32 (rmVal.truncate 32)] ++ pAl) ++ env := by
                  simp [env']
                rw [hEnvEq, hReadOther l hneRd hneRs]
                rw [← hLen6] at hl2
                exact envMatches_shift_list hMatch l v hl2
              refine Entails.trans ?_ (hCont s' env')
              rw [l1StepRel_unpack, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr,
                hPresS', hRetS']
              refine Entails.trans
                (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                  (regsOwn rbEnd ∗ tpidrOwn .discarded s.tpidrEl0 ∗
                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes arm64L0Machine cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                  ((ptsTo ea .full newBs -∗
                      wpOps arm64V4Arch .erased envCtx ({ tlsBase := tp } : Arm64CallCfg) fs.ab
                        (fun out _ => onExit out) rest env' k) ∗
                    ptsTo ea .full newBs))
                (by dsimp only [FrameR]; sep_perm) ?_
              refine sepConj_mono_right _ ?_
              refine sepConj_mono ?_ (sepImp_mp _ _)
              exact pure_sepConj_intro_left ⟨hMatchS', hSpS', hTlsS'⟩
                (Entails.of_eq (by sep_perm))

end -- public section

end VerifiedLibraries.MuslRust.V4
