/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert

/-!
# Compact VDec Decompilation Builder (`VDecCompact`)

Eliminates duplicated `FnMachBlock`, per-block `List (BitVec 8)`, unstepped
`BasicBlock`, and per-block `_mach`/`_lift` theorem boilerplate across `Tier1a`
mutant `*Decomp.lean` files while producing the exact same `CodeAtom`,
`FnMachCFG`, `IRFn`, and kernel-checked `checkFnDecompiled` certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.VDecCompact

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift

/-- Compact description of one basic block in a mutant function atom. -/
structure CompactBlock where
  gap : List (BitVec 32) := []
  words : List (BitVec 32)
  hasTerm : Bool := true
  isUnreachable : Bool := false

/-- Compact description of a full function atom + VDec lifting hints. -/
structure CompactFn where
  atomId : AtomId
  symSigs : List (TargetRef × Nat × Nat)
  sretSyms : List SymId := []
  symSimdSigs : List (SymId × Nat × Nat) := []
  relocs : List RelocSite
  /-- Optional `(byteOff, symId)` overrides when two `symSigs` entries share a `TargetRef`. -/
  symOv : List (Nat × Nat) := []
  blocks : List CompactBlock
  tail : List (BitVec 32) := []
  hints : FnHints

/-- Convert a list of 32-bit little-endian AArch64 instruction words to bytes. -/
def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

/-- Compute starting byte offsets for every block in `blocks`. -/
def blockOffsAux (off : Nat) : List CompactBlock → List Nat
  | [] => []
  | b :: rest =>
      let blkOff := off + b.gap.length * 4
      blkOff :: blockOffsAux (blkOff + b.words.length * 4) rest

/-- Starting byte offsets of all blocks in `cf`. -/
def CompactFn.blockOffs (cf : CompactFn) : List Nat :=
  blockOffsAux 0 cf.blocks

/-- `(gapBytes, blockBytes)` chunks consumed by `checkFnDecompiled_of_perBlock`. -/
def CompactFn.chunks (cf : CompactFn) : List (List (BitVec 8) × List (BitVec 8)) :=
  cf.blocks.map fun b => (wordsToBytes b.gap, wordsToBytes b.words)

/-- Trailing cold bytes after the last block. -/
def CompactFn.tailBytes (cf : CompactFn) : List (BitVec 8) :=
  wordsToBytes cf.tail

/-- Canonical `CodeAtom` with bytes built from `cf.chunks` and `cf.tailBytes`. -/
def CompactFn.atom (cf : CompactFn) : CodeAtom :=
  { id := cf.atomId
    bytes := (cf.chunks.flatMap fun p => p.1 ++ p.2) ++ cf.tailBytes
    relocs := cf.relocs
    align := 4 }

/-- Look up `(symId, argCount, retCount)` for relocation target `t` at `off`. -/
def lookupSym (symSigs : List (TargetRef × Nat × Nat))
    (symOv : List (Nat × Nat)) (off : Nat) (t : TargetRef) : Nat × Nat × Nat :=
  match symOv.find? (fun p => p.1 == off) with
  | some (_, sid) =>
      match symSigs[sid]? with
      | some (_, ac, rc) => (sid, ac, rc)
      | none => (sid, 0, 0)
  | none =>
      let rec go (idx : Nat) : List (TargetRef × Nat × Nat) → Nat × Nat × Nat
        | [] => (0, 0, 0)
        | (t', ac, rc) :: rest =>
            if t' == t then (idx, ac, rc) else go (idx + 1) rest
      go 0 symSigs

/-- Decode a list of 32-bit instruction words starting at `off` into `FnMachInst`s,
    reconstructing relocation expectations directly from `relocs` and `symSigs`.
    Structurally recursive via `skip` (for 8-byte `.adrpAdd` pairs) so kernel reduction
    avoids `WellFounded.fix`. -/
def decodeWordsAux (symSigs : List (TargetRef × Nat × Nat)) (sretSyms : List SymId)
    (symSimdSigs : List (SymId × Nat × Nat)) (relocs : List RelocSite)
    (symOv : List (Nat × Nat)) : Nat → Bool → List (BitVec 32) → List FnMachInst
  | _, _, [] => []
  | off, true, _ :: rest =>
      decodeWordsAux symSigs sretSyms symSimdSigs relocs symOv (off + 4) false rest
  | off, false, w0 :: rest =>
      match relocSiteAt relocs off with
      | none =>
          { inst := (Arm64.decode w0).getD (.udf 0#16) } ::
            decodeWordsAux symSigs sretSyms symSimdSigs relocs symOv (off + 4) false rest
      | some r1 =>
          match r1.kind with
          | .call26 =>
              let eff := effectiveCallTarget r1.target r1.addend
              let (sid, ac, rc) := lookupSym symSigs symOv off eff
              let (vac, vrc) := symSimdSigOf symSimdSigs sid
              let rel : RelocExpect :=
                if sretSyms.contains sid then
                  .call26Sret sid r1.target ac rc 0#8 r1.addend vac vrc
                else
                  .call26 sid r1.target ac rc 0#8 r1.addend vac vrc
              { inst := .bl 0#64, reloc := rel } ::
                decodeWordsAux symSigs sretSyms symSimdSigs relocs symOv (off + 4) false rest
          | .jump26 =>
              let eff := effectiveCallTarget r1.target r1.addend
              let (sid, ac, _) := lookupSym symSigs symOv off eff
              let (vac, _) := symSimdSigOf symSimdSigs sid
              let rel : RelocExpect :=
                if sretSyms.contains sid then
                  .jump26Sret sid r1.target ac r1.addend vac
                else
                  .jump26 sid r1.target ac r1.addend vac
              { inst := .b 0#64, reloc := rel } ::
                decodeWordsAux symSigs sretSyms symSimdSigs relocs symOv (off + 4) false rest
          | .adrpHi21 =>
              match rest with
              | w1 :: _ =>
                  match relaxableAdrpAddWords relocs off w0 w1 with
                  | some (rdBits, _) =>
                      let (sid, _, _) := lookupSym symSigs symOv off r1.target
                      let rd := Reg.fromZRBits (rdBits.setWidth 5)
                      { inst := .adr true rd 0#64
                        reloc := .adrpAdd sid r1.target r1.addend rd } ::
                        decodeWordsAux symSigs sretSyms symSimdSigs relocs symOv (off + 4) true rest
                  | none =>
                      let (sid, _, _) := lookupSym symSigs symOv off r1.target
                      let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
                      { inst := .adr true rd 0#64
                        reloc := .adrpPage sid r1.target r1.addend rd } ::
                        decodeWordsAux symSigs sretSyms symSimdSigs relocs symOv (off + 4) false rest
              | [] =>
                  let (sid, _, _) := lookupSym symSigs symOv off r1.target
                  let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
                  [{ inst := .adr true rd 0#64
                     reloc := .adrpPage sid r1.target r1.addend rd }]
          | k =>
              let (sid, _, _) := lookupSym symSigs symOv off r1.target
              let inst := (Arm64.decode w0).getD (.udf 0#16)
              { inst := inst
                reloc := .ldstLo12 sid r1.target r1.addend k } ::
                decodeWordsAux symSigs sretSyms symSimdSigs relocs symOv (off + 4) false rest

def decodeWords (symSigs : List (TargetRef × Nat × Nat)) (sretSyms : List SymId)
    (symSimdSigs : List (SymId × Nat × Nat)) (relocs : List RelocSite)
    (symOv : List (Nat × Nat)) (off : Nat) (ws : List (BitVec 32)) : List FnMachInst :=
  decodeWordsAux symSigs sretSyms symSimdSigs relocs symOv off false ws

/-- Split a non-empty list into `(init, some last)`, or `([], none)` if empty. -/
def splitLastOpt {α : Type _} : List α → List α × Option α
  | [] => ([], none)
  | [x] => ([], some x)
  | x :: xs =>
      let (init, last) := splitLastOpt xs
      (x :: init, last)

/-- Decode one `CompactBlock` at byte offset `startOff` into a `FnMachBlock`. -/
def CompactFn.decodeBlock (cf : CompactFn) (startOff : Nat) (cb : CompactBlock) :
    FnMachBlock :=
  if cb.isUnreachable then
    { startOff := startOff, insts := [], term := none, isUnreachable := true }
  else
    let all := decodeWords cf.symSigs cf.sretSyms cf.symSimdSigs cf.relocs cf.symOv
      startOff cb.words
    if cb.hasTerm then
      let (insts, term) := splitLastOpt all
      { startOff := startOff, insts := insts, term := term }
    else
      { startOff := startOff, insts := all, term := none }

/-- Decoded `FnMachBlock` list for `cf`. -/
def CompactFn.machBlocks (cf : CompactFn) : List FnMachBlock :=
  (cf.blockOffs.zip cf.blocks).map fun (off, cb) => cf.decodeBlock off cb

/-- Reconstructed `FnMachCFG` for `cf`. -/
def CompactFn.machCFG (cf : CompactFn) : FnMachCFG :=
  { entry := 0
    symSigs := cf.symSigs
    sretSyms := cf.sretSyms
    symSimdSigs := cf.symSimdSigs
    blocks := cf.machBlocks }

/-- Fallback empty unreachable `BasicBlock`. -/
def emptyBasicBlock : BasicBlock :=
  { params := [], ops := [], term := .unreachable }

/-- Lift one decoded block to `BasicBlock`, defaulting to `emptyBasicBlock` on failure. -/
def liftOrEmpty (offs : List Nat) (hints : FnHints) (idx : Nat) (b : FnMachBlock) :
    BasicBlock :=
  (liftFnBlockFast offs hints idx b).getD emptyBasicBlock

/-- Build `IRFn.blocks` without forcing `decodeBlock`/`liftFnBlockFast` on overridden blocks. -/
def buildIRBlocks (cf : CompactFn) (offs : List Nat)
    (irOverrides : List (Nat × BasicBlock)) : Nat → List (Nat × CompactBlock) → List BasicBlock
  | _, [] => []
  | i, (off, cb) :: rest =>
      let blk := match irOverrides.find? (fun p => p.1 == i) with
        | some (_, ir) => ir
        | none => liftOrEmpty offs cf.hints i (cf.decodeBlock off cb)
      blk :: buildIRBlocks cf offs irOverrides (i + 1) rest

/-- Lifted `BasicBlock` list for `cf`, using concrete overrides on stepped blocks. -/
def CompactFn.irBlocks (cf : CompactFn)
    (irOverrides : List (Nat × BasicBlock) := []) : List BasicBlock :=
  let offs := cf.blockOffs
  buildIRBlocks cf offs irOverrides 0 (offs.zip cf.blocks)

/-- Compact helper for `FnBlockInHint` with shared callee-saved `symLocs` and `hasFlags := false`. -/
def mkBIn (spOff : Int) (symLocs : List (Loc × SymVal))
    (ssaLocs : List (Loc × Ty)) (hasFlags : Bool := false) : FnBlockInHint :=
  { spOff := spOff, symLocs := symLocs, ssaLocs := ssaLocs, hasFlags := hasFlags }

/-- Standard contiguous saved callee-register slots `[(slot s, x29), (slot s+1, x30), ...]`. -/
def savedCalleeSlots (startSlot : Nat) (regs : List CalleeReg) :
    List (Loc × SymVal) :=
  regs.zipIdx.map fun (r, i) => (.slot (startSlot + i), .savedCallee r)

/-- Entry-block callee-saved registers in their initial GPRs (`x19..x30`). -/
def entryCalleeGprs (regs : List (Nat × CalleeReg)) : List (Loc × SymVal) :=
  regs.map fun (n, r) => (.gpr (BitVec.ofNat 5 n), .savedCallee r)

/-- Standard full `x19..x30` entry callee-saved GPR mapping. -/
def allEntryCalleeGprs : List (Loc × SymVal) :=
  entryCalleeGprs [(19, .x19), (20, .x20), (21, .x21), (22, .x22), (23, .x23), (24, .x24),
    (25, .x25), (26, .x26), (27, .x27), (28, .x28), (29, .x29), (30, .x30)]

/-- Compact helper for a list of `.i64` GPR SSA locations. -/
def g64 (regs : List Nat) : List (Loc × Ty) :=
  regs.map fun r => (.gpr (BitVec.ofNat 5 r), .i64)

/-- Lifting check helper: avoids evaluating `liftFnBlockFast` twice on unstepped blocks. -/
def checkLiftEntry (offs : List Nat) (hints : FnHints)
    (irOverrides : List (Nat × BasicBlock)) (p : FnMachBlock × Nat) : Bool :=
  match irOverrides.find? (fun q => q.1 == p.2) with
  | some (_, ir) => liftFnBlockFast offs hints p.2 p.1 == some ir
  | none => (liftFnBlockFast offs hints p.2 p.1).isSome

theorem liftFnBlockFast_of_checkLiftEntry (offs : List Nat) (hints : FnHints)
    (irOverrides : List (Nat × BasicBlock)) (b : FnMachBlock) (i : Nat)
    (h : checkLiftEntry offs hints irOverrides (b, i) = true) :
    (liftFnBlockFast offs hints i b ==
      some (match irOverrides.find? (fun q => q.1 == i) with
            | some (_, ir) => ir
            | none => liftOrEmpty offs hints i b)) = true := by
  unfold checkLiftEntry at h
  cases hf : irOverrides.find? (fun q => q.1 == i) with
  | some q =>
      simp only [hf] at h ⊢
      exact h
  | none =>
      simp only [hf] at h ⊢
      unfold liftOrEmpty
      cases hl : liftFnBlockFast offs hints i b with
      | none => simp [hl] at h
      | some ir => simp

/-- Prove `xs.all p = true` by discharging fixed-size chunks `(xs.drop (k * chunk)).take chunk`. -/
theorem list_all_of_chunks {α : Type _} (p : α → Bool) (xs : List α)
    (chunk : Nat) (hpos : 0 < chunk)
    (h : ∀ k, (xs.drop (k * chunk) |>.take chunk).all p = true) :
    xs.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hmem : xs[i] ∈ (xs.drop ((i / chunk) * chunk)).take chunk := by
    rw [List.mem_iff_getElem]
    have hrem : i % chunk < chunk := Nat.mod_lt i hpos
    have hidx : (i / chunk) * chunk + i % chunk = i := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i chunk
    refine ⟨i % chunk, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop, hidx]
  exact List.all_eq_true.mp (h (i / chunk)) _ hmem

/-- Direct entry-level machine-code check (never forces decoding outside a slice). -/
def CompactFn.checkMachEntry (cf : CompactFn) (p : Nat × CompactBlock) : Bool :=
  checkFnMachBlockBytes cf.atom.relocs (wordsToBytes p.2.words) (cf.decodeBlock p.1 p.2)

/-- Direct entry-level lifting check (takes precomputed `offs` to avoid recomputing `cf.blockOffs`). -/
def CompactFn.checkLiftEntryDirect (cf : CompactFn) (offs : List Nat)
    (irOverrides : List (Nat × BasicBlock)) (p : (Nat × CompactBlock) × Nat) : Bool :=
  checkLiftEntry offs cf.hints irOverrides (cf.decodeBlock p.1.1 p.1.2, p.2)

private theorem listForall2_mach_direct (cf : CompactFn) :
    ∀ (offs : List Nat) (blks : List CompactBlock),
      offs.length = blks.length →
      (offs.zip blks).all cf.checkMachEntry = true →
      ListForall2 (fun p b => checkFnMachBlockBytes cf.atom.relocs p.2 b = true)
        (blks.map fun b => (wordsToBytes b.gap, wordsToBytes b.words))
        ((offs.zip blks).map fun (off, cb) => cf.decodeBlock off cb)
  | [], [], _, _ => .nil
  | _ :: _, [], hlen, _ => by cases hlen
  | [], _ :: _, hlen, _ => by cases hlen
  | o :: os, b :: bs, hlen, hall => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.map_cons] at hall ⊢
      exact .cons hall.1 (listForall2_mach_direct cf os bs (Nat.succ.inj hlen) hall.2)

private theorem listForall2_lift_direct (cf : CompactFn) (offs : List Nat)
    (irOverrides : List (Nat × BasicBlock)) :
    ∀ (idx : Nat) (xs : List (Nat × CompactBlock)),
      (xs.zipIdx idx).all (cf.checkLiftEntryDirect offs irOverrides) = true →
      ListForall2 (fun p ir => (liftFnBlockFast offs cf.hints p.2 p.1 == some ir) = true)
        ((xs.map fun (off, cb) => cf.decodeBlock off cb).zipIdx idx)
        (buildIRBlocks cf offs irOverrides idx xs)
  | _, [], _ => .nil
  | idx, (off, cb) :: rest, hall => by
      simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, List.map_cons,
        buildIRBlocks] at hall ⊢
      exact .cons (liftFnBlockFast_of_checkLiftEntry offs cf.hints irOverrides
        (cf.decodeBlock off cb) idx hall.1) (listForall2_lift_direct cf offs irOverrides (idx + 1) rest hall.2)

/-- Slice-friendly `checkFnDecompiled` certificate for any `IRFn` whose `blocks` equal
    `cf.irBlocks irOverrides` (so `params`/`retTys`/`allocas` stay literal constants). -/
theorem CompactFn.checkFnDecompiled_ok_direct (cf : CompactFn) (fn : IRFn)
    (irOverrides : List (Nat × BasicBlock) := [])
    (hblocks : fn.blocks = cf.irBlocks irOverrides := by rfl)
    (hmeta : checkFnCertMeta cf.atom cf.machCFG cf.hints fn
      cf.chunks cf.tailBytes cf.blockOffs = true)
    (hlen : cf.blockOffs.length = cf.blocks.length := by decide)
    (hmach : (cf.blockOffs.zip cf.blocks).all cf.checkMachEntry = true)
    (hlift : ((cf.blockOffs.zip cf.blocks).zipIdx 0).all
      (cf.checkLiftEntryDirect cf.blockOffs irOverrides) = true)
    (hnoGot : cf.machCFG.hasGotRelocs = false := by decide) :
    checkFnDecompiled cf.atom cf.machCFG cf.hints fn = true := by
  refine checkFnDecompiled_of_perBlock cf.chunks cf.tailBytes cf.blockOffs hmeta
    (listForall2_mach_direct cf cf.blockOffs cf.blocks hlen hmach) ?_ hnoGot rfl
  rw [hblocks]
  exact listForall2_lift_direct cf cf.blockOffs irOverrides 0 (cf.blockOffs.zip cf.blocks) hlift

end BugInjection.Proofs.Computational.Tier1a.VDecCompact
