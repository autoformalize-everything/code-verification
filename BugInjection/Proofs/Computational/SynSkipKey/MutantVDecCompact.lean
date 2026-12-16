/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import BugInjection.Proofs.Computational.Tier1a.VDecCompact

/-!
# Zero-Hex Mutant VDec Decompilation Builder (`SynSkipKey.MutantVDecCompact`)

Extends `Tier1a.VDecCompact` for mutant `*Decomp.lean` files backed by existing
`GeneratedLean.BugInjectionMutantAtoms` `CodeAtom`s: slices basic blocks directly
from `atom.bytes` by `(gapLen, blkLen, hasTerm, isUnreachable)` with zero hex
literals, zero `FnMachBlock` definitions, and zero per-block `_mach`/`_lift`
boilerplate while producing the exact kernel-checked `checkFnDecompiled` certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open BugInjection.Proofs.Computational.Tier1a.VDecCompact

/-- Byte-span descriptor of one basic block sliced from an existing `CodeAtom`. -/
structure MutantBlock where
  gapLen : Nat := 0
  blkLen : Nat
  hasTerm : Bool := true
  isUnreachable : Bool := false

/-- Standard contiguous block ending with a terminator (`gapLen := 0`, `hasTerm := true`). -/
def mb (blkLen : Nat) : MutantBlock := { blkLen := blkLen }

/-- Contiguous fall-through block (`gapLen := 0`, `hasTerm := false`). -/
def mbFall (blkLen : Nat) : MutantBlock := { blkLen := blkLen, hasTerm := false }

/-- Block preceded by `gapLen` skipped bytes. -/
def mbGap (gapLen blkLen : Nat) (hasTerm : Bool := true) : MutantBlock :=
  { gapLen := gapLen, blkLen := blkLen, hasTerm := hasTerm }

/-- Unreachable empty block preceded by `gapLen` skipped bytes. -/
def mbUnreach (gapLen : Nat := 0) : MutantBlock :=
  { gapLen := gapLen, blkLen := 0, hasTerm := false, isUnreachable := true }

/-- Compact mutant function specification backed directly by `atom : CodeAtom`. -/
structure MutantCompactFn where
  atom : CodeAtom
  symSigs : List (TargetRef × Nat × Nat)
  sretSyms : List SymId := []
  symSimdSigs : List (SymId × Nat × Nat) := []
  symOv : List (Nat × Nat) := []
  blocks : List MutantBlock
  hints : FnHints

/-- Convert little-endian bytes into 32-bit AArch64 instruction words. -/
def bytesToWords : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      (b3 ++ b2 ++ b1 ++ b0) :: bytesToWords rest
  | _ => []

/-- Compute `(gapStart, blkStart)` byte offsets for every block in `blocks`. -/
def mBlockSpansAux (off : Nat) : List MutantBlock → List (Nat × Nat)
  | [] => []
  | b :: rest =>
      let blkOff := off + b.gapLen
      (off, blkOff) :: mBlockSpansAux (blkOff + b.blkLen) rest

/-- Total bytes covered by `blocks` (starting offset of trailing cold bytes). -/
def mBlockEndAux (off : Nat) : List MutantBlock → Nat
  | [] => off
  | b :: rest => mBlockEndAux (off + b.gapLen + b.blkLen) rest

/-- `(gapStart, blkStart)` pairs for all blocks in `cf`. -/
def MutantCompactFn.blockSpans (cf : MutantCompactFn) : List (Nat × Nat) :=
  mBlockSpansAux 0 cf.blocks

/-- Starting byte offsets of all blocks in `cf`. -/
def MutantCompactFn.blockOffs (cf : MutantCompactFn) : List Nat :=
  cf.blockSpans.map Prod.snd

/-- `(gapBytes, blkBytes)` chunks sliced directly from `cf.atom.bytes`. -/
def MutantCompactFn.chunks (cf : MutantCompactFn) : List (List (BitVec 8) × List (BitVec 8)) :=
  (cf.blockSpans.zip cf.blocks).map fun ((prevEnd, blkOff), mb) =>
    ((cf.atom.bytes.drop prevEnd).take mb.gapLen,
     (cf.atom.bytes.drop blkOff).take mb.blkLen)

/-- Trailing cold bytes after the last block in `cf.atom.bytes`. -/
def MutantCompactFn.tailBytes (cf : MutantCompactFn) : List (BitVec 8) :=
  cf.atom.bytes.drop (mBlockEndAux 0 cf.blocks)

/-- Decode one `MutantBlock` at `startOff` directly from `cf.atom.bytes`. -/
def MutantCompactFn.decodeBlock (cf : MutantCompactFn) (startOff : Nat) (mb : MutantBlock) :
    FnMachBlock :=
  if mb.isUnreachable then
    { startOff := startOff, insts := [], term := none, isUnreachable := true }
  else
    let blkBytes := (cf.atom.bytes.drop startOff).take mb.blkLen
    let all := decodeWords cf.symSigs cf.sretSyms cf.symSimdSigs cf.atom.relocs cf.symOv
      startOff (bytesToWords blkBytes)
    if mb.hasTerm then
      let (insts, term) := splitLastOpt all
      { startOff := startOff, insts := insts, term := term }
    else
      { startOff := startOff, insts := all, term := none }

/-- Decoded `FnMachBlock` list for `cf`. -/
def MutantCompactFn.machBlocks (cf : MutantCompactFn) : List FnMachBlock :=
  (cf.blockOffs.zip cf.blocks).map fun (off, mb) => cf.decodeBlock off mb

/-- Reconstructed `FnMachCFG` for `cf`. -/
def MutantCompactFn.machCFG (cf : MutantCompactFn) : FnMachCFG :=
  { entry := 0
    symSigs := cf.symSigs
    sretSyms := cf.sretSyms
    symSimdSigs := cf.symSimdSigs
    blocks := cf.machBlocks }

/-- Build `IRFn.blocks` without touching `cf.atom.bytes` on overridden blocks. -/
def buildMutantIRBlocks (cf : MutantCompactFn) (offs : List Nat)
    (irOverrides : List (Nat × BasicBlock)) : Nat → List (Nat × MutantBlock) → List BasicBlock
  | _, [] => []
  | i, (off, mb) :: rest =>
      let blk := match irOverrides.find? (fun p => p.1 == i) with
        | some (_, ir) => ir
        | none => liftOrEmpty offs cf.hints i (cf.decodeBlock off mb)
      blk :: buildMutantIRBlocks cf offs irOverrides (i + 1) rest

/-- Lifted `BasicBlock` list for `cf`, using concrete overrides on stepped blocks. -/
def MutantCompactFn.irBlocks (cf : MutantCompactFn)
    (irOverrides : List (Nat × BasicBlock) := []) : List BasicBlock :=
  let offs := cf.blockOffs
  buildMutantIRBlocks cf offs irOverrides 0 (offs.zip cf.blocks)

/-- Direct entry-level machine-code check for `(startOff, mb)`. -/
def MutantCompactFn.checkMachEntry (cf : MutantCompactFn) (p : Nat × MutantBlock) : Bool :=
  checkFnMachBlockBytes cf.atom.relocs ((cf.atom.bytes.drop p.1).take p.2.blkLen)
    (cf.decodeBlock p.1 p.2)

/-- Direct entry-level lifting check using precomputed `offs`. -/
def MutantCompactFn.checkLiftEntryDirect (cf : MutantCompactFn) (offs : List Nat)
    (irOverrides : List (Nat × BasicBlock)) (p : (Nat × MutantBlock) × Nat) : Bool :=
  checkLiftEntry offs cf.hints irOverrides (cf.decodeBlock p.1.1 p.1.2, p.2)

private theorem listForall2_mach_direct (cf : MutantCompactFn) :
    ∀ (spans : List (Nat × Nat)) (blks : List MutantBlock),
      spans.length = blks.length →
      ((spans.map Prod.snd).zip blks).all cf.checkMachEntry = true →
      ListForall2 (fun p b => checkFnMachBlockBytes cf.atom.relocs p.2 b = true)
        ((spans.zip blks).map fun ((pe, bo), mb) =>
          ((cf.atom.bytes.drop pe).take mb.gapLen, (cf.atom.bytes.drop bo).take mb.blkLen))
        (((spans.map Prod.snd).zip blks).map fun (bo, mb) => cf.decodeBlock bo mb)
  | [], [], _, _ => .nil
  | _ :: _, [], hlen, _ => by cases hlen
  | [], _ :: _, hlen, _ => by cases hlen
  | (_, bo) :: ss, b :: bs, hlen, hall => by
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall ⊢
      exact .cons hall.1 (listForall2_mach_direct cf ss bs (Nat.succ.inj hlen) hall.2)

private theorem listForall2_lift_direct (cf : MutantCompactFn) (offs : List Nat)
    (irOverrides : List (Nat × BasicBlock)) :
    ∀ (idx : Nat) (xs : List (Nat × MutantBlock)),
      (xs.zipIdx idx).all (cf.checkLiftEntryDirect offs irOverrides) = true →
      ListForall2 (fun p ir => (liftFnBlockFast offs cf.hints p.2 p.1 == some ir) = true)
        ((xs.map fun (off, mb) => cf.decodeBlock off mb).zipIdx idx)
        (buildMutantIRBlocks cf offs irOverrides idx xs)
  | _, [], _ => .nil
  | idx, (off, mb) :: rest, hall => by
      simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, List.map_cons,
        buildMutantIRBlocks] at hall ⊢
      exact .cons (liftFnBlockFast_of_checkLiftEntry offs cf.hints irOverrides
        (cf.decodeBlock off mb) idx hall.1)
        (listForall2_lift_direct cf offs irOverrides (idx + 1) rest hall.2)

/-- Slice-friendly `checkFnDecompiled` certificate for any mutant `IRFn` whose `blocks` equal
    `cf.irBlocks irOverrides`. -/
theorem MutantCompactFn.checkFnDecompiled_ok_direct (cf : MutantCompactFn) (fn : IRFn)
    (irOverrides : List (Nat × BasicBlock) := [])
    (hblocks : fn.blocks = cf.irBlocks irOverrides := by rfl)
    (hmeta : checkFnCertMeta cf.atom cf.machCFG cf.hints fn
      cf.chunks cf.tailBytes cf.blockOffs = true)
    (hlen : cf.blockSpans.length = cf.blocks.length := by decide)
    (hmach : (cf.blockOffs.zip cf.blocks).all cf.checkMachEntry = true)
    (hlift : ((cf.blockOffs.zip cf.blocks).zipIdx 0).all
      (cf.checkLiftEntryDirect cf.blockOffs irOverrides) = true)
    (hnoGot : cf.machCFG.hasGotRelocs = false := by decide) :
    checkFnDecompiled cf.atom cf.machCFG cf.hints fn = true := by
  refine checkFnDecompiled_of_perBlock cf.chunks cf.tailBytes cf.blockOffs hmeta
    (listForall2_mach_direct cf cf.blockSpans cf.blocks hlen hmach) ?_ hnoGot rfl
  rw [hblocks]
  exact listForall2_lift_direct cf cf.blockOffs irOverrides 0 (cf.blockOffs.zip cf.blocks) hlift

/-- Generic `noVen` discharge from a finite list of call/jump relocation offsets. -/
theorem noVen_of_offs (atom : CodeAtom) (offs : List Nat) (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hall : (atom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || offs.contains r.offset) = true) :
    ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt atom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

end BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact
