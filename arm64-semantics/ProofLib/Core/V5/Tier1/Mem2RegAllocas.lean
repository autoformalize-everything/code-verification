/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Refinement
import ProofLib.Core.V4.Core.Eval

/-!
# Stack-Alloca Partitioning, Auto-Reclamation, & Inter-Block `AbsPtr` Inference (`Mem2RegAllocas`)

ISA-agnostic separation-logic resource partitioning and inter-block abstract pointer analysis for
`mem2reg`:
1. Splits `boundedAllocas L allocas ab` into `planFieldsRes` (privately owned scalar stack cells
   promoted into pure functional `RegEnv`), `planKeptRes` (escaped stack byte ranges kept visible
   in memory), and `planPadsRes` (unused padding + non-wrap bounds held privately and auto-reclaimed
   on function exit).
2. Provides `boundedAllocas_split_plan`, `planFieldsRes_reclaim_plan`,
   `planFieldsRes_focus`, `planFieldsRes_focus_many`, and `regEnvWf_setMany`.
3. Implements `evalAbsPure`, `stepAbsEnv`, `runAbsOps`, `checkEntryAbs`, and pure list-recursive
   `inferEntryAbs` (fuel `n + 2`, zero `Id.run`/`Array`) so `checkEntryAbs fn { ..., entryAbs :=
   inferEntryAbs fn retArities }` is directly `decide`-reducible.
-/

public section

set_option autoImplicit false

namespace ProofLib.Core.V5

open ProofLib.V4
open AtomSep (Dfrac)
open AtomSep.IPM (IpmLogic)

/-! ## 1. Plan & Register-Environment Types -/

/-- A scalar stack cell `(slot, off, w)` promoted out of memory into a pure local register. -/
structure PromotedField where
  slot : AllocaId
  off  : Nat
  w    : MemW
  deriving DecidableEq, Repr

/-- An unpromoted stack byte range `(slot, off, len)` kept in separation-logic memory
    (e.g., an escaped buffer or struct out-param passed by pointer to a callee). -/
structure KeptRange where
  slot : AllocaId
  off  : Nat
  len  : Nat
  deriving DecidableEq, Repr

/-- Abstract pointer domain tracking exact stack-alloca offsets and 64-bit constants across
    pure ops and block parameters via inter-block fixed-point analysis. -/
inductive AbsPtr where
  | unknown
  | const64 (c : BitVec 64)
  | alloca (s : AllocaId) (off : BitVec 64)
  deriving DecidableEq, Repr

/-- Exposed structural equality on `AbsPtr` so `decide` reduces `inferEntryAbs`/`checkEntryAbs`
    across `module` boundaries. -/
@[expose] def AbsPtr.beq : AbsPtr → AbsPtr → Bool
  | .unknown, .unknown => true
  | .const64 c1, .const64 c2 => c1 == c2
  | .alloca s1 o1, .alloca s2 o2 => s1 == s2 && o1 == o2
  | _, _ => false

instance : BEq AbsPtr := ⟨AbsPtr.beq⟩

instance : LawfulBEq AbsPtr where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, AbsPtr.beq] at h ⊢
    · exact h
    · exact ⟨h.1, h.2⟩
  rfl {a} := by cases a <;> simp [BEq.beq, AbsPtr.beq]

/-- Lattice ordering on `AbsPtr`: `a ≤ b` means `b` is at least as general as `a`. -/
@[expose] def AbsPtr.le : AbsPtr → AbsPtr → Bool
  | _, .unknown => true
  | .const64 c1, .const64 c2 => c1 == c2
  | .alloca s1 o1, .alloca s2 o2 => s1 == s2 && o1 == o2
  | _, _ => false

/-- Lattice join on `AbsPtr` for inter-block fixed-point inference. -/
@[expose] def AbsPtr.join : AbsPtr → AbsPtr → AbsPtr
  | a, b => if AbsPtr.beq a b then a else .unknown

/-- Stack-alloca promotion plan: `fields` become pure local registers, `kept` stay in memory,
    remaining padding bytes are privately owned and auto-reclaimed on exit, `entryAbs` holds
    optional inter-block `AbsPtr` invariants per block parameter, and `retArities` maps call
    conventions to return-value counts so `AbsPtr` survives across calls in the same block. -/
structure Mem2RegPlan where
  fields     : List PromotedField := []
  kept       : List KeptRange := []
  entryAbs   : List (List AbsPtr) := []
  retArities : List (CallConvId × Nat) := []
  deriving DecidableEq, Repr

/-- Empty `Mem2RegPlan` with zero promoted fields, zero kept ranges, and empty `entryAbs`
    (instant O(1) validation via `checkMem2Reg_empty`, avoiding `inferEntryAbs` on 0-alloca
    or unpromoted functions). -/
@[expose] def Mem2RegPlan.empty : Mem2RegPlan := {}

@[simp] theorem Mem2RegPlan.empty_kept : Mem2RegPlan.empty.kept = [] := rfl
@[simp] theorem Mem2RegPlan.empty_fields : Mem2RegPlan.empty.fields = [] := rfl
@[simp] theorem Mem2RegPlan.empty_retArities : Mem2RegPlan.empty.retArities = [] := rfl
@[simp] theorem Mem2RegPlan.empty_entryAbs : Mem2RegPlan.empty.entryAbs = [] := rfl

/-- Functional register environment for promoted stack fields (`none` = still uninitialized). -/
abbrev RegEnv := List (Option Val)

@[expose] def initRegs (plan : Mem2RegPlan) : RegEnv :=
  List.replicate plan.fields.length none

@[expose] def regGet (regs : RegEnv) (idx : Nat) : Option Val :=
  (regs[idx]?).join

@[expose] def regSetOpt (regs : RegEnv) (idx : Nat) (v? : Option Val) : RegEnv :=
  regs.set idx v?

@[expose] def regSet (regs : RegEnv) (idx : Nat) (v : Val) : RegEnv :=
  regSetOpt regs idx (some v)

/-- Update a list of `(regIdx, newVal?)` entries in `RegEnv`. -/
@[expose] def regSetMany : RegEnv → List Nat → List (Option Val) → RegEnv
  | regs, [], _ => regs
  | regs, i :: is, [] => regSetMany (regSetOpt regs i none) is []
  | regs, i :: is, v? :: vs => regSetMany (regSetOpt regs i v?) is vs

/-- Typed well-formedness of a `RegEnv` relative to `fields`: every initialized entry has the
    exact `MemW.toTy` type of its field, so `Val.decodeLE f.w (Val.encodeLE f.w v) = v`. -/
@[expose] def RegEnvWf (fields : List PromotedField) (regs : RegEnv) : Prop :=
  regs.length = fields.length ∧
    ∀ i f v, fields[i]? = some f → regGet regs i = some v → v.ty = f.w.toTy

theorem regEnvWf_init (plan : Mem2RegPlan) : RegEnvWf plan.fields (initRegs plan) := by
  refine ⟨List.length_replicate, fun i f v _ hGet => ?_⟩
  simp only [regGet, initRegs, List.getElem?_replicate] at hGet
  split at hGet <;> simp at hGet

theorem regEnvWf_setOpt {fields : List PromotedField} {regs : RegEnv}
    (hWf : RegEnvWf fields regs) {idx : Nat} {f : PromotedField} {v? : Option Val}
    (hF : fields[idx]? = some f)
    (hTy : match v? with | none => True | some v => v.ty = f.w.toTy) :
    RegEnvWf fields (regSetOpt regs idx v?) := by
  rcases hWf with ⟨hLen, hTys⟩
  refine ⟨by simp [regSetOpt, hLen], fun i f' v' hFi hGet => ?_⟩
  by_cases hEq : i = idx
  · subst hEq
    rw [hF] at hFi; injection hFi with hFeq; subst hFeq
    have hLt : i < regs.length := hLen ▸ (List.getElem?_eq_some_iff.mp hF).1
    simp only [regGet, regSetOpt, List.getElem?_set_self hLt, Option.join_some] at hGet
    subst hGet
    exact hTy
  · simp only [regGet, regSetOpt, List.getElem?_set_ne (Ne.symm hEq)] at hGet
    exact hTys i f' v' hFi hGet

theorem regEnvWf_set {fields : List PromotedField} {regs : RegEnv}
    (hWf : RegEnvWf fields regs) {idx : Nat} {f : PromotedField} {v : Val}
    (hF : fields[idx]? = some f) (hTy : v.ty = f.w.toTy) :
    RegEnvWf fields (regSet regs idx v) :=
  regEnvWf_setOpt hWf hF hTy

/-! ## 2. Pure List-Recursive Inter-Block `AbsPtr` Inference & Checking -/

@[expose] def absEnvGet (aenv : List AbsPtr) (v : VarId) : AbsPtr :=
  aenv.getD v .unknown

/-- Look up the fixed return-value count for a call convention `cc`. -/
@[expose] def lookupRetArity (retArities : List (CallConvId × Nat)) (cc : CallConvId) : Option Nat :=
  (retArities.find? fun p => p.1 == cc).map Prod.snd

/-- Abstract transfer function for `CorePureOp`. -/
@[expose] def evalAbsPure (op : CorePureOp) (args : List VarId) (aenv : List AbsPtr) : AbsPtr :=
  match op, args with
  | .const .w64 c, _ => .const64 c
  | .allocaAddr s off, _ => .alloca s (BitVec.ofInt 64 off)
  | .bin .add .w64, [a, b] =>
      match absEnvGet aenv a, absEnvGet aenv b with
      | .alloca s o, .const64 c | .const64 c, .alloca s o => .alloca s (o + c)
      | .const64 c1, .const64 c2 => .const64 (c1 + c2)
      | _, _ => .unknown
  | .bin .sub .w64, [a, b] =>
      match absEnvGet aenv a, absEnvGet aenv b with
      | .alloca s o, .const64 c => .alloca s (o - c)
      | .const64 c1, .const64 c2 => .const64 (c1 - c2)
      | _, _ => .unknown
  | .bin .or .w64, [a, b] =>
      match absEnvGet aenv a, absEnvGet aenv b with
      | .alloca s o, .const64 c | .const64 c, .alloca s o => if c == 0#64 then .alloca s o else .unknown
      | _, _ => .unknown
  | _, _ => .unknown

/-- Advance the abstract pointer environment for a single `Op` (preserving `aenv` across
    `call`/`callInd` whenever `retArities` supplies the return count `r`). -/
@[expose] def stepAbsEnv (retArities : List (CallConvId × Nat)) (op : Op)
    (aenv : List AbsPtr) : List AbsPtr :=
  match op with
  | .pure pop args => evalAbsPure pop args aenv :: aenv
  | .undef _ | .load _ _ | .loadAtm _ _ _ | .rmwAtm _ _ _ _ _ | .casAtm _ _ _ _ _ _
  | .storeExcl _ _ _ _ | .syscall _ _ => .unknown :: aenv
  | .assert _ | .store _ _ _ | .storeAtm _ _ _ _ => aenv
  | .call _ cc _ | .callInd _ cc _ =>
      match lookupRetArity retArities cc with
      | some r => List.replicate r .unknown ++ aenv
      | none => []
  | .isaRaw _ _ => []

/-- Run abstract pointer tracking over a block's ops. -/
@[expose] def runAbsOps (retArities : List (CallConvId × Nat)) (aenv : List AbsPtr) :
    List Op → List AbsPtr
  | [] => aenv
  | op :: rest => runAbsOps retArities (stepAbsEnv retArities op aenv) rest

@[expose] def entryAbsAt (plan : Mem2RegPlan) (blkId : BlockId) : List AbsPtr :=
  plan.entryAbs.getD blkId []

/-- Check that every argument on a CFG jump edge `(edgeArgs → tgtAbs)` refines `tgtAbs`
    (with exact length alignment so reversed block-entry environments match 1-to-1). -/
@[expose] def checkEdgeAbs (aenvEnd : List AbsPtr) (edgeArgs : List VarId)
    (tgtAbs : List AbsPtr) : Bool :=
  tgtAbs.isEmpty ||
    (tgtAbs.length == edgeArgs.length &&
      (tgtAbs.zipIdx).all fun (a, i) =>
        match edgeArgs[i]? with
        | some v => (absEnvGet aenvEnd v).le a
        | none => false)

/-- Check all outgoing edges of a terminator against `plan.entryAbs`. -/
@[expose] def checkTermAbs (plan : Mem2RegPlan) (aenvEnd : List AbsPtr) : Term → Bool
  | .br tgt args => checkEdgeAbs aenvEnd args (entryAbsAt plan tgt)
  | .condBr _ tb tArgs eb eArgs =>
      checkEdgeAbs aenvEnd tArgs (entryAbsAt plan tb) &&
      checkEdgeAbs aenvEnd eArgs (entryAbsAt plan eb)
  | .switch _ arms defTgt =>
      arms.all (fun (tgt, args) => checkEdgeAbs aenvEnd args (entryAbsAt plan tgt)) &&
      match defTgt with
      | none => true
      | some (tgt, args) => checkEdgeAbs aenvEnd args (entryAbsAt plan tgt)
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ | .unreachable => true

/-- Decidable certificate verifying `plan.entryAbs` is an inductive inter-block `AbsPtr` invariant. -/
@[expose] def checkEntryAbs (fn : V4Fn) (plan : Mem2RegPlan) : Bool :=
  if plan.entryAbs.isEmpty then true
  else
    (entryAbsAt plan fn.entry).all (AbsPtr.beq · .unknown) &&
    (fn.blocks.zipIdx).all fun (blk, bid) =>
      let aenvEnd := runAbsOps plan.retArities (entryAbsAt plan bid).reverse blk.ops
      checkTermAbs plan aenvEnd blk.term

/-- Extract outgoing CFG edges `(targetBlock, argVars)` from a terminator. -/
@[expose] def termEdges : Term → List (BlockId × List VarId)
  | .br tgt args => [(tgt, args)]
  | .condBr _ tb ta eb ea => [(tb, ta), (eb, ea)]
  | .switch _ arms defTgt =>
      match defTgt with
      | none => arms
      | some d => d :: arms
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ | .unreachable => []

/-- Pad or truncate an abstract-pointer list to exact length `n` with `.unknown`. -/
@[expose] def alignAbsList : Nat → List AbsPtr → List AbsPtr
  | 0, _ => []
  | n + 1, [] => .unknown :: alignAbsList n []
  | n + 1, a :: as => a :: alignAbsList n as

/-- Propagate abstract pointer values along a single outgoing CFG edge `(tgt, args)`. -/
@[expose] def joinAbsEdge (paramLens : List Nat) (aenvEnd : List AbsPtr)
    (acc : Bool × List (Option (List AbsPtr))) (edge : BlockId × List VarId) :
    Bool × List (Option (List AbsPtr)) :=
  let (changed, st) := acc
  let (tgt, args) := edge
  match st[tgt]? with
  | none => (changed, st)
  | some cur? =>
      let aligned := alignAbsList (paramLens.getD tgt 0) (args.map (absEnvGet aenvEnd))
      match cur? with
      | none => (true, st.set tgt (some aligned))
      | some cur =>
          let next := List.zipWith AbsPtr.join cur aligned
          if next == cur then (changed, st)
          else (true, st.set tgt (some next))

/-- Fuel-bounded Gauss-Seidel fixed-point iteration with early exit once no block changes. -/
@[expose] def inferEntryAbsLoop (blocks : List V4Block) (paramLens : List Nat)
    (retArities : List (CallConvId × Nat)) :
    Nat → List (Option (List AbsPtr)) → List (Option (List AbsPtr))
  | 0, st => st
  | fuel + 1, st =>
      let (changed, st') := (blocks.zipIdx).foldl
        (fun acc (blk, bid) =>
          match acc.2[bid]? with
          | some (some curAbs) =>
              (termEdges blk.term).foldl
                (joinAbsEdge paramLens (runAbsOps retArities curAbs.reverse blk.ops)) acc
          | _ => acc)
        (false, st)
      if changed then inferEntryAbsLoop blocks paramLens retArities fuel st' else st'

/-- Pure list-recursive inter-block `AbsPtr` fixed-point inference (fuel `n + 2`, zero `Id.run` /
    `Array`), directly reducible by `decide` inside `checkEntryAbs`. -/
@[expose] def inferEntryAbs (fn : V4Fn) (retArities : List (CallConvId × Nat) := []) :
    List (List AbsPtr) :=
  let n := fn.blocks.length
  let paramLens := fn.blocks.map fun blk => blk.params.length
  let initSt : List (Option (List AbsPtr)) :=
    (fn.blocks.zipIdx).map fun (blk, bid) =>
      if bid == fn.entry then some (List.replicate blk.params.length .unknown) else none
  let reached := inferEntryAbsLoop fn.blocks paramLens retArities (n + 2) initSt
  let finalSt :=
    if reached.all Option.isSome then reached
    else
      let seeded := List.zipWith
        (fun blk s? => some (s?.getD (List.replicate blk.params.length .unknown)))
        fn.blocks reached
      inferEntryAbsLoop fn.blocks paramLens retArities (n + 2) seeded
  List.zipWith (fun blk s? => s?.getD (List.replicate blk.params.length .unknown)) fn.blocks finalSt

/-! ## 3. ISA-Agnostic Bounded Allocas & Partitioned Resources -/

/-- ISA-agnostic bounded alloca ownership matching architecture-specific alloca resources. -/
@[expose] def boundedAllocasAux {Prop_ : Type} (L : IpmLogic Prop_) (idx : Nat) :
    List AllocaSlot → (AllocaId → BitVec 64) → Prop_
  | [], _ => L.emp
  | d :: rest, ab =>
      L.sepConj (L.pure ((ab idx).toNat + d.size ≤ 2 ^ 64))
        (L.sepConj (L.ptsToUninit (ab idx) d.size)
          (boundedAllocasAux L (idx + 1) rest ab))

@[expose] def boundedAllocas {Prop_ : Type} (L : IpmLogic Prop_)
    (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) : Prop_ :=
  boundedAllocasAux L 0 allocas ab

/-- Separation-logic ownership of a single promoted field cell. -/
@[expose] def promotedCell {Prop_ : Type} (L : IpmLogic Prop_)
    (f : PromotedField) (ab : AllocaId → BitVec 64) : Option Val → Prop_
  | none => L.ptsToUninit (ab f.slot + BitVec.ofNat 64 f.off) f.w.bytes
  | some v => L.ptsTo (ab f.slot + BitVec.ofNat 64 f.off) .full (Val.encodeLE f.w v)

/-! ## 4. Decidable Per-Slot Disjoint Partitioning -/

/-- A tagged sub-interval inside a single stack alloca slot. -/
inductive SlotPiece where
  | field (idx : Nat) (off : Nat) (w : MemW)
  | kept (idx : Nat) (off : Nat) (len : Nat)
  | pad (off : Nat) (len : Nat)
  deriving DecidableEq, Repr

@[expose] def SlotPiece.off : SlotPiece → Nat
  | .field _ o _ | .kept _ o _ | .pad o _ => o

@[expose] def SlotPiece.len : SlotPiece → Nat
  | .field _ _ w => w.bytes
  | .kept _ _ l | .pad _ l => l

@[expose] def insertPieceByOff (p : SlotPiece) : List SlotPiece → List SlotPiece
  | [] => [p]
  | q :: qs => if p.off ≤ q.off then p :: q :: qs else q :: insertPieceByOff p qs

@[expose] def sortPiecesByOff : List SlotPiece → List SlotPiece
  | [] => []
  | p :: ps => insertPieceByOff p (sortPiecesByOff ps)

@[expose] def collectSlotPieces (slot : AllocaId) (plan : Mem2RegPlan) : List SlotPiece :=
  let fs := (plan.fields.zipIdx).filterMap fun (f, i) =>
    if f.slot == slot then some (.field i f.off f.w) else none
  let ks := (plan.kept.zipIdx).filterMap fun (k, i) =>
    if k.slot == slot then some (.kept i k.off k.len) else none
  sortPiecesByOff (fs ++ ks)

@[expose] def fillGaps (cursor size : Nat) : List SlotPiece → Option (List SlotPiece)
  | [] => if cursor ≤ size then some (if cursor < size then [.pad cursor (size - cursor)] else []) else none
  | p :: ps =>
      if cursor ≤ p.off ∧ p.off + p.len ≤ size then
        let gap := if cursor < p.off then [.pad cursor (p.off - cursor)] else []
        (fillGaps (p.off + p.len) size ps).map (gap ++ p :: ·)
      else none

/-- Decidable partition of a single alloca slot into contiguous non-overlapping pieces. -/
@[expose] def buildSlotPartition (slot : AllocaId) (size : Nat) (plan : Mem2RegPlan) :
    Option (List SlotPiece) :=
  fillGaps 0 size (collectSlotPieces slot plan)

/-- Check that every slot partitions cleanly and every field/kept entry belongs to a valid slot. -/
@[expose] def checkPlanLayout (allocas : List AllocaSlot) (plan : Mem2RegPlan) : Bool :=
  let slotsOk := (allocas.zipIdx).all fun (d, s) => (buildSlotPartition s d.size plan).isSome
  let fieldsOk := plan.fields.all fun f => f.slot < allocas.length
  let keptOk := plan.kept.all fun k => k.slot < allocas.length
  slotsOk && fieldsOk && keptOk

/-! ## 5. Partition Soundness: Entry Split & Exit Auto-Reclaim Theorems -/

section PartitionRes

variable {Prop_ : Type} (L : IpmLogic Prop_)

private theorem sepConj_swap_l (A B C : Prop_) :
    L.sepConj A (L.sepConj B C) = L.sepConj B (L.sepConj A C) := by
  rw [← L.sepConj_assoc, L.sepConj_comm A B, L.sepConj_assoc]

private theorem sepConj_zip3 (A1 B1 C1 A2 B2 C2 : Prop_) :
    L.sepConj (L.sepConj A1 (L.sepConj B1 C1)) (L.sepConj A2 (L.sepConj B2 C2)) =
      L.sepConj (L.sepConj A1 A2) (L.sepConj (L.sepConj B1 B2) (L.sepConj C1 C2)) := by
  rw [L.sepConj_assoc A1, sepConj_swap_l L (L.sepConj B1 C1) A2, ← L.sepConj_assoc A1 A2,
    L.sepConj_assoc B1 C1, sepConj_swap_l L C1 B2, ← L.sepConj_assoc B1 B2]

private theorem bupd_sepConj_mono {P P' Q Q' : Prop_}
    (hP : L.Entails P (L.bupd P')) (hQ : L.Entails Q (L.bupd Q')) :
    L.Entails (L.sepConj P Q) (L.bupd (L.sepConj P' Q')) :=
  L.entails_trans (L.sepConj_mono hP hQ) (L.bupd_sepConj _ _)

private theorem bupd_intro_mid {A B C R : Prop_}
    (h : L.Entails (L.sepConj A (L.sepConj (L.bupd B) C)) R) :
    L.Entails (L.sepConj A (L.sepConj B C)) R :=
  L.entails_trans
    (L.sepConj_mono (L.entails_refl _) (L.sepConj_mono (L.bupd_intro _) (L.entails_refl _))) h

private theorem bupd_pull_mid (A B C : Prop_) :
    L.Entails (L.sepConj A (L.sepConj (L.bupd B) C)) (L.bupd (L.sepConj A (L.sepConj B C))) := by
  rw [sepConj_swap_l L A (L.bupd B)]
  refine L.entails_trans (bupd_sepConj_mono L (L.entails_refl _) (L.bupd_intro _)) (L.bupd_mono ?_)
  rw [sepConj_swap_l L]
  exact L.entails_refl _

private def piecesUninitRes (base : BitVec 64) : List SlotPiece → Prop_
  | [] => L.emp
  | p :: ps => L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 p.off) p.len) (piecesUninitRes base ps)

private theorem piecesUninitRes_append (base : BitVec 64) (xs ys : List SlotPiece) :
    piecesUninitRes L base (xs ++ ys) = L.sepConj (piecesUninitRes L base xs) (piecesUninitRes L base ys) := by
  induction xs with
  | nil => simp only [List.nil_append, piecesUninitRes, L.emp_sepConj]
  | cons _ _ ih => simp only [List.cons_append, piecesUninitRes, ih, L.sepConj_assoc]

private theorem ptsToUninit_split_off (base : BitVec 64) {a b size : Nat}
    (hSize : size ≤ 2 ^ 64) (hLe : a ≤ b) (hEnd : b ≤ size) :
    L.ptsToUninit (base + BitVec.ofNat 64 a) (size - a) =
      L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 a) (b - a))
        (L.ptsToUninit (base + BitVec.ofNat 64 b) (size - b)) := by
  rw [show size - a = (b - a) + (size - b) by omega, L.ptsToUninit_add (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hLe]

private theorem piecesUninitRes_gap (base : BitVec 64) {a b : Nat} (hLe : a ≤ b) :
    piecesUninitRes L base (if a < b then [.pad a (b - a)] else []) =
      L.ptsToUninit (base + BitVec.ofNat 64 a) (b - a) := by
  split
  · simp [piecesUninitRes, SlotPiece.off, SlotPiece.len, L.sepConj_emp]
  · simp [show b - a = 0 by omega, piecesUninitRes, L.ptsToUninit_zero]

private theorem fillGaps_split (base : BitVec 64) {size : Nat} (hSize : size ≤ 2 ^ 64) :
    ∀ (cursor : Nat) (ps out : List SlotPiece), fillGaps cursor size ps = some out →
      L.ptsToUninit (base + BitVec.ofNat 64 cursor) (size - cursor) = piecesUninitRes L base out := by
  intro cursor ps
  induction ps generalizing cursor with
  | nil =>
      intro out hFill
      simp only [fillGaps] at hFill
      split at hFill
      · next hLe => injection hFill with hOut; subst hOut; exact (piecesUninitRes_gap L base hLe).symm
      · contradiction
  | cons p rest ih =>
      intro out hFill
      simp only [fillGaps] at hFill
      split at hFill
      · next hCond =>
          rcases hCond with ⟨hLe, hEnd⟩
          cases hRec : fillGaps (p.off + p.len) size rest with
          | none => simp [hRec] at hFill
          | some restOut =>
              rw [hRec] at hFill
              simp only [Option.map_some, Option.some.injEq] at hFill
              subst hFill
              rw [ptsToUninit_split_off L base hSize hLe (by omega),
                ptsToUninit_split_off L base hSize (a := p.off) (b := p.off + p.len) (by omega) hEnd,
                show p.off + p.len - p.off = p.len by omega, ih (p.off + p.len) restOut hRec,
                piecesUninitRes_append, piecesUninitRes, piecesUninitRes_gap L base hLe]
      · contradiction

private theorem buildSlotPartition_sound (base : BitVec 64) (slot size : Nat) (plan : Mem2RegPlan)
    (ps : List SlotPiece) (hSize : size ≤ 2 ^ 64) (hPart : buildSlotPartition slot size plan = some ps) :
    L.ptsToUninit base size = piecesUninitRes L base ps := by
  have h0 := fillGaps_split L base hSize 0 (collectSlotPieces slot plan) ps hPart
  rwa [BitVec.add_zero, Nat.sub_zero] at h0

/-- Reassociate `piecesUninitRes` of `fillGaps` output with its three disjoint components:
    promoted fields, kept ranges, and padding bytes. -/
@[expose] def slotFieldsRes (base : BitVec 64) (regs : RegEnv) : List SlotPiece → Prop_
  | [] => L.emp
  | .field idx off w :: ps =>
      let cell :=
        match regGet regs idx with
        | none => L.ptsToUninit (base + BitVec.ofNat 64 off) w.bytes
        | some v => L.ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v)
      L.sepConj cell (slotFieldsRes base regs ps)
  | _ :: ps => slotFieldsRes base regs ps

@[expose] def slotKeptRes (base : BitVec 64) : List SlotPiece → Prop_
  | [] => L.emp
  | .kept _ off len :: ps => L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) len) (slotKeptRes base ps)
  | _ :: ps => slotKeptRes base ps

@[expose] def slotPadsRes (base : BitVec 64) : List SlotPiece → Prop_
  | [] => L.emp
  | .pad off len :: ps => L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) len) (slotPadsRes base ps)
  | _ :: ps => slotPadsRes base ps

private theorem piecesUninitRes_split3 (base : BitVec 64) (n : Nat) :
    ∀ ps : List SlotPiece,
      piecesUninitRes L base ps =
        L.sepConj (slotFieldsRes L base (List.replicate n none) ps)
          (L.sepConj (slotKeptRes L base ps) (slotPadsRes L base ps)) := by
  intro ps
  induction ps with
  | nil => simp [piecesUninitRes, slotFieldsRes, slotKeptRes, slotPadsRes, L.emp_sepConj]
  | cons p rest ih =>
      cases p with
      | field idx off w =>
          have hNone : regGet (List.replicate n none) idx = none := by
            simp only [regGet, List.getElem?_replicate]; split <;> rfl
          simp only [piecesUninitRes, slotFieldsRes, slotKeptRes, slotPadsRes,
            SlotPiece.off, SlotPiece.len, hNone, ih, L.sepConj_assoc]
      | kept _ _ _ =>
          simp only [piecesUninitRes, slotFieldsRes, slotKeptRes, slotPadsRes, SlotPiece.off, SlotPiece.len, ih]
          rw [sepConj_swap_l L, L.sepConj_assoc]
      | pad _ _ =>
          simp only [piecesUninitRes, slotFieldsRes, slotKeptRes, slotPadsRes, SlotPiece.off, SlotPiece.len, ih]
          rw [sepConj_swap_l L, sepConj_swap_l L (L.ptsToUninit _ _)]

private theorem piecesLiveRes_of_split3 (base : BitVec 64) (regs : RegEnv) :
    ∀ ps : List SlotPiece,
      L.Entails
        (L.sepConj (slotFieldsRes L base regs ps)
          (L.sepConj (L.bupd (slotKeptRes L base ps)) (slotPadsRes L base ps)))
        (L.bupd (piecesUninitRes L base ps)) := by
  intro ps
  induction ps with
  | nil =>
      simp only [slotFieldsRes, slotKeptRes, slotPadsRes, piecesUninitRes, L.emp_sepConj, L.sepConj_emp]
      exact L.entails_refl _
  | cons p rest ih =>
      cases p with
      | field idx off w =>
          simp only [slotFieldsRes, slotKeptRes, slotPadsRes, piecesUninitRes, SlotPiece.off, SlotPiece.len]
          rw [L.sepConj_assoc]
          refine bupd_sepConj_mono L ?_ ih
          cases regGet regs idx with
          | none => exact L.bupd_intro _
          | some v => rw [← Val.encodeLE_length w v]; exact L.ptsTo_uninit_of_full _ _
      | kept _ _ _ =>
          simp only [slotFieldsRes, slotKeptRes, slotPadsRes, piecesUninitRes, SlotPiece.off, SlotPiece.len]
          refine L.entails_trans (bupd_pull_mid L _ _ _) <| L.entails_trans (L.bupd_mono ?_) (L.bupd_idemp _)
          rw [L.sepConj_assoc (L.ptsToUninit _ _), sepConj_swap_l L _ (L.ptsToUninit _ _)]
          exact bupd_sepConj_mono L (L.bupd_intro _) (bupd_intro_mid L ih)
      | pad _ _ =>
          simp only [slotFieldsRes, slotKeptRes, slotPadsRes, piecesUninitRes, SlotPiece.off, SlotPiece.len]
          rw [sepConj_swap_l L (L.bupd _), sepConj_swap_l L (slotFieldsRes _ _ _ _)]
          exact bupd_sepConj_mono L (L.bupd_intro _) ih

/-- Collects the pieces of all slots as `(slot, piece)` pairs for a validated `Mem2RegPlan`. -/
@[expose] def allSlotPartitions (allocas : List AllocaSlot) (plan : Mem2RegPlan) :
    List (AllocaId × List SlotPiece) :=
  (allocas.zipIdx).map fun (d, s) =>
    (s, (buildSlotPartition s d.size plan).getD [])

/-- Partitioned kept resource directly aligned with `allSlotPartitions` (zero permutation cost). -/
@[expose] def planKeptRes (allocas : List AllocaSlot) (plan : Mem2RegPlan) (ab : AllocaId → BitVec 64) : Prop_ :=
  (allSlotPartitions allocas plan).foldr (fun (s, ps) acc => L.sepConj (slotKeptRes L (ab s) ps) acc) L.emp

/-- Partitioned field resource directly aligned with `allSlotPartitions`. -/
@[expose] def planFieldsRes (allocas : List AllocaSlot) (plan : Mem2RegPlan)
    (ab : AllocaId → BitVec 64) (regs : RegEnv) : Prop_ :=
  (allSlotPartitions allocas plan).foldr (fun (s, ps) acc => L.sepConj (slotFieldsRes L (ab s) regs ps) acc) L.emp

/-- Partitioned padding + non-wrap resource directly aligned with `allSlotPartitions`. -/
@[expose] def planPadsRes (allocas : List AllocaSlot) (plan : Mem2RegPlan) (ab : AllocaId → BitVec 64) : Prop_ :=
  ((allocas.zipIdx).map fun (d, s) => (d, s, (buildSlotPartition s d.size plan).getD [])).foldr
    (fun (d, s, ps) acc => L.sepConj (L.pure ((ab s).toNat + d.size ≤ 2 ^ 64)) (L.sepConj (slotPadsRes L (ab s) ps) acc))
    L.emp

private def slotPartsFrom (plan : Mem2RegPlan) (idx : Nat) (allocas : List AllocaSlot) :
    List (AllocaId × List SlotPiece) :=
  (allocas.zipIdx idx).map fun (d, s) => (s, (buildSlotPartition s d.size plan).getD [])

private def planFieldsFrom (plan : Mem2RegPlan) (ab : AllocaId → BitVec 64) (regs : RegEnv)
    (idx : Nat) (allocas : List AllocaSlot) : Prop_ :=
  (slotPartsFrom plan idx allocas).foldr (fun (s, ps) acc => L.sepConj (slotFieldsRes L (ab s) regs ps) acc) L.emp

private def planKeptFrom (plan : Mem2RegPlan) (ab : AllocaId → BitVec 64) (idx : Nat)
    (allocas : List AllocaSlot) : Prop_ :=
  (slotPartsFrom plan idx allocas).foldr (fun (s, ps) acc => L.sepConj (slotKeptRes L (ab s) ps) acc) L.emp

private def planPadsFrom (plan : Mem2RegPlan) (ab : AllocaId → BitVec 64) (idx : Nat)
    (allocas : List AllocaSlot) : Prop_ :=
  ((allocas.zipIdx idx).map fun (d, s) => (d, s, (buildSlotPartition s d.size plan).getD [])).foldr
    (fun (d, s, ps) acc => L.sepConj (L.pure ((ab s).toNat + d.size ≤ 2 ^ 64)) (L.sepConj (slotPadsRes L (ab s) ps) acc))
    L.emp

private theorem boundedAllocas_split_aux (plan : Mem2RegPlan) (ab : AllocaId → BitVec 64) :
    ∀ (idx : Nat) (allocas : List AllocaSlot),
      (allocas.zipIdx idx).all (fun (d, s) => (buildSlotPartition s d.size plan).isSome) = true →
      L.Entails (boundedAllocasAux L idx allocas ab)
        (L.sepConj (planFieldsFrom L plan ab (initRegs plan) idx allocas)
          (L.sepConj (planKeptFrom L plan ab idx allocas) (planPadsFrom L plan ab idx allocas))) := by
  intro idx allocas
  induction allocas generalizing idx with
  | nil =>
      intro _
      simp only [boundedAllocasAux, planFieldsFrom, planKeptFrom, planPadsFrom, slotPartsFrom,
        List.zipIdx_nil, List.map_nil, List.foldr_nil, L.emp_sepConj]
      exact L.entails_refl _
  | cons d rest ih =>
      intro hAll
      simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true] at hAll
      cases hPart : buildSlotPartition idx d.size plan with
      | none => simp [hPart] at hAll
      | some ps =>
          simp only [boundedAllocasAux, planFieldsFrom, planKeptFrom, planPadsFrom, slotPartsFrom,
            List.zipIdx_cons, List.map_cons, List.foldr_cons, hPart, Option.getD_some]
          refine L.pure_sepConj_elim_left fun hNw => ?_
          rw [buildSlotPartition_sound L (ab idx) idx d.size plan ps (by omega) hPart,
            piecesUninitRes_split3 L (ab idx) plan.fields.length ps]
          refine L.entails_trans (L.sepConj_mono (L.entails_refl _) (ih (idx + 1) hAll.2)) ?_
          rw [sepConj_zip3 L]
          exact L.sepConj_mono (L.entails_refl _)
            (L.sepConj_mono (L.entails_refl _) (L.pure_sepConj_intro_left hNw (L.entails_refl _)))

/-- **Entry Split Theorem**: given `checkPlanLayout allocas plan = true`, `boundedAllocas` splits
    into `planFieldsRes` (at `initRegs`) ∗ `planKeptRes` ∗ `planPadsRes`. -/
theorem boundedAllocas_split_plan (allocas : List AllocaSlot) (plan : Mem2RegPlan)
    (ab : AllocaId → BitVec 64) (hOk : checkPlanLayout allocas plan = true) :
    L.Entails (boundedAllocas L allocas ab)
      (L.sepConj (planFieldsRes L allocas plan ab (initRegs plan))
        (L.sepConj (planKeptRes L allocas plan ab) (planPadsRes L allocas plan ab))) := by
  simp only [checkPlanLayout, Bool.and_eq_true] at hOk
  exact boundedAllocas_split_aux L plan ab 0 allocas hOk.1.1

private theorem boundedAllocas_reclaim_aux (plan : Mem2RegPlan) (ab : AllocaId → BitVec 64)
    (regs : RegEnv) :
    ∀ (idx : Nat) (allocas : List AllocaSlot),
      (allocas.zipIdx idx).all (fun (d, s) => (buildSlotPartition s d.size plan).isSome) = true →
      L.Entails
        (L.sepConj (planFieldsFrom L plan ab regs idx allocas)
          (L.sepConj (L.bupd (planKeptFrom L plan ab idx allocas)) (planPadsFrom L plan ab idx allocas)))
        (L.bupd (boundedAllocasAux L idx allocas ab)) := by
  intro idx allocas
  induction allocas generalizing idx with
  | nil =>
      intro _
      simp only [boundedAllocasAux, planFieldsFrom, planKeptFrom, planPadsFrom, slotPartsFrom,
        List.zipIdx_nil, List.map_nil, List.foldr_nil, L.emp_sepConj, L.sepConj_emp]
      exact L.entails_refl _
  | cons d rest ih =>
      intro hAll
      simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true] at hAll
      cases hPart : buildSlotPartition idx d.size plan with
      | none => simp [hPart] at hAll
      | some ps =>
          simp only [boundedAllocasAux, planFieldsFrom, planKeptFrom, planPadsFrom, slotPartsFrom,
            List.zipIdx_cons, List.map_cons, List.foldr_cons, hPart, Option.getD_some]
          rw [sepConj_swap_l L (L.bupd _) (L.pure _), sepConj_swap_l L _ (L.pure _)]
          refine L.pure_sepConj_elim_left fun hNw =>
            L.entails_trans (bupd_pull_mid L _ _ _) <| L.entails_trans (L.bupd_mono ?_) (L.bupd_idemp _)
          rw [← sepConj_zip3 L]
          have hSlot := piecesLiveRes_of_split3 L (ab idx) regs ps
          rw [← buildSlotPartition_sound L (ab idx) idx d.size plan ps (by omega) hPart] at hSlot
          exact L.entails_trans
            (bupd_sepConj_mono L (bupd_intro_mid L hSlot) (bupd_intro_mid L (ih (idx + 1) hAll.2)))
            (L.bupd_mono (L.pure_sepConj_intro_left hNw (L.entails_refl _)))

/-- **Exit Auto-Reclamation Theorem**: for ANY register state `regs`, `planFieldsRes` + `|==> planKeptRes`
    + `planPadsRes` automatically reclaims back into `|==> boundedAllocas`. -/
theorem planFieldsRes_reclaim_plan (allocas : List AllocaSlot) (plan : Mem2RegPlan)
    (ab : AllocaId → BitVec 64) (regs : RegEnv) (hOk : checkPlanLayout allocas plan = true) :
    L.Entails
      (L.sepConj (planFieldsRes L allocas plan ab regs)
        (L.sepConj (L.bupd (planKeptRes L allocas plan ab)) (planPadsRes L allocas plan ab)))
      (L.bupd (boundedAllocas L allocas ab)) := by
  simp only [checkPlanLayout, Bool.and_eq_true] at hOk
  exact boundedAllocas_reclaim_aux L plan ab regs 0 allocas hOk.1.1

end PartitionRes

/-! ## 6. Focusing Single and Multiple Promoted Fields Inside `planFieldsRes` -/

/-- Decidable check that promoted field `idx` appears uniquely in `allSlotPartitions` with its
    exact `(slot, off, w)` descriptor. -/
@[expose] def checkFieldUnique (allocas : List AllocaSlot) (plan : Mem2RegPlan)
    (idx : Nat) (f : PromotedField) : Bool :=
  let allFieldPieces := (allSlotPartitions allocas plan).flatMap fun (s, ps) =>
    ps.filterMap fun
      | .field i off w => if i == idx then some (s, off, w) else none
      | _ => none
  allFieldPieces == [(f.slot, f.off, f.w)]

/-- Full decidable layout + field-uniqueness certificate for `Mem2RegPlan`. -/
@[expose] def checkPlanValid (allocas : List AllocaSlot) (plan : Mem2RegPlan) : Bool :=
  checkPlanLayout allocas plan &&
    (plan.fields.zipIdx).all fun (f, i) => checkFieldUnique allocas plan i f

/-- Full decidable `mem2reg` certificate: verifies clean slot partitioning AND inductive
    inter-block `AbsPtr` invariants. -/
@[expose] def checkMem2Reg (fn : V4Fn) (plan : Mem2RegPlan) : Bool :=
  checkPlanValid fn.allocas plan && checkEntryAbs fn plan

/-- `Mem2RegPlan.empty` is unconditionally valid for any `V4Fn` without inspecting `fn.blocks`
    or running `inferEntryAbs` (eliminating `maxRecDepth` / `L2.raiseFn` reduction on 0-alloca
    functions). -/
theorem checkMem2Reg_empty (fn : V4Fn) : checkMem2Reg fn Mem2RegPlan.empty = true := by
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, Mem2RegPlan.empty,
    List.isEmpty_nil, ↓reduceIte, Bool.and_true, List.all_nil, List.zipIdx_nil]
  rw [List.all_eq_true]
  intro p _
  simp [buildSlotPartition, collectSlotPieces, sortPiecesByOff, fillGaps]

section FieldFocus

variable {Prop_ : Type} (L : IpmLogic Prop_)

/-- Separating conjunction of promoted cells for a list of `(field, val?)` pairs. -/
@[expose] def promotedCellsList (ab : AllocaId → BitVec 64) : List (PromotedField × Option Val) → Prop_
  | [] => L.emp
  | (f, v?) :: rest => L.sepConj (promotedCell L f ab v?) (promotedCellsList ab rest)

private def flattenFields (parts : List (AllocaId × List SlotPiece)) : List (Nat × PromotedField) :=
  parts.flatMap fun (s, ps) =>
    ps.filterMap fun | .field i off w => some (i, ⟨s, off, w⟩) | _ => none

private def flatFieldsRes (ab : AllocaId → BitVec 64) (regs : RegEnv) :
    List (Nat × PromotedField) → Prop_
  | [] => L.emp
  | (idx, f) :: rest => L.sepConj (promotedCell L f ab (regGet regs idx)) (flatFieldsRes ab regs rest)

private theorem flatFieldsRes_append (ab : AllocaId → BitVec 64) (regs : RegEnv)
    (xs ys : List (Nat × PromotedField)) :
    flatFieldsRes L ab regs (xs ++ ys) =
      L.sepConj (flatFieldsRes L ab regs xs) (flatFieldsRes L ab regs ys) := by
  induction xs with
  | nil => simp [flatFieldsRes, L.emp_sepConj]
  | cons _ _ ih => simp [flatFieldsRes, ih, L.sepConj_assoc]

private theorem planFieldsRes_eq_flat (allocas : List AllocaSlot) (plan : Mem2RegPlan)
    (ab : AllocaId → BitVec 64) (regs : RegEnv) :
    planFieldsRes L allocas plan ab regs =
      flatFieldsRes L ab regs (flattenFields (allSlotPartitions allocas plan)) := by
  suffices ∀ parts, parts.foldr (fun (s, ps) acc => L.sepConj (slotFieldsRes L (ab s) regs ps) acc) L.emp =
      flatFieldsRes L ab regs (flattenFields parts) from this _
  intro parts
  induction parts with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨s, ps⟩
      simp only [List.foldr_cons, flattenFields, List.flatMap_cons, flatFieldsRes_append, ih]
      congr 1
      induction ps with
      | nil => rfl
      | cons p _ ihr => cases p <;> simp [slotFieldsRes, flatFieldsRes, promotedCell, ihr]

private theorem flatFieldHits_eq (idx : Nat) (parts : List (AllocaId × List SlotPiece)) :
    (parts.flatMap fun (s, ps) =>
      ps.filterMap fun | .field i off w => if i == idx then some (s, off, w) else none | _ => none) =
      ((flattenFields parts).filter (·.1 == idx)).map fun p => (p.2.slot, p.2.off, p.2.w) := by
  induction parts with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨s, ps⟩
      simp only [flattenFields, List.flatMap_cons, List.filter_append, List.map_append] at ih ⊢
      rw [ih]
      congr 1
      induction ps with
      | nil => rfl
      | cons p _ ihr =>
          cases p with
          | field i off w =>
              by_cases hEq : i = idx
              · subst hEq
                simp only [List.filterMap_cons, beq_self_eq_true, ↓reduceIte,
                  List.filter_cons, List.map_cons, ihr]
              · have hF : (i == idx) = false := beq_false_of_ne hEq
                simp only [List.filterMap_cons, hF, Bool.false_eq_true, ↓reduceIte,
                  List.filter_cons, ihr]
          | kept _ _ _ | pad _ _ => simp only [List.filterMap_cons, ihr]

private theorem flatFieldsRes_filter_ne_eq (ab : AllocaId → BitVec 64) (regs : RegEnv) (idx : Nat)
    (fs : List (Nat × PromotedField)) (hNone : fs.filter (·.1 == idx) = []) :
    flatFieldsRes L ab regs (fs.filter (·.1 != idx)) = flatFieldsRes L ab regs fs := by
  rw [List.filter_eq_self.mpr]
  intro p hp
  refine bne_iff_ne.mpr fun hEq => ?_
  have : p ∈ fs.filter (·.1 == idx) := List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr hEq⟩
  simp [hNone] at this

private theorem flatFieldsRes_focus_filter (ab : AllocaId → BitVec 64) (idx : Nat)
    (f : PromotedField) (fs : List (Nat × PromotedField))
    (hHit : (fs.filter (·.1 == idx)).map (fun p => (p.2.slot, p.2.off, p.2.w)) = [(f.slot, f.off, f.w)]) :
    ∀ regs : RegEnv,
      flatFieldsRes L ab regs fs =
        L.sepConj (promotedCell L f ab (regGet regs idx))
          (flatFieldsRes L ab regs (fs.filter (·.1 != idx))) := by
  induction fs with
  | nil => simp at hHit
  | cons p rest ih =>
      rcases p with ⟨j, ⟨s, off, w⟩⟩
      by_cases hEq : j = idx
      · subst hEq
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
          List.cons.injEq, Prod.mk.injEq, List.map_eq_nil_iff] at hHit
        rcases hHit with ⟨⟨rfl, rfl, rfl⟩, hEmpty⟩
        intro regs
        simp [flatFieldsRes, flatFieldsRes_filter_ne_eq L ab regs j rest hEmpty]
      · simp only [List.filter_cons, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hHit
        intro regs
        have hBne : (j != idx) = true := bne_iff_ne.mpr hEq
        simp only [List.filter_cons, hBne, ↓reduceIte, flatFieldsRes]
        rw [ih hHit regs, sepConj_swap_l L]

private theorem flatFieldsRes_filter_setOpt_unch (ab : AllocaId → BitVec 64) (regs : RegEnv)
    (idx : Nat) (v? : Option Val) (fs : List (Nat × PromotedField)) :
    flatFieldsRes L ab (regSetOpt regs idx v?) (fs.filter (·.1 != idx)) =
      flatFieldsRes L ab regs (fs.filter (·.1 != idx)) := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      by_cases hEq : p.1 = idx
      · simp [hEq, ih]
      · have hRegNe : regGet (regSetOpt regs idx v?) p.1 = regGet regs p.1 := by
          simp [regGet, regSetOpt, List.getElem?_set_ne (Ne.symm hEq)]
        simp [bne_iff_ne, hEq, flatFieldsRes, hRegNe, ih]

private theorem filter_ne_filter_eq (idx j : Nat) (hNe : j ≠ idx)
    (fs : List (Nat × PromotedField)) :
    (fs.filter (·.1 != idx)).filter (·.1 == j) = fs.filter (·.1 == j) := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
      by_cases hEq : p.1 = idx
      · simp [hEq, beq_false_of_ne (Ne.symm hNe), ih]
      · have hBne : (p.1 != idx) = true := bne_iff_ne.mpr hEq
        simp only [List.filter_cons, hBne, ↓reduceIte]
        by_cases hj : p.1 = j <;> simp [hj, ih]

/-- Focusing theorem for `planFieldsRes`: given `checkFieldUnique allocas plan idx f = true`,
    pulls out `promotedCell L f ab (regGet regs idx)` and updates it to `some v` for `regSet`. -/
theorem planFieldsRes_focus (allocas : List AllocaSlot) (plan : Mem2RegPlan)
    (ab : AllocaId → BitVec 64) (regs : RegEnv) {idx : Nat} {f : PromotedField}
    (hUniq : checkFieldUnique allocas plan idx f = true) :
    ∃ F : Prop_,
      planFieldsRes L allocas plan ab regs =
        L.sepConj (promotedCell L f ab (regGet regs idx)) F ∧
      ∀ v : Val, idx < regs.length →
        planFieldsRes L allocas plan ab (regSet regs idx v) =
          L.sepConj (promotedCell L f ab (some v)) F := by
  let fs := flattenFields (allSlotPartitions allocas plan)
  have hHit : (fs.filter (·.1 == idx)).map (fun p => (p.2.slot, p.2.off, p.2.w)) = [(f.slot, f.off, f.w)] := by
    rw [← flatFieldHits_eq]; exact beq_iff_eq.mp hUniq
  refine ⟨flatFieldsRes L ab regs (fs.filter (·.1 != idx)), ?_, fun v hLt => ?_⟩
  · rw [planFieldsRes_eq_flat, flatFieldsRes_focus_filter L ab idx f fs hHit regs]
  · rw [planFieldsRes_eq_flat, regSet, flatFieldsRes_focus_filter L ab idx f fs hHit,
      flatFieldsRes_filter_setOpt_unch]
    simp [regGet, regSetOpt, List.getElem?_set_self hLt]

private theorem regSetMany_length (r : RegEnv) (is : List Nat) (nvs : List (Option Val)) :
    (regSetMany r is nvs).length = r.length := by
  induction is generalizing r nvs with
  | nil => rfl
  | cons _ _ ih => cases nvs <;> simp [regSetMany, ih, regSetOpt]

private theorem regSetMany_setOpt_comm (r : RegEnv) (i0 : Nat) (v0? : Option Val)
    (is : List Nat) (nvs : List (Option Val)) (hNm : i0 ∉ is) :
    regSetMany (regSetOpt r i0 v0?) is nvs = regSetOpt (regSetMany r is nvs) i0 v0? := by
  induction is generalizing r nvs with
  | nil => rfl
  | cons j js ih =>
      have hStep : ∀ v?, regSetOpt (regSetOpt r i0 v0?) j v? = regSetOpt (regSetOpt r j v?) i0 v0? :=
        fun _ => List.set_comm _ _ (fun h => hNm (by simp [h]))
      cases nvs <;> simp only [regSetMany, hStep, ih _ _ (fun h => hNm (List.mem_cons_of_mem _ h))]

private theorem flatFieldsRes_focus_many_aux (ab : AllocaId → BitVec 64)
    (idxs : List (Nat × PromotedField)) (fs : List (Nat × PromotedField))
    (hNodup : (idxs.map Prod.fst).Nodup)
    (hUniq : ∀ p ∈ idxs,
      (fs.filter (·.1 == p.1)).map (fun q => (q.2.slot, q.2.off, q.2.w)) = [(p.2.slot, p.2.off, p.2.w)]) :
    ∀ regs : RegEnv, (∀ p ∈ idxs, p.1 < regs.length) →
      ∃ F : Prop_,
        flatFieldsRes L ab regs fs =
          L.sepConj (promotedCellsList L ab (idxs.map fun p => (p.2, regGet regs p.1))) F ∧
        ∀ newVals : List (Option Val), newVals.length = idxs.length →
          flatFieldsRes L ab (regSetMany regs (idxs.map Prod.fst) newVals) fs =
            L.sepConj (promotedCellsList L ab (List.zipWith (fun p nv => (p.2, nv)) idxs newVals)) F := by
  induction idxs generalizing fs with
  | nil =>
      intro regs _
      refine ⟨flatFieldsRes L ab regs fs, by simp [promotedCellsList, L.emp_sepConj], ?_⟩
      rintro (_ | _) hLen
      · simp [regSetMany, promotedCellsList, L.emp_sepConj]
      · simp at hLen
  | cons hd tl ih =>
      rcases hd with ⟨i0, f0⟩
      simp only [List.map_cons, List.nodup_cons] at hNodup
      rcases hNodup with ⟨hNotMem, hTlNodup⟩
      have hU0 := hUniq (i0, f0) (by simp)
      intro regs hLtAll
      obtain ⟨F, hOldTl, hNewTl⟩ := ih (fs.filter (·.1 != i0)) hTlNodup
        (fun p hp => by
          rw [filter_ne_filter_eq i0 p.1 (fun h => hNotMem (h ▸ List.mem_map_of_mem (f := Prod.fst) hp))]
          exact hUniq p (List.mem_cons_of_mem _ hp))
        regs (fun p hp => hLtAll p (List.mem_cons_of_mem _ hp))
      refine ⟨F, ?_, ?_⟩
      · rw [flatFieldsRes_focus_filter L ab i0 f0 fs hU0 regs, hOldTl]
        simp only [List.map_cons, promotedCellsList, L.sepConj_assoc]
      · rintro (_ | ⟨v0?, restVals⟩) hLen
        · simp at hLen
        · simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
          simp only [List.map_cons, regSetMany, List.zipWith_cons_cons, promotedCellsList]
          rw [regSetMany_setOpt_comm regs i0 v0? (tl.map Prod.fst) restVals hNotMem,
            flatFieldsRes_focus_filter L ab i0 f0 fs hU0,
            flatFieldsRes_filter_setOpt_unch L ab _ i0 v0? fs]
          have hLtMany : i0 < (regSetMany regs (tl.map Prod.fst) restVals).length := by
            rw [regSetMany_length]; exact hLtAll (i0, f0) (by simp)
          simp only [regGet, regSetOpt, List.getElem?_set_self hLtMany, Option.join_some]
          rw [hNewTl restVals hLen, L.sepConj_assoc]

/-- Multi-field focusing for lifted calls: pulls out every distinct `(idx, f)` pair's
    `promotedCell` simultaneously from `planFieldsRes` and updates them via `regSetMany`. -/
theorem planFieldsRes_focus_many (allocas : List AllocaSlot) (plan : Mem2RegPlan)
    (ab : AllocaId → BitVec 64) (idxs : List (Nat × PromotedField))
    (hNodup : (idxs.map Prod.fst).Nodup)
    (hUniq : ∀ p ∈ idxs, checkFieldUnique allocas plan p.1 p.2 = true) :
    ∀ regs : RegEnv, (∀ p ∈ idxs, p.1 < regs.length) →
      ∃ F : Prop_,
        planFieldsRes L allocas plan ab regs =
          L.sepConj (promotedCellsList L ab (idxs.map fun p => (p.2, regGet regs p.1))) F ∧
        ∀ newVals : List (Option Val), newVals.length = idxs.length →
          planFieldsRes L allocas plan ab (regSetMany regs (idxs.map Prod.fst) newVals) =
            L.sepConj (promotedCellsList L ab (List.zipWith (fun p nv => (p.2, nv)) idxs newVals)) F := by
  intro regs hLt
  simp only [planFieldsRes_eq_flat]
  exact flatFieldsRes_focus_many_aux L ab idxs (flattenFields (allSlotPartitions allocas plan)) hNodup
    (fun p hp => by rw [← flatFieldHits_eq]; exact beq_iff_eq.mp (hUniq p hp)) regs hLt

end FieldFocus

theorem regEnvWf_setMany {fields : List PromotedField} :
    ∀ (idxs : List (Nat × PromotedField)) (regs : RegEnv) (newVals : List (Option Val)),
      RegEnvWf fields regs →
      ∀ (hLen : newVals.length = idxs.length),
      (∀ p ∈ idxs, fields[p.1]? = some p.2) →
      (∀ k (h : k < idxs.length),
        match newVals[k]'(by omega) with
        | none => True
        | some v => v.ty = (idxs[k]'h).2.w.toTy) →
      RegEnvWf fields (regSetMany regs (idxs.map Prod.fst) newVals)
  | [], _, [], hWf, _, _, _ => hWf
  | [], _, _ :: _, _, hLen, _, _ => absurd hLen (by simp)
  | _ :: _, _, [], _, hLen, _, _ => absurd hLen (by simp)
  | (i0, f0) :: tl, regs, v0? :: restVals, hWf, hLen, hFs, hTys =>
      regEnvWf_setMany tl (regSetOpt regs i0 v0?) restVals
        (regEnvWf_setOpt hWf (hFs (i0, f0) (by simp)) (hTys 0 (by simp)))
        (by simpa using hLen)
        (fun p hp => hFs p (List.mem_cons_of_mem _ hp))
        (fun k hk => hTys (k + 1) (Nat.succ_lt_succ hk))

end ProofLib.Core.V5
