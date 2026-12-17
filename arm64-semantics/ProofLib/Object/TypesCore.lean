/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Types

/-!
# ISA-Agnostic Object-Atom IR, Placement Witness, & ELF64 Slice Primitives (`ProofLib.Object.TypesCore`)

- **Layer / Role**: Untrusted, pure, ISA-agnostic object-linking infrastructure
  (`ProofLib.Object`, depending only on `AsmCore.Process.Types` — zero ISA-specific
  and zero `Iris` imports).
- **Purpose & Key Exports**:
  1. Collision-free object-atom identifiers and targets (`AtomId`, `TargetRef`, `DataKind`,
     `ExportDef`) plus generic intra-unit export binding and transitive reachability cone helpers
     (`findStrongExport?`, `bindTargetExports`, `coneLoopTargets`, `coneVisitedTargets`).
  2. Binary placement witness (`LinkPlacement`, `targetBase`, `resolveTarget`, `isUndefWeakTarget`,
     `codeTargetBase`) and placement rebinding / dead-symbol masking helpers (`rebindPlSym`,
     `rebindPlAtom1`, `maskDeadSyms`, `noDeadSymTarget`) with `@[simp]` lemmas.
  3. Computable ELF64 header and `PT_LOAD` program-header checkers (`elf64HeaderOkFor`,
     `anyProgramHeader`, `phdrEntryMapsFileSlice`, `phdrMapsFileSliceFor`, `phdrEntryMapsBssRange`).
  4. Fast `O(n log n)` structural interval sorting and disjointness/bounds checker (`intervalLe`,
     `mergeIntervalsRight`, `mergeIntervals`, `mergeAdjacentPairs`, `mergeAllRuns`,
     `sortIntervals`, `sortedIntervalsOk`, `rangesDisjointIn`).
-/

public section

namespace AtomSep.ObjLink

/-! ## Core Object-Atom IR Types -/

/-- Collision-free section atom identifier `(unit, idx)`. -/
structure AtomId where
  unit : String
  idx : Nat
  deriving Repr

instance : BEq AtomId where
  beq a b := a.unit == b.unit && a.idx == b.idx

instance : Inhabited AtomId where
  default := ⟨"", 0⟩

instance : DecidableEq AtomId := fun a b =>
  match a, b with
  | ⟨u1, i1⟩, ⟨u2, i2⟩ =>
    if hu : u1 = u2 then
      if hi : i1 = i2 then isTrue (by subst hu; subst hi; rfl)
      else isFalse (fun h => hi (by cases h; rfl))
    else isFalse (fun h => hu (by cases h; rfl))

instance : LawfulBEq AtomId where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2]
  rfl {a} := by cases a; simp [BEq.beq]

/-- Relocation target: either a direct section-atom offset or a named symbol reference. -/
inductive TargetRef where
  | atom (id : AtomId) (secOff : Nat)
  | sym (name : String) (weak : Bool)
  deriving Repr

instance : BEq TargetRef where
  beq
    | .atom id1 o1, .atom id2 o2 => id1 == id2 && o1 == o2
    | .sym n1 w1, .sym n2 w2 => n1 == n2 && w1 == w2
    | _, _ => false

instance : Inhabited TargetRef where
  default := .atom default 0

instance : DecidableEq TargetRef := fun a b =>
  match a, b with
  | .atom id1 o1, .atom id2 o2 =>
    if h1 : id1 = id2 then
      if h2 : o1 = o2 then isTrue (by subst h1; subst h2; rfl)
      else isFalse (fun h => h2 (by cases h; rfl))
    else isFalse (fun h => h1 (by cases h; rfl))
  | .sym n1 w1, .sym n2 w2 =>
    if h1 : n1 = n2 then
      if h2 : w1 = w2 then isTrue (by subst h1; subst h2; rfl)
      else isFalse (fun h => h2 (by cases h; rfl))
    else isFalse (fun h => h1 (by cases h; rfl))
  | .atom _ _, .sym _ _ => isFalse (fun h => by cases h)
  | .sym _ _, .atom _ _ => isFalse (fun h => by cases h)

instance : LawfulBEq TargetRef where
  eq_of_beq {a b} h := by
    cases a with
    | atom id1 o1 =>
      cases b with
      | atom id2 o2 =>
        cases id1; cases id2
        simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1.1, h.1.2, h.2]
      | sym _ _ => cases h
    | sym n1 w1 =>
      cases b with
      | atom _ _ => cases h
      | sym n2 w2 =>
        simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1, h.2]
  rfl {a} := by
    cases a with
    | atom id _ => cases id; simp [BEq.beq]
    | sym _ _ => simp [BEq.beq]

/-- Non-executable allocatable section classification. -/
inductive DataKind where
  | rodata
  | dataRelRo
  | writableData
  | bss
  deriving Repr

instance : BEq DataKind where
  beq
    | .rodata, .rodata => true
    | .dataRelRo, .dataRelRo => true
    | .writableData, .writableData => true
    | .bss, .bss => true
    | _, _ => false

instance : Inhabited DataKind where
  default := .rodata

instance : DecidableEq DataKind := fun a b =>
  match a, b with
  | .rodata, .rodata => isTrue rfl
  | .dataRelRo, .dataRelRo => isTrue rfl
  | .writableData, .writableData => isTrue rfl
  | .bss, .bss => isTrue rfl
  | .rodata, .dataRelRo | .rodata, .writableData | .rodata, .bss
  | .dataRelRo, .rodata | .dataRelRo, .writableData | .dataRelRo, .bss
  | .writableData, .rodata | .writableData, .dataRelRo | .writableData, .bss
  | .bss, .rodata | .bss, .dataRelRo | .bss, .writableData =>
    isFalse (fun h => by cases h)

instance : LawfulBEq DataKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

/-- Whether `DataKind` denotes a logically read-only section after static relocation. -/
@[expose] def DataKind.isReadOnly : DataKind → Bool
  | .rodata | .dataRelRo => true
  | _ => false

/-- Exported global or weak symbol binding into an atom. -/
structure ExportDef where
  name : String
  atom : AtomId
  offset : Nat := 0
  weak : Bool := false
  deriving Repr

instance : BEq ExportDef where
  beq a b := a.name == b.name && a.atom == b.atom && a.offset == b.offset && a.weak == b.weak

instance : Inhabited ExportDef where
  default := ⟨"", default, 0, false⟩

instance : DecidableEq ExportDef := fun a b =>
  match a, b with
  | ⟨n1, a1, o1, w1⟩, ⟨n2, a2, o2, w2⟩ =>
    if h1 : n1 = n2 then
      if h2 : a1 = a2 then
        if h3 : o1 = o2 then
          if h4 : w1 = w2 then isTrue (by subst h1; subst h2; subst h3; subst h4; rfl)
          else isFalse (fun h => h4 (by cases h; rfl))
        else isFalse (fun h => h3 (by cases h; rfl))
      else isFalse (fun h => h2 (by cases h; rfl))
    else isFalse (fun h => h1 (by cases h; rfl))

instance : LawfulBEq ExportDef where
  eq_of_beq {a b} h := by
    cases a with
    | mk n1 a1 o1 w1 =>
      cases b with
      | mk n2 a2 o2 w2 =>
        cases a1; cases a2
        simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.1.2, h.2]
  rfl {a} := by
    cases a with
    | mk _ a1 _ _ => cases a1; simp [BEq.beq]

/-! ## Generic Intra-Unit Export Binding & Reachability Cone Helpers -/

/-- Look up the first strong (`!weak`) export in `exports` matching `name`. -/
@[expose] def findStrongExport? (exports : List ExportDef) (name : String) : Option ExportDef :=
  exports.find? (fun e => !e.weak && e.name == name)

/-- Rewrite a non-weak symbol reference matching a strong export in `exports` directly to `.atom`. -/
@[expose] def bindTargetExports (exports : List ExportDef) (t : TargetRef) : TargetRef :=
  match t with
  | .sym name false =>
    match findStrongExport? exports name with
    | some exp => .atom exp.atom exp.offset
    | none => t
  | _ => t

/-- Generic transitive atom reachability step from a worklist of `AtomId`s. -/
@[expose] def coneLoopTargets (targetsOf : AtomId → List TargetRef) (exports : List ExportDef) :
    Nat → List AtomId → List AtomId → List AtomId
  | 0, _, visited => visited
  | _ + 1, [], visited => visited
  | fuel + 1, cur :: work, visited =>
    let targets := targetsOf cur
    let (work', visited') := targets.foldl
      (fun (wk, vis) tgt =>
        match tgt with
        | .atom id _ =>
          if vis.contains id then (wk, vis) else (id :: wk, id :: vis)
        | .sym name _ =>
          exports.foldl
            (fun (wk2, vis2) e =>
              if e.name == name && !vis2.contains e.atom then
                (e.atom :: wk2, e.atom :: vis2)
              else
                (wk2, vis2))
            (wk, vis))
      (work, visited)
    coneLoopTargets targetsOf exports fuel work' visited'

/-- Compute the visited reachable `AtomId`s starting from `rootExports`. -/
@[expose] def coneVisitedTargets (targetsOf : AtomId → List TargetRef) (exports : List ExportDef)
    (totalAtoms : Nat) (rootExports : List String) : List AtomId :=
  let (initWork, initVisited) := exports.foldl
    (fun (wk, vis) e =>
      if rootExports.contains e.name && !vis.contains e.atom then
        (e.atom :: wk, e.atom :: vis)
      else
        (wk, vis))
    ([], [])
  coneLoopTargets targetsOf exports totalAtoms initWork initVisited

/-! ## Binary Placement Witness (`LinkPlacement`) -/

/-- Concrete virtual-address, GOT, undefined-weak, and optional veneer placement witness for a
    statically linked ELF64 image. -/
structure LinkPlacement where
  atomAddr : AtomId → BitVec 64 := fun _ => 0#64
  symAddr : String → BitVec 64 := fun _ => 0#64
  undefWeak : String → Bool := fun _ => false
  gotSlot : TargetRef → BitVec 64 := fun _ => 0#64
  veneerAt : AtomId → Nat → Option (BitVec 64) := fun _ _ => none

instance : Inhabited LinkPlacement where
  default := {}

/-- Base virtual address of `t` under `pl` (prior to adding the relocation's signed `addend`). -/
@[expose] def LinkPlacement.targetBase (pl : LinkPlacement) : TargetRef → BitVec 64
  | .atom id secOff => pl.atomAddr id + BitVec.ofNat 64 secOff
  | .sym name _ => pl.symAddr name

/-- Resolved 64-bit target virtual address `S + A` (wrapping modulo `2^64`). -/
@[expose] def LinkPlacement.resolveTarget (pl : LinkPlacement) (t : TargetRef) (addend : Int) :
    BitVec 64 :=
  pl.targetBase t + BitVec.ofInt 64 addend

/-- Whether `t` is a weak symbol reference left undefined (`0`) in the final link. -/
@[expose] def LinkPlacement.isUndefWeakTarget (pl : LinkPlacement) : TargetRef → Bool
  | .sym name true => pl.undefWeak name
  | _ => false

/-- Effective symbol base for code relocation resolution: `0` for undefined weak references,
    otherwise `pl.targetBase t`. -/
@[expose] def LinkPlacement.codeTargetBase (pl : LinkPlacement) (t : TargetRef) : BitVec 64 :=
  if pl.isUndefWeakTarget t then 0#64 else pl.targetBase t

/-! ### Placement Rebinding & Dead-Symbol Masking Helpers -/

/-- Rebind `canonId`'s atom address and veneer table to `callerId` while preserving all
    symbol addresses, undefined-weak flags, and GOT slots. -/
@[expose] def rebindPlSym (pl : LinkPlacement) (callerId canonId : AtomId) : LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr callerId else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt id off := if id == canonId then pl.veneerAt callerId off else pl.veneerAt id off

@[simp] theorem rebindPlSym_atomAddr_self (pl : LinkPlacement) (callerId canonId : AtomId) :
    (rebindPlSym pl callerId canonId).atomAddr canonId = pl.atomAddr callerId := by
  simp [rebindPlSym]

@[simp] theorem rebindPlSym_atomAddr_ne (pl : LinkPlacement) (callerId canonId id : AtomId)
    (h : id ≠ canonId) :
    (rebindPlSym pl callerId canonId).atomAddr id = pl.atomAddr id := by
  simp [rebindPlSym, h]

@[simp] theorem rebindPlSym_symAddr (pl : LinkPlacement) (callerId canonId : AtomId)
    (s : String) :
    (rebindPlSym pl callerId canonId).symAddr s = pl.symAddr s := rfl

@[simp] theorem rebindPlSym_undefWeak (pl : LinkPlacement) (callerId canonId : AtomId)
    (s : String) :
    (rebindPlSym pl callerId canonId).undefWeak s = pl.undefWeak s := rfl

@[simp] theorem rebindPlSym_gotSlot (pl : LinkPlacement) (callerId canonId : AtomId)
    (t : TargetRef) :
    (rebindPlSym pl callerId canonId).gotSlot t = pl.gotSlot t := rfl

@[simp] theorem rebindPlSym_veneerAt_self (pl : LinkPlacement) (callerId canonId : AtomId)
    (off : Nat) :
    (rebindPlSym pl callerId canonId).veneerAt canonId off = pl.veneerAt callerId off := by
  simp [rebindPlSym]

@[simp] theorem rebindPlSym_veneerAt_ne (pl : LinkPlacement) (callerId canonId id : AtomId)
    (off : Nat) (h : id ≠ canonId) :
    (rebindPlSym pl callerId canonId).veneerAt id off = pl.veneerAt id off := by
  simp [rebindPlSym, h]

@[simp] theorem rebindPlSym_targetBase_sym (pl : LinkPlacement) (callerId canonId : AtomId)
    (name : String) (weak : Bool) :
    (rebindPlSym pl callerId canonId).targetBase (.sym name weak) =
      pl.targetBase (.sym name weak) := rfl

@[simp] theorem rebindPlSym_resolveTarget_sym (pl : LinkPlacement) (callerId canonId : AtomId)
    (name : String) (weak : Bool) (addend : Int) :
    (rebindPlSym pl callerId canonId).resolveTarget (.sym name weak) addend =
      pl.resolveTarget (.sym name weak) addend := rfl

@[simp] theorem rebindPlSym_isUndefWeakTarget (pl : LinkPlacement) (callerId canonId : AtomId)
    (t : TargetRef) :
    (rebindPlSym pl callerId canonId).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

/-- Rebind `canonCallerId ↦ callerId` and `canonCalleeId ↦ calleeId` for `atomAddr` (with
    `canonCallerId` taking precedence if equal) and `canonCallerId ↦ callerId` for `veneerAt`,
    preserving `symAddr`, `undefWeak`, and `gotSlot`. -/
@[expose] def rebindPlAtom1 (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId : AtomId) : LinkPlacement where
  atomAddr id :=
    if id == canonCallerId then pl.atomAddr callerId
    else if id == canonCalleeId then pl.atomAddr calleeId
    else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt id off :=
    if id == canonCallerId then pl.veneerAt callerId off else pl.veneerAt id off

@[simp] theorem rebindPlAtom1_atomAddr_caller (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId : AtomId) :
    (rebindPlAtom1 pl callerId canonCallerId calleeId canonCalleeId).atomAddr canonCallerId =
      pl.atomAddr callerId := by
  simp [rebindPlAtom1]

@[simp] theorem rebindPlAtom1_atomAddr_callee (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId : AtomId)
    (h : canonCalleeId ≠ canonCallerId) :
    (rebindPlAtom1 pl callerId canonCallerId calleeId canonCalleeId).atomAddr canonCalleeId =
      pl.atomAddr calleeId := by
  simp [rebindPlAtom1, h]

@[simp] theorem rebindPlAtom1_atomAddr_ne (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId id : AtomId)
    (h1 : id ≠ canonCallerId) (h2 : id ≠ canonCalleeId) :
    (rebindPlAtom1 pl callerId canonCallerId calleeId canonCalleeId).atomAddr id =
      pl.atomAddr id := by
  simp [rebindPlAtom1, h1, h2]

@[simp] theorem rebindPlAtom1_symAddr (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId : AtomId) (s : String) :
    (rebindPlAtom1 pl callerId canonCallerId calleeId canonCalleeId).symAddr s =
      pl.symAddr s := rfl

@[simp] theorem rebindPlAtom1_undefWeak (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId : AtomId) (s : String) :
    (rebindPlAtom1 pl callerId canonCallerId calleeId canonCalleeId).undefWeak s =
      pl.undefWeak s := rfl

@[simp] theorem rebindPlAtom1_gotSlot (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId : AtomId) (t : TargetRef) :
    (rebindPlAtom1 pl callerId canonCallerId calleeId canonCalleeId).gotSlot t =
      pl.gotSlot t := rfl

@[simp] theorem rebindPlAtom1_veneerAt_caller (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId : AtomId) (off : Nat) :
    (rebindPlAtom1 pl callerId canonCallerId calleeId canonCalleeId).veneerAt canonCallerId off =
      pl.veneerAt callerId off := by
  simp [rebindPlAtom1]

@[simp] theorem rebindPlAtom1_veneerAt_ne (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId id : AtomId) (off : Nat)
    (h : id ≠ canonCallerId) :
    (rebindPlAtom1 pl callerId canonCallerId calleeId canonCalleeId).veneerAt id off =
      pl.veneerAt id off := by
  simp [rebindPlAtom1, h]

@[simp] theorem rebindPlAtom1_isUndefWeakTarget (pl : LinkPlacement)
    (callerId canonCallerId calleeId canonCalleeId : AtomId) (t : TargetRef) :
    (rebindPlAtom1 pl callerId canonCallerId calleeId canonCalleeId).isUndefWeakTarget t =
      pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

/-- Mask every symbol name in `dead` to `0#64` in `pl.symAddr`, preserving all other
    placement fields (`atomAddr`, `undefWeak`, `gotSlot`, `veneerAt`). -/
@[expose] def maskDeadSyms (pl : LinkPlacement) (dead : List String) : LinkPlacement where
  atomAddr := pl.atomAddr
  symAddr s := if dead.contains s then 0#64 else pl.symAddr s
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt := pl.veneerAt

/-- Whether `t` does not reference any symbol name in `dead`. -/
@[expose] def noDeadSymTarget (dead : List String) (t : TargetRef) : Bool :=
  TargetRef.casesOn t (fun _ _ => true) (fun s _ => !dead.contains s)

@[simp] theorem maskDeadSyms_atomAddr (pl : LinkPlacement) (dead : List String) (id : AtomId) :
    (maskDeadSyms pl dead).atomAddr id = pl.atomAddr id := rfl

@[simp] theorem maskDeadSyms_undefWeak (pl : LinkPlacement) (dead : List String) (s : String) :
    (maskDeadSyms pl dead).undefWeak s = pl.undefWeak s := rfl

@[simp] theorem maskDeadSyms_gotSlot (pl : LinkPlacement) (dead : List String) (t : TargetRef) :
    (maskDeadSyms pl dead).gotSlot t = pl.gotSlot t := rfl

@[simp] theorem maskDeadSyms_veneerAt (pl : LinkPlacement) (dead : List String)
    (id : AtomId) (off : Nat) :
    (maskDeadSyms pl dead).veneerAt id off = pl.veneerAt id off := rfl

@[simp] theorem maskDeadSyms_symAddr_of_mem (pl : LinkPlacement) (dead : List String)
    (s : String) (h : dead.contains s = true) :
    (maskDeadSyms pl dead).symAddr s = 0#64 := by
  unfold maskDeadSyms; dsimp only; rw [h]; rfl

@[simp] theorem maskDeadSyms_symAddr_of_not_mem (pl : LinkPlacement) (dead : List String)
    (s : String) (h : dead.contains s = false) :
    (maskDeadSyms pl dead).symAddr s = pl.symAddr s := by
  unfold maskDeadSyms; dsimp only; rw [h]; rfl

@[simp] theorem maskDeadSyms_targetBase_of_noDead (pl : LinkPlacement) (dead : List String)
    (t : TargetRef) (h : noDeadSymTarget dead t = true) :
    (maskDeadSyms pl dead).targetBase t = pl.targetBase t := by
  cases t with
  | atom _ _ => rfl
  | sym s _ =>
    simp only [noDeadSymTarget, Bool.not_eq_true'] at h
    unfold LinkPlacement.targetBase maskDeadSyms; dsimp only; rw [h]; rfl

@[simp] theorem maskDeadSyms_resolveTarget_of_noDead (pl : LinkPlacement) (dead : List String)
    (t : TargetRef) (addend : Int) (h : noDeadSymTarget dead t = true) :
    (maskDeadSyms pl dead).resolveTarget t addend = pl.resolveTarget t addend := by
  simp [LinkPlacement.resolveTarget, maskDeadSyms_targetBase_of_noDead pl dead t h]

@[simp] theorem maskDeadSyms_isUndefWeakTarget (pl : LinkPlacement) (dead : List String)
    (t : TargetRef) :
    (maskDeadSyms pl dead).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

/-! ## ELF64 `PT_LOAD` Header & Program-Header Checkers -/

/-- Validate the 64-byte static ELF64 `ET_EXEC` header for `eMachine` and program-header table length. -/
abbrev elf64HeaderOkFor (eMachine : Nat) (hdrBytes : List (BitVec 8)) (ePhnum : Nat) :
    Bool :=
  decide (hdrBytes.length ≥ 64 + 56 * ePhnum) &&
  decide (ePhnum > 0) &&
  AsmCore.Process.listGetByte hdrBytes 0 == 0x7f &&
  AsmCore.Process.listGetByte hdrBytes 1 == 0x45 &&
  AsmCore.Process.listGetByte hdrBytes 2 == 0x4c &&
  AsmCore.Process.listGetByte hdrBytes 3 == 0x46 &&
  AsmCore.Process.listGetByte hdrBytes 4 == 2 &&
  AsmCore.Process.listGetByte hdrBytes 5 == 1 &&
  AsmCore.Process.listReadU16LE hdrBytes 16 == 2 &&
  AsmCore.Process.listReadU16LE hdrBytes 18 == eMachine &&
  AsmCore.Process.listReadU64LE hdrBytes 32 == 64 &&
  AsmCore.Process.listReadU16LE hdrBytes 54 == 56 &&
  AsmCore.Process.listReadU16LE hdrBytes 56 == ePhnum

/-- Check whether `n` consecutive 56-byte program-header entries in `phTable` contain a match for `p`. -/
@[expose] def anyProgramHeader (p : List (BitVec 8) → Bool) : Nat → List (BitVec 8) → Bool
  | 0, _ => false
  | n + 1, phTable => p phTable || anyProgramHeader p n (phTable.drop 56)

/-- Whether a single 56-byte program header `ph` is a `PT_LOAD` segment mapping `[fileOff, fileOff + len)`
    to `[vaddr, vaddr + len)` with `(p_flags & wantFlags) == wantFlags` and `(p_flags & forbidFlags) == 0`. -/
@[expose] def phdrEntryMapsFileSlice (fileOff : Nat) (vaddr : BitVec 64)
    (len wantFlags forbidFlags : Nat) (ph : List (BitVec 8)) : Bool :=
  let pType := AsmCore.Process.listReadU32LE ph 0
  let pFlags := AsmCore.Process.listReadU32LE ph 4
  let pOffset := AsmCore.Process.listReadU64LE ph 8
  let pVaddr := AsmCore.Process.listReadU64LE ph 16
  let pFilesz := AsmCore.Process.listReadU64LE ph 32
  let pMemsz := AsmCore.Process.listReadU64LE ph 40
  pType == 1 &&
  (pFlags &&& wantFlags) == wantFlags &&
  (pFlags &&& forbidFlags) == 0 &&
  decide (pMemsz > 0) &&
  decide (pVaddr ≤ vaddr.toNat) &&
  decide ((vaddr.toNat - pVaddr) + len ≤ pFilesz) &&
  decide (pFilesz ≤ pMemsz) &&
  fileOff == pOffset + (vaddr.toNat - pVaddr)

/-- Computable ELF64 `PT_LOAD` file-slice mapping check (`O(ePhnum)`) for `eMachine`. -/
abbrev phdrMapsFileSliceFor (eMachine : Nat) (hdrBytes : List (BitVec 8))
    (ePhnum fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) : Bool :=
  elf64HeaderOkFor eMachine hdrBytes ePhnum &&
  anyProgramHeader (phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags)
    ePhnum (hdrBytes.drop 64)

/-- Whether a single 56-byte program header `ph` is a `PF_R | PF_W` (non-`PF_X`) `PT_LOAD` segment
    whose zero-filled `[p_vaddr + p_filesz, p_vaddr + p_memsz)` tail covers `[vaddr, vaddr + len)`. -/
@[expose] def phdrEntryMapsBssRange (vaddr : BitVec 64) (len : Nat) (ph : List (BitVec 8)) : Bool :=
  let pType := AsmCore.Process.listReadU32LE ph 0
  let pFlags := AsmCore.Process.listReadU32LE ph 4
  let pVaddr := AsmCore.Process.listReadU64LE ph 16
  let pFilesz := AsmCore.Process.listReadU64LE ph 32
  let pMemsz := AsmCore.Process.listReadU64LE ph 40
  pType == 1 &&
  (pFlags &&& 6) == 6 &&
  (pFlags &&& 1) == 0 &&
  decide (pMemsz > 0) &&
  decide (pFilesz ≤ pMemsz) &&
  decide (pVaddr + pFilesz ≤ vaddr.toNat) &&
  decide ((vaddr.toNat - pVaddr) + len ≤ pMemsz)

/-! ## Fast `O(n log n)` Interval-List Disjointness & Bounds Checker -/

/-- Lexicographic order on `(base.toNat, len)` so zero-length intervals precede positive-length
    intervals at the same start address. -/
@[expose] def intervalLe (x y : BitVec 64 × Nat) : Bool :=
  if x.1.toNat == y.1.toNat then decide (x.2 ≤ y.2)
  else decide (x.1.toNat ≤ y.1.toNat)

/-- Inner structural right-scan helper for `mergeIntervals`. -/
@[expose] def mergeIntervalsRight (x : BitVec 64 × Nat) (xs : List (BitVec 64 × Nat))
    (mergeXs : List (BitVec 64 × Nat) → List (BitVec 64 × Nat)) :
    List (BitVec 64 × Nat) → List (BitVec 64 × Nat)
  | [] => x :: xs
  | y :: ys' =>
    if intervalLe x y then x :: mergeXs (y :: ys')
    else y :: mergeIntervalsRight x xs mergeXs ys'

/-- Structural merge of two sorted interval lists. -/
@[expose] def mergeIntervals : List (BitVec 64 × Nat) → List (BitVec 64 × Nat) → List (BitVec 64 × Nat)
  | [], ys => ys
  | x :: xs, ys => mergeIntervalsRight x xs (mergeIntervals xs) ys

/-- Merge adjacent sorted runs in a single bottom-up pass. -/
@[expose] def mergeAdjacentPairs : List (List (BitVec 64 × Nat)) → List (List (BitVec 64 × Nat))
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rest => mergeIntervals r1 r2 :: mergeAdjacentPairs rest

/-- Repeatedly merge adjacent runs until at most one sorted list remains. -/
@[expose] def mergeAllRuns : Nat → List (List (BitVec 64 × Nat)) → List (BitVec 64 × Nat)
  | _, [] => []
  | _, [r] => r
  | 0, runs => runs.flatten
  | fuel + 1, runs => mergeAllRuns fuel (mergeAdjacentPairs runs)

/-- Purely structural `O(n log n)` merge sort on `(base, len)` intervals. -/
@[expose] def sortIntervals (ivs : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  mergeAllRuns ivs.length (ivs.map (fun x => [x]))

/-- Linear scan checking non-overlap (`a.toNat + len₁ ≤ b.toNat`) and upper bound `≤ bound`. -/
@[expose] def sortedIntervalsOk (bound : Nat) : List (BitVec 64 × Nat) → Bool
  | [] => true
  | [(a, len)] => decide (a.toNat + len ≤ bound)
  | (a, len₁) :: (b, len₂) :: rest =>
    decide (a.toNat + len₁ ≤ b.toNat) && sortedIntervalsOk bound ((b, len₂) :: rest)

/-- Fast `O(n log n)` check that every `(a, len) ∈ ivs` satisfies `a.toNat + len ≤ bound` and
    distinct intervals in `ivs` are pairwise non-overlapping. -/
@[expose] def rangesDisjointIn (ivs : List (BitVec 64 × Nat)) (bound : Nat := 2 ^ 48) : Bool :=
  sortedIntervalsOk bound (sortIntervals ivs)

end AtomSep.ObjLink

end
