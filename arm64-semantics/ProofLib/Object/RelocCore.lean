/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.TypesCore

/-!
# Architecture-Parameterized Object-Atom IR & Data Relocation Core (`ProofLib.Object.RelocCore`)

- **Layer / Role**: Untrusted, pure, ISA-agnostic object-linking infrastructure
  (`ProofLib.Object`, depending only on `ProofLib.Object.TypesCore` — zero ISA-specific
  and zero `Iris` imports).
- **Purpose & Key Exports**:
  1. `DataRelocClass` and default parameterized section-atom IR (`RelocSiteFor RK`,
     `CodeAtomFor RK`, `ObjDataAtomFor RK`, `ObjUnitFor RK`).
  2. `RelocArch RK`: ISA-agnostic relocation and atom-carrier descriptor abstracting ELF
     `e_machine`, minimum instruction alignment (`codeWordWidth`), data-relocation classification
     (`dataRelocClass`, `dataRelocBytes`), direct-branch/GOT/relaxation predicates
     (`isCallOrJump`, `isGotOrTlsIe`, `isRelaxPairHead`), optional single-word code patching
     (`patchCodeWord`), and concrete or default atom carrier types (`RelocSite`, `CodeAtom`,
     `ObjDataAtom`, `ObjUnit`) with their projections, constructors, and updaters, plus
     `RelocArch.ofFor` for zero-boilerplate instantiation on `RelocSiteFor`/`CodeAtomFor`/
     `ObjDataAtomFor`/`ObjUnitFor`.
  3. Generic intra-unit export binding, reachability cones, and subrange helpers over any
     `arch : RelocArch RK`.
  4. ISA-agnostic signed range checks (`inSigned`, `prel32InRangeBV`, `Prel32InRangeCore`) and
     computable data-atom & `.bss` realization checkers (`dataRelocWidthFor`,
     `isInsideDataRelocFor`, `dataAtomRealizesBytesFor`, `dataAtomRealizesSliceFor`,
     `checkPhdrSliceRODataAtomFor`, `checkPhdrBssDataAtomFor`).
-/

public section

set_option autoImplicit false

namespace AtomSep.ObjLink

/-! ## 1. Data-Relocation Classification & Default Parameterized Object-Atom IR Types -/

/-- ISA-agnostic classification of ELF64 static data-section relocation kinds. -/
inductive DataRelocClass where
  | abs64
  | abs32
  | prel32
  | none
  deriving DecidableEq, Repr, Inhabited

/-- Single ELF64 `Rela` relocation site inside a code or data atom, parameterized by ISA
    relocation kind `RK`. -/
structure RelocSiteFor (RK : Type) where
  offset : Nat
  kind : RK
  target : TargetRef
  addend : Int := 0
  deriving Repr

instance {RK : Type} [Inhabited RK] : Inhabited (RelocSiteFor RK) where
  default := ⟨0, default, default, 0⟩

instance {RK : Type} [BEq RK] : BEq (RelocSiteFor RK) where
  beq a b := a.offset == b.offset && a.kind == b.kind && a.target == b.target && a.addend == b.addend

instance {RK : Type} [DecidableEq RK] : DecidableEq (RelocSiteFor RK) := fun a b =>
  match a, b with
  | ⟨o1, k1, t1, a1⟩, ⟨o2, k2, t2, a2⟩ =>
    if h1 : o1 = o2 then
      if h2 : k1 = k2 then
        if h3 : t1 = t2 then
          if h4 : a1 = a2 then isTrue (by subst h1; subst h2; subst h3; subst h4; rfl)
          else isFalse (fun h => h4 (by cases h; rfl))
        else isFalse (fun h => h3 (by cases h; rfl))
      else isFalse (fun h => h2 (by cases h; rfl))
    else isFalse (fun h => h1 (by cases h; rfl))

instance {RK : Type} [BEq RK] [LawfulBEq RK] : LawfulBEq (RelocSiteFor RK) where
  eq_of_beq {a b} h := by
    cases a; cases b
    change (_ && _ && _ && _) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    rw [h1, h2, h3, h4]
  rfl {a} := by
    cases a
    change (_ && _ && _ && _) = true
    simp

/-- Executable section atom (`.text.*`), parameterized by ISA relocation kind `RK`. -/
structure CodeAtomFor (RK : Type) where
  id : AtomId
  debugName : String := ""
  align : Nat := 4
  bytes : List (BitVec 8)
  relocs : List (RelocSiteFor RK) := []
  deriving Repr

instance {RK : Type} : Inhabited (CodeAtomFor RK) where
  default := ⟨default, "", 4, [], []⟩

instance {RK : Type} [BEq RK] : BEq (CodeAtomFor RK) where
  beq a b :=
    a.id == b.id && a.debugName == b.debugName && a.align == b.align &&
    a.bytes == b.bytes && a.relocs == b.relocs

instance {RK : Type} [DecidableEq RK] : DecidableEq (CodeAtomFor RK) := fun a b =>
  match a, b with
  | ⟨i1, d1, al1, b1, r1⟩, ⟨i2, d2, al2, b2, r2⟩ =>
    if h1 : i1 = i2 then
      if h2 : d1 = d2 then
        if h3 : al1 = al2 then
          if h4 : b1 = b2 then
            if h5 : r1 = r2 then
              isTrue (by subst h1; subst h2; subst h3; subst h4; subst h5; rfl)
            else isFalse (fun h => h5 (by cases h; rfl))
          else isFalse (fun h => h4 (by cases h; rfl))
        else isFalse (fun h => h3 (by cases h; rfl))
      else isFalse (fun h => h2 (by cases h; rfl))
    else isFalse (fun h => h1 (by cases h; rfl))

instance {RK : Type} [BEq RK] [LawfulBEq RK] : LawfulBEq (CodeAtomFor RK) where
  eq_of_beq {a b} h := by
    cases a; cases b
    change (_ && _ && _ && _ && _) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    rw [h1, h2, h3, h4, h5]
  rfl {a} := by
    cases a
    change (_ && _ && _ && _ && _) = true
    simp

/-- Non-executable allocatable section atom (`.rodata.*`, `.data.rel.ro.*`, `.data.*`, `.bss.*`),
    parameterized by ISA relocation kind `RK`. -/
structure ObjDataAtomFor (RK : Type) where
  id : AtomId
  debugName : String := ""
  kind : DataKind
  align : Nat := 1
  size : Nat
  bytes : List (BitVec 8) := []
  relocs : List (RelocSiteFor RK) := []
  deriving Repr

instance {RK : Type} : Inhabited (ObjDataAtomFor RK) where
  default := ⟨default, "", default, 1, 0, [], []⟩

instance {RK : Type} [BEq RK] : BEq (ObjDataAtomFor RK) where
  beq a b :=
    a.id == b.id && a.debugName == b.debugName && a.kind == b.kind &&
    a.align == b.align && a.size == b.size && a.bytes == b.bytes && a.relocs == b.relocs

instance {RK : Type} [DecidableEq RK] : DecidableEq (ObjDataAtomFor RK) := fun a b =>
  match a, b with
  | ⟨i1, d1, k1, al1, s1, b1, r1⟩, ⟨i2, d2, k2, al2, s2, b2, r2⟩ =>
    if h1 : i1 = i2 then
      if h2 : d1 = d2 then
        if h3 : k1 = k2 then
          if h4 : al1 = al2 then
            if h5 : s1 = s2 then
              if h6 : b1 = b2 then
                if h7 : r1 = r2 then
                  isTrue (by subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; rfl)
                else isFalse (fun h => h7 (by cases h; rfl))
              else isFalse (fun h => h6 (by cases h; rfl))
            else isFalse (fun h => h5 (by cases h; rfl))
          else isFalse (fun h => h4 (by cases h; rfl))
        else isFalse (fun h => h3 (by cases h; rfl))
      else isFalse (fun h => h2 (by cases h; rfl))
    else isFalse (fun h => h1 (by cases h; rfl))

instance {RK : Type} [BEq RK] [LawfulBEq RK] : LawfulBEq (ObjDataAtomFor RK) where
  eq_of_beq {a b} h := by
    cases a; cases b
    change (_ && _ && _ && _ && _ && _ && _) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    rw [h1, h2, h3, h4, h5, h6, h7]
  rfl {a} := by
    cases a
    change (_ && _ && _ && _ && _ && _ && _) = true
    simp

/-- Bundle of extracted code atoms, data atoms, and symbol exports for a compilation unit or
    archive, parameterized by ISA relocation kind `RK`. -/
structure ObjUnitFor (RK : Type) where
  name : String
  code : List (CodeAtomFor RK) := []
  data : List (ObjDataAtomFor RK) := []
  exports : List ExportDef := []
  deriving Repr

instance {RK : Type} : Inhabited (ObjUnitFor RK) where
  default := ⟨"", [], [], []⟩

instance {RK : Type} [BEq RK] : BEq (ObjUnitFor RK) where
  beq a b :=
    a.name == b.name && a.code == b.code && a.data == b.data && a.exports == b.exports

instance {RK : Type} [DecidableEq RK] : DecidableEq (ObjUnitFor RK) := fun a b =>
  match a, b with
  | ⟨n1, c1, d1, e1⟩, ⟨n2, c2, d2, e2⟩ =>
    if h1 : n1 = n2 then
      if h2 : c1 = c2 then
        if h3 : d1 = d2 then
          if h4 : e1 = e2 then isTrue (by subst h1; subst h2; subst h3; subst h4; rfl)
          else isFalse (fun h => h4 (by cases h; rfl))
        else isFalse (fun h => h3 (by cases h; rfl))
      else isFalse (fun h => h2 (by cases h; rfl))
    else isFalse (fun h => h1 (by cases h; rfl))

instance {RK : Type} [BEq RK] [LawfulBEq RK] : LawfulBEq (ObjUnitFor RK) where
  eq_of_beq {a b} h := by
    cases a; cases b
    change (_ && _ && _ && _) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    rw [h1, h2, h3, h4]
  rfl {a} := by
    cases a
    change (_ && _ && _ && _) = true
    simp

/-! ## 2. Architecture Relocation & Atom-Carrier Descriptor (`RelocArch`) -/

/-- Architecture relocation and atom-carrier descriptor parameterizing generic object-linking IR,
    data-relocation realization, placement transport, and ELF64 slice checkers.
    An ISA can either supply its own concrete structures (preserving native kernel `Expr.proj`
    projections) or instantiate via `RelocArch.ofFor` to reuse `RelocSiteFor`/`CodeAtomFor`/
    `ObjDataAtomFor`/`ObjUnitFor` with zero boilerplate. -/
structure RelocArch (RK : Type) where
  /-- ELF `e_machine` code (e.g., `183` for `EM_AARCH64`, `62` for `EM_X86_64`). -/
  eMachine : Nat
  /-- Minimum code-atom instruction alignment / word width in bytes (`4` on fixed-width 32-bit
      ISAs, `1` on byte-aligned variable-length ISAs). -/
  codeWordWidth : Nat := 4
  /-- Classify a relocation kind for data-section realization. -/
  dataRelocClass : RK → DataRelocClass
  /-- Whether a relocation kind is a direct call/jump subject to undef-weak / veneer handling. -/
  isCallOrJump : RK → Bool
  /-- Whether a relocation kind consults `LinkPlacement.gotSlot` (GOT / TLS-IE). -/
  isGotOrTlsIe : RK → Bool
  /-- Whether a relocation kind can start a linker-relaxable adjacent instruction pair. -/
  isRelaxPairHead : RK → Bool := fun _ => false
  /-- Relocated little-endian bytes for a data relocation at `pc` targeting `target`. -/
  dataRelocBytes : RK → BitVec 64 → BitVec 64 → Option (List (BitVec 8)) :=
    fun k pc target =>
      match dataRelocClass k with
      | .abs64 => some (AsmCore.leBytes64 target)
      | .abs32 => some (AsmCore.leBytes32 (target.setWidth 32))
      | .prel32 => some (AsmCore.leBytes32 ((target - pc).setWidth 32))
      | .none => Option.none
  /-- Optional single-word code relocation patcher (for fixed-width 32-bit ISAs). -/
  patchCodeWord : RK → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 32 :=
    fun _ w _ _ => w
  /-- Carrier type for single ELF64 `Rela` relocation sites. -/
  RelocSite : Type
  /-- Carrier type for executable section atoms (`.text.*`). -/
  CodeAtom : Type
  /-- Carrier type for non-executable data/rodata/bss section atoms. -/
  ObjDataAtom : Type
  /-- Carrier type for compilation-unit / archive bundles. -/
  ObjUnit : Type
  /-- Field projections for `RelocSite`. -/
  relOffset : RelocSite → Nat
  relKind : RelocSite → RK
  relTarget : RelocSite → TargetRef
  relAddend : RelocSite → Int
  /-- Field projections for `CodeAtom`. -/
  codeId : CodeAtom → AtomId
  codeDebugName : CodeAtom → String
  codeAlign : CodeAtom → Nat
  codeBytes : CodeAtom → List (BitVec 8)
  codeRelocs : CodeAtom → List RelocSite
  /-- Field projections for `ObjDataAtom`. -/
  dataId : ObjDataAtom → AtomId
  dataDebugName : ObjDataAtom → String
  dataKind : ObjDataAtom → DataKind
  dataAlign : ObjDataAtom → Nat
  dataSize : ObjDataAtom → Nat
  dataBytes : ObjDataAtom → List (BitVec 8)
  dataRelocs : ObjDataAtom → List RelocSite
  /-- Field projections for `ObjUnit`. -/
  unitName : ObjUnit → String
  unitCode : ObjUnit → List CodeAtom
  unitData : ObjUnit → List ObjDataAtom
  unitExports : ObjUnit → List ExportDef
  /-- Constructors & updaters needed by generic export binding, reachability cones, relocation
      remapping, and placement congruence. -/
  mkReloc : Nat → RK → TargetRef → Int → RelocSite
  withCodeRelocs : CodeAtom → List RelocSite → CodeAtom
  withDataRelocs : ObjDataAtom → List RelocSite → ObjDataAtom
  withDataIdRelocs : ObjDataAtom → AtomId → List RelocSite → ObjDataAtom
  mkObjUnit : String → List CodeAtom → List ObjDataAtom → List ExportDef → ObjUnit
  /-- Projection-constructor laws (all hold by `rfl` for concrete structures). -/
  relOffset_mkReloc : ∀ o k t a, relOffset (mkReloc o k t a) = o
  relKind_mkReloc : ∀ o k t a, relKind (mkReloc o k t a) = k
  relTarget_mkReloc : ∀ o k t a, relTarget (mkReloc o k t a) = t
  relAddend_mkReloc : ∀ o k t a, relAddend (mkReloc o k t a) = a
  dataId_withDataIdRelocs : ∀ d i rs, dataId (withDataIdRelocs d i rs) = i
  dataKind_withDataIdRelocs : ∀ d i rs, dataKind (withDataIdRelocs d i rs) = dataKind d
  dataAlign_withDataIdRelocs : ∀ d i rs, dataAlign (withDataIdRelocs d i rs) = dataAlign d
  dataSize_withDataIdRelocs : ∀ d i rs, dataSize (withDataIdRelocs d i rs) = dataSize d
  dataBytes_withDataIdRelocs : ∀ d i rs, dataBytes (withDataIdRelocs d i rs) = dataBytes d
  dataRelocs_withDataIdRelocs : ∀ d i rs, dataRelocs (withDataIdRelocs d i rs) = rs

/-- Zero-boilerplate `RelocArch RK` constructor backed by `RelocSiteFor RK`, `CodeAtomFor RK`,
    `ObjDataAtomFor RK`, and `ObjUnitFor RK`. -/
abbrev RelocArch.ofFor {RK : Type}
    (eMachine : Nat)
    (dataRelocClass : RK → DataRelocClass)
    (isCallOrJump : RK → Bool)
    (isGotOrTlsIe : RK → Bool)
    (codeWordWidth : Nat := 4)
    (isRelaxPairHead : RK → Bool := fun _ => false)
    (patchCodeWord : RK → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 32 := fun _ w _ _ => w) :
    RelocArch RK where
  eMachine := eMachine
  codeWordWidth := codeWordWidth
  dataRelocClass := dataRelocClass
  isCallOrJump := isCallOrJump
  isGotOrTlsIe := isGotOrTlsIe
  isRelaxPairHead := isRelaxPairHead
  patchCodeWord := patchCodeWord
  RelocSite := RelocSiteFor RK
  CodeAtom := CodeAtomFor RK
  ObjDataAtom := ObjDataAtomFor RK
  ObjUnit := ObjUnitFor RK
  relOffset := RelocSiteFor.offset
  relKind := RelocSiteFor.kind
  relTarget := RelocSiteFor.target
  relAddend := RelocSiteFor.addend
  codeId := CodeAtomFor.id
  codeDebugName := CodeAtomFor.debugName
  codeAlign := CodeAtomFor.align
  codeBytes := CodeAtomFor.bytes
  codeRelocs := CodeAtomFor.relocs
  dataId := ObjDataAtomFor.id
  dataDebugName := ObjDataAtomFor.debugName
  dataKind := ObjDataAtomFor.kind
  dataAlign := ObjDataAtomFor.align
  dataSize := ObjDataAtomFor.size
  dataBytes := ObjDataAtomFor.bytes
  dataRelocs := ObjDataAtomFor.relocs
  unitName := ObjUnitFor.name
  unitCode := ObjUnitFor.code
  unitData := ObjUnitFor.data
  unitExports := ObjUnitFor.exports
  mkReloc := RelocSiteFor.mk
  withCodeRelocs := fun c rs => { c with relocs := rs }
  withDataRelocs := fun d rs => { d with relocs := rs }
  withDataIdRelocs := fun d i rs => { d with id := i, relocs := rs }
  mkObjUnit := ObjUnitFor.mk
  relOffset_mkReloc := fun _ _ _ _ => rfl
  relKind_mkReloc := fun _ _ _ _ => rfl
  relTarget_mkReloc := fun _ _ _ _ => rfl
  relAddend_mkReloc := fun _ _ _ _ => rfl
  dataId_withDataIdRelocs := fun _ _ _ => rfl
  dataKind_withDataIdRelocs := fun _ _ _ => rfl
  dataAlign_withDataIdRelocs := fun _ _ _ => rfl
  dataSize_withDataIdRelocs := fun _ _ _ => rfl
  dataBytes_withDataIdRelocs := fun _ _ _ => rfl
  dataRelocs_withDataIdRelocs := fun _ _ _ => rfl

/-! ## 3. Generic `RelocArch`-Parameterized `ObjUnit`, `RelocSite`, & `CodeAtom` Helpers -/

/-- Look up a `CodeAtom` in `u` by `AtomId`. -/
@[expose] def objUnitFindCode?For {RK : Type} (arch : RelocArch RK) (u : arch.ObjUnit)
    (id : AtomId) : Option arch.CodeAtom :=
  (arch.unitCode u).find? (fun c => arch.codeId c == id)

/-- Look up an `ObjDataAtom` in `u` by `AtomId`. -/
@[expose] def objUnitFindData?For {RK : Type} (arch : RelocArch RK) (u : arch.ObjUnit)
    (id : AtomId) : Option arch.ObjDataAtom :=
  (arch.unitData u).find? (fun d => arch.dataId d == id)

/-- Look up the first strong (`!weak`) export in `u` matching `name`. -/
@[expose] def objUnitFindStrongExport?For {RK : Type} (arch : RelocArch RK) (u : arch.ObjUnit)
    (name : String) : Option ExportDef :=
  AtomSep.ObjLink.findStrongExport? (arch.unitExports u) name

/-- Rewrite a non-weak symbol reference matching a strong export in `u` directly to `.atom`. -/
@[expose] def objUnitBindTargetFor {RK : Type} (arch : RelocArch RK) (u : arch.ObjUnit)
    (t : TargetRef) : TargetRef :=
  bindTargetExports (arch.unitExports u) t

/-- Rewrite all strong intra-unit symbol references in `c` to direct `.atom` targets. -/
@[expose] def objUnitBindCodeAtomFor {RK : Type} (arch : RelocArch RK) (u : arch.ObjUnit)
    (c : arch.CodeAtom) : arch.CodeAtom :=
  arch.withCodeRelocs c
    ((arch.codeRelocs c).map fun r =>
      arch.mkReloc (arch.relOffset r) (arch.relKind r)
        (objUnitBindTargetFor arch u (arch.relTarget r)) (arch.relAddend r))

/-- Rewrite all strong intra-unit symbol references in `d` to direct `.atom` targets. -/
@[expose] def objUnitBindDataAtomFor {RK : Type} (arch : RelocArch RK) (u : arch.ObjUnit)
    (d : arch.ObjDataAtom) : arch.ObjDataAtom :=
  arch.withDataRelocs d
    ((arch.dataRelocs d).map fun r =>
      arch.mkReloc (arch.relOffset r) (arch.relKind r)
        (objUnitBindTargetFor arch u (arch.relTarget r)) (arch.relAddend r))

/-- Rewrite all strong intra-unit symbol references across `u`'s code and data atoms. -/
@[expose] def objUnitBindStrongExportsFor {RK : Type} (arch : RelocArch RK)
    (u : arch.ObjUnit) : arch.ObjUnit :=
  arch.mkObjUnit (arch.unitName u)
    ((arch.unitCode u).map (objUnitBindCodeAtomFor arch u))
    ((arch.unitData u).map (objUnitBindDataAtomFor arch u))
    (arch.unitExports u)

/-- Transitive atom reachability step from a worklist of `AtomId`s. -/
@[expose] def objUnitConeLoopFor {RK : Type} (arch : RelocArch RK) (u : arch.ObjUnit) :
    Nat → List AtomId → List AtomId → List AtomId :=
  coneLoopTargets
    (fun cur =>
      match objUnitFindCode?For arch u cur with
      | some c => (arch.codeRelocs c).map arch.relTarget
      | none =>
        match objUnitFindData?For arch u cur with
        | some d => (arch.dataRelocs d).map arch.relTarget
        | none => [])
    (arch.unitExports u)

/-- Compute the transitive reachable atom cone of `u` starting from `rootExports`. -/
@[expose] def objUnitConeFor {RK : Type} (arch : RelocArch RK) (u : arch.ObjUnit)
    (rootExports : List String) : arch.ObjUnit :=
  let totalAtoms := (arch.unitCode u).length + (arch.unitData u).length + (arch.unitExports u).length + 1
  let visited := coneVisitedTargets
    (fun cur =>
      match objUnitFindCode?For arch u cur with
      | some c => (arch.codeRelocs c).map arch.relTarget
      | none =>
        match objUnitFindData?For arch u cur with
        | some d => (arch.dataRelocs d).map arch.relTarget
        | none => [])
    (arch.unitExports u) totalAtoms rootExports
  arch.mkObjUnit (arch.unitName u)
    ((arch.unitCode u).filter (fun c => visited.contains (arch.codeId c)))
    ((arch.unitData u).filter (fun d => visited.contains (arch.dataId d)))
    ((arch.unitExports u).filter (fun e => visited.contains e.atom && rootExports.contains e.name))

/-- Look up the first relocation in `relocs` at byte offset `off`. -/
abbrev relocSiteAtFor {RK : Type} (arch : RelocArch RK) (relocs : List arch.RelocSite) (off : Nat) :
    Option arch.RelocSite :=
  relocs.find? (fun r => arch.relOffset r == off)

/-- Whether no relocation in `rs` targets any symbol name in `dead`. -/
abbrev noDeadSymRelocsFor {RK : Type} (arch : RelocArch RK) (dead : List String)
    (rs : List arch.RelocSite) : Bool :=
  rs.all (fun r => noDeadSymTarget dead (arch.relTarget r))

/-- Whether every relocation in `rels` targets a named symbol (`.sym _ _`). -/
abbrev allSymCallRelocsFor {RK : Type} (arch : RelocArch RK) (rels : List arch.RelocSite) : Bool :=
  rels.all (fun r => TargetRef.casesOn (arch.relTarget r) (fun _ _ => false) (fun _ _ => true))

/-- Extract the `(endOff - startOff)`-byte template payload of `atom` for `[startOff, endOff)`:
    supports both full parent atoms (`endOff ≤ bytes.length`, slicing at `startOff`) and
    pre-sliced range atoms (`bytes.length = endOff - startOff` with `0 < startOff`, as
    constructed via `slice_atom_bytes%`). -/
@[expose] def codeRangeBytesFor {RK : Type} (arch : RelocArch RK) (atom : arch.CodeAtom)
    (startOff endOff : Nat) : List (BitVec 8) :=
  let bs := arch.codeBytes atom
  if decide (0 < startOff) && bs.length == endOff - startOff then
    bs
  else
    (bs.drop startOff).take (endOff - startOff)

/-- Fetch the 32-bit template word at parent byte offset `off ∈ [startOff, endOff)` from `atom`. -/
@[expose] def codeWordAtRangeFor {RK : Type} (arch : RelocArch RK) (atom : arch.CodeAtom)
    (startOff endOff off : Nat) : BitVec 32 :=
  AsmCore.word32OfBytesLE (codeRangeBytesFor arch atom startOff endOff) (off - startOff)

/-- Convenience dot-methods on default `ObjUnitFor RK` / `CodeAtomFor RK`. -/
@[expose] def ObjUnitFor.findCode? {RK : Type} (u : ObjUnitFor RK) (id : AtomId) :
    Option (CodeAtomFor RK) :=
  u.code.find? (fun c => c.id == id)

@[expose] def ObjUnitFor.findData? {RK : Type} (u : ObjUnitFor RK) (id : AtomId) :
    Option (ObjDataAtomFor RK) :=
  u.data.find? (fun d => d.id == id)

@[expose] def ObjUnitFor.findStrongExport? {RK : Type} (u : ObjUnitFor RK) (name : String) :
    Option ExportDef :=
  AtomSep.ObjLink.findStrongExport? u.exports name

@[expose] def ObjUnitFor.bindTarget {RK : Type} (u : ObjUnitFor RK) (t : TargetRef) : TargetRef :=
  bindTargetExports u.exports t

@[expose] def ObjUnitFor.bindCodeAtom {RK : Type} (u : ObjUnitFor RK) (c : CodeAtomFor RK) :
    CodeAtomFor RK :=
  { c with relocs := c.relocs.map (fun r => { r with target := u.bindTarget r.target }) }

@[expose] def ObjUnitFor.bindDataAtom {RK : Type} (u : ObjUnitFor RK) (d : ObjDataAtomFor RK) :
    ObjDataAtomFor RK :=
  { d with relocs := d.relocs.map (fun r => { r with target := u.bindTarget r.target }) }

@[expose] def ObjUnitFor.bindStrongExports {RK : Type} (u : ObjUnitFor RK) : ObjUnitFor RK :=
  { u with
    code := u.code.map u.bindCodeAtom
    data := u.data.map u.bindDataAtom }

@[expose] def ObjUnitFor.coneLoop {RK : Type} (u : ObjUnitFor RK) :
    Nat → List AtomId → List AtomId → List AtomId :=
  coneLoopTargets
    (fun cur =>
      match u.findCode? cur with
      | some c => c.relocs.map RelocSiteFor.target
      | none =>
        match u.findData? cur with
        | some d => d.relocs.map RelocSiteFor.target
        | none => [])
    u.exports

@[expose] def ObjUnitFor.cone {RK : Type} (u : ObjUnitFor RK) (rootExports : List String) :
    ObjUnitFor RK :=
  let totalAtoms := u.code.length + u.data.length + u.exports.length + 1
  let visited := coneVisitedTargets
    (fun cur =>
      match u.findCode? cur with
      | some c => c.relocs.map RelocSiteFor.target
      | none =>
        match u.findData? cur with
        | some d => d.relocs.map RelocSiteFor.target
        | none => [])
    u.exports totalAtoms rootExports
  { name := u.name
    code := u.code.filter (fun c => visited.contains c.id)
    data := u.data.filter (fun d => visited.contains d.id)
    exports := u.exports.filter (fun e => visited.contains e.atom && rootExports.contains e.name) }

@[expose] def CodeAtomFor.rangeBytes {RK : Type} (atom : CodeAtomFor RK) (startOff endOff : Nat) :
    List (BitVec 8) :=
  if decide (0 < startOff) && atom.bytes.length == endOff - startOff then
    atom.bytes
  else
    (atom.bytes.drop startOff).take (endOff - startOff)

@[expose] def CodeAtomFor.wordAtRange {RK : Type} (atom : CodeAtomFor RK)
    (startOff endOff off : Nat) : BitVec 32 :=
  AsmCore.word32OfBytesLE (atom.rangeBytes startOff endOff) (off - startOff)

/-! ## 4. Signed Range Checks & Generic Data-Relocation Realization Checkers -/

/-- Signed 64-bit two's-complement range check `lo ≤ d.toInt < hi`. -/
@[expose] def inSigned (d : BitVec 64) (lo hi : Int) : Bool :=
  decide (lo ≤ d.toInt) && decide (d.toInt < hi)

/-- Computable 32-bit PC-relative range check (`±2 GiB`). -/
@[expose] def prel32InRangeBV (place target : BitVec 64) : Bool :=
  inSigned (target - place) (-(2 ^ 31 : Int)) (2 ^ 31 : Int)

/-- Propositional 32-bit PC-relative range check (`±2 GiB`). -/
@[expose] def Prel32InRangeCore (place target : BitVec 64) : Prop :=
  -(2 ^ 31 : Int) ≤ (target - place).toInt ∧ (target - place).toInt < (2 ^ 31 : Int)

theorem prel32InRangeBV_iff_core (place target : BitVec 64) :
    prel32InRangeBV place target = true ↔ Prel32InRangeCore place target := by
  unfold prel32InRangeBV inSigned Prel32InRangeCore
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Byte width of a supported data-section relocation (`8` for `.abs64`, `4` for `.abs32`/`.prel32`). -/
@[expose] def dataRelocWidthFor {RK : Type} (arch : RelocArch RK) (k : RK) : Nat :=
  match arch.dataRelocClass k with
  | .abs64 => 8
  | .abs32 | .prel32 => 4
  | .none => 0

/-- Computable check whether byte offset `off` lies strictly inside an earlier data relocation in `atom`. -/
@[expose] def isInsideDataRelocFor {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (off : Nat) : Bool :=
  (arch.dataRelocs atom).any fun r =>
    decide (arch.relOffset r < off ∧ off < arch.relOffset r + dataRelocWidthFor arch (arch.relKind r))

/-- Structural byte/relocation realization loop for `arch.ObjDataAtom`. -/
@[expose] def dataAtomRealizesBytesFor {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → List (BitVec 8) → List (BitVec 8) → Bool
  | 0, off, _, _ => decide (off ≥ arch.dataSize atom)
  | fuel + 1, off, atomRest, sliceRest =>
    if off ≥ arch.dataSize atom then
      true
    else
      match relocSiteAtFor arch (arch.dataRelocs atom) off with
      | some r =>
        let t := pl.resolveTarget (arch.relTarget r) (arch.relAddend r)
        let pc := base + BitVec.ofNat 64 off
        match arch.dataRelocClass (arch.relKind r) with
        | .abs64 =>
          decide (off + 8 ≤ arch.dataSize atom) &&
          sliceRest.take 8 == AsmCore.leBytes64 t &&
          dataAtomRealizesBytesFor arch atom pl base fuel (off + 8) (atomRest.drop 8) (sliceRest.drop 8)
        | .abs32 =>
          decide (off + 4 ≤ arch.dataSize atom) &&
          sliceRest.take 4 == AsmCore.leBytes32 (t.setWidth 32) &&
          dataAtomRealizesBytesFor arch atom pl base fuel (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
        | .prel32 =>
          decide (off + 4 ≤ arch.dataSize atom) &&
          prel32InRangeBV pc t &&
          sliceRest.take 4 == AsmCore.leBytes32 ((t - pc).setWidth 32) &&
          dataAtomRealizesBytesFor arch atom pl base fuel (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
        | .none => false
      | none =>
        sliceRest.headD 0#8 == atomRest.headD 0#8 &&
        dataAtomRealizesBytesFor arch atom pl base fuel (off + 1) atomRest.tail sliceRest.tail

/-- Computable check that `slice` realizes `atom` at `pl.atomAddr (arch.dataId atom)` under `pl`. -/
@[expose] def dataAtomRealizesSliceFor {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  let base := pl.atomAddr (arch.dataId atom)
  let align := Nat.max (arch.dataAlign atom) 1
  slice.length == arch.dataSize atom &&
  base.toNat % align == 0 &&
  decide (base.toNat + arch.dataSize atom ≤ 2 ^ 48) &&
  dataAtomRealizesBytesFor arch atom pl base (arch.dataSize atom) 0 (arch.dataBytes atom) slice

/-- Combined `PT_LOAD` read-only (`PF_R`, non-`PF_W`) slice + `dataAtomRealizesSliceFor` witness
    checker parameterized by `arch : RelocArch RK`. -/
@[expose] def checkPhdrSliceRODataAtomFor {RK : Type} (arch : RelocArch RK)
    (hdrBytes : List (BitVec 8)) (fileOff : Nat) (atom : arch.ObjDataAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  let ePhnum := AsmCore.Process.listReadU16LE hdrBytes 56
  (arch.dataKind atom).isReadOnly &&
  phdrMapsFileSliceFor arch.eMachine hdrBytes ePhnum fileOff (pl.atomAddr (arch.dataId atom))
    (arch.dataSize atom) 4 2 &&
  dataAtomRealizesSliceFor arch atom pl slice

/-- `O(ePhnum)` `.bss` zero-tail `PT_LOAD` witness checker parameterized by `arch : RelocArch RK`
    (requires no byte slice). -/
@[expose] def checkPhdrBssDataAtomFor {RK : Type} (arch : RelocArch RK)
    (hdrBytes : List (BitVec 8)) (atom : arch.ObjDataAtom) (pl : LinkPlacement) : Bool :=
  let ePhnum := AsmCore.Process.listReadU16LE hdrBytes 56
  let base := pl.atomAddr (arch.dataId atom)
  let align := Nat.max (arch.dataAlign atom) 1
  arch.dataKind atom == .bss &&
  base.toNat % align == 0 &&
  decide (base.toNat + arch.dataSize atom ≤ 2 ^ 48) &&
  elf64HeaderOkFor arch.eMachine hdrBytes ePhnum &&
  anyProgramHeader (phdrEntryMapsBssRange base (arch.dataSize atom)) ePhnum (hdrBytes.drop 64)

end AtomSep.ObjLink

end
