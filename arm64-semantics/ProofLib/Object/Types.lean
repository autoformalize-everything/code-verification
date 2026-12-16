/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.Reloc
public import ProofLib.Object.RelocCore

/-!
# Fine-Grained AArch64 Object-Atom IR & Computable ELF64 Slice Checkers (`ProofLib.Object.Types`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.Object`, computable definitions).
- **Purpose & Key Exports**: Instantiates the ISA-agnostic object-atom IR (`ProofLib.Object.RelocCore`)
  for AArch64 (`Arm64RelocKind`, `arm64RelocArch`, `RelocSite`, `CodeAtom`, `ObjDataAtom`, `ObjUnit`),
  re-exports `LinkPlacement` and generic data-relocation checkers, and defines AArch64-specific
  instruction relocation/relaxation, veneer, and `PT_LOAD` slice checkers (`phdrMapsFileSlice`,
  `codeAtomRealizesSlice`, `codeAtomRangeRealizesSlice`, `dataAtomRealizesSlice`,
  `checkPhdrSliceCodeAtom`, `checkPhdrSliceRODataAtom`, `checkPhdrBssDataAtom`,
  `veneerRealizesSlice`).
-/

public section

set_option autoImplicit false

namespace AtomSep.ObjLink

/-! ## AArch64 Object-Atom IR Types -/

/-- AArch64 ELF relocation kind alias. -/
abbrev Arm64RelocKind := Arm64.Obj.RelocKind

/-- Single ELF64 `Rela` relocation site inside an AArch64 code or data atom. -/
structure RelocSite where
  offset : Nat
  kind : Arm64.Obj.RelocKind
  target : TargetRef
  addend : Int := 0
  deriving Repr

instance : Inhabited RelocSite where
  default := ⟨0, default, default, 0⟩

instance : BEq RelocSite where
  beq a b := a.offset == b.offset && a.kind == b.kind && a.target == b.target && a.addend == b.addend

instance : DecidableEq RelocSite := fun a b =>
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

instance : LawfulBEq RelocSite where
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

/-- Executable AArch64 section atom (`.text.*`). -/
structure CodeAtom where
  id : AtomId
  debugName : String := ""
  align : Nat := 4
  bytes : List (BitVec 8)
  relocs : List RelocSite := []
  deriving Repr

instance : Inhabited CodeAtom where
  default := ⟨default, "", 4, [], []⟩

instance : BEq CodeAtom where
  beq a b :=
    a.id == b.id && a.debugName == b.debugName && a.align == b.align &&
    a.bytes == b.bytes && a.relocs == b.relocs

instance : DecidableEq CodeAtom := fun a b =>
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

instance : LawfulBEq CodeAtom where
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

/-- Non-executable allocatable AArch64 section atom (`.rodata.*`, `.data.rel.ro.*`, `.data.*`, `.bss.*`). -/
structure ObjDataAtom where
  id : AtomId
  debugName : String := ""
  kind : DataKind
  align : Nat := 1
  size : Nat
  bytes : List (BitVec 8) := []
  relocs : List RelocSite := []
  deriving Repr

instance : Inhabited ObjDataAtom where
  default := ⟨default, "", default, 1, 0, [], []⟩

instance : BEq ObjDataAtom where
  beq a b :=
    a.id == b.id && a.debugName == b.debugName && a.kind == b.kind &&
    a.align == b.align && a.size == b.size && a.bytes == b.bytes && a.relocs == b.relocs

instance : DecidableEq ObjDataAtom := fun a b =>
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

instance : LawfulBEq ObjDataAtom where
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

/-- Bundle of extracted AArch64 code atoms, data atoms, and symbol exports. -/
structure ObjUnit where
  name : String
  code : List CodeAtom := []
  data : List ObjDataAtom := []
  exports : List ExportDef := []
  deriving Repr

instance : Inhabited ObjUnit where
  default := ⟨"", [], [], []⟩

instance : BEq ObjUnit where
  beq a b :=
    a.name == b.name && a.code == b.code && a.data == b.data && a.exports == b.exports

instance : DecidableEq ObjUnit := fun a b =>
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

instance : LawfulBEq ObjUnit where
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

/-! ## AArch64 Instruction Templates, Range Predicates, and Relocation Patchers -/

/-- AArch64 `NOP` encoding (`0xd503201f`). -/
@[expose] def nopWord : BitVec 32 := 0xd503201f#32

/-- First instruction of an `ld.lld` `__AArch64AbsLongThunk_<sym>` veneer: `ldr x16, #8`. -/
@[expose] def absLongThunkLdrX16 : BitVec 32 := 0x58000050#32

/-- Second instruction of an `ld.lld` `__AArch64AbsLongThunk_<sym>` veneer: `br x16`. -/
@[expose] def absLongThunkBrX16 : BitVec 32 := 0xd61f0200#32

/-- 16-byte `ld.lld` `__AArch64AbsLongThunk` byte sequence targeting `targetAddr`. -/
@[expose] def absLongThunkBytes (targetAddr : BitVec 64) : List (BitVec 8) :=
  Arm64.leBytes32 absLongThunkLdrX16 ++
  Arm64.leBytes32 absLongThunkBrX16 ++
  Arm64.leBytes64 targetAddr

/-- Whether `w` has the AArch64 `ADRP` opcode mask. -/
@[expose] def isAdrpWord (w : BitVec 32) : Bool :=
  (w &&& 0x9f000000#32) == 0x90000000#32

/-- Whether `w` has the AArch64 `ADR` opcode mask. -/
@[expose] def isAdrWord (w : BitVec 32) : Bool :=
  (w &&& 0x9f000000#32) == 0x10000000#32

/-- Whether `w` is an unshifted 64-bit `ADD Xd, Xn, #imm12` (`sh = 0`). -/
@[expose] def isAddImm64Word (w : BitVec 32) : Bool :=
  (w &&& 0xffc00000#32) == 0x91000000#32

/-- `ADR Xd, #0` instruction template for destination register `rd`. -/
@[expose] def adrTemplate (rd : BitVec 32) : BitVec 32 :=
  0x10000000#32 ||| (rd &&& 0x1f#32)

/-- Computable 26-bit branch range check matching `Arm64.Obj.BranchInRange`. -/
@[expose] def branchInRangeBV (place target : BitVec 64) : Bool :=
  let d := target - place
  d.toNat % 4 == 0 && inSigned d (-(2 ^ 27 : Int)) (2 ^ 27 : Int)

/-- Computable `ADRP` page-offset range check (`±4 GiB`) matching `Arm64.Obj.AdrpInRange`. -/
@[expose] def adrpInRangeBV (place target : BitVec 64) : Bool :=
  inSigned (Arm64.Obj.pageOf target - Arm64.Obj.pageOf place) (-(2 ^ 32 : Int)) (2 ^ 32 : Int)

/-- Computable `ADR` byte-offset range check (`±1 MiB`) matching `Arm64.Obj.AdrInRange`. -/
@[expose] def adrInRangeBV (place target : BitVec 64) : Bool :=
  inSigned (target - place) (-(2 ^ 20 : Int)) (2 ^ 20 : Int)

/-- Computable 19-bit PC-relative range check (`±1 MiB`, 4-byte aligned) matching `Arm64.Obj.Imm19InRange`. -/
@[expose] def imm19InRangeBV (place target : BitVec 64) : Bool :=
  let d := target - place
  d.toNat % 4 == 0 && inSigned d (-(2 ^ 20 : Int)) (2 ^ 20 : Int)

/-- Computable 14-bit test-and-branch range check (`±32 KiB`, 4-byte aligned) matching `Arm64.Obj.TstBr14InRange`. -/
@[expose] def tstbr14InRangeBV (place target : BitVec 64) : Bool :=
  let d := target - place
  d.toNat % 4 == 0 && inSigned d (-(2 ^ 15 : Int)) (2 ^ 15 : Int)

/-- Computable `:lo12:` alignment check matching `Arm64.Obj.Lo12Aligned`. -/
@[expose] def lo12AlignedBV (scale : Nat) (target : BitVec 64) : Bool :=
  (target &&& Arm64.Obj.lo12AlignMask scale) == 0#64

/-- Computable 32-bit unsigned TP-offset range check (`[0, 2^32)`) matching `Arm64.Obj.TlsIeInRange`. -/
@[expose] def tlsIeInRangeBV (target : BitVec 64) : Bool :=
  Arm64.Obj.tlsIeInRange target.toNat

/-- TLSDESC -> LE `MOVZ X0, #:tprel_g1:target, LSL #16` relaxation word. -/
@[expose] def tlsdescAdrPage21Word (target : BitVec 64) : BitVec 32 :=
  0xd2a00000#32 ||| (((target >>> 16).setWidth 32 &&& 0xffff#32) <<< 5)

/-- TLSDESC -> LE `MOVK X0, #:tprel_g0_nc:target` relaxation word. -/
@[expose] def tlsdescLd64Lo12Word (target : BitVec 64) : BitVec 32 :=
  0xf2800000#32 ||| ((target.setWidth 32 &&& 0xffff#32) <<< 5)

/-- Local-exec `ADD` `:tprel_hi12:` word patcher. -/
@[expose] def tprelHi12Word (w : BitVec 32) (target : BitVec 64) : BitVec 32 :=
  (w &&& 0xffc003ff#32) ||| (((target >>> 12).setWidth 32 &&& 0xfff#32) <<< 10)

/-- Signed `MOVZ`/`MOVN` `:tprel_g1:` / `:tprel_g0:` word patcher. -/
@[expose] def movwSignedWord (shift : Nat) (w : BitVec 32) (target : BitVec 64) : BitVec 32 :=
  if decide (0 ≤ target.toInt) then
    let imm16 := ((target >>> shift).setWidth 32) &&& 0xffff#32
    (w &&& 0x7fe0001f#32) ||| 0xd2800000#32 ||| (imm16 <<< 5)
  else
    let inv := ~~~target
    let imm16 := ((inv >>> shift).setWidth 32) &&& 0xffff#32
    (w &&& 0x3fe0001f#32) ||| 0x92800000#32 ||| (imm16 <<< 5)

/-- Unsigned/non-checking `MOVK` `:tprel_g1_nc:` / `:tprel_g0_nc:` word patcher. -/
@[expose] def movwNcWord (shift : Nat) (w : BitVec 32) (target : BitVec 64) : BitVec 32 :=
  (w &&& 0xffe0001f#32) ||| ((((target >>> shift).setWidth 32) &&& 0xffff#32) <<< 5)

/-- Patch 32-bit instruction template `w` at `place` for relocation `kind` targeting `target`. -/
@[expose] def patchRelocWord (kind : Arm64.Obj.RelocKind) (w : BitVec 32) (place target : BitVec 64) :
    BitVec 32 :=
  match kind with
  | .call26 | .jump26 => Arm64.Obj.branchWord w place target
  | .adrpHi21 | .adrpHi21Nc | .adrGotPage | .tlsieAdrGottprelPage21 =>
    Arm64.Obj.adrpWord w place target
  | .addLo12 | .ldst8Lo12
  | .tlsleAddTprelLo12 | .tlsleAddTprelLo12Nc | .tlsleLdst8TprelLo12Nc =>
    Arm64.Obj.lo12Word 0 w target
  | .ldst16Lo12 | .tlsleLdst16TprelLo12Nc => Arm64.Obj.lo12Word 1 w target
  | .ldst32Lo12 | .tlsleLdst32TprelLo12Nc => Arm64.Obj.lo12Word 2 w target
  | .ldst64Lo12 | .ld64GotLo12Nc
  | .tlsieLd64GottprelLo12Nc | .tlsleLdst64TprelLo12Nc =>
    Arm64.Obj.lo12Word 3 w target
  | .ldst128Lo12 | .tlsleLdst128TprelLo12Nc => Arm64.Obj.lo12Word 4 w target
  | .condbr19 | .ldPrelLo19 => Arm64.Obj.imm19Word w place target
  | .tstbr14 => Arm64.Obj.tstbr14Word w place target
  | .adrPrelLo21 => Arm64.Obj.adrWord w place target
  | .prel32 => (target - place).setWidth 32
  | .tlsdescAdrPage21 => tlsdescAdrPage21Word target
  | .tlsdescLd64Lo12 => tlsdescLd64Lo12Word target
  | .tlsdescAddLo12 | .tlsdescCall => nopWord
  | .tlsleAddTprelHi12 => tprelHi12Word w target
  | .tlsleMovwTprelG1 => movwSignedWord 16 w target
  | .tlsleMovwTprelG1Nc => movwNcWord 16 w target
  | .tlsleMovwTprelG0 => movwSignedWord 0 w target
  | .tlsleMovwTprelG0Nc => movwNcWord 0 w target
  | .abs64 | .abs32 => w

/-- AArch64 `RelocArch` descriptor instantiating `ProofLib.Object.RelocCore` with concrete
    AArch64 `RelocSite`/`CodeAtom`/`ObjDataAtom`/`ObjUnit` structures. -/
abbrev arm64RelocArch : RelocArch Arm64.Obj.RelocKind where
  eMachine := 183
  codeWordWidth := 4
  dataRelocClass := fun
    | .abs64 => .abs64
    | .abs32 => .abs32
    | .prel32 => .prel32
    | _ => .none
  isCallOrJump := fun
    | .call26 | .jump26 => true
    | _ => false
  isGotOrTlsIe := Arm64.Obj.RelocKind.isGotOrTlsIe
  isRelaxPairHead := fun
    | .adrpHi21 | .adrGotPage | .tlsieAdrGottprelPage21 => true
    | _ => false
  patchCodeWord := patchRelocWord
  RelocSite := RelocSite
  CodeAtom := CodeAtom
  ObjDataAtom := ObjDataAtom
  ObjUnit := ObjUnit
  relOffset := RelocSite.offset
  relKind := RelocSite.kind
  relTarget := RelocSite.target
  relAddend := RelocSite.addend
  codeId := CodeAtom.id
  codeDebugName := CodeAtom.debugName
  codeAlign := CodeAtom.align
  codeBytes := CodeAtom.bytes
  codeRelocs := CodeAtom.relocs
  dataId := ObjDataAtom.id
  dataDebugName := ObjDataAtom.debugName
  dataKind := ObjDataAtom.kind
  dataAlign := ObjDataAtom.align
  dataSize := ObjDataAtom.size
  dataBytes := ObjDataAtom.bytes
  dataRelocs := ObjDataAtom.relocs
  unitName := ObjUnit.name
  unitCode := ObjUnit.code
  unitData := ObjUnit.data
  unitExports := ObjUnit.exports
  mkReloc := RelocSite.mk
  withCodeRelocs := fun c rs => { c with relocs := rs }
  withDataRelocs := fun d rs => { d with relocs := rs }
  withDataIdRelocs := fun d i rs => { d with id := i, relocs := rs }
  mkObjUnit := ObjUnit.mk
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

/-- Look up a `CodeAtom` in `u` by `AtomId`. -/
abbrev ObjUnit.findCode? (u : ObjUnit) (id : AtomId) : Option CodeAtom :=
  objUnitFindCode?For arm64RelocArch u id

/-- Look up an `ObjDataAtom` in `u` by `AtomId`. -/
abbrev ObjUnit.findData? (u : ObjUnit) (id : AtomId) : Option ObjDataAtom :=
  objUnitFindData?For arm64RelocArch u id

/-- Look up the first strong (`!weak`) export in `u` matching `name`. -/
abbrev ObjUnit.findStrongExport? (u : ObjUnit) (name : String) : Option ExportDef :=
  objUnitFindStrongExport?For arm64RelocArch u name

/-- Rewrite a non-weak symbol reference matching a strong export in `u` directly to `.atom`. -/
abbrev ObjUnit.bindTarget (u : ObjUnit) (t : TargetRef) : TargetRef :=
  objUnitBindTargetFor arm64RelocArch u t

/-- Rewrite all strong intra-unit symbol references in `c` to direct `.atom` targets. -/
abbrev ObjUnit.bindCodeAtom (u : ObjUnit) (c : CodeAtom) : CodeAtom :=
  objUnitBindCodeAtomFor arm64RelocArch u c

/-- Rewrite all strong intra-unit symbol references in `d` to direct `.atom` targets. -/
abbrev ObjUnit.bindDataAtom (u : ObjUnit) (d : ObjDataAtom) : ObjDataAtom :=
  objUnitBindDataAtomFor arm64RelocArch u d

/-- Rewrite all strong intra-unit symbol references across `u.code` and `u.data`. -/
abbrev ObjUnit.bindStrongExports (u : ObjUnit) : ObjUnit :=
  objUnitBindStrongExportsFor arm64RelocArch u

/-- Transitive atom reachability step from a worklist of `AtomId`s. -/
abbrev ObjUnit.coneLoop (u : ObjUnit) : Nat → List AtomId → List AtomId → List AtomId :=
  objUnitConeLoopFor arm64RelocArch u

/-- Compute the transitive reachable atom cone of `u` starting from `rootExports`. -/
abbrev ObjUnit.cone (u : ObjUnit) (rootExports : List String) : ObjUnit :=
  objUnitConeFor arm64RelocArch u rootExports

/-- Whether no relocation in `rs` targets any symbol name in `dead`. -/
abbrev noDeadSymRelocs (dead : List String) (rs : List RelocSite) : Bool :=
  noDeadSymRelocsFor arm64RelocArch dead rs

/-- Whether every relocation in `rels` targets a named symbol (`.sym _ _`). -/
abbrev allSymCallRelocs (rels : List RelocSite) : Bool :=
  allSymCallRelocsFor arm64RelocArch rels

/-- Look up the first relocation in `relocs` at byte offset `off`. -/
@[expose] def relocSiteAt (relocs : List RelocSite) (off : Nat) : Option RelocSite :=
  relocs.find? (fun r => r.offset == off)

/-- Bridge from direct AArch64 `relocSiteAt` to `relocSiteAtFor arm64RelocArch`. -/
theorem relocSiteAt_eq_for (relocs : List RelocSite) (off : Nat) :
    relocSiteAt relocs off = relocSiteAtFor arm64RelocArch relocs off := rfl

/-- Extract the `(endOff - startOff)`-byte template payload of `atom` for `[startOff, endOff)`. -/
abbrev CodeAtom.rangeBytes (atom : CodeAtom) (startOff endOff : Nat) : List (BitVec 8) :=
  codeRangeBytesFor arm64RelocArch atom startOff endOff

/-- Fetch the 32-bit template word at parent byte offset `off ∈ [startOff, endOff)` from `atom`. -/
abbrev CodeAtom.wordAtRange (atom : CodeAtom) (startOff endOff off : Nat) : BitVec 32 :=
  codeWordAtRangeFor arm64RelocArch atom startOff endOff off

/-! ## ELF64 `PT_LOAD` Header & Slice Realization Checkers -/

/-- Validate the 64-byte static AArch64 ELF64 `ET_EXEC` header and program-header table length. -/
@[expose] def elf64HeaderOk (hdrBytes : List (BitVec 8)) (ePhnum : Nat) : Bool :=
  elf64HeaderOkFor 183 hdrBytes ePhnum

/-- Computable ELF64 `PT_LOAD` file-slice mapping check (`O(ePhnum)`). -/
@[expose] def phdrMapsFileSlice (hdrBytes : List (BitVec 8)) (ePhnum fileOff : Nat) (vaddr : BitVec 64)
    (len wantFlags forbidFlags : Nat) : Bool :=
  elf64HeaderOk hdrBytes ePhnum &&
  anyProgramHeader (phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags)
    ePhnum (hdrBytes.drop 64)

/-- Detect an adjacent `(ADRP Xd, sym+A; ADD Xd, Xd, :lo12:(sym+A))` pair at `off` eligible for
    `ld.lld` relaxation to `(NOP; ADR Xd, sym+A)`. -/
@[expose] def relaxableAdrpAddAt (atom : CodeAtom) (off : Nat) : Option (BitVec 32 × RelocSite) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r1 =>
    if r1.kind != .adrpHi21 then none
    else
      match relocSiteAt atom.relocs (off + 4) with
      | none => none
      | some r2 =>
        let w0 := Arm64.word32OfBytesLE atom.bytes off
        let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
        let rd := w0 &&& 0x1f#32
        if r2.kind == .addLo12 &&
           r1.target == r2.target &&
           r1.addend == r2.addend &&
           isAdrpWord w0 &&
           isAdrpWord (0x90000000#32 ||| rd) &&
           isAddImm64Word w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Detect an adjacent `(ADRP Xd, :got:sym; LDR Xd, [Xd, :got_lo12:sym])` pair at `off` eligible
    for `ld.lld` GOT relaxation to `(ADRP Xd, sym; ADD Xd, Xd, :lo12:sym)` or `(NOP; ADR Xd, sym)`. -/
@[expose] def relaxableGotPairAt (atom : CodeAtom) (off : Nat) : Option (BitVec 32 × RelocSite) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r1 =>
    if r1.kind != .adrGotPage || r1.addend != 0 then none
    else
      match relocSiteAt atom.relocs (off + 4) with
      | none => none
      | some r2 =>
        let w0 := Arm64.word32OfBytesLE atom.bytes off
        let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
        let rd := w0 &&& 0x1f#32
        if r2.kind == .ld64GotLo12Nc &&
           r1.target == r2.target &&
           r2.addend == 0 &&
           isAdrpWord w0 &&
           Arm64.Obj.isLdr64UnsignedWord w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Any relocation site returned by `relaxableAdrpAddAt atom off` belongs to `atom.relocs`. -/
theorem relaxableAdrpAddAt_mem {atom : CodeAtom} {off : Nat} {rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableAdrpAddAt atom off = some (rd, r1)) : r1 ∈ atom.relocs := by
  unfold relaxableAdrpAddAt at h
  cases hrel : relocSiteAt atom.relocs off with
  | none => simp [hrel] at h
  | some r =>
    simp only [hrel] at h
    by_cases hk : r.kind != .adrpHi21
    · simp [hk] at h
    · simp only [hk] at h
      cases hrel2 : relocSiteAt atom.relocs (off + 4) with
      | none => simp [hrel2] at h
      | some r2 =>
        simp only [hrel2] at h
        split at h <;> simp at h
        exact h.2.2 ▸ List.mem_of_find?_eq_some hrel

/-- Any relocation site returned by `relaxableGotPairAt atom off` belongs to `atom.relocs`. -/
theorem relaxableGotPairAt_mem {atom : CodeAtom} {off : Nat} {rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableGotPairAt atom off = some (rd, r1)) : r1 ∈ atom.relocs := by
  unfold relaxableGotPairAt at h
  cases hrel : relocSiteAt atom.relocs off with
  | none => simp [hrel] at h
  | some r =>
    simp only [hrel] at h
    by_cases hk : (r.kind != .adrGotPage || r.addend != 0)
    · simp [hk] at h
    · simp only [hk] at h
      cases hrel2 : relocSiteAt atom.relocs (off + 4) with
      | none => simp [hrel2] at h
      | some r2 =>
        simp only [hrel2] at h
        split at h <;> simp at h
        exact h.2.2 ▸ List.mem_of_find?_eq_some hrel

/-- Detect an adjacent `(ADRP Xd, :gottprel:sym; LDR Xd, [Xd, :gottprel_lo12:sym])` pair at `off`
    eligible for `ld.lld` Initial-Exec -> Local-Exec TLS relaxation to
    `(MOVZ Xd, #:tprel_g1:sym, LSL #16; MOVK Xd, #:tprel_g0_nc:sym)`. -/
@[expose] def relaxableTlsIePairAt (atom : CodeAtom) (off : Nat) : Option (BitVec 32 × RelocSite) :=
  match relocSiteAt atom.relocs off with
  | none => none
  | some r1 =>
    if r1.kind != .tlsieAdrGottprelPage21 || r1.addend != 0 then none
    else
      match relocSiteAt atom.relocs (off + 4) with
      | none => none
      | some r2 =>
        let w0 := Arm64.word32OfBytesLE atom.bytes off
        let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
        let rd := w0 &&& 0x1f#32
        if r2.kind == .tlsieLd64GottprelLo12Nc &&
           r1.target == r2.target &&
           r2.addend == 0 &&
           isAdrpWord w0 &&
           Arm64.Obj.isLdr64UnsignedWord w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Check whether `wElf` realizes single-instruction relocation `r` on template word `w0` at `(pc, off)`. -/
@[expose] def singleRelocRealizesWord (atomId : AtomId) (pl : LinkPlacement) (pc : BitVec 64)
    (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite) : Bool :=
  let t := pl.resolveTarget r.target r.addend
  match r.kind with
  | .call26 | .jump26 =>
    if pl.isUndefWeakTarget r.target then
      wElf == Arm64.Obj.branchWord w0 pc (pc + 4#64) || wElf == nopWord
    else
      let dest := (pl.veneerAt atomId off).getD t
      branchInRangeBV pc dest && wElf == Arm64.Obj.branchWord w0 pc dest
  | .adrpHi21 =>
    adrpInRangeBV pc t && wElf == Arm64.Obj.adrpWord w0 pc t
  | .adrpHi21Nc =>
    wElf == Arm64.Obj.adrpWord w0 pc t
  | .addLo12 | .ldst8Lo12 =>
    wElf == Arm64.Obj.lo12Word 0 w0 t
  | .ldst16Lo12 =>
    lo12AlignedBV 1 t && wElf == Arm64.Obj.lo12Word 1 w0 t
  | .ldst32Lo12 =>
    lo12AlignedBV 2 t && wElf == Arm64.Obj.lo12Word 2 w0 t
  | .ldst64Lo12 =>
    lo12AlignedBV 3 t && wElf == Arm64.Obj.lo12Word 3 w0 t
  | .ldst128Lo12 =>
    lo12AlignedBV 4 t && wElf == Arm64.Obj.lo12Word 4 w0 t
  | .condbr19 | .ldPrelLo19 =>
    imm19InRangeBV pc t && wElf == Arm64.Obj.imm19Word w0 pc t
  | .tstbr14 =>
    tstbr14InRangeBV pc t && wElf == Arm64.Obj.tstbr14Word w0 pc t
  | .adrPrelLo21 =>
    adrInRangeBV pc t && wElf == Arm64.Obj.adrWord w0 pc t
  | .prel32 =>
    prel32InRangeBV pc t && wElf == (t - pc).setWidth 32
  | .adrGotPage =>
    let g := pl.gotSlot r.target
    adrpInRangeBV pc g && wElf == Arm64.Obj.adrpWord w0 pc g
  | .ld64GotLo12Nc =>
    let g := pl.gotSlot r.target
    lo12AlignedBV 3 g && wElf == Arm64.Obj.lo12Word 3 w0 g
  | .tlsieAdrGottprelPage21 =>
    let g := pl.gotSlot r.target
    (g != 0#64 && adrpInRangeBV pc g && wElf == Arm64.Obj.adrpWord w0 pc g) ||
      (tlsIeInRangeBV t && wElf == Arm64.Obj.tlsieMovzWord w0 t)
  | .tlsieLd64GottprelLo12Nc =>
    let g := pl.gotSlot r.target
    (g != 0#64 && lo12AlignedBV 3 g && wElf == Arm64.Obj.lo12Word 3 w0 g) ||
      (tlsIeInRangeBV t && wElf == Arm64.Obj.tlsieMovkWord w0 t)
  | .abs64 | .abs32 =>
    false
  | other =>
    wElf == patchRelocWord other w0 pc t

/-- Structural instruction-word realization loop stepping by `8` bytes on relaxable two-instruction
    pairs and by `4` bytes otherwise, reading cursor tails `atomRest` and `sliceRest` in `O(1)`. -/
@[expose] def codeAtomRealizesWords (atom : CodeAtom) (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → List (BitVec 8) → List (BitVec 8) → Bool
  | 0, _, _, _ => true
  | 1, off, atomRest, sliceRest =>
    let pc := base + BitVec.ofNat 64 off
    let w0 := Arm64.word32OfBytesLE atomRest 0
    let wElf0 := Arm64.word32OfBytesLE sliceRest 0
    match relocSiteAt atom.relocs off with
    | none => wElf0 == w0
    | some r => singleRelocRealizesWord atom.id pl pc off w0 wElf0 r
  | k' + 2, off, atomRest, sliceRest =>
    let pc := base + BitVec.ofNat 64 off
    let w0 := Arm64.word32OfBytesLE atomRest 0
    let wElf0 := Arm64.word32OfBytesLE sliceRest 0
    match relaxableAdrpAddAt atom off with
    | some (rd, r1) =>
      let w1 := Arm64.word32OfBytesLE atomRest 4
      let wElf1 := Arm64.word32OfBytesLE sliceRest 4
      let t := pl.resolveTarget r1.target r1.addend
      let unrelaxed :=
        adrpInRangeBV pc t &&
        wElf0 == Arm64.Obj.adrpWord w0 pc t &&
        wElf1 == Arm64.Obj.lo12Word 0 w1 t
      let relaxed :=
        adrInRangeBV (pc + 4#64) t &&
        wElf0 == nopWord &&
        wElf1 == Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) t
      (unrelaxed || relaxed) &&
        codeAtomRealizesWords atom pl base k' (off + 8) (atomRest.drop 8) (sliceRest.drop 8)
    | none =>
      match relaxableGotPairAt atom off with
      | some (rd, r1) =>
        let w1 := Arm64.word32OfBytesLE atomRest 4
        let wElf1 := Arm64.word32OfBytesLE sliceRest 4
        let s := pl.targetBase r1.target
        let g := pl.gotSlot r1.target
        let unrelaxedGot :=
          adrpInRangeBV pc g &&
          lo12AlignedBV 3 g &&
          wElf0 == Arm64.Obj.adrpWord w0 pc g &&
          wElf1 == Arm64.Obj.lo12Word 3 w1 g
        let gotToAdrpAdd :=
          adrpInRangeBV pc s &&
          wElf0 == Arm64.Obj.adrpWord w0 pc s &&
          wElf1 == Arm64.Obj.lo12Word 0 (Arm64.Obj.ldrToAddWord w1) s
        let gotToNopAdr :=
          adrInRangeBV (pc + 4#64) s &&
          wElf0 == nopWord &&
          wElf1 == Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) s
        (unrelaxedGot || gotToAdrpAdd || gotToNopAdr) &&
          codeAtomRealizesWords atom pl base k' (off + 8) (atomRest.drop 8) (sliceRest.drop 8)
      | none =>
        match relaxableTlsIePairAt atom off with
        | some (_rd, r1) =>
          let w1 := Arm64.word32OfBytesLE atomRest 4
          let wElf1 := Arm64.word32OfBytesLE sliceRest 4
          let s := pl.targetBase r1.target
          let g := pl.gotSlot r1.target
          let unrelaxedTlsIe :=
            g != 0#64 &&
            adrpInRangeBV pc g &&
            lo12AlignedBV 3 g &&
            wElf0 == Arm64.Obj.adrpWord w0 pc g &&
            wElf1 == Arm64.Obj.lo12Word 3 w1 g
          let relaxedTlsIe :=
            tlsIeInRangeBV s &&
            wElf0 == Arm64.Obj.tlsieMovzWord w0 s &&
            wElf1 == Arm64.Obj.tlsieMovkWord w1 s
          (unrelaxedTlsIe || relaxedTlsIe) &&
            codeAtomRealizesWords atom pl base k' (off + 8) (atomRest.drop 8) (sliceRest.drop 8)
        | none =>
          let wordOk :=
            match relocSiteAt atom.relocs off with
            | none => wElf0 == w0
            | some r => singleRelocRealizesWord atom.id pl pc off w0 wElf0 r
          wordOk &&
            codeAtomRealizesWords atom pl base (k' + 1) (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
termination_by structural n => n

/-- Computable check that `slice` realizes `atom` at `pl.atomAddr atom.id` under `pl`. -/
@[expose] def codeAtomRealizesSlice (atom : CodeAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) : Bool :=
  let base := pl.atomAddr atom.id
  let align := Nat.max atom.align 4
  atom.bytes.length % 4 == 0 &&
  slice.length == atom.bytes.length &&
  base.toNat % align == 0 &&
  decide (base.toNat + atom.bytes.length ≤ 2 ^ 48) &&
  atom.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ atom.bytes.length)) &&
  codeAtomRealizesWords atom pl base (atom.bytes.length / 4) 0 atom.bytes slice

/-- Detect an adjacent `(ADRP Xd, sym+A; ADD Xd, Xd, :lo12:(sym+A))` pair at `off` from its
    relocations and 32-bit template words `(w0, w1)`. -/
@[expose] def relaxableAdrpAddWords (relocs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  match relocSiteAt relocs off with
  | none => none
  | some r1 =>
    if r1.kind != .adrpHi21 then none
    else
      match relocSiteAt relocs (off + 4) with
      | none => none
      | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .addLo12 &&
           r1.target == r2.target &&
           r1.addend == r2.addend &&
           isAdrpWord w0 &&
           isAdrpWord (0x90000000#32 ||| rd) &&
           isAddImm64Word w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Detect an adjacent `(ADRP Xd, :got:sym; LDR Xd, [Xd, :got_lo12:sym])` pair at `off` from its
    relocations and 32-bit template words `(w0, w1)`. -/
@[expose] def relaxableGotPairWords (relocs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  match relocSiteAt relocs off with
  | none => none
  | some r1 =>
    if r1.kind != .adrGotPage || r1.addend != 0 then none
    else
      match relocSiteAt relocs (off + 4) with
      | none => none
      | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .ld64GotLo12Nc &&
           r1.target == r2.target &&
           r2.addend == 0 &&
           isAdrpWord w0 &&
           Arm64.Obj.isLdr64UnsignedWord w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Detect an adjacent `(ADRP Xd, :gottprel:sym; LDR Xd, [Xd, :gottprel_lo12:sym])` pair at `off`
    from its relocations and 32-bit template words `(w0, w1)`. -/
@[expose] def relaxableTlsIePairWords (relocs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  match relocSiteAt relocs off with
  | none => none
  | some r1 =>
    if r1.kind != .tlsieAdrGottprelPage21 || r1.addend != 0 then none
    else
      match relocSiteAt relocs (off + 4) with
      | none => none
      | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .tlsieLd64GottprelLo12Nc &&
           r1.target == r2.target &&
           r2.addend == 0 &&
           isAdrpWord w0 &&
           Arm64.Obj.isLdr64UnsignedWord w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else
          none

/-- Range-local `ADRP + ADD` pair detector at `off` within `[startOff, endOff)` (`off + 8 ≤ endOff`). -/
@[expose] def relaxableAdrpAddAtRange (atom : CodeAtom) (startOff endOff off : Nat) :
    Option (BitVec 32 × RelocSite) :=
  if decide (startOff ≤ off ∧ off + 8 ≤ endOff) then
    relaxableAdrpAddWords atom.relocs off
      (atom.wordAtRange startOff endOff off)
      (atom.wordAtRange startOff endOff (off + 4))
  else
    none

/-- Range-local `ADRP :got: + LDR :got_lo12:` pair detector at `off` within `[startOff, endOff)`. -/
@[expose] def relaxableGotPairAtRange (atom : CodeAtom) (startOff endOff off : Nat) :
    Option (BitVec 32 × RelocSite) :=
  if decide (startOff ≤ off ∧ off + 8 ≤ endOff) then
    relaxableGotPairWords atom.relocs off
      (atom.wordAtRange startOff endOff off)
      (atom.wordAtRange startOff endOff (off + 4))
  else
    none

/-- Range-local `ADRP :gottprel: + LDR :gottprel_lo12:` pair detector at `off` within `[startOff, endOff)`. -/
@[expose] def relaxableTlsIePairAtRange (atom : CodeAtom) (startOff endOff off : Nat) :
    Option (BitVec 32 × RelocSite) :=
  if decide (startOff ≤ off ∧ off + 8 ≤ endOff) then
    relaxableTlsIePairWords atom.relocs off
      (atom.wordAtRange startOff endOff off)
      (atom.wordAtRange startOff endOff (off + 4))
  else
    none

/-- True when `off` (`startOff + 4 ≤ off`) is the second word of a relaxable pair inside `[startOff, endOff)`. -/
@[expose] def isRelaxableSecondWordRange (atom : CodeAtom) (startOff endOff off : Nat) : Bool :=
  decide (startOff + 4 ≤ off) &&
    ((relaxableAdrpAddAtRange atom startOff endOff (off - 4)).isSome ||
      (relaxableGotPairAtRange atom startOff endOff (off - 4)).isSome ||
      (relaxableTlsIePairAtRange atom startOff endOff (off - 4)).isSome)

/-- True when `off` inside `[startOff, endOff)` is neither the first nor the second word of a
    relaxable 2-word pair inside `[startOff, endOff)`. -/
@[expose] def isStandaloneRelocOffsetRange (atom : CodeAtom) (startOff endOff off : Nat) : Bool :=
  (relaxableAdrpAddAtRange atom startOff endOff off).isNone &&
  (relaxableGotPairAtRange atom startOff endOff off).isNone &&
  (relaxableTlsIePairAtRange atom startOff endOff off).isNone &&
  !isRelaxableSecondWordRange atom startOff endOff off

/-- Structural instruction-word realization loop over `n` remaining 32-bit words starting at
    parent byte offset `off` with remaining template bytes `atomRest` and ELF bytes `sliceRest`. -/
@[expose] def codeRangeRealizesWords (atomId : AtomId) (relocs : List RelocSite)
    (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → List (BitVec 8) → List (BitVec 8) → Bool
  | 0, _, _, _ => true
  | 1, off, atomRest, sliceRest =>
    let pc := base + BitVec.ofNat 64 off
    let w0 := Arm64.word32OfBytesLE atomRest 0
    let wElf0 := Arm64.word32OfBytesLE sliceRest 0
    match relocSiteAt relocs off with
    | none => wElf0 == w0
    | some r => singleRelocRealizesWord atomId pl pc off w0 wElf0 r
  | k' + 2, off, atomRest, sliceRest =>
    let pc := base + BitVec.ofNat 64 off
    let w0 := Arm64.word32OfBytesLE atomRest 0
    let w1 := Arm64.word32OfBytesLE atomRest 4
    let wElf0 := Arm64.word32OfBytesLE sliceRest 0
    let wElf1 := Arm64.word32OfBytesLE sliceRest 4
    match relaxableAdrpAddWords relocs off w0 w1 with
    | some (rd, r1) =>
      let t := pl.resolveTarget r1.target r1.addend
      let unrelaxed :=
        adrpInRangeBV pc t &&
        wElf0 == Arm64.Obj.adrpWord w0 pc t &&
        wElf1 == Arm64.Obj.lo12Word 0 w1 t
      let relaxed :=
        adrInRangeBV (pc + 4#64) t &&
        wElf0 == nopWord &&
        wElf1 == Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) t
      (unrelaxed || relaxed) &&
        codeRangeRealizesWords atomId relocs pl base k' (off + 8)
          (atomRest.drop 8) (sliceRest.drop 8)
    | none =>
      match relaxableGotPairWords relocs off w0 w1 with
      | some (rd, r1) =>
        let s := pl.targetBase r1.target
        let g := pl.gotSlot r1.target
        let unrelaxedGot :=
          adrpInRangeBV pc g &&
          lo12AlignedBV 3 g &&
          wElf0 == Arm64.Obj.adrpWord w0 pc g &&
          wElf1 == Arm64.Obj.lo12Word 3 w1 g
        let gotToAdrpAdd :=
          adrpInRangeBV pc s &&
          wElf0 == Arm64.Obj.adrpWord w0 pc s &&
          wElf1 == Arm64.Obj.lo12Word 0 (Arm64.Obj.ldrToAddWord w1) s
        let gotToNopAdr :=
          adrInRangeBV (pc + 4#64) s &&
          wElf0 == nopWord &&
          wElf1 == Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) s
        (unrelaxedGot || gotToAdrpAdd || gotToNopAdr) &&
          codeRangeRealizesWords atomId relocs pl base k' (off + 8)
            (atomRest.drop 8) (sliceRest.drop 8)
      | none =>
        match relaxableTlsIePairWords relocs off w0 w1 with
        | some (_rd, r1) =>
          let s := pl.targetBase r1.target
          let g := pl.gotSlot r1.target
          let unrelaxedTlsIe :=
            g != 0#64 &&
            adrpInRangeBV pc g &&
            lo12AlignedBV 3 g &&
            wElf0 == Arm64.Obj.adrpWord w0 pc g &&
            wElf1 == Arm64.Obj.lo12Word 3 w1 g
          let relaxedTlsIe :=
            tlsIeInRangeBV s &&
            wElf0 == Arm64.Obj.tlsieMovzWord w0 s &&
            wElf1 == Arm64.Obj.tlsieMovkWord w1 s
          (unrelaxedTlsIe || relaxedTlsIe) &&
            codeRangeRealizesWords atomId relocs pl base k' (off + 8)
              (atomRest.drop 8) (sliceRest.drop 8)
        | none =>
          let wordOk :=
            match relocSiteAt relocs off with
            | none => wElf0 == w0
            | some r => singleRelocRealizesWord atomId pl pc off w0 wElf0 r
          wordOk &&
            codeRangeRealizesWords atomId relocs pl base (k' + 1) (off + 4)
              (atomRest.drop 4) (sliceRest.drop 4)
termination_by structural n => n

/-- Computable check that `subSlice` (of length `endOff - startOff`) realizes the subrange
    `[startOff, endOff)` of `atom` at `pl.atomAddr atom.id + startOff` under `pl`. -/
@[expose] def codeAtomRangeRealizesSlice (atom : CodeAtom) (pl : LinkPlacement)
    (startOff endOff : Nat) (subSlice : List (BitVec 8)) : Bool :=
  let base := pl.atomAddr atom.id
  let align := Nat.max atom.align 4
  let rbytes := atom.rangeBytes startOff endOff
  startOff % 4 == 0 &&
  endOff % 4 == 0 &&
  decide (startOff ≤ endOff) &&
  rbytes.length == endOff - startOff &&
  subSlice.length == endOff - startOff &&
  base.toNat % align == 0 &&
  decide (base.toNat + endOff ≤ 2 ^ 48) &&
  atom.relocs.all (fun r =>
    decide (r.offset < startOff ∨ endOff ≤ r.offset ∨
      (r.offset % 4 == 0 ∧ r.offset + 4 ≤ endOff))) &&
  codeRangeRealizesWords atom.id atom.relocs pl base
    ((endOff - startOff) / 4) startOff rbytes subSlice

/-- Structural byte/relocation realization loop for `ObjDataAtom`. -/
@[expose] def dataAtomRealizesBytes (atom : ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → List (BitVec 8) → List (BitVec 8) → Bool
  | 0, off, _, _ => decide (off ≥ atom.size)
  | fuel + 1, off, atomRest, sliceRest =>
    if off ≥ atom.size then
      true
    else
      match relocSiteAt atom.relocs off with
      | some r =>
        let t := pl.resolveTarget r.target r.addend
        let pc := base + BitVec.ofNat 64 off
        match r.kind with
        | .abs64 =>
          decide (off + 8 ≤ atom.size) &&
          sliceRest.take 8 == Arm64.leBytes64 t &&
          dataAtomRealizesBytes atom pl base fuel (off + 8) (atomRest.drop 8) (sliceRest.drop 8)
        | .abs32 =>
          decide (off + 4 ≤ atom.size) &&
          sliceRest.take 4 == Arm64.leBytes32 (t.setWidth 32) &&
          dataAtomRealizesBytes atom pl base fuel (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
        | .prel32 =>
          decide (off + 4 ≤ atom.size) &&
          prel32InRangeBV pc t &&
          sliceRest.take 4 == Arm64.leBytes32 ((t - pc).setWidth 32) &&
          dataAtomRealizesBytes atom pl base fuel (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
        | _ => false
      | none =>
        sliceRest.headD 0#8 == atomRest.headD 0#8 &&
        dataAtomRealizesBytes atom pl base fuel (off + 1) atomRest.tail sliceRest.tail

/-- Computable check that `slice` realizes `atom` at `pl.atomAddr atom.id` under `pl`. -/
@[expose] def dataAtomRealizesSlice (atom : ObjDataAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) : Bool :=
  let base := pl.atomAddr atom.id
  let align := Nat.max atom.align 1
  slice.length == atom.size &&
  base.toNat % align == 0 &&
  decide (base.toNat + atom.size ≤ 2 ^ 48) &&
  dataAtomRealizesBytes atom pl base atom.size 0 atom.bytes slice

/-- Bridge from direct AArch64 `dataAtomRealizesBytes` to `dataAtomRealizesBytesFor arm64RelocArch`. -/
theorem dataAtomRealizesBytes_eq_for (atom : ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest =
        dataAtomRealizesBytesFor arm64RelocArch atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    unfold dataAtomRealizesBytes dataAtomRealizesBytesFor
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        have hrel' : relocSiteAtFor arm64RelocArch atom.relocs off = none := hrel
        simp only [hrel']
        rw [dataAtomRealizesBytes_eq_for atom pl base fuel]
      | some r =>
        have hrel' : relocSiteAtFor arm64RelocArch atom.relocs off = some r := hrel
        simp only [hrel']
        cases r.kind <;> try rfl
        all_goals
          simp only [arm64RelocArch]
          rw [dataAtomRealizesBytes_eq_for atom pl base fuel]

/-- Bridge from direct AArch64 `dataAtomRealizesSlice` to `dataAtomRealizesSliceFor arm64RelocArch`. -/
theorem dataAtomRealizesSlice_eq_for (atom : ObjDataAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) :
    dataAtomRealizesSlice atom pl slice = dataAtomRealizesSliceFor arm64RelocArch atom pl slice := by
  unfold dataAtomRealizesSlice dataAtomRealizesSliceFor
  simp only [arm64RelocArch, dataAtomRealizesBytes_eq_for]

/-- Combined `PT_LOAD` RX slice + veneer-free `codeAtomRealizesSlice` witness checker. -/
@[expose] def checkPhdrSliceCodeAtom (hdrBytes : List (BitVec 8)) (fileOff : Nat) (atom : CodeAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  let ePhnum := Arm64.Process.listReadU16LE hdrBytes 56
  let noVeneers := !atom.relocs.any (fun r =>
    (r.kind == .call26 || r.kind == .jump26) &&
    !pl.isUndefWeakTarget r.target &&
    (pl.veneerAt atom.id r.offset).isSome)
  noVeneers &&
  phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.bytes.length 5 2 &&
  codeAtomRealizesSlice atom pl slice

/-- Combined `PT_LOAD` read-only (`PF_R`, non-`PF_W`) slice + `dataAtomRealizesSlice` witness checker. -/
abbrev checkPhdrSliceRODataAtom (hdrBytes : List (BitVec 8)) (fileOff : Nat) (atom : ObjDataAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  checkPhdrSliceRODataAtomFor arm64RelocArch hdrBytes fileOff atom pl slice

/-- `O(ePhnum)` `.bss` zero-tail `PT_LOAD` witness checker (requires no byte slice). -/
abbrev checkPhdrBssDataAtom (hdrBytes : List (BitVec 8)) (atom : ObjDataAtom)
    (pl : LinkPlacement) : Bool :=
  checkPhdrBssDataAtomFor arm64RelocArch hdrBytes atom pl

/-- Computable veneer realization checker for either a 16-byte `__AArch64AbsLongThunk`
    (`ldr x16, #8; br x16; .quad targetAddr`) or a 4-byte `B targetAddr` trampoline. -/
@[expose] def veneerRealizesSlice (veneerAddr targetAddr : BitVec 64)
    (slice : List (BitVec 8)) : Bool :=
  (veneerAddr.toNat % 8 == 0 && slice == absLongThunkBytes targetAddr) ||
  (branchInRangeBV veneerAddr targetAddr &&
    slice == Arm64.leBytes32 (Arm64.Obj.branchWord 0x14000000#32 veneerAddr targetAddr))

end AtomSep.ObjLink

end
