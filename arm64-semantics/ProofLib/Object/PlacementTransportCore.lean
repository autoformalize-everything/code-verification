/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.ElfSliceRelocCore
public import ProofLib.IPM.Core
public import ProofLib.IPM.Memory

/-!
# Architecture-Neutral Placement Pullback & Atom-Ownership Transport (`ProofLib.Object.PlacementTransportCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Purpose & Key Exports**:
  1. Pure lookup helpers (`lookupOrId`, `lookupOr`, `lookupAtomShift`) and relocation/target
     remappers (`TargetRef.isSym`, `targetAddrShift`, `remapTarget`, `remapTargetOff`,
     `remapRelocFor`, `remapReloc0For`).
  2. Unified placement pullbacks (`pullPlacement`, `pullPlacement0`, `pullPlacementOff`) with
     complete `@[simp]` projections for `atomAddr`, `symAddr`, `undefWeak`, `gotSlot`, `veneerAt`,
     `targetBase`, `resolveTarget`, and `isUndefWeakTarget`.
  3. `RelocArch`-generic computable relocation-compatibility and pair-relaxation checkers
     (`optRelocSameTargetAddendFor`, `retaggableRelocsFor`, `optPairTargetsAgreeFor`,
     `relocPairTargetsAgreeFor`, `relocCallAddendFoldsFor`, `relocMatchesTargetFor`,
     `relocsMatchTargetFor`) plus relational `RelocCompatFor` / `RelocCompatShiftFor` and
     `ListForall₂`.
  4. Generic data-atom realization congruence (`dataAtomRealizesBytesFor_eq_of_compat`,
     `dataAtomRealizesBytesFor_noRelocs_self`, `dataAtomRealizesSliceFor_imp_of_compat`) and
     `[IpmLogic Prop_]` separation-logic transport theorems for read-only data, read-write data,
     BSS, GOT slots, veneers, and abstract code-atom predicates.
-/

set_option autoImplicit false

public section

namespace AtomSep.ObjLink

open AtomSep AtomSep.IPM

/-! ## 1. Pure Lookup Helpers -/

/-- Look up `x` in an association list `pairs`, returning `x` unchanged when absent. -/
@[expose] def lookupOrId {α : Type} [BEq α] : List (α × α) → α → α
  | [], x => x
  | (a, b) :: rest, x => if x == a then b else lookupOrId rest x

/-- Look up `x` in an association list `pairs`, returning `default` when absent. -/
@[expose] def lookupOr {α β : Type} [BEq α] : List (α × β) → β → α → β
  | [], default, _ => default
  | (a, b) :: rest, default, x => if x == a then b else lookupOr rest default x

/-- Look up a per-atom 64-bit address shift, defaulting to `0#64`. -/
@[expose] def lookupAtomShift (pairs : List (AtomId × BitVec 64)) (id : AtomId) : BitVec 64 :=
  lookupOr pairs 0#64 id

@[simp] theorem lookupOrId_nil {α : Type} [BEq α] (x : α) :
    lookupOrId ([] : List (α × α)) x = x := rfl

@[simp] theorem lookupOr_nil {α β : Type} [BEq α] (d : β) (x : α) :
    lookupOr ([] : List (α × β)) d x = d := rfl

@[simp] theorem lookupAtomShift_nil (id : AtomId) :
    lookupAtomShift [] id = 0#64 := rfl

/-! ## 2. Target & Relocation Remapping -/

/-- Whether `t` is a symbol reference (`.sym _ _`). -/
@[expose] def TargetRef.isSym : TargetRef → Bool
  | .sym _ _ => true
  | .atom _ _ => false

/-- Signed address shift contributed by a `TargetRef`'s target atom (`0` for `.sym`). -/
@[expose] def targetAddrShift (addrShift : AtomId → BitVec 64) : TargetRef → Int
  | .atom id _ => (addrShift id).toInt
  | .sym _ _ => 0

/-- Remap a `TargetRef` under `(idMap, symMap)`. -/
@[expose] def remapTarget (idMap : AtomId → AtomId) (symMap : String → String := id) :
    TargetRef → TargetRef
  | .atom id secOff => .atom (idMap id) secOff
  | .sym name weak => .sym (symMap name) weak

/-- Remap a `TargetRef` under an offset-shifting atom map `idMap : AtomId → AtomId × Nat`
    and symbol map `symMap`. -/
@[expose] def remapTargetOff (idMap : AtomId → AtomId × Nat) (symMap : String → String := id) :
    TargetRef → TargetRef
  | .atom id secOff => .atom (idMap id).1 ((idMap id).2 + secOff)
  | .sym name weak => .sym (symMap name) weak

/-- Map a canonical `arch.RelocSite` to a real-binary `arch.RelocSite` under
    `(idMap, symMap, addrShift)` with signed instruction-offset shift `delta`. For `.atom id secOff`,
    adds `(addrShift id).toInt` to `arch.relAddend r` so
    `(pullPlacement pl idMap symMap addrShift).resolveTarget (arch.relTarget r) (arch.relAddend r)`
    equals `pl.resolveTarget (arch.relTarget r') (arch.relAddend r')`. -/
@[expose] def remapRelocFor {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String := id)
    (addrShift : AtomId → BitVec 64 := fun _ => 0#64) (delta : Int := 0)
    (r : arch.RelocSite) : arch.RelocSite :=
  arch.mkReloc
    ((arch.relOffset r : Int) + delta).toNat
    (arch.relKind r)
    (remapTarget idMap symMap (arch.relTarget r))
    (arch.relAddend r + targetAddrShift addrShift (arch.relTarget r))

/-- Zero-shift `arch.RelocSite` remapper reducing definitionally (`rfl`) on closed relocations. -/
@[expose] def remapReloc0For {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String := id) (r : arch.RelocSite) : arch.RelocSite :=
  arch.mkReloc
    (arch.relOffset r)
    (arch.relKind r)
    (remapTarget idMap symMap (arch.relTarget r))
    (arch.relAddend r)

@[simp] theorem targetAddrShift_zero (t : TargetRef) :
    targetAddrShift (fun _ => 0#64) t = 0 := by cases t <;> rfl

@[simp] theorem remapTarget_atom (idMap : AtomId → AtomId) (symMap : String → String) (id : AtomId) (o : Nat) :
    remapTarget idMap symMap (.atom id o) = .atom (idMap id) o := rfl

@[simp] theorem remapTarget_sym (idMap : AtomId → AtomId) (symMap : String → String) (n : String) (w : Bool) :
    remapTarget idMap symMap (.sym n w) = .sym (symMap n) w := rfl

@[simp] theorem remapTargetOff_atom (idMap : AtomId → AtomId × Nat) (symMap : String → String) (id : AtomId) (o : Nat) :
    remapTargetOff idMap symMap (.atom id o) = .atom (idMap id).1 ((idMap id).2 + o) := rfl

@[simp] theorem remapTargetOff_sym (idMap : AtomId → AtomId × Nat) (symMap : String → String) (n : String) (w : Bool) :
    remapTargetOff idMap symMap (.sym n w) = .sym (symMap n) w := rfl

@[simp] theorem remapRelocFor_offset {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (delta : Int)
    (r : arch.RelocSite) :
    arch.relOffset (remapRelocFor arch idMap symMap addrShift delta r) =
      ((arch.relOffset r : Int) + delta).toNat :=
  arch.relOffset_mkReloc _ _ _ _

@[simp] theorem remapRelocFor_kind {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (delta : Int)
    (r : arch.RelocSite) :
    arch.relKind (remapRelocFor arch idMap symMap addrShift delta r) = arch.relKind r :=
  arch.relKind_mkReloc _ _ _ _

@[simp] theorem remapRelocFor_target {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (delta : Int)
    (r : arch.RelocSite) :
    arch.relTarget (remapRelocFor arch idMap symMap addrShift delta r) =
      remapTarget idMap symMap (arch.relTarget r) :=
  arch.relTarget_mkReloc _ _ _ _

@[simp] theorem remapRelocFor_addend {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (delta : Int)
    (r : arch.RelocSite) :
    arch.relAddend (remapRelocFor arch idMap symMap addrShift delta r) =
      arch.relAddend r + targetAddrShift addrShift (arch.relTarget r) :=
  arch.relAddend_mkReloc _ _ _ _

@[simp] theorem remapReloc0For_offset {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (r : arch.RelocSite) :
    arch.relOffset (remapReloc0For arch idMap symMap r) = arch.relOffset r :=
  arch.relOffset_mkReloc _ _ _ _

@[simp] theorem remapReloc0For_kind {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (r : arch.RelocSite) :
    arch.relKind (remapReloc0For arch idMap symMap r) = arch.relKind r :=
  arch.relKind_mkReloc _ _ _ _

@[simp] theorem remapReloc0For_target {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (r : arch.RelocSite) :
    arch.relTarget (remapReloc0For arch idMap symMap r) =
      remapTarget idMap symMap (arch.relTarget r) :=
  arch.relTarget_mkReloc _ _ _ _

@[simp] theorem remapReloc0For_addend {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (r : arch.RelocSite) :
    arch.relAddend (remapReloc0For arch idMap symMap r) = arch.relAddend r :=
  arch.relAddend_mkReloc _ _ _ _

theorem remapRelocFor_zero_eq {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (r : arch.RelocSite) :
    remapRelocFor arch idMap symMap (fun _ => 0#64) 0 r = remapReloc0For arch idMap symMap r := by
  unfold remapRelocFor remapReloc0For
  simp [targetAddrShift_zero]

/-! ## 3. Unified Placement Pullbacks & `@[simp]` Projections -/

/-- Pull a concrete `LinkPlacement` back along `(idMap, symMap)` with optional per-atom signed
    base shifts `addrShift : AtomId → BitVec 64`. -/
@[expose] def pullPlacement (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String := id)
    (addrShift : AtomId → BitVec 64 := fun _ => 0#64) : LinkPlacement where
  atomAddr id := pl.atomAddr (idMap id) + addrShift id
  symAddr s := pl.symAddr (symMap s)
  undefWeak s := pl.undefWeak (symMap s)
  gotSlot t := pl.gotSlot (remapTarget idMap symMap t)
  veneerAt id off := pl.veneerAt (idMap id) ((off : Int) + (addrShift id).toInt).toNat

/-- Definitional zero-shift specialization of `pullPlacement` (no trailing `+ 0#64`). -/
@[expose] def pullPlacement0 (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String := id) : LinkPlacement where
  atomAddr id := pl.atomAddr (idMap id)
  symAddr s := pl.symAddr (symMap s)
  undefWeak s := pl.undefWeak (symMap s)
  gotSlot t := pl.gotSlot (remapTarget idMap symMap t)
  veneerAt id off := pl.veneerAt (idMap id) off

/-- Pull a concrete `LinkPlacement` back along an offset-shifting atom map
    `idMap : AtomId → AtomId × Nat` and symbol map `symMap`. -/
@[expose] def pullPlacementOff (pl : LinkPlacement)
    (idMap : AtomId → AtomId × Nat) (symMap : String → String := id) : LinkPlacement where
  atomAddr id := pl.atomAddr (idMap id).1 + BitVec.ofNat 64 (idMap id).2
  symAddr s := pl.symAddr (symMap s)
  undefWeak s := pl.undefWeak (symMap s)
  gotSlot t := pl.gotSlot (remapTargetOff idMap symMap t)
  veneerAt id off := pl.veneerAt (idMap id).1 ((idMap id).2 + off)

theorem pullPlacement_zero_eq (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) :
    pullPlacement pl idMap symMap (fun _ => 0#64) = pullPlacement0 pl idMap symMap := by
  unfold pullPlacement pullPlacement0
  congr 1
  funext id; exact BitVec.add_zero _

@[simp] theorem pullPlacement_atomAddr (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (id : AtomId) :
    (pullPlacement pl idMap symMap addrShift).atomAddr id = pl.atomAddr (idMap id) + addrShift id := rfl

@[simp] theorem pullPlacement_symAddr (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (s : String) :
    (pullPlacement pl idMap symMap addrShift).symAddr s = pl.symAddr (symMap s) := rfl

@[simp] theorem pullPlacement_undefWeak (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (s : String) :
    (pullPlacement pl idMap symMap addrShift).undefWeak s = pl.undefWeak (symMap s) := rfl

@[simp] theorem pullPlacement_gotSlot (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (t : TargetRef) :
    (pullPlacement pl idMap symMap addrShift).gotSlot t = pl.gotSlot (remapTarget idMap symMap t) := rfl

@[simp] theorem pullPlacement_veneerAt (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (id : AtomId) (off : Nat) :
    (pullPlacement pl idMap symMap addrShift).veneerAt id off =
      pl.veneerAt (idMap id) ((off : Int) + (addrShift id).toInt).toNat := rfl

@[simp] theorem pullPlacement_targetBase_atom (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (id : AtomId) (o : Nat) :
    (pullPlacement pl idMap symMap addrShift).targetBase (.atom id o) =
      (pl.atomAddr (idMap id) + addrShift id) + BitVec.ofNat 64 o := rfl

@[simp] theorem pullPlacement_targetBase_sym (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (n : String) (w : Bool) :
    (pullPlacement pl idMap symMap addrShift).targetBase (.sym n w) = pl.symAddr (symMap n) := rfl

@[simp] theorem pullPlacement_isUndefWeakTarget (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (t : TargetRef) :
    (pullPlacement pl idMap symMap addrShift).isUndefWeakTarget t =
      pl.isUndefWeakTarget (remapTarget idMap symMap t) := by
  cases t with | atom _ _ => rfl | sym _ w => cases w <;> rfl

@[simp] theorem pullPlacement_resolveTarget_remapRelocFor {RK : Type} (arch : RelocArch RK)
    (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (r : arch.RelocSite) :
    (pullPlacement pl idMap symMap addrShift).resolveTarget (arch.relTarget r) (arch.relAddend r) =
      pl.resolveTarget (arch.relTarget (remapRelocFor arch idMap symMap addrShift delta r))
        (arch.relAddend (remapRelocFor arch idMap symMap addrShift delta r)) := by
  rw [remapRelocFor_target, remapRelocFor_addend]
  cases ht : arch.relTarget r with
  | sym _ _ =>
    simp [pullPlacement, targetAddrShift, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase]
  | atom id secOff =>
    simp only [pullPlacement, targetAddrShift, remapTarget,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    have hadd : BitVec.ofInt 64 (arch.relAddend r + (addrShift id).toInt) =
        BitVec.ofInt 64 (arch.relAddend r) + addrShift id := by
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
    rw [hadd]
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
    rw [BitVec.add_comm (addrShift id), BitVec.add_assoc]

@[simp] theorem pullPlacement0_atomAddr (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (id : AtomId) :
    (pullPlacement0 pl idMap symMap).atomAddr id = pl.atomAddr (idMap id) := rfl

@[simp] theorem pullPlacement0_symAddr (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (s : String) :
    (pullPlacement0 pl idMap symMap).symAddr s = pl.symAddr (symMap s) := rfl

@[simp] theorem pullPlacement0_undefWeak (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (s : String) :
    (pullPlacement0 pl idMap symMap).undefWeak s = pl.undefWeak (symMap s) := rfl

@[simp] theorem pullPlacement0_gotSlot (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (t : TargetRef) :
    (pullPlacement0 pl idMap symMap).gotSlot t = pl.gotSlot (remapTarget idMap symMap t) := rfl

@[simp] theorem pullPlacement0_veneerAt (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (id : AtomId) (off : Nat) :
    (pullPlacement0 pl idMap symMap).veneerAt id off = pl.veneerAt (idMap id) off := rfl

@[simp] theorem pullPlacement0_targetBase (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (t : TargetRef) :
    (pullPlacement0 pl idMap symMap).targetBase t = pl.targetBase (remapTarget idMap symMap t) := by
  cases t <;> rfl

@[simp] theorem pullPlacement0_resolveTarget (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (t : TargetRef) (a : Int) :
    (pullPlacement0 pl idMap symMap).resolveTarget t a = pl.resolveTarget (remapTarget idMap symMap t) a := by
  simp [LinkPlacement.resolveTarget]

@[simp] theorem pullPlacement0_isUndefWeakTarget (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (t : TargetRef) :
    (pullPlacement0 pl idMap symMap).isUndefWeakTarget t = pl.isUndefWeakTarget (remapTarget idMap symMap t) := by
  cases t with | atom _ _ => rfl | sym _ w => cases w <;> rfl

@[simp] theorem pullPlacementOff_atomAddr (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (id : AtomId) :
    (pullPlacementOff pl idMap symMap).atomAddr id = pl.atomAddr (idMap id).1 + BitVec.ofNat 64 (idMap id).2 := rfl

@[simp] theorem pullPlacementOff_symAddr (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (s : String) :
    (pullPlacementOff pl idMap symMap).symAddr s = pl.symAddr (symMap s) := rfl

@[simp] theorem pullPlacementOff_undefWeak (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (s : String) :
    (pullPlacementOff pl idMap symMap).undefWeak s = pl.undefWeak (symMap s) := rfl

@[simp] theorem pullPlacementOff_gotSlot (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (t : TargetRef) :
    (pullPlacementOff pl idMap symMap).gotSlot t = pl.gotSlot (remapTargetOff idMap symMap t) := rfl

@[simp] theorem pullPlacementOff_veneerAt (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (id : AtomId) (off : Nat) :
    (pullPlacementOff pl idMap symMap).veneerAt id off = pl.veneerAt (idMap id).1 ((idMap id).2 + off) := rfl

@[simp] theorem pullPlacementOff_targetBase (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (t : TargetRef) :
    (pullPlacementOff pl idMap symMap).targetBase t = pl.targetBase (remapTargetOff idMap symMap t) := by
  cases t with
  | atom id secOff =>
    simp only [LinkPlacement.targetBase, pullPlacementOff_atomAddr, remapTargetOff_atom]
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  | sym _ _ => rfl

@[simp] theorem pullPlacementOff_resolveTarget (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (t : TargetRef) (a : Int) :
    (pullPlacementOff pl idMap symMap).resolveTarget t a = pl.resolveTarget (remapTargetOff idMap symMap t) a := by
  simp [LinkPlacement.resolveTarget]

@[simp] theorem pullPlacementOff_isUndefWeakTarget (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (t : TargetRef) :
    (pullPlacementOff pl idMap symMap).isUndefWeakTarget t = pl.isUndefWeakTarget (remapTargetOff idMap symMap t) := by
  cases t with | atom _ _ => rfl | sym _ w => cases w <;> rfl

/-! ## 4. `RelocArch`-Generic Compatibility Checkers & `ListForall₂` -/

/-- Pointwise binary relation lifted to two lists of equal length. -/
inductive ListForall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListForall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListForall₂ R as bs → ListForall₂ R (a :: as) (b :: bs)

theorem ListForall₂.imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListForall₂ R xs ys) (f : ∀ a b, R a b → S a b) : ListForall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (f _ _ hr) ih

theorem ListForall₂.of_refl {α : Type} {R : α → α → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, R x x) → ListForall₂ R xs xs
  | [], _ => .nil
  | x :: _, h => .cons (h x List.mem_cons_self)
      (ListForall₂.of_refl fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Check that `r` shares its target and addend with an optional adjacent relocation site. -/
@[expose] def optRelocSameTargetAddendFor {RK : Type} (arch : RelocArch RK) (r : arch.RelocSite) :
    Option arch.RelocSite → Bool
  | some r2 => arch.relTarget r == arch.relTarget r2 && arch.relAddend r == arch.relAddend r2
  | none => true

/-- Check that every relocation in `rels` is either non-GOT / non-TLS-IE or a `.sym`-targeted
    GOT / TLS-IE relocation, and every relaxable pair head agrees on target and addend with any
    adjacent `+arch.codeWordWidth` relocation. -/
@[expose] def retaggableRelocsFor {RK : Type} (arch : RelocArch RK)
    (rels : List arch.RelocSite) : Bool :=
  rels.all (fun r => !arch.isGotOrTlsIe (arch.relKind r) || (arch.relTarget r).isSym) &&
  rels.all (fun r =>
    if arch.isRelaxPairHead (arch.relKind r) then
      optRelocSameTargetAddendFor arch r (relocSiteAtFor arch rels (arch.relOffset r + arch.codeWordWidth))
    else true)

/-- Helper comparing adjacent relocation pairs between two lists. -/
@[expose] def optPairTargetsAgreeFor {RK : Type} (arch : RelocArch RK) (r₁ r₂ : arch.RelocSite) :
    Option arch.RelocSite → Option arch.RelocSite → Bool
  | some n₁, some n₂ =>
    ((arch.relTarget r₁ == arch.relTarget n₁) == (arch.relTarget r₂ == arch.relTarget n₂)) &&
    ((arch.relAddend r₁ == arch.relAddend n₁) == (arch.relAddend r₂ == arch.relAddend n₂))
  | none, none => true
  | _, _ => false

/-- Computable check that relaxable two-instruction pairs and GOT/TLS-IE zero-addend guards behave
    identically on aligned relocation lists `rels₁` and `rels₂`. -/
@[expose] def relocPairTargetsAgreeFor {RK : Type} (arch : RelocArch RK)
    (rels₁ rels₂ : List arch.RelocSite) : Bool :=
  (rels₁.zip rels₂).all fun (r₁, r₂) =>
    (!arch.isGotOrTlsIe (arch.relKind r₁) || ((arch.relAddend r₁ == 0) == (arch.relAddend r₂ == 0))) &&
    if arch.isRelaxPairHead (arch.relKind r₁) then
      optPairTargetsAgreeFor arch r₁ r₂
        (relocSiteAtFor arch rels₁ (arch.relOffset r₁ + arch.codeWordWidth))
        (relocSiteAtFor arch rels₂ (arch.relOffset r₂ + arch.codeWordWidth))
    else true

/-- Check whether two direct call/jump relocations on `.atom` targets fold non-negative addends
    into `secOff` with the same effective byte offset. -/
@[expose] def relocCallAddendFoldsFor {RK : Type} (arch : RelocArch RK)
    (k : RK) (t₁ : TargetRef) (a₁ : Int) (t₂ : TargetRef) (a₂ : Int) : Bool :=
  if arch.isCallOrJump k then
    match t₁, a₁, t₂, a₂ with
    | .atom id₁ off₁, Int.ofNat k₁, .atom id₂ off₂, Int.ofNat k₂ =>
      id₁ == id₂ && off₁ + k₁ == off₂ + k₂
    | _, _, _, _ => false
  else false

/-- Computable check that `r₁` and `r₂` match under `(idMap, symMap)` (with offset-shifting
    `idMap : AtomId → AtomId × Nat`), allowing non-negative direct call/jump addends on `.atom`
    targets to fold into `secOff`. -/
@[expose] def relocMatchesTargetFor {RK : Type} [BEq RK] (arch : RelocArch RK)
    (idMap : AtomId → AtomId × Nat) (symMap : String → String := id)
    (r₁ r₂ : arch.RelocSite) : Bool :=
  arch.relOffset r₁ == arch.relOffset r₂ && arch.relKind r₁ == arch.relKind r₂ &&
  ((arch.relTarget r₁ == remapTargetOff idMap symMap (arch.relTarget r₂) &&
      arch.relAddend r₁ == arch.relAddend r₂) ||
    relocCallAddendFoldsFor arch (arch.relKind r₁) (arch.relTarget r₁) (arch.relAddend r₁)
      (remapTargetOff idMap symMap (arch.relTarget r₂)) (arch.relAddend r₂))

/-- Pointwise computable check that `rels₁` and `rels₂` match under `relocMatchesTargetFor`. -/
@[expose] def relocsMatchTargetFor {RK : Type} [BEq RK] (arch : RelocArch RK)
    (idMap : AtomId → AtomId × Nat) (symMap : String → String := id) :
    List arch.RelocSite → List arch.RelocSite → Bool
  | [], [] => true
  | r₁ :: rs₁, r₂ :: rs₂ =>
    relocMatchesTargetFor arch idMap symMap r₁ r₂ &&
    relocsMatchTargetFor arch idMap symMap rs₁ rs₂
  | _, _ => false

/-- General relational compatibility of two relocation sites `(r₁, r₂)` under placements
    `(pl₁, pl₂)` and owning atom IDs `(atomId₁, atomId₂)`. -/
@[expose] def RelocCompatFor {RK : Type} (arch : RelocArch RK)
    (pl₁ pl₂ : LinkPlacement) (atomId₁ atomId₂ : AtomId)
    (r₁ r₂ : arch.RelocSite) : Prop :=
  arch.relOffset r₁ = arch.relOffset r₂ ∧ arch.relKind r₁ = arch.relKind r₂ ∧
  pl₁.resolveTarget (arch.relTarget r₁) (arch.relAddend r₁) =
    pl₂.resolveTarget (arch.relTarget r₂) (arch.relAddend r₂) ∧
  (arch.isCallOrJump (arch.relKind r₁) = true →
    pl₁.isUndefWeakTarget (arch.relTarget r₁) = pl₂.isUndefWeakTarget (arch.relTarget r₂) ∧
    pl₁.veneerAt atomId₁ (arch.relOffset r₁) = pl₂.veneerAt atomId₂ (arch.relOffset r₂)) ∧
  (arch.isGotOrTlsIe (arch.relKind r₁) = true →
    pl₁.gotSlot (arch.relTarget r₁) = pl₂.gotSlot (arch.relTarget r₂))

/-- Shifted relational compatibility of two relocation sites `(r₁, r₂)` separated by signed offset
    `delta`. -/
@[expose] def RelocCompatShiftFor {RK : Type} (arch : RelocArch RK)
    (pl₁ pl₂ : LinkPlacement) (atomId₁ atomId₂ : AtomId)
    (delta : Int) (r₁ r₂ : arch.RelocSite) : Prop :=
  0 ≤ (arch.relOffset r₂ : Int) + delta ∧ arch.relOffset r₁ = ((arch.relOffset r₂ : Int) + delta).toNat ∧
  arch.relKind r₁ = arch.relKind r₂ ∧
  pl₁.resolveTarget (arch.relTarget r₁) (arch.relAddend r₁) =
    pl₂.resolveTarget (arch.relTarget r₂) (arch.relAddend r₂) ∧
  (arch.isCallOrJump (arch.relKind r₁) = true →
    pl₁.isUndefWeakTarget (arch.relTarget r₁) = pl₂.isUndefWeakTarget (arch.relTarget r₂) ∧
    pl₁.veneerAt atomId₁ (arch.relOffset r₁) = pl₂.veneerAt atomId₂ (arch.relOffset r₂)) ∧
  (arch.isGotOrTlsIe (arch.relKind r₁) = true →
    pl₁.gotSlot (arch.relTarget r₁) = pl₂.gotSlot (arch.relTarget r₂))

theorem relocCompatShiftFor_zero_of_compat {RK : Type} {arch : RelocArch RK}
    {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId} {r₁ r₂ : arch.RelocSite}
    (h : RelocCompatFor arch pl₁ pl₂ id₁ id₂ r₁ r₂) :
    RelocCompatShiftFor arch pl₁ pl₂ id₁ id₂ 0 r₁ r₂ := by
  rcases h with ⟨hoff, hkind, hres, hcall, hgot⟩
  exact ⟨by omega, by simpa using hoff, hkind, hres, hcall, hgot⟩

theorem relocPairTargetsAgreeFor_refl {RK : Type} (arch : RelocArch RK)
    (rels : List arch.RelocSite) :
    relocPairTargetsAgreeFor arch rels rels = true := by
  have hdiag : ∀ (xs : List arch.RelocSite) (q : arch.RelocSite × arch.RelocSite),
      q ∈ xs.zip xs → q.1 = q.2 := by
    intro xs; induction xs with
    | nil => intro _ hq; cases hq
    | cons _ _ ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact ih q hq'
  unfold relocPairTargetsAgreeFor; rw [List.all_eq_true]
  intro ⟨r₁, r₂⟩ hp
  have heq : r₁ = r₂ := hdiag rels (r₁, r₂) hp; subst heq
  simp only [beq_self_eq_true, Bool.or_true, Bool.true_and]
  split
  · cases relocSiteAtFor arch rels (arch.relOffset r₁ + arch.codeWordWidth) <;>
      simp [optPairTargetsAgreeFor]
  · rfl

theorem relocSiteAtFor_of_compatShift {RK : Type} {arch : RelocArch RK}
    {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId} {delta : Int}
    {rels₁ rels₂ : List arch.RelocSite}
    (hfor : ListForall₂ (RelocCompatShiftFor arch pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    {off : Nat} (hoff : 0 ≤ (off : Int) + delta) :
    (relocSiteAtFor arch rels₁ ((off : Int) + delta).toNat = none ∧
      relocSiteAtFor arch rels₂ off = none) ∨
    (∃ r₁ r₂, relocSiteAtFor arch rels₁ ((off : Int) + delta).toNat = some r₁ ∧
      relocSiteAtFor arch rels₂ off = some r₂ ∧
      RelocCompatShiftFor arch pl₁ pl₂ id₁ id₂ delta r₁ r₂ ∧
      (r₁, r₂) ∈ rels₁.zip rels₂) := by
  induction hfor with
  | nil => left; exact ⟨rfl, rfl⟩
  | @cons r₁ r₂ rs₁ rs₂ hrc _ ih =>
    have hr_ge := hrc.1; have hr_off := hrc.2.1
    simp only [relocSiteAtFor, List.find?_cons]
    by_cases heq : arch.relOffset r₂ = off
    · have h1 : (arch.relOffset r₁ == ((off : Int) + delta).toNat) = true := by
        rw [hr_off, heq]; simp
      have h2 : (arch.relOffset r₂ == off) = true := by simp [heq]
      rw [h1, h2]; right; exact ⟨r₁, r₂, rfl, rfl, hrc, List.mem_cons_self⟩
    · have h1 : (arch.relOffset r₁ == ((off : Int) + delta).toNat) = false :=
        beq_false_of_ne (by omega)
      have h2 : (arch.relOffset r₂ == off) = false := beq_false_of_ne heq
      rw [h1, h2]
      rcases ih with ⟨hn1, hn2⟩ | ⟨a, b, hs1, hs2, hab, hmem⟩
      · left; exact ⟨hn1, hn2⟩
      · right; exact ⟨a, b, hs1, hs2, hab, List.mem_cons_of_mem _ hmem⟩

theorem relocs_all_offset_of_compatFor {RK : Type} {arch : RelocArch RK}
    {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId}
    {rels₁ rels₂ : List arch.RelocSite}
    (hfor : ListForall₂ (RelocCompatFor arch pl₁ pl₂ id₁ id₂) rels₁ rels₂)
    (w n : Nat) :
    rels₁.all (fun r => arch.relOffset r % w == 0 && decide (arch.relOffset r + w ≤ n)) =
    rels₂.all (fun r => arch.relOffset r % w == 0 && decide (arch.relOffset r + w ≤ n)) := by
  induction hfor with
  | nil => rfl
  | cons hrc _ ih => simp only [List.all_cons, hrc.1, ih]

theorem forall₂_remapRelocFor {RK : Type} (arch : RelocArch RK) (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) (addrShift : AtomId → BitVec 64)
    {realId canonId : AtomId} {delta : Int}
    (hid : realId = idMap canonId) (hshift : (addrShift canonId).toInt = delta)
    {rels : List arch.RelocSite} (hge : ∀ r ∈ rels, 0 ≤ (arch.relOffset r : Int) + delta) :
    ListForall₂
      (RelocCompatShiftFor arch pl (pullPlacement pl idMap symMap addrShift) realId canonId delta)
      (rels.map (remapRelocFor arch idMap symMap addrShift delta)) rels := by
  induction rels with
  | nil => exact ListForall₂.nil
  | cons r rs ih =>
    refine ListForall₂.cons ⟨hge r List.mem_cons_self,
      remapRelocFor_offset arch idMap symMap addrShift delta r,
      remapRelocFor_kind arch idMap symMap addrShift delta r,
      (pullPlacement_resolveTarget_remapRelocFor arch pl idMap symMap addrShift delta r).symm,
      fun _ => ⟨by
          rw [remapRelocFor_target]
          exact (pullPlacement_isUndefWeakTarget pl idMap symMap addrShift (arch.relTarget r)).symm,
        by
          rw [remapRelocFor_offset]
          simp [pullPlacement, hid, hshift]⟩,
      fun _ => by rw [remapRelocFor_target]; rfl⟩
      (ih fun r' hr' => hge r' (List.mem_cons_of_mem _ hr'))

theorem forall₂_relocCompatFor_remap0 {RK : Type} (arch : RelocArch RK) (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) (addrShift : AtomId → BitVec 64)
    {realId canonId : AtomId} {realRels canonRels : List arch.RelocSite}
    (hid : realId = idMap canonId) (hshift0 : addrShift canonId = 0#64)
    (hrels : realRels = canonRels.map (remapRelocFor arch idMap symMap addrShift 0)) :
    ListForall₂ (RelocCompatFor arch pl (pullPlacement pl idMap symMap addrShift) realId canonId)
      realRels canonRels := by
  have hshift_int : (addrShift canonId).toInt = 0 := by rw [hshift0]; rfl
  rw [hrels]
  exact (forall₂_remapRelocFor arch pl idMap symMap addrShift hid hshift_int (fun _ _ => by omega)).imp
    fun _ _ ⟨_, hoff, hk, hres, hcall, hgot⟩ => ⟨by simpa using hoff, hk, hres, hcall, hgot⟩

theorem forall₂_relocCompatFor_unchanged {RK : Type} (arch : RelocArch RK) (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) (addrShift : AtomId → BitVec 64)
    {atomId : AtomId} {rels : List arch.RelocSite}
    (hid : idMap atomId = atomId) (hshift0 : addrShift atomId = 0#64)
    (hrels : ∀ r ∈ rels,
      (∀ id secOff, arch.relTarget r = .atom id secOff → idMap id = id ∧ addrShift id = 0#64) ∧
      (∀ name weak, arch.relTarget r = .sym name weak → symMap name = name)) :
    ListForall₂ (RelocCompatFor arch pl (pullPlacement pl idMap symMap addrShift) atomId atomId)
      rels rels := by
  refine ListForall₂.of_refl fun r hr => ?_
  have hfix := hrels r hr
  have ht_eq : remapTarget idMap symMap (arch.relTarget r) = arch.relTarget r := by
    cases ht : arch.relTarget r with
    | atom id secOff => simp [remapTarget, (hfix.1 id secOff ht).1]
    | sym name weak => simp [remapTarget, hfix.2 name weak ht]
  have hres : pl.resolveTarget (arch.relTarget r) (arch.relAddend r) =
      (pullPlacement pl idMap symMap addrShift).resolveTarget (arch.relTarget r) (arch.relAddend r) := by
    cases ht : arch.relTarget r with
    | atom id secOff =>
      obtain ⟨hi, hs⟩ := hfix.1 id secOff ht
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, pullPlacement, hi, hs]
    | sym name weak =>
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, pullPlacement, hfix.2 name weak ht]
  exact ⟨rfl, rfl, hres, fun _ => ⟨by simp [pullPlacement_isUndefWeakTarget, ht_eq],
    by simp [pullPlacement, hid, hshift0]⟩, fun _ => by simp [pullPlacement_gotSlot, ht_eq]⟩

theorem relocSiteAtFor_remap {RK : Type} (arch : RelocArch RK) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (delta : Int)
    (rels : List arch.RelocSite) (off : Nat)
    (hrels_ge : ∀ r ∈ rels, 0 ≤ (arch.relOffset r : Int) + delta) (hoff_ge : 0 ≤ (off : Int) + delta) :
    relocSiteAtFor arch (rels.map (remapRelocFor arch idMap symMap addrShift delta)) ((off : Int) + delta).toNat =
      (relocSiteAtFor arch rels off).map (remapRelocFor arch idMap symMap addrShift delta) := by
  induction rels with
  | nil => rfl
  | cons r rs ih =>
    unfold relocSiteAtFor at ih ⊢
    simp only [List.map_cons, List.find?_cons, remapRelocFor_offset]
    have hr_ge := hrels_ge r List.mem_cons_self
    have hbeq : (((arch.relOffset r : Int) + delta).toNat == ((off : Int) + delta).toNat) =
        (arch.relOffset r == off) := by
      by_cases h : arch.relOffset r = off
      · subst h; simp
      · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
    rw [hbeq]; cases (arch.relOffset r == off)
    · exact ih (fun r' hr' => hrels_ge r' (List.mem_cons_of_mem _ hr'))
    · rfl

theorem relocPairTargetsAgreeFor_of_retaggable {RK : Type} (arch : RelocArch RK)
    (idMap : AtomId → AtomId) (symMap : String → String := id)
    (addrShift : AtomId → BitVec 64 := fun _ => 0#64) (delta : Int := 0)
    {rels : List arch.RelocSite}
    (hret : retaggableRelocsFor arch rels = true)
    (hge : ∀ r ∈ rels, 0 ≤ (arch.relOffset r : Int) + delta) :
    relocPairTargetsAgreeFor arch (rels.map (remapRelocFor arch idMap symMap addrShift delta)) rels = true := by
  have hzip : ∀ (xs : List arch.RelocSite) (p : arch.RelocSite × arch.RelocSite),
      p ∈ (xs.map (remapRelocFor arch idMap symMap addrShift delta)).zip xs →
      p.2 ∈ xs ∧ p.1 = remapRelocFor arch idMap symMap addrShift delta p.2 := by
    intro xs; induction xs with
    | nil => intro _ hp; cases hp
    | cons _ _ ih =>
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨List.mem_cons_self, rfl⟩
      · obtain ⟨hm, heq⟩ := ih p hp'; exact ⟨List.mem_cons_of_mem _ hm, heq⟩
  unfold retaggableRelocsFor at hret; simp only [Bool.and_eq_true, List.all_eq_true] at hret
  unfold relocPairTargetsAgreeFor; rw [List.all_eq_true]
  intro ⟨r₁, r₂⟩ hp
  obtain ⟨hr2_mem, hr1_eq⟩ := hzip rels (r₁, r₂) hp; dsimp only at hr2_mem hr1_eq; subst hr1_eq
  simp only [remapRelocFor_kind, remapRelocFor_offset, remapRelocFor_addend, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · have hsym := hret.1 r₂ hr2_mem
    cases hgot : arch.isGotOrTlsIe (arch.relKind r₂)
    · simp
    · simp only [hgot, Bool.not_true, Bool.false_or] at hsym ⊢
      cases ht : arch.relTarget r₂ with
      | atom _ _ => simp [ht, TargetRef.isSym] at hsym
      | sym _ _ => simp [targetAddrShift]
  · by_cases hhead : arch.isRelaxPairHead (arch.relKind r₂) = true
    · simp only [hhead, ↓reduceIte]
      have hr2_ge := hge r₂ hr2_mem
      have hw : ((arch.relOffset r₂ : Int) + delta).toNat + arch.codeWordWidth =
          (((arch.relOffset r₂ + arch.codeWordWidth : Nat) : Int) + delta).toNat := by omega
      rw [hw, relocSiteAtFor_remap arch idMap symMap addrShift delta rels
        (arch.relOffset r₂ + arch.codeWordWidth) hge (by omega)]
      have hpair := hret.2 r₂ hr2_mem; simp only [hhead, ↓reduceIte] at hpair
      cases hf2 : relocSiteAtFor arch rels (arch.relOffset r₂ + arch.codeWordWidth) with
      | none => rfl
      | some n₂ =>
        simp only [hf2, optRelocSameTargetAddendFor, Bool.and_eq_true, beq_iff_eq] at hpair
        simp only [Option.map_some, optPairTargetsAgreeFor, remapRelocFor_target, remapRelocFor_addend,
          hpair.1, hpair.2, beq_self_eq_true, Bool.and_self]
    · simp [hhead]

theorem relocCompatFor_of_matchesTarget {RK : Type} [BEq RK] [LawfulBEq RK]
    {arch : RelocArch RK}
    (hdisj : ∀ k, arch.isCallOrJump k = true → arch.isGotOrTlsIe k = false)
    {idMap : AtomId → AtomId × Nat} {symMap : String → String} {pl : LinkPlacement}
    {realId canonId : AtomId} (hid : idMap canonId = (realId, 0))
    {r₁ r₂ : arch.RelocSite}
    (hm : relocMatchesTargetFor arch idMap symMap r₁ r₂ = true) :
    RelocCompatFor arch pl (pullPlacementOff pl idMap symMap) realId canonId r₁ r₂ := by
  simp only [relocMatchesTargetFor, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨hoff, hkind⟩, ⟨ht, ha⟩ | hfold⟩
  · exact ⟨hoff, hkind, by rw [pullPlacementOff_resolveTarget, ht, ha],
      fun _ => ⟨by rw [pullPlacementOff_isUndefWeakTarget, ht], by simp [pullPlacementOff, hid, hoff]⟩,
      fun _ => by simp [pullPlacementOff, ht]⟩
  · unfold relocCallAddendFoldsFor at hfold
    cases hcj : arch.isCallOrJump (arch.relKind r₁) with
    | false => simp [hcj] at hfold
    | true =>
      simp only [hcj, ↓reduceIte] at hfold
      cases ht1 : arch.relTarget r₁ with
      | sym _ _ => simp [ht1] at hfold
      | atom id₁ off₁ =>
        cases ha1 : arch.relAddend r₁ with
        | negSucc _ => simp [ht1, ha1] at hfold
        | ofNat k₁ =>
          cases ht2 : remapTargetOff idMap symMap (arch.relTarget r₂) with
          | sym _ _ => simp [ht1, ha1, ht2] at hfold
          | atom id₂ off₂ =>
            cases ha2 : arch.relAddend r₂ with
            | negSucc _ => simp [ht1, ha1, ht2, ha2] at hfold
            | ofNat k₂ =>
              simp only [ht1, ha1, ht2, ha2, Bool.and_eq_true, beq_iff_eq] at hfold
              rcases hfold with ⟨rfl, hsum⟩
              refine ⟨hoff, hkind, ?_,
                fun _ => ⟨by rw [pullPlacementOff_isUndefWeakTarget, ht1, ht2]; rfl,
                  by simp [pullPlacementOff, hid, hoff]⟩,
                fun hgot => by rw [hdisj (arch.relKind r₁) hcj] at hgot; cases hgot⟩
              rw [pullPlacementOff_resolveTarget, ht1, ha1, ht2, ha2]
              simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
              have hof : ∀ n : Nat, BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n := fun _ => rfl
              rw [hof, hof, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hsum]

theorem forall₂_of_relocsMatchTargetFor {RK : Type} [BEq RK] [LawfulBEq RK]
    {arch : RelocArch RK}
    (hdisj : ∀ k, arch.isCallOrJump k = true → arch.isGotOrTlsIe k = false)
    {idMap : AtomId → AtomId × Nat} {symMap : String → String} {pl : LinkPlacement}
    {realId canonId : AtomId} (hid : idMap canonId = (realId, 0)) :
    ∀ {rs₁ rs₂ : List arch.RelocSite},
      relocsMatchTargetFor arch idMap symMap rs₁ rs₂ = true →
      ListForall₂ (RelocCompatFor arch pl (pullPlacementOff pl idMap symMap) realId canonId) rs₁ rs₂
  | [], [], _ => ListForall₂.nil
  | r₁ :: rs₁, r₂ :: rs₂, hm => by
    simp only [relocsMatchTargetFor, Bool.and_eq_true] at hm
    exact ListForall₂.cons (relocCompatFor_of_matchesTarget hdisj hid hm.1)
      (forall₂_of_relocsMatchTargetFor hdisj hid hm.2)
  | [], _ :: _, hm => by simp [relocsMatchTargetFor] at hm
  | _ :: _, [], hm => by simp [relocsMatchTargetFor] at hm

/-! ## 5. Generic Data-Atom Realization Congruence -/

theorem dataAtomRealizesBytesFor_eq_of_compat {RK : Type} {arch : RelocArch RK}
    {d₁ d₂ : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement} {base : BitVec 64}
    (hsize : arch.dataSize d₁ = arch.dataSize d₂)
    (hfor : ListForall₂ (RelocCompatFor arch pl₁ pl₂ (arch.dataId d₁) (arch.dataId d₂))
      (arch.dataRelocs d₁) (arch.dataRelocs d₂)) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytesFor arch d₁ pl₁ base fuel off atomRest sliceRest =
      dataAtomRealizesBytesFor arch d₂ pl₂ base fuel off atomRest sliceRest := by
  have hshift := hfor.imp (fun _ _ h => relocCompatShiftFor_zero_of_compat h)
  intro fuel; induction fuel with
  | zero => intro _ _ _; unfold dataAtomRealizesBytesFor; rw [hsize]
  | succ fuel ih =>
    intro off atomRest sliceRest
    unfold dataAtomRealizesBytesFor; rw [hsize]
    split
    · rfl
    · have hsite := relocSiteAtFor_of_compatShift hshift (off := off) (by omega)
      simp only [Int.add_zero, Int.toNat_natCast] at hsite
      rcases hsite with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, _⟩
      · simp only [h1, h2, ih]
      · simp only [h1, h2, hrc.2.2.1, hrc.2.2.2.1]
        cases arch.dataRelocClass (arch.relKind r₂) <;> simp only [ih]

theorem dataAtomRealizesBytesFor_noRelocs_self {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hnorel : arch.dataRelocs atom = []) :
    ∀ (fuel off : Nat) (bs : List (BitVec 8)),
      off + fuel ≥ arch.dataSize atom → dataAtomRealizesBytesFor arch atom pl base fuel off bs bs = true
  | 0, _, _, hge => by unfold dataAtomRealizesBytesFor; simp; omega
  | fuel + 1, off, bs, hge => by
    unfold dataAtomRealizesBytesFor
    split
    · rfl
    · simp only [hnorel, relocSiteAtFor, List.find?_nil, beq_self_eq_true, Bool.true_and]
      exact dataAtomRealizesBytesFor_noRelocs_self arch atom pl base hnorel fuel (off + 1) bs.tail (by omega)

theorem dataAtomRealizesSliceFor_imp_of_compat {RK : Type} {arch : RelocArch RK}
    {real canon : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement} {slice : List (BitVec 8)}
    (halign : Nat.max (arch.dataAlign real) 1 % Nat.max (arch.dataAlign canon) 1 = 0)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (haddr : pl₁.atomAddr (arch.dataId real) = pl₂.atomAddr (arch.dataId canon))
    (hrels : ListForall₂ (RelocCompatFor arch pl₁ pl₂ (arch.dataId real) (arch.dataId canon))
      (arch.dataRelocs real) (arch.dataRelocs canon))
    (hreal : dataAtomRealizesSliceFor arch real pl₁ slice = true) :
    dataAtomRealizesSliceFor arch canon pl₂ slice = true := by
  unfold dataAtomRealizesSliceFor at hreal ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
  obtain ⟨⟨⟨hslen, hal_r⟩, hbnd_r⟩, hbytes_r⟩ := hreal
  have hal_c : (pl₂.atomAddr (arch.dataId canon)).toNat % Nat.max (arch.dataAlign canon) 1 = 0 := by
    rw [← haddr]
    exact Nat.dvd_iff_mod_eq_zero.mp
      (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign) (Nat.dvd_iff_mod_eq_zero.mpr hal_r))
  refine ⟨⟨⟨by rw [← hsize]; exact hslen, hal_c⟩, by rw [← haddr, ← hsize]; exact hbnd_r⟩, ?_⟩
  rw [← haddr, ← hsize, ← hbytes, ← dataAtomRealizesBytesFor_eq_of_compat hsize hrels]; exact hbytes_r

/-! ## 6. `[IpmLogic Prop_]` Generic Atom Ownership Predicates & Transport Theorems -/

/-- Architecture-neutral read-only data-atom ownership over any `IpmLogic Prop_`. -/
@[expose] def RODataAtomLoadedG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement) : Prop_ :=
  L.sepExistsT fun slice =>
    L.sepConj (L.pure (dataAtomRealizesSliceFor arch atom pl slice = true))
      (L.ptsTo (pl.atomAddr (arch.dataId atom)) .discarded slice)

/-- Architecture-neutral writable data-atom ownership over any `IpmLogic Prop_`. -/
@[expose] def RWDataAtomInitG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement) : Prop_ :=
  L.sepExistsT fun slice =>
    L.sepConj (L.pure (dataAtomRealizesSliceFor arch atom pl slice = true))
      (L.ptsTo (pl.atomAddr (arch.dataId atom)) .full slice)

/-- Architecture-neutral zero-initialized `.bss` data-atom ownership over any `IpmLogic Prop_`. -/
@[expose] def BssDataAtomInitG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement) : Prop_ :=
  L.ptsTo (pl.atomAddr (arch.dataId atom)) .full (List.replicate (arch.dataSize atom) 0#8)

/-- Architecture-neutral persistent 8-byte GOT slot ownership over any `IpmLogic Prop_`. -/
@[expose] def GotSlotFrozenG {Prop_ : Type} [L : IpmLogic Prop_]
    (pl : LinkPlacement) (tgt : TargetRef) : Prop_ :=
  L.ptsTo (pl.gotSlot tgt) .discarded (AsmCore.Obj.bytesLE 8 (pl.targetBase tgt))

/-- Architecture-neutral code-atom ownership parameterized by an ISA realization checker
    `codeRealizes` and executable byte-slice predicate `codeAt`. -/
@[expose] def CodeAtomLoadedG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK)
    (codeRealizes : arch.CodeAtom → LinkPlacement → List (BitVec 8) → Bool)
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    (atom : arch.CodeAtom) (pl : LinkPlacement) : Prop_ :=
  L.sepExistsT fun slice =>
    L.sepConj (L.pure (codeRealizes atom pl slice = true))
      (codeAt (pl.atomAddr (arch.codeId atom)) slice)

/-- Architecture-neutral veneer ownership parameterized by an ISA veneer checker
    `veneerRealizes` and executable byte-slice predicate `codeAt`. -/
@[expose] def VeneerLoadedG {Prop_ : Type} [L : IpmLogic Prop_]
    (veneerRealizes : BitVec 64 → BitVec 64 → List (BitVec 8) → Bool)
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    (veneerAddr targetAddr : BitVec 64) : Prop_ :=
  L.sepExistsT fun slice =>
    L.sepConj (L.pure (veneerRealizes veneerAddr targetAddr slice = true))
      (codeAt veneerAddr slice)

theorem CodeAtomLoadedG.eq_of_realizes {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK}
    {codeRealizes : arch.CodeAtom → LinkPlacement → List (BitVec 8) → Bool}
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    {real canon : arch.CodeAtom} {pl₁ pl₂ : LinkPlacement}
    (haddr : pl₁.atomAddr (arch.codeId real) = pl₂.atomAddr (arch.codeId canon))
    (hreal : ∀ slice, codeRealizes real pl₁ slice = codeRealizes canon pl₂ slice) :
    CodeAtomLoadedG arch codeRealizes codeAt real pl₁ =
      CodeAtomLoadedG arch codeRealizes codeAt canon pl₂ := by
  unfold CodeAtomLoadedG; rw [haddr]; congr 1; funext slice; rw [hreal slice]

theorem CodeAtomLoadedG.transport_of_realizes {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK}
    {codeRealizes : arch.CodeAtom → LinkPlacement → List (BitVec 8) → Bool}
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    {real canon : arch.CodeAtom} {pl₁ pl₂ : LinkPlacement}
    (haddr : pl₁.atomAddr (arch.codeId real) = pl₂.atomAddr (arch.codeId canon))
    (hreal : ∀ slice, codeRealizes real pl₁ slice = true → codeRealizes canon pl₂ slice = true) :
    L.Entails (CodeAtomLoadedG arch codeRealizes codeAt real pl₁)
      (CodeAtomLoadedG arch codeRealizes codeAt canon pl₂) := by
  unfold CodeAtomLoadedG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hr => ?_
  refine L.entails_trans ?_ (L.sepExistsT_intro _ slice)
  exact L.pure_sepConj_intro_left (hreal slice hr) (by rw [haddr]; exact L.entails_refl _)

theorem RODataAtomLoadedG.eq_of_transport {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : arch.dataAlign real = arch.dataAlign canon)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (haddr : pl₁.atomAddr (arch.dataId real) = pl₂.atomAddr (arch.dataId canon))
    (hrels : ListForall₂ (RelocCompatFor arch pl₁ pl₂ (arch.dataId real) (arch.dataId canon))
      (arch.dataRelocs real) (arch.dataRelocs canon)) :
    RODataAtomLoadedG (Prop_ := Prop_) arch real pl₁ =
      RODataAtomLoadedG (Prop_ := Prop_) arch canon pl₂ := by
  unfold RODataAtomLoadedG; rw [haddr]; congr 1; funext slice; congr 2
  unfold dataAtomRealizesSliceFor; dsimp only
  rw [haddr, halign, hsize, hbytes, dataAtomRealizesBytesFor_eq_of_compat hsize hrels]

theorem RODataAtomLoadedG.transport {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : Nat.max (arch.dataAlign real) 1 % Nat.max (arch.dataAlign canon) 1 = 0)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (haddr : pl₁.atomAddr (arch.dataId real) = pl₂.atomAddr (arch.dataId canon))
    (hrels : ListForall₂ (RelocCompatFor arch pl₁ pl₂ (arch.dataId real) (arch.dataId canon))
      (arch.dataRelocs real) (arch.dataRelocs canon)) :
    L.Entails (RODataAtomLoadedG arch real pl₁) (RODataAtomLoadedG arch canon pl₂) := by
  unfold RODataAtomLoadedG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hreal => ?_
  refine L.entails_trans ?_ (L.sepExistsT_intro _ slice)
  exact L.pure_sepConj_intro_left
    (dataAtomRealizesSliceFor_imp_of_compat halign hsize hbytes haddr hrels hreal)
    (by rw [haddr]; exact L.entails_refl _)

theorem RODataAtomLoadedG.retag {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : arch.dataId real = idMap (arch.dataId canon))
    (hshift0 : addrShift (arch.dataId canon) = 0#64)
    (halign : Nat.max (arch.dataAlign real) 1 % Nat.max (arch.dataAlign canon) 1 = 0)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (hrels : arch.dataRelocs real =
      (arch.dataRelocs canon).map (remapRelocFor arch idMap symMap addrShift 0)) :
    L.Entails (RODataAtomLoadedG arch real pl)
      (RODataAtomLoadedG arch canon (pullPlacement pl idMap symMap addrShift)) :=
  RODataAtomLoadedG.transport halign hsize hbytes (by simp [pullPlacement, hid, hshift0])
    (forall₂_relocCompatFor_remap0 arch pl idMap symMap addrShift hid hshift0 hrels)

theorem RODataAtomLoadedG.retag0 {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : arch.dataId real = idMap (arch.dataId canon))
    (halign : Nat.max (arch.dataAlign real) 1 % Nat.max (arch.dataAlign canon) 1 = 0)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (hrels : arch.dataRelocs real =
      (arch.dataRelocs canon).map (remapReloc0For arch idMap symMap)) :
    L.Entails (RODataAtomLoadedG arch real pl)
      (RODataAtomLoadedG arch canon (pullPlacement0 pl idMap symMap)) := by
  rw [← pullPlacement_zero_eq]
  exact RODataAtomLoadedG.retag hid rfl halign hsize hbytes
    (by rw [hrels]; exact List.map_congr_left fun r _ => (remapRelocFor_zero_eq arch idMap symMap r).symm)

theorem RODataAtomLoadedG.pull_unchanged {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : idMap (arch.dataId atom) = arch.dataId atom)
    (hshift0 : addrShift (arch.dataId atom) = 0#64)
    (hrels : ∀ r ∈ arch.dataRelocs atom,
      (∀ id secOff, arch.relTarget r = .atom id secOff → idMap id = id ∧ addrShift id = 0#64) ∧
      (∀ name weak, arch.relTarget r = .sym name weak → symMap name = name)) :
    RODataAtomLoadedG (Prop_ := Prop_) arch atom pl =
      RODataAtomLoadedG (Prop_ := Prop_) arch atom (pullPlacement pl idMap symMap addrShift) :=
  RODataAtomLoadedG.eq_of_transport rfl rfl rfl (by simp [pullPlacement, hid, hshift0])
    (forall₂_relocCompatFor_unchanged arch pl idMap symMap addrShift hid hshift0 hrels)

theorem RODataAtomLoadedG.pull0_unchanged {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : idMap (arch.dataId atom) = arch.dataId atom)
    (hrels : ∀ r ∈ arch.dataRelocs atom,
      (∀ id secOff, arch.relTarget r = .atom id secOff → idMap id = id) ∧
      (∀ name weak, arch.relTarget r = .sym name weak → symMap name = name)) :
    RODataAtomLoadedG (Prop_ := Prop_) arch atom pl =
      RODataAtomLoadedG (Prop_ := Prop_) arch atom (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact RODataAtomLoadedG.pull_unchanged hid rfl fun r hr =>
    ⟨fun id secOff ht => ⟨(hrels r hr).1 id secOff ht, rfl⟩, (hrels r hr).2⟩

theorem RODataAtomLoadedG.to_ptsTo_slice {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {atom : arch.ObjDataAtom} {pl : LinkPlacement} {off len : Nat}
    (hnorel : arch.dataRelocs atom = []) (hlen : (arch.dataBytes atom).length = arch.dataSize atom)
    (hsub : off + len ≤ arch.dataSize atom) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom) + BitVec.ofNat 64 off) .discarded
        (((arch.dataBytes atom).drop off).take len)) := by
  unfold RODataAtomLoadedG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hreal => ?_
  rw [dataAtomRealizesSliceFor_noRelocs_eq hreal hnorel hlen]
  exact ptsTo_slice_ro_pers off len (by omega)

theorem RODataAtomLoadedG.extract_subslice_retag {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom}
    {pl₁ pl₂ : LinkPlacement} {off : Nat}
    (haddr : pl₂.atomAddr (arch.dataId canon) =
      pl₁.atomAddr (arch.dataId real) + BitVec.ofNat 64 off)
    (halign : Nat.max (arch.dataAlign real) 1 % Nat.max (arch.dataAlign canon) 1 = 0)
    (hoff_align : off % Nat.max (arch.dataAlign canon) 1 = 0)
    (hr_norel : arch.dataRelocs real = []) (hc_norel : arch.dataRelocs canon = [])
    (hr_len : (arch.dataBytes real).length = arch.dataSize real)
    (hc_len : (arch.dataBytes canon).length = arch.dataSize canon)
    (hsub : off + arch.dataSize canon ≤ arch.dataSize real)
    (hbytes : ((arch.dataBytes real).drop off).take (arch.dataSize canon) = arch.dataBytes canon) :
    L.Entails (RODataAtomLoadedG arch real pl₁) (RODataAtomLoadedG arch canon pl₂) := by
  unfold RODataAtomLoadedG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hreal => ?_
  have hb := dataAtomRealizesSliceFor_bounds hreal
  rw [dataAtomRealizesSliceFor_noRelocs_eq hreal hr_norel hr_len]
  have hpts : L.Entails (L.ptsTo (pl₁.atomAddr (arch.dataId real)) .discarded (arch.dataBytes real))
      (L.ptsTo (pl₁.atomAddr (arch.dataId real) + BitVec.ofNat 64 off) .discarded
        (((arch.dataBytes real).drop off).take (arch.dataSize canon))) :=
    ptsTo_slice_ro_pers off (arch.dataSize canon) (by omega)
  rw [hbytes, ← haddr] at hpts
  have htoNat : (pl₂.atomAddr (arch.dataId canon)).toNat =
      (pl₁.atomAddr (arch.dataId real)).toNat + off := by
    rw [haddr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hal_c : (pl₂.atomAddr (arch.dataId canon)).toNat % Nat.max (arch.dataAlign canon) 1 = 0 := by
    rw [htoNat, Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp
        (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign)
          (Nat.dvd_iff_mod_eq_zero.mpr hb.2.1)),
      hoff_align]; simp
  have hcanon_real : dataAtomRealizesSliceFor arch canon pl₂ (arch.dataBytes canon) = true := by
    unfold dataAtomRealizesSliceFor
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨hc_len, hal_c⟩, by rw [htoNat]; omega⟩,
      dataAtomRealizesBytesFor_noRelocs_self arch canon pl₂ (pl₂.atomAddr (arch.dataId canon))
        hc_norel (arch.dataSize canon) 0 (arch.dataBytes canon) (by omega)⟩
  refine L.entails_trans hpts ?_
  refine L.entails_trans ?_ (L.sepExistsT_intro _ (arch.dataBytes canon))
  exact L.pure_sepConj_intro_left hcanon_real (L.entails_refl _)

theorem RODataAtomLoadedG.pullOff_noRelocs {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {idMap : AtomId → AtomId × Nat} {symMap : String → String}
    {real canon : arch.ObjDataAtom} {pl : LinkPlacement}
    (hid : idMap (arch.dataId canon) = (arch.dataId real, 0))
    (halign : Nat.max (arch.dataAlign real) 1 % Nat.max (arch.dataAlign canon) 1 = 0)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (hr₁ : arch.dataRelocs real = []) (hr₂ : arch.dataRelocs canon = []) :
    L.Entails (RODataAtomLoadedG arch real pl)
      (RODataAtomLoadedG arch canon (pullPlacementOff pl idMap symMap)) :=
  RODataAtomLoadedG.transport halign hsize hbytes (by simp [pullPlacementOff, hid])
    (by rw [hr₁, hr₂]; exact ListForall₂.nil)

theorem RWDataAtomInitG.eq_of_transport {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : arch.dataAlign real = arch.dataAlign canon)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (haddr : pl₁.atomAddr (arch.dataId real) = pl₂.atomAddr (arch.dataId canon))
    (hrels : ListForall₂ (RelocCompatFor arch pl₁ pl₂ (arch.dataId real) (arch.dataId canon))
      (arch.dataRelocs real) (arch.dataRelocs canon)) :
    RWDataAtomInitG (Prop_ := Prop_) arch real pl₁ =
      RWDataAtomInitG (Prop_ := Prop_) arch canon pl₂ := by
  unfold RWDataAtomInitG; rw [haddr]; congr 1; funext slice; congr 2
  unfold dataAtomRealizesSliceFor; dsimp only
  rw [haddr, halign, hsize, hbytes, dataAtomRealizesBytesFor_eq_of_compat hsize hrels]

theorem RWDataAtomInitG.transport {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : Nat.max (arch.dataAlign real) 1 % Nat.max (arch.dataAlign canon) 1 = 0)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (haddr : pl₁.atomAddr (arch.dataId real) = pl₂.atomAddr (arch.dataId canon))
    (hrels : ListForall₂ (RelocCompatFor arch pl₁ pl₂ (arch.dataId real) (arch.dataId canon))
      (arch.dataRelocs real) (arch.dataRelocs canon)) :
    L.Entails (RWDataAtomInitG arch real pl₁) (RWDataAtomInitG arch canon pl₂) := by
  unfold RWDataAtomInitG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hreal => ?_
  refine L.entails_trans ?_ (L.sepExistsT_intro _ slice)
  exact L.pure_sepConj_intro_left
    (dataAtomRealizesSliceFor_imp_of_compat halign hsize hbytes haddr hrels hreal)
    (by rw [haddr]; exact L.entails_refl _)

theorem RWDataAtomInitG.retag {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : arch.dataId real = idMap (arch.dataId canon))
    (hshift0 : addrShift (arch.dataId canon) = 0#64)
    (halign : Nat.max (arch.dataAlign real) 1 % Nat.max (arch.dataAlign canon) 1 = 0)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (hrels : arch.dataRelocs real =
      (arch.dataRelocs canon).map (remapRelocFor arch idMap symMap addrShift 0)) :
    L.Entails (RWDataAtomInitG arch real pl)
      (RWDataAtomInitG arch canon (pullPlacement pl idMap symMap addrShift)) :=
  RWDataAtomInitG.transport halign hsize hbytes (by simp [pullPlacement, hid, hshift0])
    (forall₂_relocCompatFor_remap0 arch pl idMap symMap addrShift hid hshift0 hrels)

theorem RWDataAtomInitG.retag0 {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : arch.dataId real = idMap (arch.dataId canon))
    (halign : Nat.max (arch.dataAlign real) 1 % Nat.max (arch.dataAlign canon) 1 = 0)
    (hsize : arch.dataSize real = arch.dataSize canon)
    (hbytes : arch.dataBytes real = arch.dataBytes canon)
    (hrels : arch.dataRelocs real =
      (arch.dataRelocs canon).map (remapReloc0For arch idMap symMap)) :
    L.Entails (RWDataAtomInitG arch real pl)
      (RWDataAtomInitG arch canon (pullPlacement0 pl idMap symMap)) := by
  rw [← pullPlacement_zero_eq]
  exact RWDataAtomInitG.retag hid rfl halign hsize hbytes
    (by rw [hrels]; exact List.map_congr_left fun r _ => (remapRelocFor_zero_eq arch idMap symMap r).symm)

theorem BssDataAtomInitG.eq_of_transport {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (haddr : pl₁.atomAddr (arch.dataId real) = pl₂.atomAddr (arch.dataId canon))
    (hsize : arch.dataSize real = arch.dataSize canon) :
    BssDataAtomInitG (Prop_ := Prop_) arch real pl₁ =
      BssDataAtomInitG (Prop_ := Prop_) arch canon pl₂ := by
  unfold BssDataAtomInitG; rw [haddr, hsize]

theorem BssDataAtomInitG.retag {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : arch.dataId real = idMap (arch.dataId canon))
    (hshift0 : addrShift (arch.dataId canon) = 0#64)
    (hsize : arch.dataSize real = arch.dataSize canon) :
    L.Entails (BssDataAtomInitG arch real pl)
      (BssDataAtomInitG arch canon (pullPlacement pl idMap symMap addrShift)) :=
  IpmLogic.entails_of_eq (BssDataAtomInitG.eq_of_transport (by simp [pullPlacement, hid, hshift0]) hsize)

theorem BssDataAtomInitG.retag0 {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {real canon : arch.ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : arch.dataId real = idMap (arch.dataId canon))
    (hsize : arch.dataSize real = arch.dataSize canon) :
    L.Entails (BssDataAtomInitG arch real pl)
      (BssDataAtomInitG arch canon (pullPlacement0 pl idMap symMap)) :=
  IpmLogic.entails_of_eq (BssDataAtomInitG.eq_of_transport (by simp [pullPlacement0, hid]) hsize)

theorem GotSlotFrozenG.transport {Prop_ : Type} [L : IpmLogic Prop_]
    {pl₁ pl₂ : LinkPlacement} {tgt₁ tgt₂ : TargetRef}
    (hgot : pl₁.gotSlot tgt₁ = pl₂.gotSlot tgt₂) (htgt : pl₁.targetBase tgt₁ = pl₂.targetBase tgt₂) :
    L.Entails (GotSlotFrozenG pl₁ tgt₁) (GotSlotFrozenG pl₂ tgt₂) := by
  unfold GotSlotFrozenG; rw [hgot, htgt]; exact L.entails_refl _

theorem GotSlotFrozenG.pull {Prop_ : Type} [L : IpmLogic Prop_]
    {pl : LinkPlacement} {idMap : AtomId → AtomId}
    {symMap : String → String} {addrShift : AtomId → BitVec 64}
    {tgtReal tgtCanon : TargetRef}
    (htgt : tgtReal = remapTarget idMap symMap tgtCanon)
    (hshift0 : targetAddrShift addrShift tgtCanon = 0) :
    L.Entails (GotSlotFrozenG pl tgtReal)
      (GotSlotFrozenG (pullPlacement pl idMap symMap addrShift) tgtCanon) := by
  subst htgt
  refine GotSlotFrozenG.transport rfl ?_
  cases tgtCanon with
  | sym _ _ => rfl
  | atom id secOff =>
    have hs : addrShift id = 0#64 := by
      have hi : (addrShift id).toInt = (0#64 : BitVec 64).toInt := hshift0
      exact BitVec.eq_of_toInt_eq hi
    simp [LinkPlacement.targetBase, pullPlacement, hs]

theorem GotSlotFrozenG.pull0 {Prop_ : Type} [L : IpmLogic Prop_]
    {pl : LinkPlacement} {idMap : AtomId → AtomId}
    {symMap : String → String} {tgtReal tgtCanon : TargetRef}
    (htgt : tgtReal = remapTarget idMap symMap tgtCanon) :
    L.Entails (GotSlotFrozenG pl tgtReal)
      (GotSlotFrozenG (pullPlacement0 pl idMap symMap) tgtCanon) := by
  subst htgt
  exact GotSlotFrozenG.transport rfl (pullPlacement0_targetBase pl idMap symMap tgtCanon).symm

theorem GotSlotFrozenG.pullOff {Prop_ : Type} [L : IpmLogic Prop_]
    {pl : LinkPlacement} {idMap : AtomId → AtomId × Nat}
    {symMap : String → String} {tgtReal tgtCanon : TargetRef}
    (htgt : tgtReal = remapTargetOff idMap symMap tgtCanon) :
    L.Entails (GotSlotFrozenG pl tgtReal)
      (GotSlotFrozenG (pullPlacementOff pl idMap symMap) tgtCanon) := by
  subst htgt
  exact GotSlotFrozenG.transport rfl (pullPlacementOff_targetBase pl idMap symMap tgtCanon).symm

theorem VeneerLoadedG.transport {Prop_ : Type} [L : IpmLogic Prop_]
    {veneerRealizes : BitVec 64 → BitVec 64 → List (BitVec 8) → Bool}
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    {v₁ v₂ t₁ t₂ : BitVec 64} (hv : v₁ = v₂) (ht : t₁ = t₂) :
    L.Entails (VeneerLoadedG veneerRealizes codeAt v₁ t₁)
      (VeneerLoadedG veneerRealizes codeAt v₂ t₂) := by
  rw [hv, ht]; exact L.entails_refl _

end AtomSep.ObjLink

end
