/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.PlacementTransportCore
public import ProofLib.Process.ElfInitWorldCore
import ProofLib.Pure.Bytes

/-!
# Architecture-Neutral Per-Atom Separation-Logic Core & Lookup Trees (`ProofLib.Core.ObjUnitCore`)

- **Layer / Role**: Untrusted, ISA-agnostic object-atom separation-logic foundation
  (`ProofLib.Core`, zero ISA-specific and zero `Iris` imports).
- **Purpose & Key Exports**:
  1. Direct-branch placement target helpers (`LinkPlacement.callTarget`,
     `LinkPlacement.callTargetAddend`) and `@[simp]` lemmas.
  2. Generic `[IpmLogic Prop_]` object-atom predicates (`CodeAtomRangeLoadedG`, `CodeWordAtG`,
     `CodeSingleRelocAtG`), reusing `CodeAtomLoadedG`, `RODataAtomLoadedG`, `RWDataAtomInitG`,
     `BssDataAtomInitG`, `GotSlotFrozenG`, and `VeneerLoadedG` from
     `ProofLib.Object.PlacementTransportCore`, together with `IsPersistent` instances.
  3. Generic `ElfInitWorldOps` `memPool` realization bridges (`CodeAtomLoadedG.of_phdrAndRealizes`,
     `CodeAtomLoadedG.of_phdrSliceTakeExact`, `RODataAtomLoadedG.of_checkPhdrSlice_pure`,
     `RODataAtomLoadedG.of_checkPhdrSlice`, `RODataAtomLoadedG.of_phdrRw_freeze`,
     `RWDataAtomInitG.of_phdrAndRealizes`, `BssDataAtomInitG.of_checkPhdrBss`,
     `GotSlotFrozenG.of_phdr_ro`, `GotSlotFrozenG.of_phdr_rw`, `VeneerLoadedG.of_phdr_rx`) and
     subslice extraction (`codeAt_subslice_core`, `ptsTo_discarded_subslice_core`).
  4. Generic data-atom realization uniqueness (`dataAtomRealizesBytesFor_unique`,
     `dataAtomRealizesSliceFor_unique`), COMDAT/shared `.rodata` subslice bridges
     (`RODataAtomLoadedG.of_subslice`, `roDataAtomLoadedG_{bounds,noRelocs,extract_slice,read_byte}`),
     and placement rebinding / dead-symbol masking congruence lemmas.
  5. Balanced $O(\log K)$ word-lookup tree (`CodeWordTree`, `CodeWordTree.ValidFor`,
     `verifyCodeWordTreeFor`, `CodeWordTree.validFor_lookup_props`,
     `CodeWordTree.codeWordAtG_of_lookup`) and $O(N)$-check / $O(\log K)$-lookup byte partition
     tree (`BytesPartTree`, `BytesPartTree.check`, `BytesPartTree.lookup`,
     `BytesPartTree.lookupSpan`, `BytesPartTree.sliceSpan_of_check`, `BytesPartTree.slice_of_check`).
-/

set_option autoImplicit false

public section

namespace AtomSep.ObjLink

open AsmCore AsmCore.Process ElfInitWorldCore AtomSep AtomSep.IPM

/-! ## 1. Placement Target Helpers (`LinkPlacement.callTarget`, `callTargetAddend`) -/

/-- Effective direct-branch destination at `(atomId, off)` for zero-addend target `tgt`:
    uses the range-extension veneer `pl.veneerAt atomId off` when present, or `pl.targetBase tgt`
    otherwise. -/
@[expose] def LinkPlacement.callTarget (pl : LinkPlacement) (atomId : AtomId) (off : Nat)
    (tgt : TargetRef) : BitVec 64 :=
  (pl.veneerAt atomId off).getD (pl.targetBase tgt)

@[simp] theorem LinkPlacement.callTarget_of_veneerAt_none (pl : LinkPlacement) (atomId : AtomId)
    (off : Nat) (tgt : TargetRef) (h : pl.veneerAt atomId off = none) :
    pl.callTarget atomId off tgt = pl.targetBase tgt := by
  simp [LinkPlacement.callTarget, h]

@[simp] theorem LinkPlacement.callTarget_of_veneerAt_some (pl : LinkPlacement) (atomId : AtomId)
    (off : Nat) (tgt : TargetRef) (v : BitVec 64) (h : pl.veneerAt atomId off = some v) :
    pl.callTarget atomId off tgt = v := by
  simp [LinkPlacement.callTarget, h]

@[simp] theorem LinkPlacement.resolveTarget_zero (pl : LinkPlacement) (tgt : TargetRef) :
    pl.resolveTarget tgt 0 = pl.targetBase tgt := by
  unfold LinkPlacement.resolveTarget
  have hz : BitVec.ofInt 64 0 = 0#64 := rfl
  rw [hz, BitVec.add_zero]

/-- Effective direct-branch destination at `(atomId, off)` for target `tgt` with signed
    `addend`: uses the range-extension veneer `pl.veneerAt atomId off` when present, or
    `pl.resolveTarget tgt addend` otherwise. -/
@[expose] def LinkPlacement.callTargetAddend (pl : LinkPlacement) (atomId : AtomId) (off : Nat)
    (tgt : TargetRef) (addend : Int) : BitVec 64 :=
  (pl.veneerAt atomId off).getD (pl.resolveTarget tgt addend)

@[simp] theorem LinkPlacement.callTargetAddend_zero (pl : LinkPlacement) (atomId : AtomId)
    (off : Nat) (tgt : TargetRef) :
    pl.callTargetAddend atomId off tgt 0 = pl.callTarget atomId off tgt := by
  simp [LinkPlacement.callTargetAddend, LinkPlacement.callTarget]

@[simp] theorem LinkPlacement.callTargetAddend_noVeneer (pl : LinkPlacement) (atomId : AtomId)
    (off : Nat) (tgt : TargetRef) (addend : Int) (h : pl.veneerAt atomId off = none) :
    pl.callTargetAddend atomId off tgt addend = pl.resolveTarget tgt addend := by
  simp [LinkPlacement.callTargetAddend, h]

@[simp] theorem LinkPlacement.callTargetAddend_veneer (pl : LinkPlacement) (atomId : AtomId)
    (off : Nat) (tgt : TargetRef) (addend : Int) (v : BitVec 64)
    (h : pl.veneerAt atomId off = some v) :
    pl.callTargetAddend atomId off tgt addend = v := by
  simp [LinkPlacement.callTargetAddend, h]

@[simp] theorem LinkPlacement.targetBase_atom_zero (pl : LinkPlacement) (id : AtomId) :
    pl.targetBase (.atom id 0) = pl.atomAddr id := by
  simp [LinkPlacement.targetBase]

/-! ## 2. Generic `[IpmLogic Prop_]` Per-Atom Predicates & Persistence Instances -/

/-- Architecture-neutral range-local executable code-atom ownership `[startOff, endOff)` at
    `pl.atomAddr (arch.codeId atom) + BitVec.ofNat 64 startOff` over any `IpmLogic Prop_`. -/
@[expose] def CodeAtomRangeLoadedG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK)
    (codeRangeRealizes : arch.CodeAtom → LinkPlacement → Nat → Nat → List (BitVec 8) → Bool)
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    (atom : arch.CodeAtom) (pl : LinkPlacement) (startOff endOff : Nat) : Prop_ :=
  L.sepExistsT fun subSlice =>
    L.sepConj (L.pure (codeRangeRealizes atom pl startOff endOff subSlice = true))
      (codeAt (pl.atomAddr (arch.codeId atom) + BitVec.ofNat 64 startOff) subSlice)

/-- Architecture-neutral single 4-byte-aligned literal instruction word `w0` at
    `pl.atomAddr atomId + off`. -/
@[expose] def CodeWordAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    (atomId : AtomId) (pl : LinkPlacement) (off : Nat) (w0 : BitVec 32) : Prop_ :=
  let pc := pl.atomAddr atomId + BitVec.ofNat 64 off
  L.sepConj (L.pure (pc.toNat % 4 = 0)) (codeAt pc (AsmCore.leBytes32 w0))

/-- Architecture-neutral single 4-byte-aligned relocated instruction word realizing `(w0, r)` at
    `pl.atomAddr atomId + off`. -/
@[expose] def CodeSingleRelocAtG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK)
    (singleRelocProp :
      AtomId → LinkPlacement → BitVec 64 → Nat → BitVec 32 → BitVec 32 → arch.RelocSite → Prop)
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    (atomId : AtomId) (pl : LinkPlacement) (off : Nat) (w0 : BitVec 32)
    (r : arch.RelocSite) : Prop_ :=
  let pc := pl.atomAddr atomId + BitVec.ofNat 64 off
  L.sepExistsT fun wElf =>
    L.sepConj (L.pure (singleRelocProp atomId pl pc off w0 wElf r ∧ pc.toNat % 4 = 0))
      (codeAt pc (AsmCore.leBytes32 wElf))

/-- Persistence of `Type 0` existential quantification (`L.sepExistsT`) when every fiber is
    persistent. -/
theorem persistent_sepExistsT {Prop_ α : Type} [L : IpmLogic Prop_] {Φ : α → Prop_}
    (h : ∀ x, L.Persistent (Φ x)) :
    L.Persistent (L.sepExistsT Φ) := by
  refine L.persistent_of_pers_eq (L.sepExistsT Φ) ?_
  refine L.entails_antisymm (L.pers_elim _) ?_
  refine L.sepExistsT_elim fun x => ?_
  rw [← L.pers_eq_self (Φ x) (h x)]
  exact L.pers_mono (L.sepExistsT_intro Φ x)

instance instIsPersistentRODataAtomLoadedG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement) :
    IsPersistent (L := L) (RODataAtomLoadedG arch atom pl) where
  persistent :=
    persistent_sepExistsT fun slice =>
      (instIsPersistentSepConj
        (L.pure (dataAtomRealizesSliceFor arch atom pl slice = true))
        (L.ptsTo (pl.atomAddr (arch.dataId atom)) .discarded slice)).persistent

instance instIsPersistentGotSlotFrozenG {Prop_ : Type} [L : IpmLogic Prop_]
    (pl : LinkPlacement) (tgt : TargetRef) :
    IsPersistent (L := L) (GotSlotFrozenG pl tgt) where
  persistent := L.ptsTo_discarded_pers (pl.gotSlot tgt) (AsmCore.Obj.bytesLE 8 (pl.targetBase tgt))

instance instIsPersistentCodeAtomLoadedG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK)
    (codeRealizes : arch.CodeAtom → LinkPlacement → List (BitVec 8) → Bool)
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    [hcode : ∀ a bs, IsPersistent (L := L) (codeAt a bs)]
    (atom : arch.CodeAtom) (pl : LinkPlacement) :
    IsPersistent (L := L) (CodeAtomLoadedG arch codeRealizes codeAt atom pl) where
  persistent :=
    persistent_sepExistsT fun slice =>
      (instIsPersistentSepConj
        (L.pure (codeRealizes atom pl slice = true))
        (codeAt (pl.atomAddr (arch.codeId atom)) slice)).persistent

instance instIsPersistentCodeAtomRangeLoadedG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK)
    (codeRangeRealizes : arch.CodeAtom → LinkPlacement → Nat → Nat → List (BitVec 8) → Bool)
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    [hcode : ∀ a bs, IsPersistent (L := L) (codeAt a bs)]
    (atom : arch.CodeAtom) (pl : LinkPlacement) (startOff endOff : Nat) :
    IsPersistent (L := L) (CodeAtomRangeLoadedG arch codeRangeRealizes codeAt atom pl startOff endOff) where
  persistent :=
    persistent_sepExistsT fun subSlice =>
      (instIsPersistentSepConj
        (L.pure (codeRangeRealizes atom pl startOff endOff subSlice = true))
        (codeAt (pl.atomAddr (arch.codeId atom) + BitVec.ofNat 64 startOff) subSlice)).persistent

instance instIsPersistentVeneerLoadedG {Prop_ : Type} [L : IpmLogic Prop_]
    (veneerRealizes : BitVec 64 → BitVec 64 → List (BitVec 8) → Bool)
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    [hcode : ∀ a bs, IsPersistent (L := L) (codeAt a bs)]
    (veneerAddr targetAddr : BitVec 64) :
    IsPersistent (L := L) (VeneerLoadedG veneerRealizes codeAt veneerAddr targetAddr) where
  persistent :=
    persistent_sepExistsT fun slice =>
      (instIsPersistentSepConj
        (L.pure (veneerRealizes veneerAddr targetAddr slice = true))
        (codeAt veneerAddr slice)).persistent

instance instIsPersistentCodeWordAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    [hcode : ∀ a bs, IsPersistent (L := L) (codeAt a bs)]
    (atomId : AtomId) (pl : LinkPlacement) (off : Nat) (w0 : BitVec 32) :
    IsPersistent (L := L) (CodeWordAtG codeAt atomId pl off w0) where
  persistent :=
    (instIsPersistentSepConj
      (L.pure ((pl.atomAddr atomId + BitVec.ofNat 64 off).toNat % 4 = 0))
      (codeAt (pl.atomAddr atomId + BitVec.ofNat 64 off) (AsmCore.leBytes32 w0))).persistent

instance instIsPersistentCodeSingleRelocAtG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK)
    (singleRelocProp :
      AtomId → LinkPlacement → BitVec 64 → Nat → BitVec 32 → BitVec 32 → arch.RelocSite → Prop)
    (codeAt : BitVec 64 → List (BitVec 8) → Prop_)
    [hcode : ∀ a bs, IsPersistent (L := L) (codeAt a bs)]
    (atomId : AtomId) (pl : LinkPlacement) (off : Nat) (w0 : BitVec 32)
    (r : arch.RelocSite) :
    IsPersistent (L := L) (CodeSingleRelocAtG arch singleRelocProp codeAt atomId pl off w0 r) where
  persistent :=
    persistent_sepExistsT fun wElf =>
      (instIsPersistentSepConj
        (L.pure (singleRelocProp atomId pl (pl.atomAddr atomId + BitVec.ofNat 64 off) off w0 wElf r ∧
          (pl.atomAddr atomId + BitVec.ofNat 64 off).toNat % 4 = 0))
        (codeAt (pl.atomAddr atomId + BitVec.ofNat 64 off) (AsmCore.leBytes32 wElf))).persistent

/-! ## 3. Subslice Extraction & `memPool` Realization Bridges (`ElfInitWorldOps`) -/

theorem addr_add_nat_assoc_core (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Extract a contiguous subslice `sliceAt (base + off) ((bs.drop off).take len)` from any
    append-splitting byte-slice predicate `sliceAt base bs` whenever `off + len ≤ bs.length ≤ 2 ^ 64`. -/
theorem codeAt_subslice_core {Prop_ : Type} [L : IpmLogic Prop_]
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    (happend : ∀ {base : BitVec 64} {bs1 bs2 : List (BitVec 8)},
      bs1.length + bs2.length ≤ 2 ^ 64 →
      codeAt base (bs1 ++ bs2) =
        L.sepConj (codeAt base bs1) (codeAt (base + BitVec.ofNat 64 bs1.length) bs2))
    {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hsub : off + len ≤ bs.length) (hbound : bs.length ≤ 2 ^ 64) :
    L.Entails (codeAt base bs) (codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take len)) := by
  have hsplit := AtomSep.Pure.split_slice_three (bs := bs) (off := off) (len := len) hsub
  unfold AtomSep.Pure.readSlice at hsplit
  have hlen_take : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen_mid : ((bs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have hlen_drop : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  have h12 : (bs.take off ++ (bs.drop off).take len).length +
      (bs.drop (off + len)).length ≤ 2 ^ 64 := by
    rw [List.length_append, hlen_take, hlen_mid, hlen_drop]; omega
  have h1 : (bs.take off).length + ((bs.drop off).take len).length ≤ 2 ^ 64 := by
    rw [hlen_take, hlen_mid]; omega
  have heq : codeAt base bs =
      L.sepConj
        (L.sepConj (codeAt base (bs.take off))
          (codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take len)))
        (codeAt (base + BitVec.ofNat 64 (off + len)) (bs.drop (off + len))) := by
    conv => lhs; rw [hsplit]
    rw [happend h12, happend h1, hlen_take]
    simp [List.length_append, hlen_take, hlen_mid]
  exact L.entails_trans (IpmLogic.entails_of_eq heq)
    (L.entails_trans (L.sepConj_elim_left _ _) (IpmLogic.sepConj_elim_right _ _))

/-- Extract a persistent subslice `L.ptsTo (base + off) .discarded ((bs.drop off).take len)` from
    `L.ptsTo base .discarded bs` whenever `off + len ≤ bs.length ≤ 2 ^ 64`. -/
theorem ptsTo_discarded_subslice_core {Prop_ : Type} [L : IpmLogic Prop_]
    {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hsub : off + len ≤ bs.length) (hbound : bs.length ≤ 2 ^ 64) :
    L.Entails (L.ptsTo base .discarded bs)
      (L.ptsTo (base + BitVec.ofNat 64 off) .discarded ((bs.drop off).take len)) :=
  codeAt_subslice_core (codeAt := fun a s => L.ptsTo a .discarded s)
    (fun h => L.ptsTo_append h) hsub hbound

/-- Extract a single 32-bit little-endian word slice from `codeAt base slice` at `off`. -/
theorem codeAt_word_of_slice_core {Prop_ : Type} [L : IpmLogic Prop_]
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    (happend : ∀ {base : BitVec 64} {bs1 bs2 : List (BitVec 8)},
      bs1.length + bs2.length ≤ 2 ^ 64 →
      codeAt base (bs1 ++ bs2) =
        L.sepConj (codeAt base bs1) (codeAt (base + BitVec.ofNat 64 bs1.length) bs2))
    {base : BitVec 64} {slice : List (BitVec 8)} {off : Nat}
    (hsub : off + 4 ≤ slice.length) (hbound : slice.length ≤ 2 ^ 64) :
    L.Entails (codeAt base slice)
      (codeAt (base + BitVec.ofNat 64 off) (AsmCore.leBytes32 (AsmCore.word32OfBytesLE slice off))) := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE hsub]
  exact codeAt_subslice_core happend hsub hbound

/-- Extract a single 32-bit little-endian word slice from `codeAt (base + startOff) subSlice` at `off`. -/
theorem codeAt_word_of_subSlice_core {Prop_ : Type} [L : IpmLogic Prop_]
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    (happend : ∀ {base : BitVec 64} {bs1 bs2 : List (BitVec 8)},
      bs1.length + bs2.length ≤ 2 ^ 64 →
      codeAt base (bs1 ++ bs2) =
        L.sepConj (codeAt base bs1) (codeAt (base + BitVec.ofNat 64 bs1.length) bs2))
    {base : BitVec 64} {subSlice : List (BitVec 8)} {startOff off : Nat}
    (hstart : startOff ≤ off) (hsub : (off - startOff) + 4 ≤ subSlice.length)
    (hbound : subSlice.length ≤ 2 ^ 64) :
    L.Entails (codeAt (base + BitVec.ofNat 64 startOff) subSlice)
      (codeAt (base + BitVec.ofNat 64 off)
        (AsmCore.leBytes32 (AsmCore.word32OfBytesLE subSlice (off - startOff)))) := by
  have hc := codeAt_word_of_slice_core (codeAt := codeAt) @happend (base := base + BitVec.ofNat 64 startOff)
    (slice := subSlice) (off := off - startOff) hsub hbound
  rwa [addr_add_nat_assoc_core, Nat.add_sub_of_le hstart] at hc

/-- Realize `CodeAtomLoadedG arch codeRealizes W.codeAt atom pl` from `W.memPool` via
    `phdrMapsFileSliceFor ... 5 2 = true` and `codeRealizes atom pl slice = true`. -/
theorem CodeAtomLoadedG.of_phdrAndRealizes {Prop_ RK : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {arch : RelocArch RK}
    {codeRealizes : arch.CodeAtom → LinkPlacement → List (BitVec 8) → Bool}
    {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : arch.CodeAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take (arch.codeBytes atom).length)
    (hphdr : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff (pl.atomAddr (arch.codeId atom))
      (arch.codeBytes atom).length 5 2 = true)
    (hreal : codeRealizes atom pl slice = true) :
    L.Entails (W.memPool m (addrRangeDomCore (pl.atomAddr (arch.codeId atom)) (arch.codeBytes atom).length))
      (CodeAtomLoadedG arch codeRealizes W.codeAt atom pl) := by
  have hpool := memPool_of_phdrMapsFileSlice_rx_core W hparse hmem hhdr hslice hphdr
  refine L.entails_trans (IpmLogic.entails_of_eq hpool) ?_
  refine L.entails_trans (L.sepConj_elim_left _ _) ?_
  unfold CodeAtomLoadedG
  refine L.entails_trans ?_ (L.sepExistsT_intro _ slice)
  exact L.pure_sepConj_intro_left hreal (L.entails_refl _)

/-- Realize `CodeAtomLoadedG arch codeRealizes W.codeAt atom pl` from `W.memPool` when
    `phdrMapsFileSliceFor` uses the header-derived `e_phnum = listReadU16LE hdrBytes 56`. -/
theorem CodeAtomLoadedG.of_phdrSliceTakeExact {Prop_ RK : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {arch : RelocArch RK}
    {codeRealizes : arch.CodeAtom → LinkPlacement → List (BitVec 8) → Bool}
    {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : arch.CodeAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take (arch.codeBytes atom).length)
    (hphdr : phdrMapsFileSliceFor eMachine hdrBytes (AsmCore.Process.listReadU16LE hdrBytes 56)
      fileOff (pl.atomAddr (arch.codeId atom)) (arch.codeBytes atom).length 5 2 = true)
    (hreal : codeRealizes atom pl slice = true) :
    L.Entails (W.memPool m (addrRangeDomCore (pl.atomAddr (arch.codeId atom)) (arch.codeBytes atom).length))
      (CodeAtomLoadedG arch codeRealizes W.codeAt atom pl) := by
  obtain ⟨hhdr_len, hphdr_exact⟩ := phdrMapsFileSlice_take_exact_for hphdr
  let nHdr := AsmCore.Process.listReadU16LE hdrBytes 56
  have htake_eq : hdrBytes.take (64 + 56 * nHdr) = elfBytes.take (64 + 56 * nHdr) := by
    have hhdr_len' : (elfBytes.take (64 + 56 * ePhnum)).length ≥ 64 + 56 * nHdr := by
      rw [← hhdr]; exact hhdr_len
    have hle : 64 + 56 * nHdr ≤ 64 + 56 * ePhnum := by
      rw [List.length_take] at hhdr_len'
      omega
    rw [hhdr, List.take_take, Nat.min_eq_left hle]
  exact CodeAtomLoadedG.of_phdrAndRealizes W hparse hmem htake_eq hslice hphdr_exact hreal

/-- Pure entailment realizing `RODataAtomLoadedG arch atom pl` from `W.memPool` via
    `checkPhdrSliceRODataAtomFor` (handles both `Perm.ro` and `--no-rosegment` `Perm.rx`). -/
theorem RODataAtomLoadedG.of_checkPhdrSlice_pure {Prop_ RK : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {arch : RelocArch RK} {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take (arch.dataSize atom))
    (hcheck : checkPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl slice = true) :
    L.Entails (W.memPool m (addrRangeDomCore (pl.atomAddr (arch.dataId atom)) (arch.dataSize atom)))
      (RODataAtomLoadedG arch atom pl) := by
  obtain ⟨_, _, _, hlen_eq, hreal, _, hpt⟩ :=
    checkPhdrSliceRODataAtomFor_sound hparse hmem hhdr hslice hcheck
  have hbounds := dataAtomRealizesSliceFor_bounds hreal
  have hlen64 : slice.length ≤ 2 ^ 64 := by omega
  have hpool : L.Entails (W.memPool m (addrRangeDomCore (pl.atomAddr (arch.dataId atom)) (arch.dataSize atom)))
      (L.ptsTo (pl.atomAddr (arch.dataId atom)) .discarded slice) := by
    rw [← hlen_eq]
    exact memPool_range_ro_or_rx_core W m slice (pl.atomAddr (arch.dataId atom)) hlen64 (fun i hi => by
      have hi' : i < arch.dataSize atom := by omega
      have h := hpt i hi'
      exact ⟨h.1, h.2.2.1, h.2.2.2⟩)
  refine L.entails_trans hpool ?_
  unfold RODataAtomLoadedG
  refine L.entails_trans ?_ (L.sepExistsT_intro _ slice)
  exact L.pure_sepConj_intro_left hreal (L.entails_refl _)

/-- Basic-update form realizing `L.bupd (RODataAtomLoadedG arch atom pl)` from `W.memPool` via
    `checkPhdrSliceRODataAtomFor`. -/
theorem RODataAtomLoadedG.of_checkPhdrSlice {Prop_ RK : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {arch : RelocArch RK} {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take (arch.dataSize atom))
    (hcheck : checkPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl slice = true) :
    L.Entails (W.memPool m (addrRangeDomCore (pl.atomAddr (arch.dataId atom)) (arch.dataSize atom)))
      (L.bupd (RODataAtomLoadedG arch atom pl)) :=
  L.entails_trans
    (RODataAtomLoadedG.of_checkPhdrSlice_pure W hparse hmem hhdr hslice hcheck)
    (L.bupd_intro _)

/-- Realize `L.bupd (RODataAtomLoadedG arch atom pl)` when `.data.rel.ro` sits in a `PF_R | PF_W`
    segment (`wantFlags = 6, forbidFlags = 1`), freezing `L.ptsTo .full` via `L.ptsTo_persist`. -/
theorem RODataAtomLoadedG.of_phdrRw_freeze {Prop_ RK : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {arch : RelocArch RK} {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take (arch.dataSize atom))
    (hphdr : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff (pl.atomAddr (arch.dataId atom))
      (arch.dataSize atom) 6 1 = true)
    (hreal : dataAtomRealizesSliceFor arch atom pl slice = true) :
    L.Entails (W.memPool m (addrRangeDomCore (pl.atomAddr (arch.dataId atom)) (arch.dataSize atom)))
      (L.bupd (RODataAtomLoadedG arch atom pl)) := by
  have hpool := memPool_of_phdrMapsFileSlice_rw_core W hparse hmem hhdr hslice hphdr
  refine L.entails_trans (IpmLogic.entails_of_eq hpool) ?_
  refine L.entails_trans (L.ptsTo_persist (pl.atomAddr (arch.dataId atom)) .full slice) (L.bupd_mono ?_)
  unfold RODataAtomLoadedG
  refine L.entails_trans ?_ (L.sepExistsT_intro _ slice)
  exact L.pure_sepConj_intro_left hreal (L.entails_refl _)

/-- Realize `RWDataAtomInitG arch atom pl` from `W.memPool` via `phdrMapsFileSliceFor ... 6 1 = true`
    and `dataAtomRealizesSliceFor arch atom pl slice = true`. -/
theorem RWDataAtomInitG.of_phdrAndRealizes {Prop_ RK : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {arch : RelocArch RK} {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take (arch.dataSize atom))
    (hphdr : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff (pl.atomAddr (arch.dataId atom))
      (arch.dataSize atom) 6 1 = true)
    (hreal : dataAtomRealizesSliceFor arch atom pl slice = true) :
    L.Entails (W.memPool m (addrRangeDomCore (pl.atomAddr (arch.dataId atom)) (arch.dataSize atom)))
      (RWDataAtomInitG arch atom pl) := by
  have hpool := memPool_of_phdrMapsFileSlice_rw_core W hparse hmem hhdr hslice hphdr
  refine L.entails_trans (IpmLogic.entails_of_eq hpool) ?_
  unfold RWDataAtomInitG
  refine L.entails_trans ?_ (L.sepExistsT_intro _ slice)
  exact L.pure_sepConj_intro_left hreal (L.entails_refl _)

/-- Realize `BssDataAtomInitG arch atom pl` from `W.memPool` via `checkPhdrBssDataAtomFor`. -/
theorem BssDataAtomInitG.of_checkPhdrBss {Prop_ RK : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {arch : RelocArch RK} {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hcheck : checkPhdrBssDataAtomFor arch hdrBytes atom pl = true) :
    L.Entails (W.memPool m (addrRangeDomCore (pl.atomAddr (arch.dataId atom)) (arch.dataSize atom)))
      (BssDataAtomInitG arch atom pl) := by
  obtain ⟨_, _, _, hpt⟩ := checkPhdrBssDataAtomFor_sound hparse hmem hhdr hcheck
  have hsz_bound : arch.dataSize atom ≤ 2 ^ 48 := by
    unfold checkPhdrBssDataAtomFor at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    omega
  have hlen_rep : (List.replicate (arch.dataSize atom) (0#8)).length = arch.dataSize atom :=
    List.length_replicate
  have hpool : W.memPool m (addrRangeDomCore (pl.atomAddr (arch.dataId atom)) (arch.dataSize atom)) =
      L.ptsTo (pl.atomAddr (arch.dataId atom)) .full (List.replicate (arch.dataSize atom) 0#8) := by
    conv => lhs; rw [← hlen_rep]
    exact W.memPool_range_rw m (pl.atomAddr (arch.dataId atom)) (List.replicate (arch.dataSize atom) 0#8)
      (by rw [hlen_rep]; omega)
      (fun i hi => by
        have hi' : i < arch.dataSize atom := by simpa [hlen_rep] using hi
        have h := hpt i hi'
        refine ⟨h.1, h.2.1, ?_⟩
        rw [List.getElem_replicate]
        exact h.2.2)
  exact IpmLogic.entails_of_eq hpool

/-- Realize `GotSlotFrozenG pl tgt` from `W.memPool` when the GOT slot lies in a read-only segment
    (`wantFlags = 4, forbidFlags = 2`). -/
theorem GotSlotFrozenG.of_phdr_ro {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 4 2 = true)
    (hval : slice = AsmCore.Obj.bytesLE 8 (pl.targetBase tgt)) :
    L.Entails (W.memPool m (addrRangeDomCore (pl.gotSlot tgt) 8))
      (GotSlotFrozenG pl tgt) := by
  have hpool := memPool_of_phdrMapsFileSlice_ro_core W hparse hmem hhdr hslice hphdr
  unfold GotSlotFrozenG
  rw [← hval]
  exact hpool

/-- Realize `L.bupd (GotSlotFrozenG pl tgt)` from `W.memPool` when the GOT slot lies in a
    `PF_R | PF_W` segment (`wantFlags = 6, forbidFlags = 1`), freezing via `L.ptsTo_persist`. -/
theorem GotSlotFrozenG.of_phdr_rw {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_) {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 6 1 = true)
    (hval : slice = AsmCore.Obj.bytesLE 8 (pl.targetBase tgt)) :
    L.Entails (W.memPool m (addrRangeDomCore (pl.gotSlot tgt) 8))
      (L.bupd (GotSlotFrozenG pl tgt)) := by
  have hpool := memPool_of_phdrMapsFileSlice_rw_core W hparse hmem hhdr hslice hphdr
  unfold GotSlotFrozenG
  rw [← hval]
  exact L.entails_trans (IpmLogic.entails_of_eq hpool) (L.ptsTo_persist (pl.gotSlot tgt) .full slice)

/-- Realize `VeneerLoadedG veneerRealizes W.codeAt veneerAddr targetAddr` from `W.memPool` via
    `phdrMapsFileSliceFor ... 5 2 = true` and `veneerRealizes veneerAddr targetAddr slice = true`. -/
theorem VeneerLoadedG.of_phdr_rx {Prop_ : Type} [L : IpmLogic Prop_]
    (W : ElfInitWorldOps Prop_)
    {veneerRealizes : BitVec 64 → BitVec 64 → List (BitVec 8) → Bool}
    {cfg : ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {m : Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat}
    {veneerAddr targetAddr : BitVec 64}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hmem : ElfMemLoadedFor cfg img inputs m)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff veneerAddr len 5 2 = true)
    (hven : veneerRealizes veneerAddr targetAddr slice = true) :
    L.Entails (W.memPool m (addrRangeDomCore veneerAddr len))
      (VeneerLoadedG veneerRealizes W.codeAt veneerAddr targetAddr) := by
  have hpool := memPool_of_phdrMapsFileSlice_rx_core W hparse hmem hhdr hslice hphdr
  refine L.entails_trans (IpmLogic.entails_of_eq hpool) ?_
  refine L.entails_trans (L.sepConj_elim_left _ _) ?_
  unfold VeneerLoadedG
  refine L.entails_trans ?_ (L.sepExistsT_intro _ slice)
  exact L.pure_sepConj_intro_left hven (L.entails_refl _)

/-! ## 4. Data-Atom Uniqueness, Read-Only Extraction, & COMDAT Subslice Bridges -/

/-- `dataAtomRealizesBytesFor` uniquely determines the realized byte suffix at every step. -/
theorem dataAtomRealizesBytesFor_unique {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (fuel off : Nat) (atomRest s1 s2 : List (BitVec 8)),
      s1.length = arch.dataSize atom - off →
      s2.length = arch.dataSize atom - off →
      dataAtomRealizesBytesFor arch atom pl base fuel off atomRest s1 = true →
      dataAtomRealizesBytesFor arch atom pl base fuel off atomRest s2 = true →
      s1 = s2
  | 0, off, _, s1, s2, hs1, hs2, h1, _ => by
    simp only [dataAtomRealizesBytesFor, decide_eq_true_eq] at h1
    have h0 : arch.dataSize atom - off = 0 := by omega
    exact (List.eq_nil_of_length_eq_zero (hs1.trans h0)).trans
      (List.eq_nil_of_length_eq_zero (hs2.trans h0)).symm
  | fuel + 1, off, atomRest, s1, s2, hs1, hs2, h1, h2 => by
    unfold dataAtomRealizesBytesFor at h1 h2
    by_cases hge : off ≥ arch.dataSize atom
    · have h0 : arch.dataSize atom - off = 0 := by omega
      exact (List.eq_nil_of_length_eq_zero (hs1.trans h0)).trans
        (List.eq_nil_of_length_eq_zero (hs2.trans h0)).symm
    · simp only [hge, ↓reduceIte] at h1 h2
      cases hrel : relocSiteAtFor arch (arch.dataRelocs atom) off with
      | none =>
        simp only [hrel, Bool.and_eq_true, beq_iff_eq] at h1 h2
        cases s1 with
        | nil => simp at hs1; omega
        | cons b1 r1 =>
          cases s2 with
          | nil => simp at hs2; omega
          | cons b2 r2 =>
            have hb : b1 = b2 := h1.1.trans h2.1.symm
            have hr : r1 = r2 :=
              dataAtomRealizesBytesFor_unique arch atom pl base fuel (off + 1) atomRest.tail r1 r2
                (by simp at hs1 ⊢; omega) (by simp at hs2 ⊢; omega) h1.2 h2.2
            rw [hb, hr]
      | some r =>
        simp only [hrel] at h1 h2
        cases hk : arch.dataRelocClass (arch.relKind r) with
        | none =>
          simp only [hk] at h1
          contradiction
        | abs64 =>
          simp only [hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
          rcases h1 with ⟨⟨_, htake1⟩, hrec1⟩
          rcases h2 with ⟨⟨_, htake2⟩, hrec2⟩
          have htake : s1.take 8 = s2.take 8 := htake1.trans htake2.symm
          have hdrop : s1.drop 8 = s2.drop 8 :=
            dataAtomRealizesBytesFor_unique arch atom pl base fuel (off + 8) (atomRest.drop 8)
              (s1.drop 8) (s2.drop 8) (by simp; omega) (by simp; omega) hrec1 hrec2
          rw [← List.take_append_drop 8 s1, ← List.take_append_drop 8 s2, htake, hdrop]
        | abs32 =>
          simp only [hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
          rcases h1 with ⟨⟨_, htake1⟩, hrec1⟩
          rcases h2 with ⟨⟨_, htake2⟩, hrec2⟩
          have htake : s1.take 4 = s2.take 4 := htake1.trans htake2.symm
          have hdrop : s1.drop 4 = s2.drop 4 :=
            dataAtomRealizesBytesFor_unique arch atom pl base fuel (off + 4) (atomRest.drop 4)
              (s1.drop 4) (s2.drop 4) (by simp; omega) (by simp; omega) hrec1 hrec2
          rw [← List.take_append_drop 4 s1, ← List.take_append_drop 4 s2, htake, hdrop]
        | prel32 =>
          simp only [hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
          rcases h1 with ⟨⟨⟨_, _⟩, htake1⟩, hrec1⟩
          rcases h2 with ⟨⟨⟨_, _⟩, htake2⟩, hrec2⟩
          have htake : s1.take 4 = s2.take 4 := htake1.trans htake2.symm
          have hdrop : s1.drop 4 = s2.drop 4 :=
            dataAtomRealizesBytesFor_unique arch atom pl base fuel (off + 4) (atomRest.drop 4)
              (s1.drop 4) (s2.drop 4) (by simp; omega) (by simp; omega) hrec1 hrec2
          rw [← List.take_append_drop 4 s1, ← List.take_append_drop 4 s2, htake, hdrop]

/-- `dataAtomRealizesSliceFor arch atom pl` uniquely determines the realized byte slice. -/
theorem dataAtomRealizesSliceFor_unique {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    {s1 s2 : List (BitVec 8)}
    (h1 : dataAtomRealizesSliceFor arch atom pl s1 = true)
    (h2 : dataAtomRealizesSliceFor arch atom pl s2 = true) :
    s1 = s2 := by
  unfold dataAtomRealizesSliceFor at h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  exact dataAtomRealizesBytesFor_unique arch atom pl (pl.atomAddr (arch.dataId atom))
    (arch.dataSize atom) 0 (arch.dataBytes atom) s1 s2 (by omega) (by omega) h1.2 h2.2

/-- Derive `RODataAtomLoadedG arch secondary pl` from a primary `RODataAtomLoadedG arch primary pl`
    covering a shared or suffix-merged read-only slice
    `[primaryBase + off, primaryBase + off + arch.dataSize secondary)`. -/
theorem RODataAtomLoadedG.of_subslice {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {primary secondary : arch.ObjDataAtom} {pl : LinkPlacement}
    {primarySlice : List (BitVec 8)} {off : Nat}
    (hprim : dataAtomRealizesSliceFor arch primary pl primarySlice = true)
    (haddr : pl.atomAddr (arch.dataId secondary) =
      pl.atomAddr (arch.dataId primary) + BitVec.ofNat 64 off)
    (hsub : off + arch.dataSize secondary ≤ arch.dataSize primary)
    (hsec : dataAtomRealizesSliceFor arch secondary pl
      ((primarySlice.drop off).take (arch.dataSize secondary)) = true) :
    L.Entails (RODataAtomLoadedG arch primary pl) (RODataAtomLoadedG arch secondary pl) := by
  unfold RODataAtomLoadedG
  refine L.sepExistsT_elim fun sl => L.pure_sepConj_elim_left fun hsl => ?_
  have heq : sl = primarySlice := dataAtomRealizesSliceFor_unique hsl hprim
  rw [heq]
  have hb := dataAtomRealizesSliceFor_bounds hprim
  have hpts := ptsTo_discarded_subslice_core (Prop_ := Prop_) (base := pl.atomAddr (arch.dataId primary))
    (bs := primarySlice) (off := off) (len := arch.dataSize secondary) (by omega) (by omega)
  rw [← haddr] at hpts
  refine L.entails_trans hpts ?_
  refine L.entails_trans ?_ (L.sepExistsT_intro _ ((primarySlice.drop off).take (arch.dataSize secondary)))
  exact L.pure_sepConj_intro_left hsec (L.entails_refl _)

/-- Alignment and user-space upper-bound facts entailed by `RODataAtomLoadedG arch atom pl`. -/
theorem roDataAtomLoadedG_bounds {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (atom : arch.ObjDataAtom) (pl : LinkPlacement) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.pure ((pl.atomAddr (arch.dataId atom)).toNat % Nat.max (arch.dataAlign atom) 1 = 0 ∧
        (pl.atomAddr (arch.dataId atom)).toNat + arch.dataSize atom ≤ 2 ^ 48)) := by
  unfold RODataAtomLoadedG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hreal => ?_
  have hb := dataAtomRealizesSliceFor_bounds hreal
  exact L.pure_intro ⟨hb.2.1, hb.2.2⟩

/-- When `arch.dataRelocs atom = []` and `(arch.dataBytes atom).length = arch.dataSize atom`,
    `RODataAtomLoadedG arch atom pl` entails `L.ptsTo (pl.atomAddr (arch.dataId atom)) .discarded (arch.dataBytes atom)`. -/
theorem roDataAtomLoadedG_noRelocs {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (hnorel : arch.dataRelocs atom = [])
    (hlen : (arch.dataBytes atom).length = arch.dataSize atom) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom)) .discarded (arch.dataBytes atom)) := by
  unfold RODataAtomLoadedG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hreal => ?_
  rw [dataAtomRealizesSliceFor_noRelocs_eq hreal hnorel hlen]
  exact L.entails_refl _

/-- Extract a subslice of a relocation-free `RODataAtomLoadedG` atom at byte offset `off` and length `len`. -/
theorem roDataAtomLoadedG_extract_slice {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    {off len : Nat}
    (hsub : off + len ≤ arch.dataSize atom)
    (hnorel : arch.dataRelocs atom = [])
    (hlen : (arch.dataBytes atom).length = arch.dataSize atom) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom) + BitVec.ofNat 64 off) .discarded
        (((arch.dataBytes atom).drop off).take len)) := by
  refine L.entails_trans (L.assert_pure_left (roDataAtomLoadedG_bounds arch atom pl)) ?_
  refine L.pure_sepConj_elim_left fun ⟨_, hbound48⟩ => ?_
  refine L.entails_trans (roDataAtomLoadedG_noRelocs hnorel hlen) ?_
  exact ptsTo_discarded_subslice_core (by omega) (by omega)

/-- Extract a single non-relocated byte from `RODataAtomLoadedG arch atom pl`. -/
theorem roDataAtomLoadedG_read_byte {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {atom : arch.ObjDataAtom} {pl : LinkPlacement} {off : Nat}
    (hoff : off < arch.dataSize atom)
    (hnone : relocSiteAtFor arch (arch.dataRelocs atom) off = none)
    (hnot_in : isInsideDataRelocFor arch atom off = false) :
    L.Entails (RODataAtomLoadedG arch atom pl)
      (L.ptsTo (pl.atomAddr (arch.dataId atom) + BitVec.ofNat 64 off) .discarded
        [(arch.dataBytes atom).getD off 0#8]) := by
  unfold RODataAtomLoadedG
  refine L.sepExistsT_elim fun slice => L.pure_sepConj_elim_left fun hreal => ?_
  have hb := dataAtomRealizesSliceFor_bounds hreal
  have hbyte := dataAtomRealizesSliceFor_byte hreal hoff hnone hnot_in
  have hsub1 : (slice.drop off).take 1 = [(arch.dataBytes atom).getD off 0#8] := by
    have hlt : off < slice.length := by rw [hb.1]; exact hoff
    have hdrop : slice.drop off = (slice[off]'hlt) :: slice.drop (off + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop, List.take_succ_cons, List.take_zero, hbyte]
  rw [← hsub1]
  exact ptsTo_discarded_subslice_core (by omega) (by omega)

/-! ## 5. Placement Rebinding, Dead-Symbol Masking, & Generic Code-Range Bridges -/

/-- Automatic 4-byte PC alignment `(pl.atomAddr (arch.codeId atom) + off).toNat % 4 = 0` derived from
    atom base alignment and offset alignment. -/
theorem atomOffset_align4For {RK : Type} {arch : RelocArch RK} {atom : arch.CodeAtom}
    {pl : LinkPlacement} {off : Nat}
    (hbase_align : (pl.atomAddr (arch.codeId atom)).toNat % Nat.max (arch.codeAlign atom) 4 = 0)
    (hoff_align : off % 4 = 0)
    (halign_atom : Nat.max (arch.codeAlign atom) 4 % 4 = 0 := by decide) :
    (pl.atomAddr (arch.codeId atom) + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  have hb4 : (pl.atomAddr (arch.codeId atom)).toNat % 4 = 0 := by
    have hdvd1 : 4 ∣ Nat.max (arch.codeAlign atom) 4 := Nat.dvd_of_mod_eq_zero halign_atom
    have hdvd2 : Nat.max (arch.codeAlign atom) 4 ∣ (pl.atomAddr (arch.codeId atom)).toNat :=
      Nat.dvd_of_mod_eq_zero hbase_align
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd1 hdvd2)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Generic `rebindPlSym` transfer for `CodeAtomLoadedG` given a realization transfer lemma. -/
theorem codeAtomLoadedG_rebindSym {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK}
    {codeRealizes : arch.CodeAtom → LinkPlacement → List (BitVec 8) → Bool}
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    {callerAtom canonAtom : arch.CodeAtom} {pl : LinkPlacement}
    (hreal : ∀ slice, codeRealizes callerAtom pl slice = true →
      codeRealizes canonAtom (rebindPlSym pl (arch.codeId callerAtom) (arch.codeId canonAtom)) slice = true) :
    L.Entails (CodeAtomLoadedG arch codeRealizes codeAt callerAtom pl)
      (CodeAtomLoadedG arch codeRealizes codeAt canonAtom
        (rebindPlSym pl (arch.codeId callerAtom) (arch.codeId canonAtom))) :=
  CodeAtomLoadedG.transport_of_realizes
    (rebindPlSym_atomAddr_self pl (arch.codeId callerAtom) (arch.codeId canonAtom)).symm hreal

/-- Generic `maskDeadSyms` invariance for `CodeAtomLoadedG`. -/
theorem codeAtomLoadedG_maskDeadSyms {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK}
    {codeRealizes : arch.CodeAtom → LinkPlacement → List (BitVec 8) → Bool}
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    {atom : arch.CodeAtom} {pl : LinkPlacement} {dead : List String}
    (hreal : ∀ slice, codeRealizes atom (maskDeadSyms pl dead) slice = codeRealizes atom pl slice) :
    CodeAtomLoadedG arch codeRealizes codeAt atom pl =
      CodeAtomLoadedG arch codeRealizes codeAt atom (maskDeadSyms pl dead) :=
  CodeAtomLoadedG.eq_of_realizes rfl (fun slice => (hreal slice).symm)

/-- Generic `maskDeadSyms` invariance for `CodeAtomRangeLoadedG`. -/
theorem codeAtomRangeLoadedG_maskDeadSyms {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK}
    {codeRangeRealizes : arch.CodeAtom → LinkPlacement → Nat → Nat → List (BitVec 8) → Bool}
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    {atom : arch.CodeAtom} {pl : LinkPlacement} {dead : List String} {startOff endOff : Nat}
    (hreal : ∀ slice, codeRangeRealizes atom (maskDeadSyms pl dead) startOff endOff slice =
      codeRangeRealizes atom pl startOff endOff slice) :
    CodeAtomRangeLoadedG arch codeRangeRealizes codeAt atom pl startOff endOff =
      CodeAtomRangeLoadedG arch codeRangeRealizes codeAt atom (maskDeadSyms pl dead) startOff endOff := by
  unfold CodeAtomRangeLoadedG
  simp only [maskDeadSyms_atomAddr, hreal]

/-- `RODataAtomLoadedG` is unchanged by `maskDeadSyms` when `atom` has no relocations targeting `dead`. -/
theorem roDataAtomLoadedG_maskDeadSyms {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {atom : arch.ObjDataAtom} {pl : LinkPlacement} {dead : List String}
    (hno : noDeadSymRelocsFor arch dead (arch.dataRelocs atom) = true) :
    RODataAtomLoadedG (Prop_ := Prop_) arch atom pl =
      RODataAtomLoadedG (Prop_ := Prop_) arch atom (maskDeadSyms pl dead) := by
  unfold RODataAtomLoadedG
  simp only [maskDeadSyms_atomAddr, dataAtomRealizesSliceFor_maskDeadSyms hno]

/-- `RWDataAtomInitG` is unchanged by `maskDeadSyms` when `atom` has no relocations targeting `dead`. -/
theorem rwDataAtomInitG_maskDeadSyms {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {atom : arch.ObjDataAtom} {pl : LinkPlacement} {dead : List String}
    (hno : noDeadSymRelocsFor arch dead (arch.dataRelocs atom) = true) :
    RWDataAtomInitG (Prop_ := Prop_) arch atom pl =
      RWDataAtomInitG (Prop_ := Prop_) arch atom (maskDeadSyms pl dead) := by
  unfold RWDataAtomInitG
  simp only [maskDeadSyms_atomAddr, dataAtomRealizesSliceFor_maskDeadSyms hno]

/-- `BssDataAtomInitG` is unchanged by `maskDeadSyms`. -/
theorem bssDataAtomInitG_maskDeadSyms {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {atom : arch.ObjDataAtom} {pl : LinkPlacement} {dead : List String} :
    BssDataAtomInitG (Prop_ := Prop_) arch atom pl =
      BssDataAtomInitG (Prop_ := Prop_) arch atom (maskDeadSyms pl dead) := rfl

/-- `GotSlotFrozenG` is unchanged by `maskDeadSyms` when `tgt` is not in `dead`. -/
theorem gotSlotFrozenG_maskDeadSyms {Prop_ : Type} [L : IpmLogic Prop_]
    {pl : LinkPlacement} {dead : List String} {tgt : TargetRef}
    (hno : noDeadSymTarget dead tgt = true) :
    GotSlotFrozenG (Prop_ := Prop_) pl tgt =
      GotSlotFrozenG (Prop_ := Prop_) (maskDeadSyms pl dead) tgt := by
  unfold GotSlotFrozenG
  simp only [maskDeadSyms_gotSlot, maskDeadSyms_targetBase_of_noDead pl dead tgt hno]

/-! ## 6. Balanced `O(log K)` Word-Lookup Tree (`CodeWordTree`) -/

/-- Balanced binary lookup tree of non-relocated 32-bit instruction words in an `arch.CodeAtom`.
    Certifies `atom` once in linear `O(K + R)` time at `O(log K)` recursion depth, then resolves
    each non-relocated instruction word in `O(log K)` steps without linear `List` scans. -/
inductive CodeWordTree : Type where
  | empty : CodeWordTree
  | leaf (w? : Option (BitVec 32)) : CodeWordTree
  | relocLeaf (w : BitVec 32) : CodeWordTree
  | branch (half : Nat) (l r : CodeWordTree) : CodeWordTree
  deriving Inhabited, Repr

/-- Look up the non-relocated 32-bit instruction word at 32-bit word index `idx = off / 4`. -/
@[expose] def CodeWordTree.lookup : CodeWordTree → Nat → Option (BitVec 32)
  | .empty, _ => none
  | .leaf w?, 0 => w?
  | .leaf _, _ + 1 => none
  | .relocLeaf _, _ => none
  | .branch half l r, idx =>
    if idx < half then l.lookup idx else r.lookup (idx - half)

/-- Look up the raw 32-bit template word at word index `idx = off / 4` (for both non-relocated
    `.leaf (some w)` and relocated `.relocLeaf w` entries). -/
@[expose] def CodeWordTree.lookupRaw : CodeWordTree → Nat → Option (BitVec 32)
  | .empty, _ => none
  | .leaf w?, 0 => w?
  | .leaf _, _ + 1 => none
  | .relocLeaf w, 0 => some w
  | .relocLeaf _, _ + 1 => none
  | .branch half l r, idx =>
    if idx < half then l.lookupRaw idx else r.lookupRaw (idx - half)

/-- Tail-recursive check that relocation offsets in `rels` are `≥ prev` and non-decreasing. -/
@[expose] def relocsSortedFromFor {RK : Type} (arch : RelocArch RK) :
    Nat → List arch.RelocSite → Bool
  | _, [] => true
  | prev, r :: rs =>
    if prev ≤ arch.relOffset r then relocsSortedFromFor arch (arch.relOffset r) rs else false

/-- Drop leading relocations whose byte offset is strictly below `off`. -/
@[expose] def dropRelocsLtFor {RK : Type} (arch : RelocArch RK) (off : Nat) :
    List arch.RelocSite → List arch.RelocSite
  | [] => []
  | r :: rs => if arch.relOffset r < off then dropRelocsLtFor arch off rs else r :: rs

/-- Check that `rels'` (already stripped of `< off` entries) has no entry at `off`. -/
@[expose] def noRelocAtHeadFor {RK : Type} (arch : RelocArch RK) (off : Nat) :
    List arch.RelocSite → Bool
  | [] => true
  | r0 :: _ => decide (off < arch.relOffset r0)

/-- Single-pass `O(K + R)` validator for `CodeWordTree` at `O(log K)` recursion depth. -/
@[expose] def verifyCodeWordTreeFor {RK : Type} (arch : RelocArch RK) :
    CodeWordTree → Nat → Nat → List (BitVec 8) → List arch.RelocSite →
      Option (List (BitVec 8) × List arch.RelocSite)
  | .empty, 0, _, bs, rels => some (bs, rels)
  | .empty, _ + 1, _, _, _ => none
  | .leaf none, 1, _, _ :: _ :: _ :: _ :: bs', rels => some (bs', rels)
  | .leaf (some w), 1, off, b0 :: b1 :: b2 :: b3 :: bs', rels =>
    let rels' := dropRelocsLtFor arch off rels
    if noRelocAtHeadFor arch off rels' && ((b3 ++ b2 ++ b1 ++ b0) == w) then
      some (bs', rels')
    else
      none
  | .leaf _, _, _, _, _ => none
  | .relocLeaf w, 1, _, b0 :: b1 :: b2 :: b3 :: bs', rels =>
    if (b3 ++ b2 ++ b1 ++ b0) == w then some (bs', rels) else none
  | .relocLeaf _, _, _, _, _ => none
  | .branch half l r, span, off, bs, rels =>
    if half ≤ span then
      match verifyCodeWordTreeFor arch l half off bs rels with
      | none => none
      | some (bsMid, relsMid) =>
        verifyCodeWordTreeFor arch r (span - half) (off + 4 * half) bsMid relsMid
    else
      none

/-- Computable whole-atom validity predicate for `tree : CodeWordTree` over `nWords` 32-bit words. -/
@[expose] def CodeWordTree.ValidFor {RK : Type} (arch : RelocArch RK) (tree : CodeWordTree)
    (atom : arch.CodeAtom) (nWords : Nat) : Bool :=
  Nat.max (arch.codeAlign atom) 4 % 4 == 0 &&
  relocsSortedFromFor arch 0 (arch.codeRelocs atom) &&
  (verifyCodeWordTreeFor arch tree nWords 0 (arch.codeBytes atom) (arch.codeRelocs atom)).isSome

private theorem getD_drop_byte : ∀ (a : Nat) (xs : List (BitVec 8)) (k : Nat),
    (xs.drop a).getD k 0#8 = xs.getD (a + k) 0#8
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | a + 1, _ :: xs, k => by
    have heq : a + 1 + k = (a + k) + 1 := by omega
    rw [List.drop_succ_cons, heq]
    exact getD_drop_byte a xs k

private theorem word32OfBytesLE_drop_cw (xs : List (BitVec 8)) (a b : Nat) :
    AsmCore.word32OfBytesLE (xs.drop a) b = AsmCore.word32OfBytesLE xs (a + b) := by
  simp only [AsmCore.word32OfBytesLE, getD_drop_byte, Nat.add_assoc]

private theorem relocsSortedFromFor_mono {RK : Type} {arch : RelocArch RK} :
    ∀ {p1 p2 : Nat} {rels : List arch.RelocSite},
      p1 ≤ p2 → relocsSortedFromFor arch p2 rels = true → relocsSortedFromFor arch p1 rels = true
  | _, _, [], _, _ => rfl
  | p1, p2, r :: rs, hle, h => by
    unfold relocsSortedFromFor at h ⊢
    split at h
    · next h2 =>
      have h1 : p1 ≤ arch.relOffset r := Nat.le_trans hle h2
      simpa only [h1, ↓reduceIte] using h
    · nomatch h

private theorem relocsSortedFromFor_lower {RK : Type} {arch : RelocArch RK} :
    ∀ {prev : Nat} {rels : List arch.RelocSite},
      relocsSortedFromFor arch prev rels = true → ∀ r ∈ rels, prev ≤ arch.relOffset r
  | _, [], _, _, hr => nomatch hr
  | _, _ :: _, h, _, hr => by
    unfold relocsSortedFromFor at h
    split at h
    · next hle =>
      cases hr with
      | head => exact hle
      | tail _ hm => exact Nat.le_trans hle (relocsSortedFromFor_lower h _ hm)
    · nomatch h

private theorem relocsSortedFromFor_dropRelocsLtFor {RK : Type} {arch : RelocArch RK} (off : Nat) :
    ∀ {prev : Nat} {rels : List arch.RelocSite},
      relocsSortedFromFor arch prev rels = true →
      relocsSortedFromFor arch prev (dropRelocsLtFor arch off rels) = true
  | _, [], _ => rfl
  | prev, r :: rs, h => by
    unfold relocsSortedFromFor at h
    split at h
    · next hle =>
      unfold dropRelocsLtFor
      split
      · exact relocsSortedFromFor_dropRelocsLtFor off (relocsSortedFromFor_mono hle h)
      · unfold relocsSortedFromFor
        simpa only [hle, ↓reduceIte] using h
    · nomatch h

private theorem mem_dropRelocsLtFor {RK : Type} {arch : RelocArch RK} {off : Nat} {r : arch.RelocSite} :
    ∀ {rels : List arch.RelocSite}, r ∈ rels → off ≤ arch.relOffset r →
      r ∈ dropRelocsLtFor arch off rels
  | [], hr, _ => nomatch hr
  | r0 :: rs, hr, hge => by
    unfold dropRelocsLtFor
    split
    · next hlt =>
      cases hr with
      | head => omega
      | tail _ hm => exact mem_dropRelocsLtFor hm hge
    · exact hr

private def RelocTailInvFor {RK : Type} (arch : RelocArch RK)
    (allRels rels : List arch.RelocSite) (bound : Nat) : Prop :=
  (∀ r ∈ allRels, bound ≤ arch.relOffset r → r ∈ rels) ∧ relocsSortedFromFor arch 0 rels = true

private theorem relocTailInvFor_weaken {RK : Type} {arch : RelocArch RK}
    {allRels rels : List arch.RelocSite} {b1 b2 : Nat}
    (hle : b1 ≤ b2) (h : RelocTailInvFor arch allRels rels b1) :
    RelocTailInvFor arch allRels rels b2 :=
  ⟨fun r hr hb2 => h.1 r hr (Nat.le_trans hle hb2), h.2⟩

private theorem relocTailInvFor_drop {RK : Type} {arch : RelocArch RK}
    {allRels rels : List arch.RelocSite} {bound off : Nat}
    (hle : bound ≤ off) (h : RelocTailInvFor arch allRels rels bound) :
    RelocTailInvFor arch allRels (dropRelocsLtFor arch off rels) off :=
  ⟨fun r hr hoff => mem_dropRelocsLtFor (h.1 r hr (Nat.le_trans hle hoff)) hoff,
   relocsSortedFromFor_dropRelocsLtFor off h.2⟩

private theorem relocSiteAtFor_none_of_tailInv {RK : Type} {arch : RelocArch RK}
    {allRels rels : List arch.RelocSite} {off : Nat}
    (hinv : RelocTailInvFor arch allRels rels off)
    (hhead : noRelocAtHeadFor arch off rels = true) :
    relocSiteAtFor arch allRels off = none := by
  unfold relocSiteAtFor
  rw [List.find?_eq_none]
  intro r hr
  rw [beq_iff_eq]
  intro heq
  have hmem : r ∈ rels := hinv.1 r hr (by omega)
  cases rels with
  | nil => nomatch hmem
  | cons r0 rs =>
    unfold noRelocAtHeadFor at hhead
    rw [decide_eq_true_eq] at hhead
    have hsort := hinv.2
    unfold relocsSortedFromFor at hsort
    have hz : 0 ≤ arch.relOffset r0 := Nat.zero_le (arch.relOffset r0)
    simp only [hz, ↓reduceIte] at hsort
    cases hmem with
    | head => omega
    | tail _ hm =>
      have hge := relocsSortedFromFor_lower hsort r hm
      omega

private theorem verifyCodeWordTreeFor_props {RK : Type} {arch : RelocArch RK} :
    ∀ (t : CodeWordTree) (span off : Nat) (bs bsOut : List (BitVec 8))
      (allRels rels relsOut : List arch.RelocSite),
      verifyCodeWordTreeFor arch t span off bs rels = some (bsOut, relsOut) →
      RelocTailInvFor arch allRels rels off →
      4 * span ≤ bs.length ∧
      bsOut = bs.drop (4 * span) ∧
      RelocTailInvFor arch allRels relsOut (off + 4 * span) ∧
      (∀ idx w, t.lookup idx = some w →
        idx < span ∧
        AsmCore.word32OfBytesLE bs (4 * idx) = w ∧
        relocSiteAtFor arch allRels (off + 4 * idx) = none) ∧
      (∀ idx w, t.lookupRaw idx = some w →
        idx < span ∧
        AsmCore.word32OfBytesLE bs (4 * idx) = w)
  | .empty, 0, off, bs, bsOut, allRels, rels, relsOut, hv, hinv => by
    unfold verifyCodeWordTreeFor at hv
    injection hv with hp; injection hp with hbs hrels
    subst hbs hrels
    refine ⟨by omega, by simp, ?_, ?_, ?_⟩
    · rwa [Nat.mul_zero, Nat.add_zero]
    · intro idx w hl; nomatch hl
    · intro idx w hl; nomatch hl
  | .empty, _ + 1, _, _, _, _, _, _, hv, _ => by
    nomatch hv
  | .leaf w?, span, off, bs, bsOut, allRels, rels, relsOut, hv, hinv => by
    cases span with
    | zero => unfold verifyCodeWordTreeFor at hv; cases w? <;> nomatch hv
    | succ s' =>
      cases s' with
      | succ _ => unfold verifyCodeWordTreeFor at hv; cases w? <;> nomatch hv
      | zero =>
        cases w? with
        | none =>
          cases bs with | nil => nomatch hv | cons b0 bs1 =>
          cases bs1 with | nil => nomatch hv | cons b1 bs2 =>
          cases bs2 with | nil => nomatch hv | cons b2 bs3 =>
          cases bs3 with | nil => nomatch hv | cons b3 bs4 =>
          change some (bs4, rels) = some (bsOut, relsOut) at hv
          injection hv with hp; injection hp with hbs hrels
          subst hbs hrels
          refine ⟨by simp, rfl, relocTailInvFor_weaken (by omega) hinv, ?_, ?_⟩
          · intro idx w hl
            cases idx with
            | zero => nomatch hl
            | succ _ => nomatch hl
          · intro idx w hl
            cases idx with
            | zero => nomatch hl
            | succ _ => nomatch hl
        | some w0 =>
          cases bs with | nil => nomatch hv | cons b0 bs1 =>
          cases bs1 with | nil => nomatch hv | cons b1 bs2 =>
          cases bs2 with | nil => nomatch hv | cons b2 bs3 =>
          cases bs3 with | nil => nomatch hv | cons b3 bs4 =>
          change (if (noRelocAtHeadFor arch off (dropRelocsLtFor arch off rels) && ((b3 ++ b2 ++ b1 ++ b0) == w0)) = true
            then some (bs4, dropRelocsLtFor arch off rels) else none) = some (bsOut, relsOut) at hv
          split at hv
          · next hcond =>
            injection hv with hp; injection hp with hbs hrels
            subst hbs hrels
            rw [Bool.and_eq_true, beq_iff_eq] at hcond
            have hinv' := relocTailInvFor_drop (Nat.le_refl off) hinv
            have hnone := relocSiteAtFor_none_of_tailInv hinv' hcond.1
            refine ⟨by simp, rfl, relocTailInvFor_weaken (by omega) hinv', ?_, ?_⟩
            · intro idx w hl
              cases idx with
              | succ _ => nomatch hl
              | zero =>
                change some w0 = some w at hl
                injection hl with hw
                subst hw
                have hnone0 : relocSiteAtFor arch allRels (off + 4 * 0) = none := by
                  rwa [Nat.mul_zero, Nat.add_zero]
                exact ⟨by omega, hcond.2, hnone0⟩
            · intro idx w hl
              cases idx with
              | succ _ => nomatch hl
              | zero =>
                change some w0 = some w at hl
                injection hl with hw
                subst hw
                exact ⟨by omega, hcond.2⟩
          · nomatch hv
  | .relocLeaf w0, span, off, bs, bsOut, allRels, rels, relsOut, hv, hinv => by
    cases span with
    | zero => unfold verifyCodeWordTreeFor at hv; nomatch hv
    | succ s' =>
      cases s' with
      | succ _ => unfold verifyCodeWordTreeFor at hv; nomatch hv
      | zero =>
        cases bs with | nil => nomatch hv | cons b0 bs1 =>
        cases bs1 with | nil => nomatch hv | cons b1 bs2 =>
        cases bs2 with | nil => nomatch hv | cons b2 bs3 =>
        cases bs3 with | nil => nomatch hv | cons b3 bs4 =>
        change (if ((b3 ++ b2 ++ b1 ++ b0) == w0) = true then some (bs4, rels) else none) =
          some (bsOut, relsOut) at hv
        split at hv
        · next hcond =>
          injection hv with hp; injection hp with hbs hrels
          subst hbs hrels
          rw [beq_iff_eq] at hcond
          refine ⟨by simp, rfl, relocTailInvFor_weaken (by omega) hinv, ?_, ?_⟩
          · intro idx w hl; nomatch hl
          · intro idx w hl
            cases idx with
            | succ _ => nomatch hl
            | zero =>
              change some w0 = some w at hl
              injection hl with hw
              subst hw
              exact ⟨by omega, hcond⟩
        · nomatch hv
  | .branch half l r, span, off, bs, bsOut, allRels, rels, relsOut, hv, hinv => by
    unfold verifyCodeWordTreeFor at hv
    split at hv
    · next hhalf =>
      cases hvl : verifyCodeWordTreeFor arch l half off bs rels with
      | none => rw [hvl] at hv; nomatch hv
      | some mid =>
        rcases mid with ⟨bsMid, relsMid⟩
        rw [hvl] at hv
        have ihl := verifyCodeWordTreeFor_props l half off bs bsMid allRels rels relsMid hvl hinv
        have ihr := verifyCodeWordTreeFor_props r (span - half) (off + 4 * half) bsMid bsOut
          allRels relsMid relsOut hv ihl.2.2.1
        have hbsMid_len : bsMid.length = bs.length - 4 * half := by
          rw [ihl.2.1, List.length_drop]
        refine ⟨by omega, ?_, ?_, ?_, ?_⟩
        · rw [ihr.2.1, ihl.2.1, List.drop_drop]
          congr 1; omega
        · have heq : (off + 4 * half) + 4 * (span - half) = off + 4 * span := by omega
          have hinv_r := ihr.2.2.1
          rwa [heq] at hinv_r
        · intro idx w hl
          unfold CodeWordTree.lookup at hl
          split at hl
          · next hlt =>
            obtain ⟨_, hw, hnr⟩ := ihl.2.2.2.1 idx w hl
            exact ⟨by omega, hw, hnr⟩
          · next hge =>
            obtain ⟨hlt_r, hw_r, hnr_r⟩ := ihr.2.2.2.1 (idx - half) w hl
            have hw : AsmCore.word32OfBytesLE bs (4 * idx) = w := by
              rw [ihl.2.1, word32OfBytesLE_drop_cw] at hw_r
              have hidx : 4 * half + 4 * (idx - half) = 4 * idx := by omega
              rwa [hidx] at hw_r
            have hnr : relocSiteAtFor arch allRels (off + 4 * idx) = none := by
              have hidx : (off + 4 * half) + 4 * (idx - half) = off + 4 * idx := by omega
              rwa [hidx] at hnr_r
            exact ⟨by omega, hw, hnr⟩
        · intro idx w hl
          unfold CodeWordTree.lookupRaw at hl
          split at hl
          · next hlt =>
            obtain ⟨_, hw⟩ := ihl.2.2.2.2 idx w hl
            exact ⟨by omega, hw⟩
          · next hge =>
            obtain ⟨hlt_r, hw_r⟩ := ihr.2.2.2.2 (idx - half) w hl
            have hw : AsmCore.word32OfBytesLE bs (4 * idx) = w := by
              rw [ihl.2.1, word32OfBytesLE_drop_cw] at hw_r
              have hidx : 4 * half + 4 * (idx - half) = 4 * idx := by omega
              rwa [hidx] at hw_r
            exact ⟨by omega, hw⟩
    · nomatch hv

/-- Pure soundness of `CodeWordTree.ValidFor`: an `O(log K)` `tree.lookup (off / 4) = some w` hit
    certifies atom alignment, in-bounds length, exact little-endian template word `w`, and
    absence of any relocation at `off`. -/
theorem CodeWordTree.validFor_lookup_props {RK : Type} {arch : RelocArch RK} {atom : arch.CodeAtom}
    {tree : CodeWordTree} {nWords off : Nat} {w : BitVec 32}
    (hvalid : tree.ValidFor arch atom nWords = true)
    (hoff_align : off % 4 = 0)
    (hlookup : tree.lookup (off / 4) = some w) :
    Nat.max (arch.codeAlign atom) 4 % 4 = 0 ∧
    off + 4 ≤ (arch.codeBytes atom).length ∧
    AsmCore.word32OfBytesLE (arch.codeBytes atom) off = w ∧
    relocSiteAtFor arch (arch.codeRelocs atom) off = none := by
  unfold CodeWordTree.ValidFor at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hvalid
  rcases hvalid with ⟨⟨halign_atom, hsort⟩, ⟨⟨bsOut, relsOut⟩, hv⟩⟩
  have hinv0 : RelocTailInvFor arch (arch.codeRelocs atom) (arch.codeRelocs atom) 0 :=
    ⟨fun _ hr _ => hr, hsort⟩
  obtain ⟨hlen_le, _, _, hlk, _⟩ :=
    verifyCodeWordTreeFor_props tree nWords 0 (arch.codeBytes atom) bsOut
      (arch.codeRelocs atom) (arch.codeRelocs atom) relsOut hv hinv0
  obtain ⟨hlt, hw, hnone⟩ := hlk (off / 4) w hlookup
  have hoff_eq : 4 * (off / 4) = off := by omega
  rw [hoff_eq] at hw
  have hnone' : relocSiteAtFor arch (arch.codeRelocs atom) off = none := by simpa [hoff_eq] using hnone
  exact ⟨halign_atom, by omega, hw, hnone'⟩

/-- Pure raw-word soundness of `CodeWordTree.ValidFor`: an `O(log K)`
    `tree.lookupRaw (off / 4) = some w` hit certifies atom alignment, in-bounds length, and the
    exact little-endian template word `w` at `off` (including relocated instruction sites). -/
theorem CodeWordTree.validFor_lookupRaw_props {RK : Type} {arch : RelocArch RK} {atom : arch.CodeAtom}
    {tree : CodeWordTree} {nWords off : Nat} {w : BitVec 32}
    (hvalid : tree.ValidFor arch atom nWords = true)
    (hoff_align : off % 4 = 0)
    (hlookup : tree.lookupRaw (off / 4) = some w) :
    Nat.max (arch.codeAlign atom) 4 % 4 = 0 ∧
    off + 4 ≤ (arch.codeBytes atom).length ∧
    AsmCore.word32OfBytesLE (arch.codeBytes atom) off = w := by
  unfold CodeWordTree.ValidFor at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hvalid
  rcases hvalid with ⟨⟨halign_atom, hsort⟩, ⟨⟨bsOut, relsOut⟩, hv⟩⟩
  have hinv0 : RelocTailInvFor arch (arch.codeRelocs atom) (arch.codeRelocs atom) 0 :=
    ⟨fun _ hr _ => hr, hsort⟩
  obtain ⟨hlen_le, _, _, _, hlkRaw⟩ :=
    verifyCodeWordTreeFor_props tree nWords 0 (arch.codeBytes atom) bsOut
      (arch.codeRelocs atom) (arch.codeRelocs atom) relsOut hv hinv0
  obtain ⟨hlt, hw⟩ := hlkRaw (off / 4) w hlookup
  have hoff_eq : 4 * (off / 4) = off := by omega
  rw [hoff_eq] at hw
  exact ⟨halign_atom, by omega, hw⟩

/-- Generic `O(log K)` `CodeWordAtG` extraction from a certified `CodeWordTree.ValidFor` and a
    per-ISA non-relocated word-extraction rule. -/
theorem CodeWordTree.codeWordAtG_of_lookup {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK}
    {codeRealizes : arch.CodeAtom → LinkPlacement → List (BitVec 8) → Bool}
    {codeAt : BitVec 64 → List (BitVec 8) → Prop_}
    {atom : arch.CodeAtom} {pl : LinkPlacement}
    {tree : CodeWordTree} {nWords off : Nat} {w : BitVec 32}
    (hwordNoReloc :
      off % 4 = 0 →
      off + 4 ≤ (arch.codeBytes atom).length →
      relocSiteAtFor arch (arch.codeRelocs atom) off = none →
      Nat.max (arch.codeAlign atom) 4 % 4 = 0 →
      L.Entails (CodeAtomLoadedG arch codeRealizes codeAt atom pl)
        (CodeWordAtG codeAt (arch.codeId atom) pl off (AsmCore.word32OfBytesLE (arch.codeBytes atom) off)))
    (hvalid : tree.ValidFor arch atom nWords = true)
    (hoff_align : off % 4 = 0)
    (hlookup : tree.lookup (off / 4) = some w) :
    L.Entails (CodeAtomLoadedG arch codeRealizes codeAt atom pl)
      (CodeWordAtG codeAt (arch.codeId atom) pl off w) := by
  obtain ⟨halign_atom, hbound, hw, hnone⟩ :=
    CodeWordTree.validFor_lookup_props hvalid hoff_align hlookup
  rw [← hw]
  exact hwordNoReloc hoff_align hbound hnone halign_atom

/-! ## 7. Balanced `O(N)`-Check / `O(log K)`-Lookup Byte Partition Tree (`BytesPartTree`) -/

/-- Balanced binary partition tree over a byte list (`List (BitVec 8)`).
    Certifies an entire partition of `parent.bytes` once in a single `O(N)` pass via
    `BytesPartTree.check` (`decide +kernel`), then looks up any leaf slice in `O(log K)` steps
    via `BytesPartTree.lookup` without re-traversing `parent.bytes`. -/
inductive BytesPartTree : Type where
  | leaf (seg : List (BitVec 8)) : BytesPartTree
  | node (leftLen : Nat) (l r : BytesPartTree) : BytesPartTree
  deriving Inhabited, Repr

/-- Match `seg` as a prefix of `bs` in one linear pass, returning the remaining suffix and the
    updated byte count `acc + seg.length` (or `none` on mismatch). -/
@[expose] def matchDropBytes :
    List (BitVec 8) → List (BitVec 8) → Nat → Option (List (BitVec 8) × Nat)
  | rest, [], acc => some (rest, acc)
  | b :: rest, s :: ss, acc =>
      if b == s then matchDropBytes rest ss (acc + 1) else none
  | [], _ :: _, _ => none

/-- Single-pass `O(N)` partition checker for `BytesPartTree` at `O(log K)` recursion depth,
    returning the remaining byte suffix and updated cumulative offset. -/
@[expose] def BytesPartTree.checkGo :
    BytesPartTree → List (BitVec 8) → Nat → Option (List (BitVec 8) × Nat)
  | .leaf seg, bs, acc => matchDropBytes bs seg acc
  | .node leftLen l r, bs, acc =>
      match l.checkGo bs acc with
      | none => none
      | some (bsMid, accMid) =>
        if accMid == acc + leftLen then
          r.checkGo bsMid accMid
        else
          none

/-- Single-pass `O(N)` whole-list partition check: returns `true` iff `bs` is the exact
    concatenation of `t`'s leaves, every `node leftLen l r` has `leftLen` equal to the total
    byte length of `l`, and `bs.length = len`. -/
@[expose] def BytesPartTree.check (t : BytesPartTree) (bs : List (BitVec 8)) (len : Nat) : Bool :=
  match t.checkGo bs 0 with
  | some ([], total) => total == len
  | _ => false

/-- Look up the leaf byte segment starting at byte offset `off` in `O(log K)` steps without
    unfolding the leaf byte lists. -/
@[expose] def BytesPartTree.lookup : BytesPartTree → Nat → Option (List (BitVec 8))
  | .leaf seg, 0 => some seg
  | .leaf _, _ + 1 => none
  | .node leftLen l r, off =>
      if off < leftLen then l.lookup off else r.lookup (off - leftLen)

/-- Look up the leaf byte segment and its exact byte length at byte offset `off` in `O(log K)`
    steps given the tree's total byte length `span`, without unfolding or traversing leaf byte lists. -/
@[expose] def BytesPartTree.lookupSpan :
    BytesPartTree → Nat → Nat → Option (List (BitVec 8) × Nat)
  | .leaf seg, span, 0 => some (seg, span)
  | .leaf _, _, _ + 1 => none
  | .node leftLen l r, span, off =>
      if off < leftLen then l.lookupSpan leftLen off
      else r.lookupSpan (span - leftLen) (off - leftLen)

/-- Pairwise merge helper for building a balanced `BytesPartTree` via structural recursion. -/
@[expose] def BytesPartTree.mergePairs :
    List (BytesPartTree × Nat) → List (BytesPartTree × Nat)
  | [] => []
  | [x] => [x]
  | (l, lLen) :: (r, rLen) :: rest => (.node lLen l r, lLen + rLen) :: mergePairs rest

/-- Bottom-up balanced tree reduction helper using structural fuel recursion. -/
@[expose] def BytesPartTree.buildBottomUp : Nat → List (BytesPartTree × Nat) → BytesPartTree
  | _, [] => .leaf []
  | _, [(t, _)] => t
  | 0, (t, _) :: _ => t
  | fuel + 1, xs => buildBottomUp fuel (mergePairs xs)

/-- Build a balanced `BytesPartTree` from `(segLen, seg)` pairs without inspecting the byte
    contents of `seg`. Every `segLen` is validated against `seg.length` by `BytesPartTree.check`. -/
@[expose] def BytesPartTree.ofSized (segs : List (Nat × List (BitVec 8))) : BytesPartTree :=
  buildBottomUp segs.length (segs.map fun p => (.leaf p.2, p.1))

private theorem matchDropBytes_props :
    ∀ (bs seg bsOut : List (BitVec 8)) (acc accOut : Nat),
      matchDropBytes bs seg acc = some (bsOut, accOut) →
      bs = seg ++ bsOut ∧ accOut = acc + seg.length
  | bs, [], bsOut, acc, accOut, h => by
    unfold matchDropBytes at h
    injection h with hp; injection hp with hbs hacc
    subst hbs hacc
    exact ⟨rfl, by simp⟩
  | [], _ :: _, _, _, _, h => by
    nomatch h
  | b :: bs, s :: ss, bsOut, acc, accOut, h => by
    unfold matchDropBytes at h
    split at h
    · next heq =>
      have hbs := beq_iff_eq.mp heq
      subst hbs
      obtain ⟨hrest, hlen⟩ := matchDropBytes_props bs ss bsOut (acc + 1) accOut h
      refine ⟨by simp [hrest], by simp; omega⟩
    · nomatch h

private theorem BytesPartTree.checkGo_props :
    ∀ (t : BytesPartTree) (bs bsOut : List (BitVec 8)) (acc accOut : Nat),
      t.checkGo bs acc = some (bsOut, accOut) →
      acc ≤ accOut ∧
      accOut - acc ≤ bs.length ∧
      bsOut = bs.drop (accOut - acc) ∧
      (∀ off seg segLen, t.lookupSpan (accOut - acc) off = some (seg, segLen) →
        seg.length = segLen ∧
        off + seg.length ≤ accOut - acc ∧
        (bs.drop off).take seg.length = seg)
  | .leaf seg, bs, bsOut, acc, accOut, h => by
    unfold BytesPartTree.checkGo at h
    obtain ⟨hbs, hacc⟩ := matchDropBytes_props bs seg bsOut acc accOut h
    subst hbs hacc
    refine ⟨by omega, by simp, ?_, ?_⟩
    · have hsub : acc + seg.length - acc = seg.length := by omega
      rw [hsub, List.drop_left]
    · intro off seg' segLen hl
      cases off with
      | succ _ => nomatch hl
      | zero =>
        change some (seg, acc + seg.length - acc) = some (seg', segLen) at hl
        injection hl with hp; injection hp with hseg hlen
        subst hseg hlen
        refine ⟨by omega, by omega, by simp⟩
  | .node leftLen l r, bs, bsOut, acc, accOut, h => by
    unfold BytesPartTree.checkGo at h
    cases hl : l.checkGo bs acc with
    | none => rw [hl] at h; nomatch h
    | some mid =>
      rcases mid with ⟨bsMid, accMid⟩
      rw [hl] at h
      dsimp only at h
      split at h
      · next hmid =>
        have hmidEq : accMid = acc + leftLen := beq_iff_eq.mp hmid
        obtain ⟨hl_le, hl_len, hl_drop, hl_lkp⟩ := checkGo_props l bs bsMid acc accMid hl
        obtain ⟨hr_le, hr_len, hr_drop, hr_lkp⟩ := checkGo_props r bsMid bsOut accMid accOut h
        have hLeftEq : accMid - acc = leftLen := by omega
        have hRightEq : accOut - accMid = accOut - acc - leftLen := by omega
        rw [hLeftEq] at hl_len hl_drop hl_lkp
        rw [hRightEq] at hr_lkp
        have hbsMid_len : bsMid.length = bs.length - leftLen := by
          rw [hl_drop, List.length_drop]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [hr_drop, hl_drop, List.drop_drop]
          congr 1; omega
        · intro off seg segLen hlkp
          unfold BytesPartTree.lookupSpan at hlkp
          split at hlkp
          · next hlt =>
            obtain ⟨hseg_len, hseg_le, hseg_eq⟩ := hl_lkp off seg segLen hlkp
            exact ⟨hseg_len, by omega, hseg_eq⟩
          · next hge =>
            obtain ⟨hseg_len, hseg_le, hseg_eq⟩ := hr_lkp (off - leftLen) seg segLen hlkp
            rw [hl_drop, List.drop_drop] at hseg_eq
            have hoff : leftLen + (off - leftLen) = off := by omega
            rw [hoff] at hseg_eq
            exact ⟨hseg_len, by omega, hseg_eq⟩
      · nomatch h

private theorem BytesPartTree.lookupSpan_of_lookup :
    ∀ (t : BytesPartTree) (span off : Nat) (seg : List (BitVec 8)),
      t.lookup off = some seg →
      ∃ segLen, t.lookupSpan span off = some (seg, segLen)
  | .leaf seg0, span, 0, seg, h => by
    change some seg0 = some seg at h
    injection h with hseg; subst hseg
    exact ⟨span, rfl⟩
  | .leaf _, _, _ + 1, _, h => by nomatch h
  | .node leftLen l r, span, off, seg, h => by
    unfold BytesPartTree.lookup at h
    unfold BytesPartTree.lookupSpan
    split at h
    · next hlt =>
      simp only [hlt, ↓reduceIte]
      exact lookupSpan_of_lookup l leftLen off seg h
    · next hge =>
      simp only [hge, ↓reduceIte]
      exact lookupSpan_of_lookup r (span - leftLen) (off - leftLen) seg h

/-- Span-aware soundness of `BytesPartTree.check`: proves `bs.length = len` and that every
    `O(log K)` `lookupSpan len off = some (seg, segLen)` hit certifies both `seg.length = segLen`
    and `(bs.drop off).take seg.length = seg` without traversing `bs` or `seg`. -/
theorem BytesPartTree.sliceSpan_of_check {t : BytesPartTree} {bs : List (BitVec 8)} {len : Nat}
    (hcheck : t.check bs len = true) :
    bs.length = len ∧
      ∀ off seg segLen, t.lookupSpan len off = some (seg, segLen) →
        seg.length = segLen ∧ (bs.drop off).take seg.length = seg := by
  unfold BytesPartTree.check at hcheck
  cases hgo : t.checkGo bs 0 with
  | none => rw [hgo] at hcheck; nomatch hcheck
  | some res =>
    rcases res with ⟨rem, total⟩
    rw [hgo] at hcheck
    cases rem with
    | cons _ _ => nomatch hcheck
    | nil =>
      have htot : total = len := beq_iff_eq.mp hcheck
      subst htot
      obtain ⟨_, hle, hdrop, hlkp⟩ := BytesPartTree.checkGo_props t bs [] 0 total hgo
      simp only [Nat.sub_zero] at hle hdrop hlkp
      have hge : bs.length ≤ total := by
        have hlen0 : (bs.drop total).length = 0 := by rw [← hdrop]; rfl
        rw [List.length_drop] at hlen0
        omega
      exact ⟨by omega, fun off seg segLen h =>
        let hr := hlkp off seg segLen h
        ⟨hr.1, hr.2.2⟩⟩

/-- Soundness of `BytesPartTree.check`: a single passing check proves both `bs.length = len`
    and that every `O(log K)` `BytesPartTree.lookup` hit matches `(bs.drop off).take seg.length`. -/
theorem BytesPartTree.slice_of_check {t : BytesPartTree} {bs : List (BitVec 8)} {len : Nat}
    (hcheck : t.check bs len = true) :
    bs.length = len ∧
      ∀ off seg, t.lookup off = some seg → (bs.drop off).take seg.length = seg := by
  obtain ⟨hlen, hspan⟩ := BytesPartTree.sliceSpan_of_check hcheck
  refine ⟨hlen, fun off seg hlkp => ?_⟩
  obtain ⟨segLen, hlkpSpan⟩ := BytesPartTree.lookupSpan_of_lookup t len off seg hlkp
  exact (hspan off seg segLen hlkpSpan).2

end AtomSep.ObjLink

end
