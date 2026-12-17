/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit
public import ProofLib.ABI.RodataRelocCore
public import ProofLib.Pure.Bytes
import ProofLib.IPM.Arm64

/-!
# Reflective AArch64 `.rodata` `.abs64` / `.abs32` Relocation Evaluator (`ProofLib.ABI.RodataReloc`)

- **Layer / Role**: Untrusted AArch64 `.rodata` / `.data.rel.ro` proof automation (`ProofLib.ABI`).
- **Purpose**: Thin AArch64 specialization of `ProofLib.ABI.RodataRelocCore` preserving
  `checkRODataRelocs`, `realizeRODataBytes`, `realizeRODataBytes_length`,
  `dataAtomRealizesBytes_eq_realizeRODataBytes`, `roDataAtomLoaded_realizes_bytes`,
  `rwDataAtomInit_realizes_bytes`, `roDataAtomLoaded_extract_subslice`,
  `roDataAtomLoaded_extract_abs64`, `roDataAtomLoaded_extract_sym_abs64`, and
  `roDataAtomLoaded_extract_abs32`.
-/

public section

set_option autoImplicit false

namespace AtomSep.ObjLink

open Arm64
open Arm64.Process

/-! ## 1. AArch64 Specializations of `RodataRelocCore` -/

/-- Byte width for absolute data relocations supported by `realizeRODataBytes`
    (`8` for `.abs64`, `4` for `.abs32`). -/
@[expose] def absDataRelocWidth : Arm64.Obj.RelocKind → Option Nat
  | .abs64 => some 8
  | .abs32 => some 4
  | _ => none

/-- Verify that `rs` is sorted, non-overlapping starting at `≥ minOff`, bounded by `size`,
    and consists exclusively of `.abs64` or `.abs32` relocations. -/
abbrev checkSortedAbsRelocs (size : Nat) : Nat → List RelocSite → Bool :=
  checkSortedAbsRelocsFor arm64RelocArch size

/-- Placement-independent check that `atom` has exact initializer length (`atom.bytes.length = atom.size`)
    and sorted, non-overlapping `.abs64`/`.abs32` relocations within `[0, atom.size)`. -/
abbrev checkRODataRelocs (atom : ObjDataAtom) : Bool :=
  checkRODataRelocsFor arm64RelocArch atom

/-- Relocated little-endian byte chunk emitted by `r` under `pl`. -/
@[expose] def realizeDataRelocChunk (pl : LinkPlacement) (r : RelocSite) : List (BitVec 8) :=
  let t := pl.resolveTarget r.target r.addend
  match r.kind with
  | .abs64 => Arm64.leBytes64 t
  | .abs32 => Arm64.leBytes32 (t.truncate 32)
  | _ => []

/-- Build the sequence of non-empty static slices and relocated chunks of `atom` from byte offset `pos`. -/
@[expose] def roDataChunks (atom : ObjDataAtom) (pl : LinkPlacement) :
    Nat → List RelocSite → List (List (BitVec 8))
  | pos, [] =>
    if pos < atom.size then
      [(atom.bytes.drop pos).take (atom.size - pos)]
    else
      []
  | pos, r :: rest =>
    let w := (absDataRelocWidth r.kind).getD 0
    let relChunk := realizeDataRelocChunk pl r
    let tail := relChunk :: roDataChunks atom pl (r.offset + w) rest
    if pos < r.offset then
      (atom.bytes.drop pos).take (r.offset - pos) :: tail
    else
      tail

/-- Reflective byte realization of `atom` under `pl`. -/
@[expose] def realizeRODataBytes (atom : ObjDataAtom) (pl : LinkPlacement) : List (BitVec 8) :=
  concatByteChunks (roDataChunks atom pl 0 atom.relocs)

/-- Bridge from direct AArch64 `absDataRelocWidth` to `absDataRelocWidthFor arm64RelocArch`. -/
theorem absDataRelocWidth_eq_for (k : Arm64.Obj.RelocKind) :
    absDataRelocWidth k = absDataRelocWidthFor arm64RelocArch k := by
  cases k <;> rfl

/-- Bridge from direct AArch64 `realizeDataRelocChunk` to `realizeDataRelocChunkFor arm64RelocArch`. -/
theorem realizeDataRelocChunk_eq_for (pl : LinkPlacement) (r : RelocSite) :
    realizeDataRelocChunk pl r = realizeDataRelocChunkFor arm64RelocArch pl r := by
  rcases r with ⟨_, k, _, _⟩
  cases k <;> rfl

/-- Bridge from direct AArch64 `roDataChunks` to `roDataChunksFor arm64RelocArch`. -/
theorem roDataChunks_eq_for (atom : ObjDataAtom) (pl : LinkPlacement) :
    ∀ (pos : Nat) (rs : List RelocSite),
      roDataChunks atom pl pos rs = roDataChunksFor arm64RelocArch atom pl pos rs
  | _, [] => rfl
  | pos, r :: rest => by
    unfold roDataChunks roDataChunksFor
    dsimp only
    rw [absDataRelocWidth_eq_for, realizeDataRelocChunk_eq_for, roDataChunks_eq_for]

/-- Bridge from direct AArch64 `realizeRODataBytes` to `realizeRODataBytesFor arm64RelocArch`. -/
theorem realizeRODataBytes_eq_for (atom : ObjDataAtom) (pl : LinkPlacement) :
    realizeRODataBytes atom pl = realizeRODataBytesFor arm64RelocArch atom pl :=
  congrArg concatByteChunks (roDataChunks_eq_for atom pl 0 atom.relocs)

/-- Length of `realizeRODataBytes atom pl` equals `atom.size` whenever `checkRODataRelocs atom = true`. -/
theorem realizeRODataBytes_length {atom : ObjDataAtom} (pl : LinkPlacement)
    (hok : checkRODataRelocs atom = true := by decide) :
    (realizeRODataBytes atom pl).length = atom.size := by
  rw [realizeRODataBytes_eq_for]
  exact realizeRODataBytesFor_length pl hok

/-- Full `dataAtomRealizesBytes` uniqueness: when `checkRODataRelocs atom = true` and `bs.length = atom.size`,
    `dataAtomRealizesBytes` uniquely determines `bs = realizeRODataBytes atom pl`. -/
theorem dataAtomRealizesBytes_full_eq_realizeRODataBytes
    {atom : ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64} {bs : List (BitVec 8)}
    (hok : checkRODataRelocs atom = true)
    (hlen : bs.length = atom.size)
    (hbytes : dataAtomRealizesBytes atom pl base atom.size 0 atom.bytes bs = true) :
    bs = realizeRODataBytes atom pl := by
  rw [realizeRODataBytes_eq_for]
  exact dataAtomRealizesBytesFor_full_eq_realizeRODataBytesFor hok hlen
    (dataAtomRealizesBytes_eq_for atom pl base atom.size 0 atom.bytes bs ▸ hbytes)

/-- `dataAtomRealizesSlice` uniqueness: when `checkRODataRelocs atom = true`, any `bs` satisfying
    `dataAtomRealizesSlice atom pl bs = true` equals `realizeRODataBytes atom pl`. -/
theorem dataAtomRealizesBytes_eq_realizeRODataBytes
    {atom : ObjDataAtom} {pl : LinkPlacement} {bs : List (BitVec 8)}
    (hok : checkRODataRelocs atom = true)
    (hreal : dataAtomRealizesSlice atom pl bs = true) :
    bs = realizeRODataBytes atom pl := by
  rw [realizeRODataBytes_eq_for]
  exact dataAtomRealizesBytesFor_eq_realizeRODataBytesFor hok
    (dataAtomRealizesSlice_eq_for atom pl bs ▸ hreal)

/-- Alias of `dataAtomRealizesBytes_eq_realizeRODataBytes` under `dataAtomRealizesSlice` naming. -/
theorem dataAtomRealizesSlice_eq_realizeRODataBytes
    {atom : ObjDataAtom} {pl : LinkPlacement} {bs : List (BitVec 8)}
    (hok : checkRODataRelocs atom = true)
    (hreal : dataAtomRealizesSlice atom pl bs = true) :
    bs = realizeRODataBytes atom pl := by
  rw [realizeRODataBytes_eq_for]
  exact dataAtomRealizesSliceFor_eq_realizeRODataBytesFor hok
    (dataAtomRealizesSlice_eq_for atom pl bs ▸ hreal)

/-- Pure subslice lookup for a relocated entry `r` in `realizeRODataBytes atom pl`. -/
theorem realizeRODataBytes_readSlice_reloc {atom : ObjDataAtom} (pl : LinkPlacement)
    {off w : Nat} {r : RelocSite}
    (hok : checkRODataRelocs atom = true)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hw : absDataRelocWidth r.kind = some w) :
    off + w ≤ atom.size ∧
    AtomSep.Pure.readSlice (realizeRODataBytes atom pl) off w = realizeDataRelocChunk pl r := by
  rw [realizeRODataBytes_eq_for, realizeDataRelocChunk_eq_for]
  exact realizeRODataBytesFor_readSlice_reloc pl hok hrel
    (absDataRelocWidth_eq_for r.kind ▸ hw)

/-! ## 2. Separation-Logic Extraction Theorems for `RODataAtomLoaded` & `RWDataAtomInit` -/

/-- Extract the full realized persistent `ptsTo` byte slice from `RODataAtomLoaded atom pl`. -/
theorem roDataAtomLoaded_realizes_bytes (atom : ObjDataAtom) (pl : LinkPlacement)
    (hok : checkRODataRelocs atom = true := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id) .discarded (realizeRODataBytes atom pl) := by
  rw [roDataAtomLoaded_eq_G, realizeRODataBytes_eq_for]
  exact roDataAtomLoadedG_realizes_bytes (Prop_ := SepProp) arm64RelocArch atom pl hok

/-- Extract the full realized initial exclusive `ptsTo` byte slice from `RWDataAtomInit atom pl`. -/
theorem rwDataAtomInit_realizes_bytes (atom : ObjDataAtom) (pl : LinkPlacement)
    (hok : checkRODataRelocs atom = true := by decide) :
    RWDataAtomInit atom pl ⊢
      ptsTo (pl.atomAddr atom.id) .full (realizeRODataBytes atom pl) := by
  rw [rwDataAtomInit_eq_G, realizeRODataBytes_eq_for]
  exact rwDataAtomInitG_realizes_bytes (Prop_ := SepProp) arm64RelocArch atom pl hok

/-- Extract an arbitrary subslice `AtomSep.Pure.readSlice (realizeRODataBytes atom pl) off len` from
    `RODataAtomLoaded atom pl`. -/
theorem roDataAtomLoaded_extract_subslice (atom : ObjDataAtom) (pl : LinkPlacement)
    (off len : Nat)
    (hok : checkRODataRelocs atom = true := by decide)
    (hbnd : off + len ≤ atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
        (AtomSep.Pure.readSlice (realizeRODataBytes atom pl) off len) := by
  rw [roDataAtomLoaded_eq_G, realizeRODataBytes_eq_for]
  exact roDataAtomLoadedG_extract_subslice (Prop_ := SepProp) arm64RelocArch atom pl off len hok hbnd

/-- Extract a single `.abs64` relocated pointer `ptsToU64 (base + off) .discarded (pl.resolveTarget tgt addend)`
    directly from `RODataAtomLoaded atom pl`, discharging all static checks by `decide`. -/
theorem roDataAtomLoaded_extract_abs64 (atom : ObjDataAtom) (pl : LinkPlacement)
    (off : Nat) (tgt : TargetRef) (addend : Int)
    (hok : checkRODataRelocs atom = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs64, target := tgt, addend := addend } := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
        (pl.resolveTarget tgt addend) := by
  rw [roDataAtomLoaded_eq_G]
  exact roDataAtomLoadedG_extract_abs64 (Prop_ := SepProp) arm64RelocArch atom pl off .abs64 tgt addend
    rfl hok hrel

/-- Zero-addend symbol specialization of `roDataAtomLoaded_extract_abs64`, yielding
    `ptsToU64 (base + off) .discarded (pl.symAddr sym)` directly. -/
theorem roDataAtomLoaded_extract_sym_abs64 (atom : ObjDataAtom) (pl : LinkPlacement)
    (off : Nat) (sym : String) (isWeak : Bool := false)
    (hok : checkRODataRelocs atom = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs64, target := .sym sym isWeak, addend := 0 } := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
        (pl.symAddr sym) := by
  rw [roDataAtomLoaded_eq_G]
  exact roDataAtomLoadedG_extract_sym_abs64 (Prop_ := SepProp) arm64RelocArch atom pl off .abs64 sym
    isWeak rfl hok hrel

/-- Extract a single `.abs32` relocated word `ptsToU32 (base + off) .discarded ((pl.resolveTarget tgt addend).truncate 32)`
    directly from `RODataAtomLoaded atom pl`, discharging all static checks by `decide`. -/
theorem roDataAtomLoaded_extract_abs32 (atom : ObjDataAtom) (pl : LinkPlacement)
    (off : Nat) (tgt : TargetRef) (addend : Int)
    (hok : checkRODataRelocs atom = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs32, target := tgt, addend := addend } := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU32 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
        ((pl.resolveTarget tgt addend).truncate 32) := by
  rw [roDataAtomLoaded_eq_G]
  exact roDataAtomLoadedG_extract_abs32 (Prop_ := SepProp) arm64RelocArch atom pl off .abs32 tgt addend
    rfl hok hrel

/-! ## 3. Self-Contained Unit Tests (`private`) -/

private def testPurePtrTableAtom : ObjDataAtom :=
  { id := { unit := "widget.o", idx := 0 }
    kind := .dataRelRo
    align := 8
    size := 16
    bytes := List.replicate 16 0#8
    relocs := [
      { offset := 0, kind := .abs64, target := .sym "widget_drop" false, addend := 0 },
      { offset := 8, kind := .abs64, target := .sym "widget_clone" false, addend := 0 }
    ] }

private theorem testPurePtrTable_defeq (pl : LinkPlacement) :
    realizeRODataBytes testPurePtrTableAtom pl =
      Arm64.leBytes64 (pl.resolveTarget (.sym "widget_drop" false) 0) ++
      Arm64.leBytes64 (pl.resolveTarget (.sym "widget_clone" false) 0) :=
  rfl

private def testVtableAtom : ObjDataAtom :=
  { id := { unit := "widget.o", idx := 1 }
    kind := .dataRelRo
    align := 8
    size := 24
    bytes := [0x18#8, 0x00#8, 0x00#8, 0x00#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] ++
             List.replicate 16 0#8
    relocs := [
      { offset := 8,  kind := .abs64, target := .sym "widget_drop" false, addend := 0 },
      { offset := 16, kind := .abs64, target := .sym "widget_fmt" false, addend := 0 }
    ] }

private theorem testVtable_realizes_bytes (pl : LinkPlacement) :
    RODataAtomLoaded testVtableAtom pl ⊢
      ptsTo (pl.atomAddr testVtableAtom.id) .discarded
        ([0x18#8, 0x00#8, 0x00#8, 0x00#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] ++
         Arm64.leBytes64 (pl.resolveTarget (.sym "widget_drop" false) 0) ++
         Arm64.leBytes64 (pl.resolveTarget (.sym "widget_fmt" false) 0)) :=
  roDataAtomLoaded_realizes_bytes testVtableAtom pl

private theorem testVtable_extract_drop_fn (pl : LinkPlacement) :
    RODataAtomLoaded testVtableAtom pl ⊢
      ptsToU64 (pl.atomAddr testVtableAtom.id + 8#64) .discarded
        (pl.symAddr "widget_drop") := by
  simpa using roDataAtomLoaded_extract_abs64 testVtableAtom pl 8 (.sym "widget_drop" false) 0

private theorem testVtable_extract_fmt_fn (pl : LinkPlacement) :
    RODataAtomLoaded testVtableAtom pl ⊢
      ptsToU64 (pl.atomAddr testVtableAtom.id + 16#64) .discarded
        (pl.symAddr "widget_fmt") :=
  roDataAtomLoaded_extract_sym_abs64 testVtableAtom pl 16 "widget_fmt"

private theorem testVtable_extract_header (pl : LinkPlacement) :
    RODataAtomLoaded testVtableAtom pl ⊢
      ptsTo (pl.atomAddr testVtableAtom.id + 0#64) .discarded
        [0x18#8, 0x00#8, 0x00#8, 0x00#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] :=
  roDataAtomLoaded_extract_subslice testVtableAtom pl 0 8

private def testSinglePtrAtom : ObjDataAtom :=
  { id := { unit := "widget.o", idx := 2 }
    kind := .writableData
    align := 8
    size := 8
    bytes := List.replicate 8 0#8
    relocs := [{ offset := 0, kind := .abs64, target := .sym "widget_ptr" false, addend := 0 }] }

private def testNoRelocRoAtom : ObjDataAtom :=
  { id := { unit := "widget.o", idx := 3 }
    kind := .rodata
    align := 16
    size := 4
    bytes := [0x01#8, 0x02#8, 0x03#8, 0x04#8]
    relocs := [] }

private theorem testUnfold_dataAtomRealizesBytes_and_relocSiteAt
    {atom : ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true) :
    ∀ (fuel cur : Nat), cur < atom.size →
      dataAtomRealizesBytes atom pl (pl.atomAddr atom.id) (fuel + 1) cur
        (atom.bytes.drop cur) (slice.drop cur) = true →
      True := by
  intro fuel cur hlt hloop
  unfold dataAtomRealizesBytes at hloop
  have hnge : ¬(cur ≥ atom.size) := by omega
  simp only [hnge, ↓reduceIte] at hloop
  cases hrel : relocSiteAt atom.relocs cur with
  | none =>
    rw [hrel] at hloop; dsimp only at hloop
    trivial
  | some r =>
    rw [hrel] at hloop; dsimp only at hloop
    have hmem : r ∈ atom.relocs ∧ r.offset = cur := by
      unfold relocSiteAt at hrel
      exact ⟨List.mem_of_find?_eq_some hrel,
        beq_iff_eq.mp (List.find?_some (p := fun (x : RelocSite) => x.offset == cur) hrel)⟩
    have hk : r.kind = .abs64 := beq_iff_eq.mp (List.all_eq_true.mp hall r hmem.1)
    rw [hk] at hloop; dsimp only at hloop
    trivial

private theorem testUnfold_rwDataAtomInit_and_slice (pl : LinkPlacement) :
    RWDataAtomInit testSinglePtrAtom pl ⊢
      ptsToU64 (pl.atomAddr testSinglePtrAtom.id) .full (pl.symAddr "widget_ptr") := by
  unfold RWDataAtomInit ptsToU64; apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hlen : slice.length = 8 := (dataAtomRealizesSlice_bounds hreal).1
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hb := hreal.2.2.2
  dsimp [dataAtomRealizesBytes, testSinglePtrAtom, relocSiteAt, List.find?] at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have htake : slice.take 8 = slice := List.take_of_length_le (by omega)
  have hres : pl.resolveTarget (.sym "widget_ptr" false) 0 = pl.symAddr "widget_ptr" := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [htake, hres] at hb; rw [hb.1.2]; exact Entails.rfl

private theorem testUnfold_realizeRODataBytes_and_roDataChunks (pl : LinkPlacement) :
    realizeRODataBytes testNoRelocRoAtom pl = testNoRelocRoAtom.bytes := by
  unfold realizeRODataBytes roDataChunks
  simp [testNoRelocRoAtom, concatByteChunks]

private theorem testSimp_realizeRODataBytes_relocChunks (pl : LinkPlacement) :
    realizeRODataBytes testSinglePtrAtom pl = Arm64.leBytes64 (pl.symAddr "widget_ptr") := by
  simp [realizeRODataBytes, roDataChunks, concatByteChunks, realizeDataRelocChunk,
    absDataRelocWidth, testSinglePtrAtom, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

end AtomSep.ObjLink

namespace AtomSep

export ObjLink (
  absDataRelocWidth
  checkSortedAbsRelocs
  checkRODataRelocs
  realizeDataRelocChunk
  concatByteChunks
  roDataChunks
  realizeRODataBytes
  realizeRODataBytes_length
  realizeRODataBytes_readSlice_reloc
  dataAtomRealizesBytes_full_eq_realizeRODataBytes
  dataAtomRealizesBytes_eq_realizeRODataBytes
  dataAtomRealizesSlice_eq_realizeRODataBytes
  roDataAtomLoaded_realizes_bytes
  rwDataAtomInit_realizes_bytes
  roDataAtomLoaded_extract_subslice
  roDataAtomLoaded_extract_abs64
  roDataAtomLoaded_extract_sym_abs64
  roDataAtomLoaded_extract_abs32
)

end AtomSep

end
