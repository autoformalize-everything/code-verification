/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControlOps
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableModel
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableRehashPure
public import VerifiedLibraries.RustStd.Proofs.Collections.SwissTableAt
import VerifiedLibraries.RustStd.Proofs.Collections.SwissTableSimd

/-!
# `RawTableInner::rehash_in_place` (`size_of = 8`) — Convert, Probe, & Hasher Phases

Layout-independent machine-code template proof for Rust `hashbrown`'s crate-emitted
`RawTableInner::rehash_in_place` monomorphization for 8-byte buckets (`size_of = 8`;
`572` B / `143` instructions, `80` B stack frame, two `.call26` relocations at `+0x34` and
`+0x230` targeting `memmove`, and an indirect `blr x23` hasher callback).

Exports:
- `RehashInPlaceUsizeAtomOk` — structural matcher for any crate-emitted `rehash_in_place` atom.
- `rehashHasherSpec` — indirect `FnMut(&mut RawTableInner, usize) -> u64` callback contract.
- `rehashInPlaceUsizeSpec` / `rehash_in_place_usize_atom_ok` — direct `RawTableInner` +
  `SwissBucketsBelowAt` + mirrored-control-slice contract.
- `rehashInPlaceUsizeSwissSpec` / `rehash_in_place_usize_swiss_atom_ok` — ready-to-use bridge over
  `SwissTableAt block 8 8 hashFn (fun p k _ => ptsToU64 p .full k) ctrl st`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.SwissTable

public section

/-! ## 1. Canonical Template & Exported Contracts -/

/-- Canonical 143-instruction (`572` B) AArch64 body of `RawTableInner::rehash_in_place`
    for `size_of = 8` buckets (two `.call26 memmove` sites at `+0x34` and `+0x230` zeroed). -/
@[expose] def rehashInPlaceUsizeTemplateWords : List (BitVec 32) := [
  0xa9bb7bfd#32, 0xa90167fa#32, 0xa9025ff8#32, 0xa90357f6#32, 0xa9044ff4#32, 0x910003fd#32, 0xa9405809#32, 0xaa0003f3#32,
  0xb10006c8#32, 0x54000103#32, 0x91002120#32, 0xaa0903e1#32, 0xaa0803e2#32, 0x94000000#32, 0xaa1f03e9#32, 0x92800008#32,
  0x1400006d#32, 0x0f04e400#32, 0xd343fd0a#32, 0xf240091f#32, 0xaa0103f4#32, 0xaa0903eb#32, 0x9a8a054a#32, 0xfd400161#32,
  0xf100054a#32, 0x0e20a821#32, 0x0ea01c21#32, 0xfc008561#32, 0x54ffff61#32, 0xf100211f#32, 0x54000d43#32, 0xf940012a#32,
  0xf828692a#32, 0xf9401457#32, 0xaa1f03f5#32, 0x52801ff8#32, 0x14000044#32, 0xaa1403e0#32, 0xaa1303e1#32, 0xaa1503e2#32,
  0xd63f02e0#32, 0xa9402668#32, 0x8a00012a#32, 0xfc6a6900#32, 0x0e20a800#32, 0x9e66000d#32, 0xb40003ed#32, 0x8a00012b#32,
  0xdac001ac#32, 0xdac0118c#32, 0x8b4c0d6b#32, 0x8a09016b#32, 0x38eb690c#32, 0x36f8044c#32, 0xcb0a02ac#32, 0xcb0a016a#32,
  0xca0c014a#32, 0x8a09014a#32, 0xf100215f#32, 0x54000463#32, 0xd379fc0a#32, 0x386b690c#32, 0xd100216d#32, 0x382b690a#32,
  0xaa2b03eb#32, 0x8a0901ad#32, 0xf940026e#32, 0xd37df169#32, 0x7103fd9f#32, 0x8b0d01cb#32, 0x3900216a#32, 0x540004e0#32,
  0xf869690a#32, 0xf87a7b2b#32, 0xf83a7b2a#32, 0xf829690b#32, 0x17ffffd9#32, 0x5280010c#32, 0x8a00012b#32, 0x8b0c016b#32,
  0x9100218c#32, 0x8a09016b#32, 0xfc6b6900#32, 0x0e20a800#32, 0x9e66000d#32, 0xb5fffb6d#32, 0x17fffff9#32, 0xfd400100#32,
  0x0e20a800#32, 0x9e66000b#32, 0xdac0016b#32, 0xdac0116b#32, 0xd343fd6b#32, 0x17ffffd9#32, 0xd379fc0a#32, 0x3835690a#32,
  0xd10022a8#32, 0xf940026b#32, 0x8a080128#32, 0x8b080168#32, 0x3900210a#32, 0xeb1602bf#32, 0x910006b5#32, 0x54000220#32,
  0xf9400279#32, 0x38756b28#32, 0x7102011f#32, 0x54ffff41#32, 0xaa3503fa#32, 0x17ffffb8#32, 0xa9402e6a#32, 0x38356958#32,
  0xd10022aa#32, 0xf940026c#32, 0x8a0a016a#32, 0x8b0a018a#32, 0x39002158#32, 0xf87a7b2a#32, 0xf829690a#32, 0x17ffffee#32,
  0xf9400668#32, 0x91000509#32, 0xd343fd29#32, 0xd37df12a#32, 0xcb090149#32, 0xf100211f#32, 0xf9400e6a#32, 0x9a893108#32,
  0xcb0a0108#32, 0xf9000a68#32, 0xa9444ff4#32, 0xa94357f6#32, 0xa9425ff8#32, 0xa94167fa#32, 0xa8c57bfd#32, 0xd65f03c0#32,
  0x91002120#32, 0xaa0903e1#32, 0xaa0203f5#32, 0xaa0803e2#32, 0x94000000#32, 0xaa1503e2#32, 0x17ffff93#32
]

/-- Canonical 572-byte machine code of `RawTableInner::rehash_in_place` (`size_of = 8`). -/
@[expose] def rehashInPlaceUsizeTemplateBytes : List (BitVec 8) :=
  wordsToBytes rehashInPlaceUsizeTemplateWords

/-- Structural check matching any crate-emitted `RawTableInner::rehash_in_place` (`size_of = 8`)
    atom whose `.call26` relocations at `+0x34` and `+0x230` target `memmoveTarget`. -/
structure RehashInPlaceUsizeAtomOk (memmoveTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_eq : atom.align = 4 := by decide
  bytes_eq : atom.bytes = rehashInPlaceUsizeTemplateBytes := by decide
  relocs_eq : atom.relocs = [
    { offset := 0x34, kind := .call26, target := memmoveTarget, addend := 0 },
    { offset := 0x230, kind := .call26, target := memmoveTarget, addend := 0 }
  ] := by decide

/-- Contract for the indirect `FnMut(&mut RawTableInner, usize) -> u64` hasher callback invoked via
    `blr x23` at `+0xa0` inside `RawTableInner::rehash_in_place`. -/
@[expose] def rehashHasherSpec (dataPtr rawTablePtr ctrl : BitVec 64)
    (scanIdx : Nat) (key hashVal : BitVec 64)
    (stackNeed : Nat) (HasherEnv : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = rawTablePtr ∧ rb.x2 = BitVec.ofNat 64 scanIdx⌝ ∗
    ptsToU64 rawTablePtr .full ctrl ∗
    ptsToU64 (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) .full key ∗
    HasherEnv
  post := fun _ rb' =>
    ptsToU64 rawTablePtr .full ctrl ∗
    ptsToU64 (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) .full key ∗
    HasherEnv ∗
    ⌜rb'.x0 = hashVal⌝

#derive_abi_frames rehashHasherSpec

end

public section

/-! ## 2. Canonical Atom & Pure/Spatial Helpers -/

@[expose] def rehashCanonMemmoveTarget : TargetRef := .sym "memmove" false

@[expose] def rehashCanonAtom : CodeAtom :=
  { id := { unit := "ruststd_rehash_in_place_usize_tpl", idx := 0 }
    align := 4
    bytes := rehashInPlaceUsizeTemplateBytes
    relocs := [
      { offset := 0x34, kind := .call26, target := rehashCanonMemmoveTarget, addend := 0 },
      { offset := 0x230, kind := .call26, target := rehashCanonMemmoveTarget, addend := 0 }
    ] }

abbrev usizeEntryRep : BitVec 64 → BitVec 64 → Unit → SepProp :=
  fun p k _ => ptsToU64 p .full k

/-- Non-vacuity witness for `usizeEntryRep`. -/
theorem usizeEntryRep_init (p k : BitVec 64) :
    ptsToU64 p .full k ⊢ usizeEntryRep p k () :=
  Entails.rfl

theorem ctrl_add_not_shl3_eq (ctrl : BitVec 64) (idx : Nat) :
    ctrl + ((~~~(BitVec.ofNat 64 idx)) <<< 3) = ctrl - BitVec.ofNat 64 (8 * (idx + 1)) := by
  have hof : BitVec.ofNat 64 (8 * (idx + 1)) = (BitVec.ofNat 64 idx + 1#64) * 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
  rw [hof]
  bv_solve

theorem mirror_write_addr_eq (ctrl : BitVec 64) (buckets idx : Nat) :
    ctrl + ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (buckets - 1)) + 8#64 =
      ctrl + BitVec.ofNat 64 (mirrorWriteOffset buckets idx) := by
  rw [BitVec.add_assoc, mirrorWriteOffset, BitVec.ofNat_add, groupBeforeOffset, BitVec.ofNat_toNat]
  rfl

theorem bv64_growth_left_eq {k items : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hle : items ≤ bucketToGrowthLeft (2 ^ k)) :
    let mask : BitVec 64 := BitVec.ofNat 64 (2 ^ k - 1)
    let buckets : BitVec 64 := mask + 1#64
    let q : BitVec 64 := buckets >>> 3
    let q7 : BitVec 64 := (q <<< 3) - q
    (if mask < 8#64 then mask else q7) - BitVec.ofNat 64 items =
      BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k) - items) := by
  have hpow4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hpow30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  have hgl_lt := bucketToGrowthLeft_lt_pow2 hk2
  have hgl_bv :
      (if BitVec.ofNat 64 (2 ^ k - 1) < 8#64 then BitVec.ofNat 64 (2 ^ k - 1)
       else (((BitVec.ofNat 64 (2 ^ k - 1) + 1#64) >>> 3) <<< 3) -
            ((BitVec.ofNat 64 (2 ^ k - 1) + 1#64) >>> 3)) =
      BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k)) := by
    apply BitVec.eq_of_toNat_eq
    have hbuckets : BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = BitVec.ofNat 64 (2 ^ k) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)]; omega
    rw [hbuckets]
    unfold bucketToGrowthLeft
    by_cases hlt8 : 2 ^ k < 8
    · have hk2_eq : k = 2 := by
        by_cases h3 : 3 ≤ k
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) h3; omega
        · omega
      subst hk2_eq; decide
    · by_cases heq8 : 2 ^ k = 8
      · have hk3_eq : k = 3 := by
          by_cases h2 : k = 2
          · subst h2; simp at hlt8
          · by_cases h4 : 4 ≤ k
            · have := Nat.pow_le_pow_right (by decide : 0 < 2) h4; omega
            · omega
        subst hk3_eq; decide
      · have hgt8 : 8 < 2 ^ k := by omega
        have hcond1 : ¬ (BitVec.ofNat 64 (2 ^ k - 1) < 8#64) := by
          rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 64)]
          change ¬ (2 ^ k - 1 < 8); omega
        have hcond2 : ¬ (2 ^ k ≤ 8) := by omega
        have hne0 : 2 ^ k ≠ 0 := by omega
        rw [ite_eq_right hcond1, ite_eq_right hne0, ite_eq_right hcond2]
        have hshr : (BitVec.ofNat 64 (2 ^ k) >>> 3).toNat = 2 ^ k / 8 := by
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)]
          exact Nat.shiftRight_eq_div_pow _ 3
        have hshl : ((BitVec.ofNat 64 (2 ^ k) >>> 3) <<< 3).toNat = (2 ^ k / 8) * 8 := by
          rw [BitVec.toNat_shiftLeft, hshr, Nat.shiftLeft_eq]
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_sub, hshr, hshl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : (2 ^ k / 8) * 7 < 2 ^ 64)]
        omega
  dsimp only
  rw [hgl_bv]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bucketToGrowthLeft (2 ^ k) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : items < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bucketToGrowthLeft (2 ^ k) - items < 2 ^ 64)]
  omega

private theorem swissBucketsBelowFrom_focus1 {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64) :
    ∀ (startIdx : Nat) (entries : List (BucketEntry K V)) {j : Nat} (hj : j < entries.length),
      ∃ R : SepProp,
        (SwissBucketsBelowFrom bucketSize entryRep ctrl startIdx entries ⊢
          (SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + j + 1))) (entries[j]'hj) ∗ R)) ∧
        (∀ ej' : BucketEntry K V,
          (SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + j + 1))) ej' ∗ R) ⊢
            SwissBucketsBelowFrom bucketSize entryRep ctrl startIdx (entries.set j ej'))
  | _, [], _, hj => by simp at hj
  | startIdx, _ :: es, 0, _ =>
    ⟨SwissBucketsBelowFrom bucketSize entryRep ctrl (startIdx + 1) es, Entails.rfl, fun _ => Entails.rfl⟩
  | startIdx, e :: es, j + 1, hj => by
    obtain ⟨R0, hopen0, hclose0⟩ := swissBucketsBelowFrom_focus1 bucketSize entryRep ctrl (startIdx + 1) es (by simpa using hj)
    refine ⟨SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) e ∗ R0, ?_, ?_⟩
    · dsimp only [SwissBucketsBelowFrom]; rw [show startIdx + (j + 1) + 1 = startIdx + 1 + j + 1 by omega]
      exact Entails.trans (sepConj_mono Entails.rfl hopen0) (by sep_perm)
    · intro ej'; dsimp only [List.set, SwissBucketsBelowFrom]
      rw [show startIdx + (j + 1) + 1 = startIdx + 1 + j + 1 by omega]
      exact Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (hclose0 ej'))

private theorem swissBucketsBelowFrom_focus2 {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64) :
    ∀ (startIdx : Nat) (entries : List (BucketEntry K V)) {i j : Nat}
      (hi : i < entries.length) (hj : j < entries.length) (_hne : i ≠ j),
      ∃ R : SepProp,
        (SwissBucketsBelowFrom bucketSize entryRep ctrl startIdx entries ⊢
          (SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + i + 1))) (entries[i]'hi) ∗
           SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + j + 1))) (entries[j]'hj) ∗ R)) ∧
        (∀ ei' ej' : BucketEntry K V,
          (SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + i + 1))) ei' ∗
           SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + j + 1))) ej' ∗ R) ⊢
            SwissBucketsBelowFrom bucketSize entryRep ctrl startIdx ((entries.set i ei').set j ej'))
  | _, [], _, _, hi, _, _ => by simp at hi
  | _, _ :: _, 0, 0, _, _, hne => False.elim (hne rfl)
  | startIdx, _ :: es, 0, j + 1, _, hj, _ => by
    obtain ⟨R1, hopen1, hclose1⟩ := swissBucketsBelowFrom_focus1 bucketSize entryRep ctrl (startIdx + 1) es (by simpa using hj)
    refine ⟨R1, ?_, ?_⟩
    · dsimp only [SwissBucketsBelowFrom]; rw [Nat.add_zero, show startIdx + (j + 1) + 1 = startIdx + 1 + j + 1 by omega]
      exact sepConj_mono Entails.rfl hopen1
    · intro ei' ej'; dsimp only [List.set, SwissBucketsBelowFrom]
      rw [Nat.add_zero, show startIdx + (j + 1) + 1 = startIdx + 1 + j + 1 by omega]
      exact sepConj_mono Entails.rfl (hclose1 ej')
  | startIdx, _ :: es, i + 1, 0, hi, _, _ => by
    obtain ⟨R1, hopen1, hclose1⟩ := swissBucketsBelowFrom_focus1 bucketSize entryRep ctrl (startIdx + 1) es (by simpa using hi)
    refine ⟨R1, ?_, ?_⟩
    · dsimp only [SwissBucketsBelowFrom]; rw [Nat.add_zero, show startIdx + (i + 1) + 1 = startIdx + 1 + i + 1 by omega]
      exact Entails.trans (sepConj_mono Entails.rfl hopen1) (by sep_perm)
    · intro ei' ej'; dsimp only [List.set, SwissBucketsBelowFrom]
      rw [Nat.add_zero, show startIdx + (i + 1) + 1 = startIdx + 1 + i + 1 by omega]
      exact Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (hclose1 ei'))
  | startIdx, e :: es, i + 1, j + 1, hi, hj, hne => by
    obtain ⟨R0, hopen0, hclose0⟩ := swissBucketsBelowFrom_focus2 bucketSize entryRep ctrl (startIdx + 1) es
      (by simpa using hi) (by simpa using hj) (fun h => hne (by rw [h]))
    refine ⟨SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) e ∗ R0, ?_, ?_⟩
    · dsimp only [SwissBucketsBelowFrom]
      rw [show startIdx + (i + 1) + 1 = startIdx + 1 + i + 1 by omega, show startIdx + (j + 1) + 1 = startIdx + 1 + j + 1 by omega]
      exact Entails.trans (sepConj_mono Entails.rfl hopen0) (by sep_perm)
    · intro ei' ej'; dsimp only [List.set, SwissBucketsBelowFrom]
      rw [show startIdx + (i + 1) + 1 = startIdx + 1 + i + 1 by omega, show startIdx + (j + 1) + 1 = startIdx + 1 + j + 1 by omega]
      exact Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (hclose0 ei' ej'))

private theorem swissBucketsBelowAt_focus1 {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) {j : Nat} (hj : j < entries.length) :
    ∃ R : SepProp,
      (SwissBucketsBelowAt bucketSize entryRep ctrl entries ⊢
        (SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (j + 1))) (entries[j]'hj) ∗ R)) ∧
      (∀ ej' : BucketEntry K V,
        (SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (j + 1))) ej' ∗ R) ⊢
          SwissBucketsBelowAt bucketSize entryRep ctrl (entries.set j ej')) := by
  simpa [SwissBucketsBelowAt] using swissBucketsBelowFrom_focus1 bucketSize entryRep ctrl 0 entries hj

theorem swissBucketsBelowAt_focus2 {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    (entries : List (BucketEntry K V)) {i j : Nat}
    (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j) :
    ∃ R : SepProp,
      (SwissBucketsBelowAt bucketSize entryRep ctrl entries ⊢
        (SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (i + 1))) (entries[i]'hi) ∗
         SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (j + 1))) (entries[j]'hj) ∗ R)) ∧
      (∀ ei' ej' : BucketEntry K V,
        (SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (i + 1))) ei' ∗
         SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (j + 1))) ej' ∗ R) ⊢
          SwissBucketsBelowAt bucketSize entryRep ctrl ((entries.set i ei').set j ej')) := by
  simpa [SwissBucketsBelowAt] using swissBucketsBelowFrom_focus2 bucketSize entryRep ctrl 0 entries hi hj hne

theorem swissBucketsBelowFrom_congr_finish {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64) :
    ∀ (startIdx : Nat) (xs ys : List (BucketEntry K V)),
      xs.length = ys.length →
      (∀ j (hx : j < xs.length) (hy : j < ys.length),
        (ys[j]'hy = .empty ∧ (xs[j]'hx).isFull = false) ∨
        (∃ k v, ys[j]'hy = .full k v ∧ xs[j]'hx = .full k v)) →
      SwissBucketsBelowFrom bucketSize entryRep ctrl startIdx xs ⊢
        SwissBucketsBelowFrom bucketSize entryRep ctrl startIdx ys
  | _, [], [], _, _ => Entails.rfl
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | startIdx, x :: xs, y :: ys, hlen, hpt => by
    have h0 := hpt 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at h0
    have hhd : SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) x ⊢
        SwissBucketAt bucketSize entryRep (ctrl - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) y := by
      rcases h0 with ⟨hy_emp, hx_nf⟩ | ⟨k, v, hy_f, hx_f⟩
      · rw [hy_emp]; cases x with | empty => exact Entails.rfl | deleted => exact Entails.rfl | full _ _ => simp [BucketEntry.isFull] at hx_nf
      · rw [hy_f, hx_f]; exact Entails.rfl
    exact sepConj_mono hhd (swissBucketsBelowFrom_congr_finish bucketSize entryRep ctrl (startIdx + 1) xs ys
      (by simpa using hlen) (fun j hx hy => by simpa using hpt (j + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)))

theorem writeSlice_single_eq_set {bs : List (BitVec 8)} {idx : Nat} {b : BitVec 8}
    (hidx : idx < bs.length) :
    writeSlice bs idx [b] = bs.set idx b := by
  unfold writeSlice
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  by_cases hlt : i < idx
  · have hm : i < min idx bs.length := by omega
    simp [List.length_take, hm, List.getElem_set_ne (by omega : idx ≠ i)]
  · by_cases heq : i = idx
    · subst heq; simp [List.length_take, Nat.min_eq_left (by omega : i ≤ bs.length)]
    · have hlen1 : (bs.take idx ++ [b]).length = idx + 1 := by
        simp [List.length_take, Nat.min_eq_left (by omega : idx ≤ bs.length)]
      rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_set_ne (by omega)]
      congr 1; simp [hlen1]; omega

private theorem ctrl_focus_write_two {k idx : Nat} {bs : List (BitVec 8)} {b : BitVec 8}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hidx : idx < 2 ^ k) (hlen : bs.length = 2 ^ k + 8) :
    writeSlice (writeSlice bs idx [b]) (mirrorWriteOffset (2 ^ k) idx) [b] =
      setCtrl (2 ^ k) bs idx b := by
  have hm_lt : mirrorWriteOffset (2 ^ k) idx < bs.length := by
    have := mirrorWriteOffset_lt (k := k) (idx := idx) hk30; omega
  have hpow4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  rw [writeSlice_single_eq_set (by omega : idx < bs.length),
      writeSlice_single_eq_set (by rw [List.length_set]; exact hm_lt)]
  rfl

/-! ## 3. Machine Proof Phases -/

@[expose] def RehashSavedRegs (rb0 rb : MachineRegs) (rawTablePtr dataPtr hasherPc : BitVec 64) (k : Nat) : Prop :=
  rb.sp = rb0.sp - 80#64 ∧ rb.x29 = rb0.sp - 80#64 ∧
  rb.x19 = rawTablePtr ∧ rb.x20 = dataPtr ∧
  rb.x22 = BitVec.ofNat 64 (2 ^ k - 1) ∧ rb.x23 = hasherPc ∧ rb.x24 = 0xff#64 ∧
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧ rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧ rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧ rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧ rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem RehashSavedRegs.of_cs {rb0 rb1 rb2 : MachineRegs}
    {rawTablePtr dataPtr hasherPc : BitVec 64} {k : Nat}
    (h1 : RehashSavedRegs rb0 rb1 rawTablePtr dataPtr hasherPc k) (h2 : CalleeSavedPreserved rb1 rb2) :
    RehashSavedRegs rb0 rb2 rawTablePtr dataPtr hasherPc k := by
  rcases h1 with ⟨a, b, c, d, e, f, g, h, i, j, l, m, n, o, p, q, r⟩
  exact ⟨h2.sp_eq.trans a, h2.x29_eq.trans b, h2.x19_eq.trans c, h2.x20_eq.trans d,
    h2.x22_eq.trans e, h2.x23_eq.trans f, h2.x24_eq.trans g, h2.x27_eq.trans h, h2.x28_eq.trans i,
    h2.d8_eq.trans j, h2.d9_eq.trans l, h2.d10_eq.trans m, h2.d11_eq.trans n,
    h2.d12_eq.trans o, h2.d13_eq.trans p, h2.d14_eq.trans q, h2.d15_eq.trans r⟩

@[expose] def RehashStateProp (rawTablePtr ctrl growthLeftOld : BitVec 64)
    (k items : Nat) (hashFn : BitVec 64 → BitVec 64)
    (ctrlEntries physEntries : List (BucketEntry (BitVec 64) Unit))
    (HasherEnv : SepProp) : SepProp :=
  ptsToU64 rawTablePtr .full ctrl ∗
  ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ k - 1)) ∗
  ptsToU64 (rawTablePtr + 16#64) .full growthLeftOld ∗
  ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 items) ∗
  SwissBucketsBelowAt 8 usizeEntryRep ctrl physEntries ∗
  ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hashFn))) ∗
  HasherEnv

theorem rehashCanonAtom_bytes_len : rehashCanonAtom.bytes.length = 572 := by
  decide +kernel

theorem readSlice_eight_eq_leBytes64 (bs : List (BitVec 8)) (off : Nat)
    (hbnd : off + 8 ≤ bs.length) :
    readSlice bs off 8 = leBytes64 (leWord64 bs off) := by
  apply List.ext_getElem (by simp [readSlice]; omega)
  intro i hi1 hi2
  have hi8 : i < 8 := by simp at hi2; exact hi2
  have h1 : (readSlice bs off 8)[i]'hi1 = bs[off + i]'(by omega) := by
    simp [readSlice]
  rw [h1]
  have h2 : (leBytes64 (leWord64 bs off))[i]'hi2 = byteLane64 (leWord64 bs off) i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [leBytes64, byteLane64]; bv_solve)
  rw [h2, byteLane64_leWord64 bs off hi8, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Phase 1 (`+0x5c → +0x74`): SIMD convert loop turning `8 * rem` control bytes via
    `cmlt v1.8b, v1.8b, #0; orr v1.8b, v1.8b, v0.8b`. -/
theorem rehash_convert_loop_ok {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hctx : ctx ⊢ CodeAtomLoaded rehashCanonAtom pl)
    {ctrl : BitVec 64} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (rem : Nat) (hrem_pos : 0 < rem)
    {off : Nat} (hbnd : off + 8 * rem ≤ bs.length) (hlim : bs.length < 2 ^ 63)
    {rb : MachineRegs}
    (hx10 : rb.x10 = BitVec.ofNat 64 rem)
    (hx11 : rb.x11 = ctrl + BitVec.ofNat 64 off)
    (hv0 : rb.simd.v0 = BitVec.zeroExtend 128 0x8080808080808080#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.x2 = rb.x2 → rb'.x8 = rb.x8 → rb'.x9 = rb.x9 →
      CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x74#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo ctrl .full (rehashConvPrefix bs (off + 8 * rem)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x5c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo ctrl .full (rehashConvPrefix bs off) ∗ R) post := by
  induction rem generalizing off rb with
  | zero => omega
  | succ rem' ih =>
    have hlen_pre : (rehashConvPrefix bs off).length = bs.length := rehashConvPrefix_length bs off
    have h8_le : off + 8 ≤ (rehashConvPrefix bs off).length := by omega
    have hw_eq : leWord64 (rehashConvPrefix bs off) off = leWord64 bs off :=
      leWord64_rehashConvPrefix_self bs (by omega)
    have hslice_eq : readSlice (rehashConvPrefix bs off) off 8 = leBytes64 (leWord64 bs off) := by
      rw [← hw_eq]
      exact readSlice_eight_eq_leBytes64 (rehashConvPrefix bs off) off h8_le
    have hfoc := ptsTo_focus_eq_simplified (base := ctrl) (addr := ctrl + BitVec.ofNat 64 off)
      (dq := .full) (fullBs := rehashConvPrefix bs off)
      (sliceBs := leBytes64 (leWord64 bs off)) (off := off) (len := 8) rfl (by omega) hslice_eq
    refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
      ptsTo ctrl .full (rehashConvPrefix bs off) ∗ (ctx ∗ regsOwn rb ∗ R))
      (Entails.trans (sepConj_mono (by rw [hfoc]; exact Entails.rfl) Entails.rfl) (by sep_perm))) ?_
    sym_steps to 0x64
    refine step_atom_cmlt8b hctx (off := 0x64) (rn := 1#5) (rd := 1#5)
      (hoff_bound := by rw [rehashCanonAtom_bytes_len]; omega)
      (hdec := by decide +kernel)
      (hcont := ?_)
    sym_steps to 0x70
    have hstore_eq : leBytes64 (BitVec.truncate 64
        ((evalCmltZero8b (BitVec.zeroExtend 128 (leWord64 bs off))) |||
         BitVec.zeroExtend 128 0x8080808080808080#64)) =
        (leBytes64 (leWord64 bs off)).map rehashCtrlByte := by
      rw [evalCmltZero8b_eq_pure]
      have htrunc : BitVec.truncate 64 (pureCmltZero8b (BitVec.zeroExtend 128 (leWord64 bs off)) |||
          BitVec.zeroExtend 128 0x8080808080808080#64) =
          ((pureCmltZero8b (BitVec.zeroExtend 128 (leWord64 bs off))).truncate 64) ||| BITMASK_MASK := by
        bv_solve
      rw [htrunc]
      exact rehashCtrlWord64_leBytes64 (leWord64 bs off)
    have hunfoc := ptsTo_unfocus_write (base := ctrl) (addr := ctrl + BitVec.ofNat 64 off)
      (dq := .full) (fullBs := rehashConvPrefix bs off) (off := off) (len := 8)
      (patch := (leBytes64 (leWord64 bs off)).map rehashCtrlByte)
      (outBs := rehashConvPrefix bs (off + 8)) rfl (by simp)
      (rehashConvPrefix_step_eight bs (by omega))
    have hpts_eq :
        ptsTo (ctrl + BitVec.ofNat 64 off) .full
            (leBytes64 (BitVec.truncate 64
              (evalCmltZero8b (BitVec.zeroExtend 128 (leWord64 bs off)) ||| rb.simd.v0))) =
        ptsTo (ctrl + BitVec.ofNat 64 off) .full ((leBytes64 (leWord64 bs off)).map rehashCtrlByte) := by
      rw [hv0, hstore_eq]
    sep_rw [hpts_eq]
    sep_apply hunfoc
    sym_branch hbr
    · -- taken (`b.ne 0x5c`): rem' > 0
      have hrem'_pos : 0 < rem' := by
        apply Classical.byContradiction; intro h0
        have hr0 : rem' = 0 := by omega
        subst hr0; rw [hx10] at hbr; simp at hbr
      refine ih hrem'_pos (off := off + 8) (by omega) ?_ ?_ ?_ ?_
      · dsimp only; rw [hx10]; apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]; omega
      · dsimp only; rw [hx11, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : off + 8 < 2 ^ 64)]
      · exact hv0
      · intro rb' hx2 hx8 hx9 hcs
        have hadd : off + 8 + 8 * rem' = off + 8 * (rem' + 1) := by omega
        rw [hadd]
        exact hcont rb' hx2 hx8 hx9 (CalleeSavedPreserved.trans {} hcs)
    · -- fallthrough (`rem' = 0`): exit to `0x74`
      have hr0 : rem' = 0 := by
        apply Classical.byContradiction; intro hne
        rw [hx10] at hbr
        have h1 : BitVec.ofNat 64 (rem' + 1) = 1#64 := by simpa using hbr
        have ht := congrArg BitVec.toNat h1
        simp [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at ht; omega
      subst hr0
      rw [show off + 8 = off + 8 * (0 + 1) by omega]
      exact hcont _ rfl rfl rfl {}

theorem pow2_four_or_ge8 {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · exact Or.inl (by subst h2; decide)
  · have h3 : 3 ≤ k := by omega
    exact Or.inr (Nat.pow_le_pow_right (by decide : 0 < 2) h3)

theorem focus_ctrl_byte_at {k idx : Nat} {ctrl : BitVec 64}
    {entries : List (BucketEntry (BitVec 64) Unit)} {hashFn : BitVec 64 → BitVec 64}
    (hk2 : 2 ≤ k) (hlc : entries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte hashFn))) =
      ptsTo (ctrl + BitVec.ofNat 64 idx) .full [(entries[idx]'(by omega)).ctrlByte hashFn] ∗
      PtsToFocusedRest ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte hashFn))) idx 1 := by
  have hb48 := pow2_four_or_ge8 hk2
  have hplen : (entries.map (BucketEntry.ctrlByte hashFn)).length = 2 ^ k := by simp [hlc]
  have hmlen : (mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte hashFn))).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length hplen hb48
  refine ptsTo_focus_eq_simplified (base := ctrl) (addr := ctrl + BitVec.ofNat 64 idx)
    (dq := .full) (fullBs := mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte hashFn)))
    (sliceBs := [(entries[idx]'(by omega)).ctrlByte hashFn]) (off := idx) (len := 1) rfl (by omega) ?_
  have hget : (mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte hashFn)))[idx]'(by omega) =
      (entries[idx]'(by omega)).ctrlByte hashFn := by
    have h0 := mirrorCtrlBytes_getElem_groupLaneByte (primary := entries.map (BucketEntry.ctrlByte hashFn))
      (pos := idx) (lane := 0) (by rw [hplen]; exact hb48) (by rw [hplen]; exact hidx) (by decide)
    simp only [Nat.add_zero, hplen] at h0; rw [h0]; unfold groupLaneByte
    have hnp : ¬ ((entries.map (BucketEntry.ctrlByte hashFn)).length = 4 ∧ 4 ≤ idx + 0 ∧ idx + 0 < 8) := by
      rw [hplen]; intro ⟨h4, hge, _⟩; omega
    rw [ite_eq_right hnp, Nat.add_zero, hplen, Nat.mod_eq_of_lt hidx,
        List.getElem?_eq_getElem (by rw [hplen]; exact hidx), Option.getD_some, List.getElem_map]
  apply List.ext_getElem (by simp [readSlice]; omega)
  intro i hi1 hi2; obtain rfl : i = 0 := by simp at hi2; omega
  simp [readSlice, hget]

theorem focus_ctrl_mirror_at {k idx : Nat} {ctrl : BitVec 64} {bs : List (BitVec 8)}
    (hk30 : k ≤ 30) (hlen : bs.length = 2 ^ k + 8) :
    let mOff := mirrorWriteOffset (2 ^ k) idx
    ptsTo ctrl .full bs =
      ptsTo (ctrl + BitVec.ofNat 64 mOff) .full
        [bs[mOff]'(by have := mirrorWriteOffset_lt (k := k) (idx := idx) hk30; omega)] ∗
      PtsToFocusedRest ctrl .full bs mOff 1 := by
  have hm_lt : mirrorWriteOffset (2 ^ k) idx < bs.length := by
    have := mirrorWriteOffset_lt (k := k) (idx := idx) hk30; omega
  refine ptsTo_focus_eq_simplified (base := ctrl)
    (addr := ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) idx))
    (dq := .full) (fullBs := bs) (sliceBs := [bs[mirrorWriteOffset (2 ^ k) idx]'hm_lt])
    (off := mirrorWriteOffset (2 ^ k) idx) (len := 1) rfl (by omega) ?_
  apply List.ext_getElem (by simp [readSlice]; omega)
  intro i hi1 hi2; obtain rfl : i = 0 := by simp at hi2; omega
  simp [readSlice]

theorem setCtrl_mirror_entries {k idx : Nat} {hashFn : BitVec 64 → BitVec 64}
    {entries : List (BucketEntry (BitVec 64) Unit)} (e' : BucketEntry (BitVec 64) Unit)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlc : entries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    writeSlice (writeSlice (mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte hashFn)))
        idx [e'.ctrlByte hashFn])
      (mirrorWriteOffset (2 ^ k) idx) [e'.ctrlByte hashFn] =
      mirrorCtrlBytes (2 ^ k) ((entries.set idx e').map (BucketEntry.ctrlByte hashFn)) := by
  have hplen : (entries.map (BucketEntry.ctrlByte hashFn)).length = 2 ^ k := by simp [hlc]
  rw [ctrl_focus_write_two hk2 hk30 hidx (mirrorCtrlBytes_length hplen (pow2_four_or_ge8 hk2)),
      setCtrl_mirrorCtrlBytes (e'.ctrlByte hashFn) hk2 hk30 hplen hidx, List.map_set]

private theorem evalCmltZero8b_mirrorCtrl_eq {primary : List (BitVec 8)} {pos : Nat}
    (hb : primary.length = 4 ∨ 8 ≤ primary.length) (hpos : pos < primary.length) :
    let w := leWord64 (mirrorCtrlBytes primary.length primary) pos
    let m8 := packMask8 (fun l => isSpecialTag (groupLaneByte primary pos l))
    BitVec.truncate 64 (evalCmltZero8b (BitVec.zeroExtend 128 w)) = expandByteMask m8 := by
  dsimp only
  rw [evalCmltZero8b_eq_pure, pureCmltZero8b_eq_expandByteMask,
      Pure.SwissTable.truncate64_zeroExtend128, Pure.SwissTable.truncate64_zeroExtend128]
  congr 1; unfold matchEmptyOrDeleted
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [packMask8_getLsbD _ hi, packMask8_getLsbD _ hi, byteLane64_leWord64_mirrorCtrlBytes hb hpos hi]
  unfold isSpecialTag; bv_solve

/-- Phase 2 (`+0x13c → +0xc0`): quadratic probe loop inside `rehash_in_place`. -/
private theorem rehash_probe_loop_ok {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hctx : ctx ⊢ CodeAtomLoaded rehashCanonAtom pl)
    {ctrl h : BitVec 64} {k step : Nat} {primary : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hp : primary.length = 2 ^ k)
    (hstep_le : step ≤ 2 ^ k / 8)
    (hhit : ∃ lane < 8, isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) step) lane) = true)
    (hprev : ∀ s l : Nat, s < step → l < 8 →
      isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) s) l) = false)
    {s : Nat} (hs_pos : 0 < s) (hs_le : s ≤ step)
    {rb : MachineRegs}
    (hx8 : rb.x8 = ctrl) (hx9 : rb.x9 = BitVec.ofNat 64 (2 ^ k - 1))
    (hx11 : rb.x11 = BitVec.ofNat 64 (probeGroupPos h (2 ^ k) (s - 1)))
    (hx12 : rb.x12 = BitVec.ofNat 64 (8 * s))
    (hcont : ∀ rb' : MachineRegs,
      rb'.x0 = rb.x0 → rb'.x8 = ctrl → rb'.x9 = BitVec.ofNat 64 (2 ^ k - 1) → rb'.x10 = rb.x10 →
      rb'.x11 = BitVec.ofNat 64 (probeGroupPos h (2 ^ k) step) →
      rb'.x13 = expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) step) l))) →
      CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0xc0#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗ R) post) :
    Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x13c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗ R) post := by
  have hb48 := pow2_four_or_ge8 hk2
  have hpow4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hpow30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  have hmlen : (mirrorCtrlBytes (2 ^ k) primary).length = 2 ^ k + 8 := mirrorCtrlBytes_length hp hb48
  suffices hgen : ∀ (rem : Nat) {s : Nat} {rb : MachineRegs},
      step - s = rem → 0 < s → s ≤ step →
      rb.x8 = ctrl → rb.x9 = BitVec.ofNat 64 (2 ^ k - 1) →
      rb.x11 = BitVec.ofNat 64 (probeGroupPos h (2 ^ k) (s - 1)) →
      rb.x12 = BitVec.ofNat 64 (8 * s) →
      (∀ rb' : MachineRegs,
        rb'.x0 = rb.x0 → rb'.x8 = ctrl → rb'.x9 = BitVec.ofNat 64 (2 ^ k - 1) → rb'.x10 = rb.x10 →
        rb'.x11 = BitVec.ofNat 64 (probeGroupPos h (2 ^ k) step) →
        rb'.x13 = expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) step) l))) →
        CalleeSavedPreserved rb rb' →
        Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0xc0#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗ R) post) →
      Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x13c#64)
        (ctx ∗ regsOwn rb ∗ ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗ R) post from
    hgen (step - s) rfl hs_pos hs_le hx8 hx9 hx11 hx12 hcont
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro s rb hrem hs_pos hs_le hx8 hx9 hx11 hx12 hcont
    have hpos_lt : probeGroupPos h (2 ^ k) s < 2 ^ k := Nat.mod_lt _ (by omega)
    have hpos_prev_lt : probeGroupPos h (2 ^ k) (s - 1) < 2 ^ k := Nat.mod_lt _ (by omega)
    have hpos_next : ((BitVec.ofNat 64 (probeGroupPos h (2 ^ k) (s - 1)) + BitVec.ofNat 64 (8 * s)) &&&
        BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 (probeGroupPos h (2 ^ k) s) := by
      have hbv := probeGroupPos_succ_bv h hk30 (step := s - 1) (by omega)
      rw [Nat.sub_add_cancel hs_pos] at hbv
      apply BitVec.eq_of_toNat_eq
      rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : probeGroupPos h (2 ^ k) s < 2 ^ 64)]
    have hfoc := ptsTo_focus_eq_simplified (base := ctrl)
      (addr := ctrl + BitVec.ofNat 64 (probeGroupPos h (2 ^ k) s)) (dq := .full)
      (fullBs := mirrorCtrlBytes (2 ^ k) primary)
      (sliceBs := leBytes64 (leWord64 (mirrorCtrlBytes (2 ^ k) primary) (probeGroupPos h (2 ^ k) s)))
      (off := probeGroupPos h (2 ^ k) s) (len := 8) rfl (by omega)
      (readSlice_eight_eq_leBytes64 _ _ (by omega))
    refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
      ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗ (ctx ∗ regsOwn rb ∗ R))
      (Entails.trans (sepConj_mono (by rw [hfoc]; exact Entails.rfl) Entails.rfl) (by sep_perm))) ?_
    sym_steps to 0x148
    have haddr_eq : rb.x8 + ((rb.x11 + rb.x12) &&& rb.x9) =
        ctrl + BitVec.ofNat 64 (probeGroupPos h (2 ^ k) s) := by rw [hx8, hx9, hx11, hx12, hpos_next]
    sym_steps to 0x14c
    refine step_atom_cmlt8b hctx (off := 0x14c) (rn := 0#5) (rd := 0#5)
      (hoff_bound := by rw [rehashCanonAtom_bytes_len]; omega)
      (hdec := by decide +kernel) (hcont := ?_)
    sym_steps to 0x154
    have hunfoc := ptsTo_unfocus_ro (base := ctrl)
      (addr := ctrl + BitVec.ofNat 64 (probeGroupPos h (2 ^ k) s)) (dq := .full)
      (fullBs := mirrorCtrlBytes (2 ^ k) primary)
      (sliceBs := leBytes64 (leWord64 (mirrorCtrlBytes (2 ^ k) primary) (probeGroupPos h (2 ^ k) s)))
      (off := probeGroupPos h (2 ^ k) s) (len := 8) rfl
      (readSlice_eight_eq_leBytes64 _ _ (by omega)).symm
    sep_apply hunfoc
    have hx13_eq : BitVec.truncate 64
        (evalCmltZero8b (BitVec.zeroExtend 128 (leWord64 (mirrorCtrlBytes (2 ^ k) primary) (probeGroupPos h (2 ^ k) s)))) =
        expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) s) l))) := by
      have h1 := evalCmltZero8b_mirrorCtrl_eq (primary := primary) (pos := probeGroupPos h (2 ^ k) s)
        (by rw [hp]; exact hb48) (by rw [hp]; exact hpos_lt)
      simpa [hp] using h1
    sym_branch hbr
    · by_cases hdone : s = step
      · subst hdone
        exact hcont _ rfl hx8 hx9 rfl (by dsimp only; rw [hx9, hx11, hx12]; exact hpos_next) hx13_eq {}
      · exfalso
        have hm0 : packMask8 (fun l => isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) s) l)) = 0#8 := by
          apply Classical.byContradiction; intro hne
          obtain ⟨l, hl, htrue⟩ := (packMask8_ne_zero_iff _).mp hne
          rw [hprev s l (by omega) hl] at htrue; exact Bool.noConfusion htrue
        rw [hx13_eq, hm0] at hbr; simp at hbr
    · by_cases hdone : s = step
      · exfalso; subst hdone
        have hm_ne : packMask8 (fun l => isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) s) l)) ≠ 0#8 :=
          (packMask8_ne_zero_iff _).mpr hhit
        rw [hx13_eq] at hbr
        exact hm_ne ((expandByteMask_eq_zero_iff _).mp (by simpa using hbr))
      · sym_step
        refine ih (step - (s + 1)) (by omega) (s := s + 1) rfl (by omega) (by omega) hx8 hx9
          (by dsimp only; rw [hx9, hx11, hx12]; simpa using hpos_next)
          (by dsimp only; rw [hx12]; apply BitVec.eq_of_toNat_eq
              simp [Nat.mod_eq_of_lt (by omega : 8 * s < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 8 * (s + 1) < 2 ^ 64)]; omega)
          (fun rb' h0 h8 h9 h10 h11 h13 hcs => hcont rb' h0 h8 h9 h10 h11 h13 (CalleeSavedPreserved.trans {} hcs))

theorem and_mask_hash_eq (h : BitVec 64) {k : Nat} (hk30 : k ≤ 30) :
    (BitVec.ofNat 64 (2 ^ k - 1) &&& h) = BitVec.ofNat 64 (h.toNat % 2 ^ k) := by
  have hpow30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  have hlt : h.toNat % 2 ^ k < 2 ^ 64 := by have := Nat.mod_lt h.toNat (Nat.two_pow_pos k); omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.and_comm, and_bucketMask_toNat _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Phase 3 (`+0x94 → +0xd8`): invokes the indirect hasher (`blr x23`) and runs the inline
    `find_insert_index` probe (including the 4-bucket padding fallback at `+0x15c`). -/
theorem rehash_select_slot_ok {onExit : ProcessOutcome → Prop}
    {ctx R HasherEnv : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hctx : ctx ⊢ CodeAtomLoaded rehashCanonAtom pl)
    {rawTablePtr dataPtr hasherPc ctrl growthLeftOld : BitVec 64}
    {k items scanIdx : Nat} {hashFn : BitVec 64 → BitVec 64}
    {ctrlEntries physEntries origEntries : List (BucketEntry (BitVec 64) Unit)}
    {key : BitVec 64} {hasherStackNeed : Nat} {post : BitVec 64 → SepProp}
    (hinv : RehashInPlaceInv hashFn k ctrlEntries physEntries origEntries scanIdx)
    (hscan : scanIdx < 2 ^ k)
    (hphys : physEntries[scanIdx]'(by have := hinv.2.2.2.1; omega) = .full key ())
    (hhasher : AbiCallOk onExit hasherPc ctx
      (rehashHasherSpec dataPtr rawTablePtr ctrl scanIdx key (hashFn key) hasherStackNeed HasherEnv))
    {rb : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx19 : rb.x19 = rawTablePtr) (hx20 : rb.x20 = dataPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 scanIdx) (hx22 : rb.x22 = BitVec.ofNat 64 (2 ^ k - 1))
    (hx23 : rb.x23 = hasherPc)
    (hcont : ∀ (rb' : MachineRegs) (newIdx : Nat) (hnew : newIdx < 2 ^ k),
      rb'.x0 = hashFn key → rb'.x8 = ctrl → rb'.x9 = BitVec.ofNat 64 (2 ^ k - 1) →
      rb'.x10 = BitVec.ofNat 64 ((hashFn key).toNat % 2 ^ k) →
      rb'.x11 = BitVec.ofNat 64 newIdx →
      CalleeSavedPreserved rb rb' →
      (ctrlEntries[newIdx]'(by have := hinv.2.2.1; omega)).isSpecial = true →
      (3 ≤ k → ∃ step lane : Nat, step < 2 ^ k ∧ lane < 8 ∧
        (probeGroupPos (hashFn key) (2 ^ k) step + lane) % 2 ^ k = newIdx ∧
        ∀ s l : Nat, s < step → l < 8 →
          isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte hashFn))
            (probeGroupPos (hashFn key) (2 ^ k) s) l) = false) →
      Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0xd8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp hasherStackNeed ∗
          RehashStateProp rawTablePtr ctrl growthLeftOld k items hashFn ctrlEntries physEntries HasherEnv ∗ R) post) :
    Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0x94#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp hasherStackNeed ∗
        RehashStateProp rawTablePtr ctrl growthLeftOld k items hashFn ctrlEntries physEntries HasherEnv ∗ R) post := by
  have hk2 := hinv.1; have hk30 := hinv.2.1; have hlc := hinv.2.2.1; have hlp := hinv.2.2.2.1
  have hb48 := pow2_four_or_ge8 hk2
  have hpow4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hpow30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  let primary := ctrlEntries.map (BucketEntry.ctrlByte hashFn)
  have hplen : primary.length = 2 ^ k := by simp [primary, hlc]
  have hmlen : (mirrorCtrlBytes (2 ^ k) primary).length = 2 ^ k + 8 := mirrorCtrlBytes_length hplen hb48
  -- 1. Focus bucket `scanIdx` and call `blr x23` (`rehashHasherSpec`) at `+0xa0`.
  obtain ⟨RBuck, hopenB, hcloseB⟩ := swissBucketsBelowAt_focus1 8 usizeEntryRep ctrl physEntries (by omega : scanIdx < physEntries.length)
  rw [hphys] at hopenB
  dsimp only [RehashStateProp]
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    SwissBucketsBelowAt 8 usizeEntryRep ctrl physEntries ∗ _)
    (Entails.trans (sepConj_mono hopenB Entails.rfl) (by sep_perm))) ?_
  sym_steps to 0xa0
  dsimp only [SwissBucketAt, usizeEntryRep]
  let Rblr : SepProp :=
    RBuck ∗ ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ k - 1)) ∗
    ptsToU64 (rawTablePtr + 16#64) .full growthLeftOld ∗
    ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 items) ∗
    ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗ R
  let rb_blr : MachineRegs := { rb with x0 := rb.x20, x1 := rb.x19, x2 := rb.x21 }
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_blr ∗ StackBelow rb.sp hasherStackNeed ∗
      (rehashHasherSpec dataPtr rawTablePtr ctrl scanIdx key (hashFn key) hasherStackNeed HasherEnv).pre rb_blr ∗ Rblr) ?_ ?_
  · dsimp only [rehashHasherSpec, Rblr]
    refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ regsOwn rb_blr ∗ StackBelow rb.sp hasherStackNeed ∗
      (ptsToU64 rawTablePtr .full ctrl ∗ ptsToU64 (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) .full key ∗ HasherEnv) ∗
      (RBuck ∗ ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ k - 1)) ∗
       ptsToU64 (rawTablePtr + 16#64) .full growthLeftOld ∗ ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 items) ∗
       ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗ R)) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono (pure_sepConj_intro_left ⟨hx20, hx19, hx21⟩ Entails.rfl) Entails.rfl)))
  refine step_atom_blr_frameX30 (atom := rehashCanonAtom) (pl := pl) (off := 0xa0) (rn := .x23)
    (entry := hasherPc)
    (spec := rehashHasherSpec dataPtr rawTablePtr ctrl scanIdx key (hashFn key) hasherStackNeed HasherEnv)
    (rehashHasherSpec_frameX30 _ _ _ _ _ _ _ _) hctx
    (hoff_bound := by rw [rehashCanonAtom_bytes_len]; omega)
    (hdec := by decide +kernel) (htarget := by dsimp [MachineRegs.readReg64]; exact hx23)
    (hsp := hsp) (hcap := Nat.le_refl _) (hok := hhasher) (hcont := ?_)
  intro rb1 hcs1
  have hcs1_0 : CalleeSavedPreserved rb rb1 := CalleeSavedPreserved.trans {} hcs1
  dsimp only [rehashHasherSpec]
  rw [show (pl.atomAddr rehashCanonAtom.id + 0xa0#64) + 4#64 = pl.atomAddr rehashCanonAtom.id + 0xa4#64 by bv_solve]
  have hpull_x0 :
      (ctx ∗ regsOwn rb1 ∗ StackBelow rb_blr.sp hasherStackNeed ∗
        (ptsToU64 rawTablePtr .full ctrl ∗ ptsToU64 (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) .full key ∗
          HasherEnv ∗ ⌜rb1.x0 = hashFn key⌝) ∗ Rblr) ⊢
      ⌜rb1.x0 = hashFn key⌝ ∗ (ctx ∗ regsOwn rb1 ∗ StackBelow rb.sp hasherStackNeed ∗
        ptsToU64 rawTablePtr .full ctrl ∗ ptsToU64 (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) .full key ∗
        HasherEnv ∗ Rblr) := by
    dsimp only [rb_blr]; sep_perm
  refine Reaches.mono_pre hpull_x0 (Reaches.pure_left fun hx0 => ?_)
  dsimp only [Rblr]
  have hcloseB' := hcloseB (.full key ())
  have hset_self : physEntries.set scanIdx (.full key ()) = physEntries := by
    rw [← hphys]; simp
  rw [hset_self] at hcloseB'
  dsimp only [SwissBucketAt, usizeEntryRep] at hcloseB'
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ctrl - BitVec.ofNat 64 (8 * (scanIdx + 1))) .full key ∗ RBuck) ∗ _)
    (Entails.trans (sepConj_mono hcloseB' Entails.rfl) (by sep_perm))) ?_
  -- 2. Obtain first special probe group `step` and set up shared continuation at `+0xc0`.
  obtain ⟨step, hstep_le, hstep_lt, hhit, hprev⟩ := RehashInPlaceInv_first_special_group hinv (hashFn key)
  let m8 := packMask8 (fun l => isSpecialTag (groupLaneByte primary (probeGroupPos (hashFn key) (2 ^ k) step) l))
  have hm_ne : m8 ≠ 0#8 := (packMask8_ne_zero_iff _).mpr hhit
  obtain ⟨hlane_lt, hlane_true, _⟩ := lowestSetBit8_spec hm_ne
  let lane := lowestSetBit8 m8
  let candIdx := (probeGroupPos (hashFn key) (2 ^ k) step + lane) % 2 ^ k
  have hcand_lt : candIdx < 2 ^ k := Nat.mod_lt _ (by omega)
  have hcont_c0 : ∀ rb_c : MachineRegs,
      rb_c.x0 = hashFn key → rb_c.x8 = ctrl → rb_c.x9 = BitVec.ofNat 64 (2 ^ k - 1) →
      rb_c.x10 = BitVec.ofNat 64 ((hashFn key).toNat % 2 ^ k) →
      rb_c.x11 = BitVec.ofNat 64 (probeGroupPos (hashFn key) (2 ^ k) step) →
      rb_c.x13 = expandByteMask m8 → CalleeSavedPreserved rb rb_c →
      Reaches onExit (pl.atomAddr rehashCanonAtom.id + 0xc0#64)
        (ctx ∗ regsOwn rb_c ∗ ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗
          StackBelow rb.sp hasherStackNeed ∗
          ptsToU64 rawTablePtr .full ctrl ∗ ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ k - 1)) ∗
          ptsToU64 (rawTablePtr + 16#64) .full growthLeftOld ∗ ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 items) ∗
          SwissBucketsBelowAt 8 usizeEntryRep ctrl physEntries ∗ HasherEnv ∗ R) post := by
    intro rb_c hc0 hc8 hc9 hc10 hc11 hc13 hcs_c
    have hcand_bv : ((rb_c.x11 + (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits rb_c.x13)) >>> 3)) &&& rb_c.x9) =
        BitVec.ofNat 64 candIdx := by
      rw [hc11, hc13, hc9]
      have hclz : BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits (expandByteMask m8))) >>> 3 =
          BitVec.ofNat 64 lane :=
        clz64_rbit64_expandByteMask_shr3 m8
      rw [hclz]
      apply BitVec.eq_of_toNat_eq
      have hpos_lt : probeGroupPos (hashFn key) (2 ^ k) step < 2 ^ k := Nat.mod_lt _ (by omega)
      rw [and_bucketMask_toNat _ (by omega), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : probeGroupPos (hashFn key) (2 ^ k) step < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : probeGroupPos (hashFn key) (2 ^ k) step + lane < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : candIdx < 2 ^ 64)]
    have hfoc_c := focus_ctrl_byte_at (k := k) (idx := candIdx) (ctrl := ctrl)
      (entries := ctrlEntries) (hashFn := hashFn) hk2 hlc hcand_lt
    refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
      ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗ _)
      (Entails.trans (sepConj_mono (by rw [hfoc_c]; exact Entails.rfl) Entails.rfl) (by sep_perm))) ?_
    sym_steps to 0xd0
    have haddr_c : rb_c.x8 + ((rb_c.x11 + (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits rb_c.x13)) >>> 3)) &&& rb_c.x9) =
        ctrl + BitVec.ofNat 64 candIdx := by rw [hc8, hcand_bv]
    sym_steps to 0xd4
    have hunfoc_c := ptsTo_unfocus_ro (base := ctrl) (addr := ctrl + BitVec.ofNat 64 candIdx)
      (dq := .full) (fullBs := mirrorCtrlBytes (2 ^ k) primary)
      (sliceBs := [(ctrlEntries[candIdx]'(by omega)).ctrlByte hashFn])
      (off := candIdx) (len := 1) rfl ?_
    · sep_apply hunfoc_c
      sym_branch hbr2
      · -- taken (`+0x15c`): 4-bucket fallback (`k = 2`)
        have hnot_sp : (ctrlEntries[candIdx]'(by omega)).isSpecial = false := by
          cases hce : ctrlEntries[candIdx]'(by omega) <;>
            simp [hce, BucketEntry.ctrlByte, BucketEntry.isSpecial, TAG_EMPTY, TAG_DELETED] at hbr2 ⊢
        have hk2_eq : k = 2 := by
          apply Classical.byContradiction; intro hne2
          have hk3 : 3 ≤ k := by omega
          have hge8 : 8 ≤ primary.length := by rw [hplen]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk3
          have hgl := groupLaneByte_of_ge_eight hge8 (pos := probeGroupPos (hashFn key) (2 ^ k) step) (lane := lane)
          rw [packMask8_getLsbD _ hlane_lt, hgl] at hlane_true
          simp only [primary, List.getElem_map, List.length_map, hlc] at hlane_true
          cases hce : ctrlEntries[candIdx]'(by omega) <;>
            simp [hce, candIdx, BucketEntry.ctrlByte, BucketEntry.isSpecial, TAG_EMPTY, TAG_DELETED] at hlane_true hnot_sp
        subst hk2_eq
        obtain ⟨hfb_lt4, hfb_sp⟩ := RehashInPlaceInv_four_fallback hinv
        let m0 := packMask8 (fun l => isSpecialTag (groupLaneByte primary 0 l))
        have hmlen4 : (mirrorCtrlBytes 4 primary).length = 12 := hmlen
        have hfoc0 := ptsTo_focus_eq_simplified (base := ctrl) (addr := ctrl) (dq := .full)
          (fullBs := mirrorCtrlBytes 4 primary) (sliceBs := leBytes64 (leWord64 (mirrorCtrlBytes 4 primary) 0))
          (off := 0) (len := 8) (by simp) (by omega) (readSlice_eight_eq_leBytes64 _ 0 (by omega))
        refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
          ptsTo ctrl .full (mirrorCtrlBytes 4 primary) ∗ _)
          (Entails.trans (sepConj_mono (by rw [hfoc0]; exact Entails.rfl) Entails.rfl) (by sep_perm))) ?_
        sym_steps to 0x160
        refine step_atom_cmlt8b hctx (off := 0x160) (rn := 0#5) (rd := 0#5)
          (hoff_bound := by rw [rehashCanonAtom_bytes_len]; omega)
          (hdec := by decide +kernel) (hcont := ?_)
        sym_steps to 0x174
        have hunfoc0 := ptsTo_unfocus_ro (base := ctrl) (addr := ctrl) (dq := .full)
          (fullBs := mirrorCtrlBytes 4 primary) (sliceBs := leBytes64 (leWord64 (mirrorCtrlBytes 4 primary) 0))
          (off := 0) (len := 8) (by simp) (readSlice_eight_eq_leBytes64 _ 0 (by omega)).symm
        sep_apply hunfoc0
        sym_step
        have hx11_fb : BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits
            (BitVec.truncate 64 (evalCmltZero8b (BitVec.zeroExtend 128 (leWord64 (mirrorCtrlBytes 4 primary) 0)))))) >>> 3 =
            BitVec.ofNat 64 (lowestSetBit8 m0) := by
          have h1 := evalCmltZero8b_mirrorCtrl_eq (primary := primary) (pos := 0)
            (by rw [hplen]; exact Or.inl rfl) (by omega)
          rw [hplen] at h1; rw [h1]
          exact clz64_rbit64_expandByteMask_shr3 m0
        refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          (hcont _ (lowestSetBit8 m0) (by omega) hc0 hc8 hc9 hc10 hx11_fb
            (CalleeSavedPreserved.trans hcs_c {}) hfb_sp (fun h3 => by omega))
        dsimp only [RehashStateProp]; sep_perm
      · -- fallthrough (`+0xd8`): `candIdx` is special
        have hcand_sp : (ctrlEntries[candIdx]'(by omega)).isSpecial = true := by
          cases hce : ctrlEntries[candIdx]'(by omega) <;>
            simp [hce, BucketEntry.ctrlByte, BucketEntry.isSpecial, TAG_EMPTY, TAG_DELETED] at hbr2 ⊢
        refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
          (hcont _ candIdx hcand_lt hc0 hc8 hc9 hc10 hcand_bv (CalleeSavedPreserved.trans hcs_c {}) hcand_sp
            (fun _ => ⟨step, lane, hstep_lt, hlane_lt, rfl, hprev⟩))
        dsimp only [RehashStateProp]; sep_perm
    · -- slice equality for `hunfoc_c`
      have h0 := mirrorCtrlBytes_getElem_groupLaneByte (primary := primary) (pos := candIdx) (lane := 0)
        (by rw [hplen]; exact hb48) (by rw [hplen]; exact hcand_lt) (by decide)
      simp only [Nat.add_zero, hplen] at h0
      apply List.ext_getElem (by simp [readSlice]; omega)
      intro i hi1 hi2; obtain rfl : i = 0 := by simp at hi1; omega
      simp only [List.getElem_cons_zero, readSlice, List.getElem_take, List.getElem_drop, Nat.add_zero, h0]
      unfold groupLaneByte
      have hnp : ¬ (primary.length = 4 ∧ 4 ≤ candIdx + 0 ∧ candIdx + 0 < 8) := by rw [hplen]; intro ⟨h4, hge, _⟩; omega
      rw [ite_eq_right hnp, Nat.add_zero, hplen, Nat.mod_eq_of_lt hcand_lt,
          List.getElem?_eq_getElem (by rw [hplen]; exact hcand_lt), Option.getD_some, List.getElem_map]
  -- 3. Step initial probe (`+0xa4..+0xb8`) and dispatch `step = 0` vs `step > 0`.
  let h1Pos := (hashFn key).toNat % 2 ^ k
  have hh1_lt : h1Pos < 2 ^ k := Nat.mod_lt _ (by omega)
  have hfoc0 := ptsTo_focus_eq_simplified (base := ctrl) (addr := ctrl + BitVec.ofNat 64 h1Pos)
    (dq := .full) (fullBs := mirrorCtrlBytes (2 ^ k) primary)
    (sliceBs := leBytes64 (leWord64 (mirrorCtrlBytes (2 ^ k) primary) h1Pos))
    (off := h1Pos) (len := 8) rfl (by omega) (readSlice_eight_eq_leBytes64 _ _ (by omega))
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) primary) ∗ _)
    (Entails.trans (sepConj_mono (by rw [hfoc0]; exact Entails.rfl) Entails.rfl) (by sep_perm))) ?_
  have hx19_1 : rb1.x19 = rawTablePtr := hcs1_0.x19_eq.trans hx19
  have hpair_eq : ptsTo rawTablePtr .full (leBytes64 ctrl ++ leBytes64 (BitVec.ofNat 64 (2 ^ k - 1))) =
      ptsToU64 rawTablePtr .full ctrl ∗ ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ k - 1)) := by
    dsimp only [ptsToU64]
    rw [ptsTo_append (by simp)]
    simp
  sep_rw [← hpair_eq]
  sym_steps to 0xac
  sep_rw [hpair_eq]
  have haddr0 : ctrl + (BitVec.ofNat 64 (2 ^ k - 1) &&& rb1.x0) = ctrl + BitVec.ofNat 64 h1Pos := by
    rw [hx0, and_mask_hash_eq _ hk30]
  sym_steps to 0xb0
  refine step_atom_cmlt8b hctx (off := 0xb0) (rn := 0#5) (rd := 0#5)
    (hoff_bound := by rw [rehashCanonAtom_bytes_len]; omega)
    (hdec := by decide +kernel) (hcont := ?_)
  sym_steps to 0xb8
  have hunfoc0 := ptsTo_unfocus_ro (base := ctrl) (addr := ctrl + BitVec.ofNat 64 h1Pos)
    (dq := .full) (fullBs := mirrorCtrlBytes (2 ^ k) primary)
    (sliceBs := leBytes64 (leWord64 (mirrorCtrlBytes (2 ^ k) primary) h1Pos))
    (off := h1Pos) (len := 8) rfl (readSlice_eight_eq_leBytes64 _ _ (by omega)).symm
  sep_apply hunfoc0
  have hx13_0 : BitVec.truncate 64
      (evalCmltZero8b (BitVec.zeroExtend 128 (leWord64 (mirrorCtrlBytes (2 ^ k) primary) h1Pos))) =
      expandByteMask (packMask8 (fun l => isSpecialTag (groupLaneByte primary h1Pos l))) := by
    have h1 := evalCmltZero8b_mirrorCtrl_eq (primary := primary) (pos := h1Pos)
      (by rw [hplen]; exact hb48) (by rw [hplen]; exact hh1_lt)
    simpa [hplen] using h1
  sym_branch hbr
  · -- taken (`cbz -> +0x134`): `step > 0`
    have hstep_pos : 0 < step := by
      apply Classical.byContradiction; intro h0
      have hs0 : step = 0 := by omega
      subst hs0
      have hm_eq : packMask8 (fun l => isSpecialTag (groupLaneByte primary h1Pos l)) = m8 := by
        simp [m8, h1Pos]
      rw [hx13_0, hm_eq] at hbr
      exact hm_ne ((expandByteMask_eq_zero_iff _).mp (by simpa using hbr))
    sym_steps to 0x13c
    let Rprobe : SepProp :=
      StackBelow rb.sp hasherStackNeed ∗
      ptsToU64 rawTablePtr .full ctrl ∗ ptsToU64 (rawTablePtr + 8#64) .full (BitVec.ofNat 64 (2 ^ k - 1)) ∗
      ptsToU64 (rawTablePtr + 16#64) .full growthLeftOld ∗ ptsToU64 (rawTablePtr + 24#64) .full (BitVec.ofNat 64 items) ∗
      SwissBucketsBelowAt 8 usizeEntryRep ctrl physEntries ∗ HasherEnv ∗ R
    refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      (rehash_probe_loop_ok (R := Rprobe) hctx hk2 hk30 hplen hstep_le hhit hprev (s := 1) (by decide) (by omega)
        rfl rfl (by dsimp only; rw [hx0, and_mask_hash_eq _ hk30]; rfl) rfl ?_)
    · dsimp only [Rprobe]; sep_perm
    · intro rb_c hc0 hc8 hc9 hc10 hc11 hc13 hcs_c
      dsimp only [Rprobe]
      exact Reaches.mono_pre (by sep_perm)
        (hcont_c0 rb_c (hc0.trans hx0) hc8 hc9 (hc10.trans (by dsimp only; rw [hx0, and_mask_hash_eq _ hk30]))
          hc11 hc13 (CalleeSavedPreserved.trans hcs1_0 (CalleeSavedPreserved.trans {} hcs_c)))
  · -- fallthrough (`+0xbc -> +0xc0`): `step = 0`
    have hs0 : step = 0 := by
      apply Classical.byContradiction; intro hne0
      have hm0 : packMask8 (fun l => isSpecialTag (groupLaneByte primary h1Pos l)) = 0#8 := by
        apply Classical.byContradiction; intro hne
        obtain ⟨l, hl, ht⟩ := (packMask8_ne_zero_iff _).mp hne
        have hp0 := hprev 0 l (by omega) hl
        simp only [probeGroupPos_zero] at hp0
        rw [hp0] at ht; exact Bool.noConfusion ht
      rw [hx13_0, hm0] at hbr; simp at hbr
    subst hs0
    sym_steps to 0xc0
    refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      (hcont_c0 _ hx0 rfl rfl (by dsimp only; rw [hx0, and_mask_hash_eq _ hk30])
        (by dsimp only; rw [hx0, and_mask_hash_eq _ hk30]; rfl) (by simpa [m8, h1Pos] using hx13_0)
        (CalleeSavedPreserved.trans hcs1_0 {}))
    sep_perm

end

end VerifiedLibraries.RustStd.Collections
