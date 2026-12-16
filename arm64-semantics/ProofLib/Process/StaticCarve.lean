/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Core.ObjUnit
public import ProofLib.Object.StaticTypes
public import ProofLib.Process.ElfInit
public import ProofLib.Process.FastElf
public import ProofLib.Process.FastPlacement
public import ProofLib.Process.StaticCarveCore
public import ProofLib.Pure.Bytes
import ProofLib.IPM.Arm64
public meta import Lean
public meta import Arm64.Trusted.Surface.IncludeBytes
public meta import ProofLib.Logic
public meta import ProofLib.Core.ObjUnit
public meta import ProofLib.Object.StaticTypes
public meta import ProofLib.Process.ElfInit
public meta import ProofLib.Process.FastElf
public meta import ProofLib.Process.FastPlacement
public meta import ProofLib.Process.StaticCarveCore

/-!
# Declarative Static ELF64 Memory Carving & Context Projection (`ProofLib.Process.StaticCarve`)

- **Layer / Role**: Untrusted whole-binary static linking automation (`ProofLib.Process`,
  AArch64 instantiation of `ProofLib.Process.StaticCarveCore`).
- **Purpose & Key Exports**:
  1. Re-exports ISA-neutral `B4K`/`Quad` page extraction and `checkElfHeaderSummaryFor`
     from `ProofLib.Process.StaticCarveCore`, instantiated at `Arm64.Process.arm64ElfCfg`.
  2. AArch64 per-interval `StaticAtomKind` soundness lemmas (`carve_leaf_codeSlice_fast`,
     `carve_leaf_codePhdrAndRealizes_fast`, `BssDataAtomInit.of_rwDataAtomInit`),
     $O(N)$ divide-and-conquer binary-tree `memPool` carving, and `world_init_of_carve_static`.
  3. `elab_static_carve <stem> from <elfBytes> using <cfg> (masking [s1, ...])?` command
     elaborator and `AtomId`- / `TargetRef`-indexed `extract_loaded_ctx` / `extract_writable_init`
     spatial extraction tactics delegating to `StaticCarveCore`.
-/

public section

namespace AtomSep.ObjLink

private theorem dataAtomRealizesBytes_zero_noRelocs (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hrelocs : atom.relocs = []) :
    ∀ (sliceRest atomRest : List (BitVec 8)) (off : Nat),
      (∀ b ∈ atomRest, b = 0#8) →
      off + sliceRest.length = atom.size →
      dataAtomRealizesBytes atom pl base sliceRest.length off atomRest sliceRest = true →
      sliceRest = List.replicate sliceRest.length 0#8
  | [], _, _, _, _, _ => rfl
  | b :: bs, atomRest, off, hatom, hsz, hloop => by
    have hlt : ¬ (off ≥ atom.size) := by
      simp only [List.length_cons] at hsz; omega
    have hnone : relocSiteAt atom.relocs off = none := by
      simp [relocSiteAt, hrelocs]
    simp only [List.length_cons, dataAtomRealizesBytes, hlt, ↓reduceIte,
      hnone, Bool.and_eq_true, beq_iff_eq, List.headD_cons, List.tail_cons] at hloop
    have hatom_hd : atomRest.headD 0#8 = 0#8 := by
      cases atomRest with
      | nil => rfl
      | cons a tl => exact hatom a (List.mem_cons_self ..)
    have hatom_tl : ∀ x ∈ atomRest.tail, x = 0#8 := by
      cases atomRest with
      | nil => intro _ hx; cases hx
      | cons _ tl => exact fun x hx => hatom x (List.mem_cons_of_mem _ hx)
    have hb0 : b = 0#8 := hloop.1.trans hatom_hd
    have htail := dataAtomRealizesBytes_zero_noRelocs atom pl base hrelocs bs atomRest.tail
      (off + 1) hatom_tl (by simp at hsz; omega) hloop.2
    rw [List.length_cons, List.replicate_succ, hb0, ← htail]

/-- Upgrade `RWDataAtomInit atom pl` to `BssDataAtomInit atom pl` when `atom` has no relocations
    and all initial template bytes are zero (covering `atom.bytes = []`). -/
theorem BssDataAtomInit.of_rwDataAtomInit_zero {atom : ObjDataAtom} {pl : LinkPlacement}
    (hzero : (atom.relocs.isEmpty && atom.bytes.all (· == 0#8)) = true) :
    RWDataAtomInit atom pl ⊢ BssDataAtomInit atom pl := by
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq] at hzero
  obtain ⟨hrelocs, hbytes⟩ := hzero
  unfold RWDataAtomInit BssDataAtomInit
  refine sepExists_elim fun slice => ?_
  refine pure_sepConj_elim_left fun hreal => ?_
  have hreal_u := hreal
  unfold dataAtomRealizesSlice at hreal_u
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hreal_u
  obtain ⟨hlen, _, _, hbytes_ok⟩ := hreal_u
  have hlen' : slice.length = atom.size := hlen
  have hslice_eq := dataAtomRealizesBytes_zero_noRelocs atom pl (pl.atomAddr atom.id) hrelocs
    slice atom.bytes 0 hbytes (by omega) (by simpa only [hlen'] using hbytes_ok)
  rw [hslice_eq, hlen']
  exact Entails.rfl

/-- Upgrade `RWDataAtomInit atom pl` to `BssDataAtomInit atom pl` when `atom.relocs = []` and
    `atom.bytes = []` (`.bss` atoms placed inside file-backed `PF_W` slices). -/
theorem BssDataAtomInit.of_rwDataAtomInit {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrelocs : atom.relocs = []) (hbytes : atom.bytes = []) :
    RWDataAtomInit atom pl ⊢ BssDataAtomInit atom pl :=
  BssDataAtomInit.of_rwDataAtomInit_zero (by simp [hrelocs, hbytes])

end AtomSep.ObjLink

namespace AtomSep.Process

open Arm64 Arm64.Process AtomSep.ObjLink StaticCarveCore

/-! ## 1–2. Shared `StaticCarveCore` Re-Exports & AArch64 `arm64ElfCfg` Instantiations -/

export StaticCarveCore (
  Quad B4 B16 B64 B256 B1K B4K
  quadCons b1Cons b4Cons b16Cons b64Cons b256Cons b1kCons b4kCons
  quadDrop b1Drop b4Drop b16Drop b64Drop b256Drop b1kDrop b4kDrop
  flattenPages fastHasExactLen dropPages pageDrop pageExtract
  flattenPages_length pageDrop_eq pageExtract_eq_drop_take
  slice_eq_of_pageExtract hdr_eq_of_pageExtract
  slice_eq_of_pageExtract_dec hdr_eq_of_pageExtract_dec
  RegionSummary regionToSummary insertRegionSummary
  skipBytesAndCont hasNulByte fastHasNul drop4Bytes drop24Bytes
  checkSymtabEntries checkSymtabBounds checkSymtabSummary
  staticRangeDom staticRangeDom_zero_eq
  checkNoPtTls phdr_no_pt_tls_of_bool
)

abbrev regionSummaryAlignedValid (r : RegionSummary) : Bool :=
  regionSummaryAlignedValidFor arm64ElfCfg r

abbrev regionSummariesDisjointAndAligned (rs : List RegionSummary) : Bool :=
  regionSummariesDisjointAndAlignedFor arm64ElfCfg rs

abbrev entryInExecSummary (entry : BitVec 64) (rs : List RegionSummary) : Bool :=
  entryInExecSummaryFor arm64ElfCfg entry rs

abbrev parseProgramHeaderSummary (fileSize : Nat) (ph : List (BitVec 8))
    (ePhoff ePhBytes : Nat) (accRegions : List RegionSummary) (accPhdrVaddr : BitVec 64)
    (accMaxEnd : Nat) : Option (List RegionSummary × BitVec 64 × Nat) :=
  parseProgramHeaderSummaryFor arm64ElfCfg fileSize ph ePhoff ePhBytes accRegions accPhdrVaddr accMaxEnd

abbrev parseProgramHeadersSummary (fileSize ePhoff ePhBytes : Nat)
    (n : Nat) (phTable : List (BitVec 8)) (regs : List RegionSummary)
    (phdr : BitVec 64) (mx : Nat) : Option (List RegionSummary × BitVec 64 × Nat) :=
  parseProgramHeadersSummaryFor arm64ElfCfg fileSize ePhoff ePhBytes n phTable regs phdr mx

noncomputable abbrev checkElfHeaderSummary (pages : List B4K) (tail : List (BitVec 8))
    (numFull lastLen symWin : Nat) (entry phdrVaddr : BitVec 64) (phnum maxBrk : Nat) : Bool :=
  checkElfHeaderSummaryFor arm64ElfCfg pages tail numFull lastLen symWin entry phdrVaddr phnum maxBrk

/-- Soundness of the segment-body-free `checkElfHeaderSummary` validator against `ElfImage.parse`. -/
theorem checkElfHeaderSummary_sound
    {elfBytes : List (BitVec 8)} {pages : List B4K} {tail : List (BitVec 8)}
    {numFull lastLen symWin : Nat}
    {entry phdrVaddr : BitVec 64} {phnum maxBrk : Nat}
    (helf : elfBytes = flattenPages pages tail)
    (hok : checkElfHeaderSummary pages tail numFull lastLen symWin entry phdrVaddr phnum maxBrk = true) :
    ∃ img,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entry ∧
      img.phdrVaddr = phdrVaddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ maxBrk :=
  checkElfHeaderSummaryFor_sound helf hok

/-! ## 3. AArch64 Binary-Tree `memPool` Carving, World Init, & Spatial Extraction Combinators -/

private abbrev arm64WorldOps : ElfInitWorldCore.ElfInitWorldOps SepProp where
  memPool := memPool
  codeAt := codeAt
  memPool_false := memPool_false
  memPool_disjoint := fun m {_ _} h => memPool_disjoint m h
  memPool_carve := fun m {_ _} h => memPool_carve m h
  memPool_range_rx := memPool_range_rx
  memPool_range_ro := memPool_range_ro
  memPool_range_rw := memPool_range_rw

theorem memPool_split_staticRange (m : Memory) {lo cut hi : Nat}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true) :
    memPool m (staticRangeDom lo hi) =
      (memPool m (staticRangeDom lo cut) ∗ memPool m (staticRangeDom cut hi)) :=
  memPool_split_staticRange_core arm64WorldOps m hle1 hle2

theorem memPool_sub_addrRange (m : Memory) {lo hi : Nat} {vaddr : BitVec 64} {size : Nat}
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true) :
    memPool m (staticRangeDom lo hi) ⊢ memPool m (addrRangeDom vaddr size) :=
  memPool_sub_addrRange_core arm64WorldOps m hlo hhi hbound

theorem carve_leaf_rawRoSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr size 4 2 = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> ptsTo vaddr .discarded slice :=
  Entails.trans (memPool_sub_addrRange s0.mem hlo hhi hbound)
    (Entails.trans (memPool_of_phdrMapsFileSlice_ro hparse hload hhdr hslice hphdr)
      (bupd_intro _))

theorem carve_leaf_rawRelroSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr size 6 1 = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> ptsTo vaddr .discarded slice :=
  Entails.trans (memPool_sub_addrRange s0.mem hlo hhi hbound)
    (Entails.trans (Entails.of_eq (memPool_of_phdrMapsFileSlice_rw hparse hload hhdr hslice hphdr))
      (ptsTo_persist vaddr .full slice))

theorem carve_leaf_codeSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.bytes.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hcheck : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> CodeAtomLoaded atom pl := by
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact Entails.trans hsub
    (Entails.trans (CodeAtomLoaded.of_checkPhdrSlice hparse hload hhdr hslice hcheck)
      (bupd_intro _))

theorem carve_leaf_codePhdrAndRealizes {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.bytes.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id)
      atom.bytes.length 5 2 = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> CodeAtomLoaded atom pl := by
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact Entails.trans hsub
    (Entails.trans (CodeAtomLoaded.of_phdrAndRealizes hparse hload hhdr hslice hphdr hreal)
      (bupd_intro _))

private theorem codeAtomRealizesSlice_length_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (h : codeAtomRealizesSlice atom pl slice = true) :
    atom.bytes.length = slice.length := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2.symm

theorem carve_leaf_codeSlice_fast {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hslen : slice.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hcheck : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> CodeAtomLoaded atom pl := by
  have hreal : codeAtomRealizesSlice atom pl slice = true := by
    unfold checkPhdrSliceCodeAtom at hcheck
    simp only [Bool.and_eq_true] at hcheck
    exact hcheck.2
  exact carve_leaf_codeSlice hparse hload hhdr hlo hhi hbound hv
    ((codeAtomRealizesSlice_length_eq hreal).trans hslen) hslice hcheck

theorem carve_leaf_codePhdrAndRealizes_fast {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hslen : slice.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id)
      atom.bytes.length 5 2 = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> CodeAtomLoaded atom pl :=
  carve_leaf_codePhdrAndRealizes hparse hload hhdr hlo hhi hbound hv
    ((codeAtomRealizesSlice_length_eq hreal).trans hslen) hslice hphdr hreal

theorem carve_leaf_roDataSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hcheck : checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> RODataAtomLoaded atom pl := by
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact Entails.trans hsub (RODataAtomLoaded.of_checkPhdrSlice hparse hload hhdr hslice hcheck)

theorem carve_leaf_relroDataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> RODataAtomLoaded atom pl := by
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact Entails.trans hsub (RODataAtomLoaded.of_phdrRw_freeze hparse hload hhdr hslice hphdr hreal)

theorem carve_leaf_gotSlot_ro {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff : Nat} {vaddr : BitVec 64}
    {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + 8 ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.gotSlot tgt = vaddr)
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 4 2 = true)
    (hval : slice = Arm64.Obj.bytesLE 8 (pl.targetBase tgt)) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> GotSlotFrozen pl tgt := by
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv] at hsub
  exact Entails.trans hsub
    (Entails.trans (GotSlotFrozen.of_phdr_ro hparse hload hhdr hslice hphdr hval) (bupd_intro _))

theorem carve_leaf_gotSlot_rw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff : Nat} {vaddr : BitVec 64}
    {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + 8 ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.gotSlot tgt = vaddr)
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 6 1 = true)
    (hval : slice = Arm64.Obj.bytesLE 8 (pl.targetBase tgt)) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> GotSlotFrozen pl tgt := by
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv] at hsub
  exact Entails.trans hsub (GotSlotFrozen.of_phdr_rw hparse hload hhdr hslice hphdr hval)

theorem carve_leaf_rwDataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> RWDataAtomInit atom pl := by
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact Entails.trans hsub
    (Entails.trans (RWDataAtomInit.of_phdrAndRealizes hparse hload hhdr hslice hphdr hreal)
      (bupd_intro _))

theorem carve_leaf_bssDataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes : List (BitVec 8)} {ePhnum lo hi size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hcheck : checkPhdrBssDataAtom hdrBytes atom pl = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> BssDataAtomInit atom pl := by
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  exact Entails.trans hsub
    (Entails.trans (BssDataAtomInit.of_checkPhdrBss hparse hload hhdr hcheck) (bupd_intro _))

theorem carve_leaf_bssInFileSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hzero : (atom.relocs.isEmpty && atom.bytes.all (· == 0#8)) = true) :
    memPool s0.mem (staticRangeDom lo hi) ⊢ |==> BssDataAtomInit atom pl := by
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact Entails.trans hsub
    (Entails.trans
      (Entails.trans (RWDataAtomInit.of_phdrAndRealizes hparse hload hhdr hslice hphdr hreal)
        (BssDataAtomInit.of_rwDataAtomInit_zero hzero))
      (bupd_intro _))

/-- Transport a carved leaf's separation-logic postcondition along a propositional equality
    (used when masking dead symbols in `LinkPlacement`). -/
theorem carve_leaf_eq {m : Memory} {lo hi : Nat} {P Q : SepProp}
    (h : memPool m (staticRangeDom lo hi) ⊢ |==> P) (heq : P = Q) :
    memPool m (staticRangeDom lo hi) ⊢ |==> Q :=
  carve_leaf_eq_core arm64WorldOps h heq

/-- Binary-tree merge when `(L, R)` is `(Pers, Pers)`, `(Rw, Rw)`, or `(Pers, Rw)`. -/
theorem carve_merge_adj {m : Memory} {lo cut hi : Nat} {L R : SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : memPool m (staticRangeDom lo cut) ⊢ |==> L)
    (hr : memPool m (staticRangeDom cut hi) ⊢ |==> R) :
    memPool m (staticRangeDom lo hi) ⊢ |==> (L ∗ R) :=
  carve_merge_adj_core arm64WorldOps hle1 hle2 hl hr

/-- Binary-tree merge for `(Rw W1, Pers P2) → Both P2 W1`. -/
theorem carve_merge_wp {m : Memory} {lo cut hi : Nat} {W1 P2 : SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : memPool m (staticRangeDom lo cut) ⊢ |==> W1)
    (hr : memPool m (staticRangeDom cut hi) ⊢ |==> P2) :
    memPool m (staticRangeDom lo hi) ⊢ |==> (P2 ∗ W1) :=
  carve_merge_wp_core arm64WorldOps hle1 hle2 hl hr

/-- Binary-tree merge for `(Pers P1, Both P2 W2) → Both (P1 ∗ P2) W2`. -/
theorem carve_merge_pb {m : Memory} {lo cut hi : Nat} {P1 P2 W2 : SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : memPool m (staticRangeDom lo cut) ⊢ |==> P1)
    (hr : memPool m (staticRangeDom cut hi) ⊢ |==> (P2 ∗ W2)) :
    memPool m (staticRangeDom lo hi) ⊢ |==> ((P1 ∗ P2) ∗ W2) :=
  carve_merge_pb_core arm64WorldOps hle1 hle2 hl hr

/-- Binary-tree merge for `(Both P1 W1, Pers P2) → Both (P1 ∗ P2) W1`. -/
theorem carve_merge_bp {m : Memory} {lo cut hi : Nat} {P1 W1 P2 : SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : memPool m (staticRangeDom lo cut) ⊢ |==> (P1 ∗ W1))
    (hr : memPool m (staticRangeDom cut hi) ⊢ |==> P2) :
    memPool m (staticRangeDom lo hi) ⊢ |==> ((P1 ∗ P2) ∗ W1) :=
  carve_merge_bp_core arm64WorldOps hle1 hle2 hl hr

/-- Binary-tree merge for `(Rw W1, Both P2 W2) → Both P2 (W1 ∗ W2)`. -/
theorem carve_merge_wb {m : Memory} {lo cut hi : Nat} {W1 P2 W2 : SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : memPool m (staticRangeDom lo cut) ⊢ |==> W1)
    (hr : memPool m (staticRangeDom cut hi) ⊢ |==> (P2 ∗ W2)) :
    memPool m (staticRangeDom lo hi) ⊢ |==> (P2 ∗ (W1 ∗ W2)) :=
  carve_merge_wb_core arm64WorldOps hle1 hle2 hl hr

/-- Binary-tree merge for `(Both P1 W1, Rw W2) → Both P1 (W1 ∗ W2)`. -/
theorem carve_merge_bw {m : Memory} {lo cut hi : Nat} {P1 W1 W2 : SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : memPool m (staticRangeDom lo cut) ⊢ |==> (P1 ∗ W1))
    (hr : memPool m (staticRangeDom cut hi) ⊢ |==> W2) :
    memPool m (staticRangeDom lo hi) ⊢ |==> (P1 ∗ (W1 ∗ W2)) :=
  carve_merge_bw_core arm64WorldOps hle1 hle2 hl hr

/-- Binary-tree merge for `(Both P1 W1, Both P2 W2) → Both (P1 ∗ P2) (W1 ∗ W2)`. -/
theorem carve_merge_bb {m : Memory} {lo cut hi : Nat} {P1 W1 P2 W2 : SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : memPool m (staticRangeDom lo cut) ⊢ |==> (P1 ∗ W1))
    (hr : memPool m (staticRangeDom cut hi) ⊢ |==> (P2 ∗ W2)) :
    memPool m (staticRangeDom lo hi) ⊢ |==> ((P1 ∗ P2) ∗ (W1 ∗ W2)) :=
  carve_merge_bb_core arm64WorldOps hle1 hle2 hl hr

theorem carve_root_both {m : Memory} {bound : Nat} {P W : SepProp}
    (h : memPool m (staticRangeDom 0 bound) ⊢ |==> (P ∗ W)) :
    memPool m (fun a => decide (a.toNat < bound)) ⊢ |==> (P ∗ W) :=
  carve_root_both_core arm64WorldOps h

theorem carve_root_pers {m : Memory} {bound : Nat} {P : SepProp}
    (h : memPool m (staticRangeDom 0 bound) ⊢ |==> P) :
    memPool m (fun a => decide (a.toNat < bound)) ⊢ |==> (P ∗ emp) :=
  carve_root_pers_core arm64WorldOps h

theorem carve_root_rw {m : Memory} {bound : Nat} {W : SepProp}
    (h : memPool m (staticRangeDom 0 bound) ⊢ |==> W) :
    memPool m (fun a => decide (a.toNat < bound)) ⊢ |==> (emp ∗ W) :=
  carve_root_rw_core arm64WorldOps h

theorem carve_root_empty (m : Memory) (bound : Nat) :
    memPool m (fun a => decide (a.toNat < bound)) ⊢ |==> (emp ∗ emp) :=
  carve_root_empty_core arm64WorldOps m bound

private theorem world_init_group
    (A1 A2 A3 A4 A5 A6 A7 A8 A8b A8c A9 A10 A11 M A13 A14 : SepProp) :
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A8b ∗ A8c ∗ A9 ∗ A10 ∗ A11 ∗ M ∗ A13 ∗ A14) =
      ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A8b ∗ A8c ∗ A9 ∗ A10 ∗ A11) ∗
        (M ∗ (A13 ∗ A14))) := by
  ac_rfl

private theorem world_init_rearrange
    (A1 A2 A3 A4 A5 A6 A7 A8 A8b A8c A9 A10 A11 L W A13 A14 : SepProp) :
    ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A8b ∗ A8c ∗ A9 ∗ A10 ∗ A11) ∗
      ((L ∗ W) ∗ (A13 ∗ A14))) =
      (L ∗ A4 ∗ A14 ∗ A13 ∗ W ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A8b ∗ A8c ∗ A1 ∗ A2 ∗ A3 ∗ A9 ∗ A10 ∗ A11) := by
  ac_rfl

private theorem bupd_frame_mid {A M M' B : SepProp} (h : M ⊢ |==> M') :
    (A ∗ (M ∗ B)) ⊢ |==> (A ∗ (M' ∗ B)) :=
  bupd_frame_mid_core h

/-- Generic `fullStateWorldAt g s0` initialization combining `loadState_world_init_at` with any
    static lower-memory carving proof `hcarve`. -/
theorem world_init_of_carve_static_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {LoadedCtx WritableInit : SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorldAt g s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigAltStackOwn {} ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) := by
  have hinit := loadState_world_init_at g hvalid hbrk hload
  rw [hphdr, hphent, hphnum, hentry] at hinit
  refine Entails.trans hinit (bupd_bind ?_)
  rw [world_init_group]
  refine Entails.trans (bupd_frame_mid (hcarve hparse hload)) ?_
  rw [world_init_rearrange]
  exact Entails.rfl

/-- Generic `fullStateWorld s0` initialization combining `loadState_world_init` with any
    static lower-memory carving proof `hcarve`. -/
theorem world_init_of_carve_static {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {LoadedCtx WritableInit : SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorld s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigAltStackOwn {} ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) := by
  simpa only [fullStateWorldAt_gib64, vaSlotsAt_gib64,
    show VaGranularity.gib64.initSupply = 3998 from rfl] using
    world_init_of_carve_static_at .gib64 hcarve hparse hentry hphdr hphent hphnum hbrk hvalid hload

private theorem world_init_with_sigs_group
    (A1 A2 A3 A4 A5 A6 A7 A8 A8b A8s A8c A8m A8p A9 A10 A11 M A13 A14 : SepProp) :
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A8b ∗ A8s ∗ A8c ∗ A8m ∗ A8p ∗ A9 ∗ A10 ∗ A11 ∗ M ∗ A13 ∗ A14) =
      ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A8b ∗ A8s ∗ A8c ∗ A8m ∗ A8p ∗ A9 ∗ A10 ∗ A11) ∗
        (M ∗ (A13 ∗ A14))) := by
  ac_rfl

private theorem world_init_with_sigs_rearrange
    (A1 A2 A3 A4 A5 A6 A7 A8 A8b A8s A8c A8m A8p A9 A10 A11 L W A13 A14 : SepProp) :
    ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A8b ∗ A8s ∗ A8c ∗ A8m ∗ A8p ∗ A9 ∗ A10 ∗ A11) ∗
      ((L ∗ W) ∗ (A13 ∗ A14))) =
      (L ∗ A4 ∗ A14 ∗ A13 ∗ W ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A8b ∗ A8s ∗ A8c ∗ A8m ∗ A8p ∗ A1 ∗ A2 ∗ A3 ∗ A9 ∗ A10 ∗ A11) := by
  ac_rfl

/-- Generic `fullStateWorld s0` initialization combining `loadState_world_init_with_sigs` with any
    static lower-memory carving proof `hcarve`, retaining initial `sigActionsOwn (fun _ => {})`,
    `sigMaskOwn 0#64`, and `sigPendingOwn 0#64`. -/
theorem world_init_with_sigs_of_carve_static {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {LoadedCtx WritableInit : SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : ElfImage.parse elfBytes = .ok img → img.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorld s0 ⊢
      |==> (LoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) := by
  have hinit := loadState_world_init_with_sigs hvalid hbrk hload
  rw [hphdr, hphent, hphnum, hentry] at hinit
  refine Entails.trans hinit (bupd_bind ?_)
  rw [world_init_with_sigs_group]
  refine Entails.trans (bupd_frame_mid (hcarve hparse hload)) ?_
  rw [world_init_with_sigs_rearrange]
  exact Entails.rfl

/-! ### Persistent & Linear Spatial Extraction Combinators -/

theorem persistent_entails_sepConj (Ctx : SepProp) [hP : SepPersistent Ctx] {A B : SepProp}
    (ha : Ctx ⊢ A) (hb : Ctx ⊢ B) :
    Ctx ⊢ (A ∗ B) :=
  persistent_entails_sepConj_core Ctx hP ha hb

theorem proj_step_left {Ctx A B : SepProp} (h : Ctx ⊢ (A ∗ B)) : Ctx ⊢ A :=
  proj_step_left_core h

theorem proj_step_right {Ctx A B : SepProp} (h : Ctx ⊢ (A ∗ B)) : Ctx ⊢ B :=
  proj_step_right_core h

theorem AllSlicesMatch.left {bytes : List (BitVec 8)} {l r : SliceTree}
    (h : AllSlicesMatch bytes (.node l r)) : AllSlicesMatch bytes l :=
  allSlicesMatch_left h

theorem AllSlicesMatch.right {bytes : List (BitVec 8)} {l r : SliceTree}
    (h : AllSlicesMatch bytes (.node l r)) : AllSlicesMatch bytes r :=
  allSlicesMatch_right h

theorem AllSlicesMatch.leaf_len {bytes : List (BitVec 8)} {off len : Nat} {slice : List (BitVec 8)}
    (h : AllSlicesMatch bytes (.leaf off len slice)) : slice.length = len :=
  allSlicesMatch_leaf_len h

theorem AllSlicesMatch.leaf_eq {bytes : List (BitVec 8)} {off len : Nat} {slice : List (BitVec 8)}
    (h : AllSlicesMatch bytes (.leaf off len slice)) : slice = (bytes.drop off).take len :=
  allSlicesMatch_leaf_eq h

private theorem sepListCore_eq_sepList (xs : List SepProp) :
    sepListCore xs = sepList xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => exact congrArg (sepConj x) ih

theorem sepList_nil_intro : emp ⊢ sepList [] :=
  sepListCore_nil_intro

theorem sepList_singleton_intro (P : SepProp) : P ⊢ sepList [P] :=
  sepListCore_singleton_intro P

theorem sepList_append_intro {A B : SepProp} {xs ys : List SepProp}
    (ha : A ⊢ sepList xs) (hb : B ⊢ sepList ys) :
    (A ∗ B) ⊢ sepList (xs ++ ys) := by
  rw [← sepListCore_eq_sepList] at ha hb ⊢
  exact sepListCore_append_intro ha hb

theorem sepList_nil_elim : sepList [] ⊢ emp :=
  sepListCore_nil_elim

theorem sepList_singleton_elim (P : SepProp) : sepList [P] ⊢ P :=
  sepListCore_singleton_elim P

theorem sepList_append_elim {A B : SepProp} {xs ys : List SepProp}
    (ha : sepList xs ⊢ A) (hb : sepList ys ⊢ B) :
    sepList (xs ++ ys) ⊢ (A ∗ B) := by
  rw [← sepListCore_eq_sepList] at ha hb ⊢
  exact sepListCore_append_elim ha hb

theorem sepList_pull_here (x : SepProp) (xs : List SepProp) :
    sepList (x :: xs) ⊢ (x ∗ sepList xs) :=
  Entails.rfl

theorem sepList_pull_there (y x : SepProp) {xs rest : List SepProp}
    (h : sepList xs ⊢ (x ∗ sepList rest)) :
    sepList (y :: xs) ⊢ (x ∗ sepList (y :: rest)) := by
  simp only [← sepListCore_eq_sepList] at h ⊢
  exact sepListCore_pull_there y x h

theorem sepList_perm_nil (xs : List SepProp) : sepList xs ⊢ sepList [] :=
  affine_elim (sepList xs)

theorem sepList_perm_cons {xs rest : List SepProp} {x : SepProp} {ys : List SepProp}
    (hpull : sepList xs ⊢ (x ∗ sepList rest))
    (hrest : sepList rest ⊢ sepList ys) :
    sepList xs ⊢ sepList (x :: ys) :=
  Entails.trans hpull (sepConj_mono_right x hrest)

end AtomSep.Process
end

/-! ## 4. AArch64 Frontend for Spatial Extraction Tactics & `elab_static_carve` -/

public meta section

namespace AtomSep.Process

open Lean Meta Elab Tactic Command StaticCarveCore

private def fastPlStrThreshold : Nat := 24

private def mkFastAtomAddrEqArm64 (plExpr atomIdExpr vaddrE : Expr) : MetaM Expr := do
  if let some (u, _) ← decodeAtomIdFast? atomIdExpr then
    if u.length > fastPlStrThreshold then
      let lhs := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr atomIdExpr
      if let some prf ← AtomSep.ObjLink.mkFastPlFieldEq? lhs vaddrE then
        return prf
  return mkEqReflBv64 vaddrE

private def mkFastGotSlotEqArm64 (plExpr tgtExpr vaddrE : Expr) : MetaM Expr := do
  let tw ← whnf tgtExpr
  let isLong : Bool ←
    if tw.isAppOfArity ``AtomSep.ObjLink.TargetRef.sym 2 then
      match ← AtomSep.ObjLink.evalClosedStringLit? tw.appFn!.appArg! with
      | some s => Pure.pure (s.length > fastPlStrThreshold)
      | none => Pure.pure false
    else if tw.isAppOfArity ``AtomSep.ObjLink.TargetRef.atom 2 then
      match ← decodeAtomIdFast? tw.appFn!.appArg! with
      | some (u, _) => Pure.pure (u.length > fastPlStrThreshold)
      | none => Pure.pure false
    else Pure.pure false
  if isLong then
    let lhs := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.gotSlot) plExpr tgtExpr
    if let some prf ← AtomSep.ObjLink.mkFastPlFieldEq? lhs vaddrE then
      return prf
  return mkEqReflBv64 vaddrE

private def buildDeadBytesListArm64? (deadListE : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  let mut cur ← whnf deadListE
  let mut items : Array (Expr × String) := #[]
  let mut hasLong := false
  while cur.isAppOfArity ``List.cons 3 do
    let sE := cur.appFn!.appArg!
    let some s ← AtomSep.ObjLink.evalClosedStringLit? sE | return none
    if s.length > fastPlStrThreshold then hasLong := true
    items := items.push (sE, s)
    cur ← whnf cur.appArg!
  if !cur.isAppOfArity ``List.nil 1 then return none
  if !hasLong then
    return some (mkApp (mkConst ``List.nil [Level.zero])
      (mkApp (mkConst ``List [Level.zero]) (mkConst ``UInt8)), mkConst ``True.intro, false)
  let listU8Ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``UInt8)
  let mut bssE := mkApp (mkConst ``List.nil [Level.zero]) listU8Ty
  let mut hEq := mkConst ``True.intro
  for (sE, s) in items.reverse do
    let (bsE, hBytes) := AtomSep.ObjLink.mkFastStrBytesEq sE s
    bssE := mkApp3 (mkConst ``List.cons [Level.zero]) listU8Ty bsE bssE
    hEq ← mkAppM ``And.intro #[hBytes, hEq]
  return some (bssE, hEq, true)

private def mkFastNoDeadSymTargetProofArm64 (deadListE tgtExpr : Expr)
    (deadInfo? : Option (Expr × Expr × Bool)) : MetaM Expr := do
  let some (deadBssE, hDead, deadLong) := deadInfo? | return mkEqReflBoolTrue
  let tw ← whnf tgtExpr
  if tw.isAppOfArity ``AtomSep.ObjLink.TargetRef.sym 2 then
    let sE := tw.appFn!.appArg!
    let weakE := tw.appArg!
    if let some s ← AtomSep.ObjLink.evalClosedStringLit? sE then
      if deadLong || s.length > fastPlStrThreshold then
        let (bsE, hBytes) := AtomSep.ObjLink.mkFastStrBytesEq sE s
        let reflFalse := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
        let prf := mkAppN (mkConst ``AtomSep.ObjLink.noDeadSymTarget_sym_of_bytes)
          #[deadListE, deadBssE, sE, bsE, weakE, hDead, hBytes, reflFalse]
        return prf
  return mkEqReflBoolTrue

private def mkFastNoDeadSymRelocsProofArm64 (deadListE relocsExpr : Expr)
    (deadInfo? : Option (Expr × Expr × Bool)) : MetaM Expr := do
  let some (_, _, deadLong) := deadInfo? | return mkEqReflBoolTrue
  let mut cur ← whnf relocsExpr
  let mut relocs : Array Expr := #[]
  let mut anyLong := deadLong
  while cur.isAppOfArity ``List.cons 3 do
    let rE := cur.appFn!.appArg!
    relocs := relocs.push rE
    if !anyLong then
      let tgtE ← whnf (mkApp (mkConst ``AtomSep.ObjLink.RelocSite.target) rE)
      if tgtE.isAppOfArity ``AtomSep.ObjLink.TargetRef.sym 2 then
        if let some s ← AtomSep.ObjLink.evalClosedStringLit? tgtE.appFn!.appArg! then
          if s.length > fastPlStrThreshold then anyLong := true
    cur ← whnf cur.appArg!
  if !cur.isAppOfArity ``List.nil 1 || !anyLong then return mkEqReflBoolTrue
  let realDeadInfo? ← match deadInfo? with
    | some (bss, h, true) => Pure.pure (some (bss, h, true))
    | _ =>
      let mut dcur ← whnf deadListE
      let mut ditems : Array (Expr × String) := #[]
      let mut ok := true
      while dcur.isAppOfArity ``List.cons 3 do
        let sE := dcur.appFn!.appArg!
        match ← AtomSep.ObjLink.evalClosedStringLit? sE with
        | some s => ditems := ditems.push (sE, s)
        | none => ok := false; break
        dcur ← whnf dcur.appArg!
      if !ok || !dcur.isAppOfArity ``List.nil 1 then Pure.pure none
      else
        let listU8Ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``UInt8)
        let mut bssE := mkApp (mkConst ``List.nil [Level.zero]) listU8Ty
        let mut hEq := mkConst ``True.intro
        for (sE, s) in ditems.reverse do
          let (bsE, hBytes) := AtomSep.ObjLink.mkFastStrBytesEq sE s
          bssE := mkApp3 (mkConst ``List.cons [Level.zero]) listU8Ty bsE bssE
          hEq ← mkAppM ``And.intro #[hBytes, hEq]
        Pure.pure (some (bssE, hEq, true))
  let mut prf := mkApp (mkConst ``AtomSep.ObjLink.noDeadSymRelocs_nil) deadListE
  let mut tailList := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``AtomSep.ObjLink.RelocSite)
  for rE in relocs.reverse do
    let tgtE := mkApp (mkConst ``AtomSep.ObjLink.RelocSite.target) rE
    let hr ← mkFastNoDeadSymTargetProofArm64 deadListE tgtE realDeadInfo?
    prf := mkAppN (mkConst ``AtomSep.ObjLink.noDeadSymRelocs_cons) #[deadListE, rE, tailList, hr, prf]
    tailList := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``AtomSep.ObjLink.RelocSite) rE tailList
  return prf

private def arm64StaticCarveOps : StaticCarveMetaOps where
  propTy := ``AtomSep.SepProp
  entails := ``AtomSep.Entails
  entailsRfl := ``AtomSep.Entails.rfl
  entailsTrans := ``AtomSep.Entails.trans
  emp := ``AtomSep.emp
  sepConj := ``AtomSep.sepConj
  affineElim := ``AtomSep.affine_elim
  sepPersistent := ``AtomSep.SepPersistent
  sepPersistentEmp := ``AtomSep.sepPersistent_emp
  sepPersistentSepConj := ``AtomSep.sepPersistent_sepConj
  sepPersistentPtsToDiscarded := ``AtomSep.sepPersistent_ptsTo_discarded
  ptsTo := ``AtomSep.ptsTo
  codeAt := ``AtomSep.codeAt
  atomicLeafHeads := #[
    ``AtomSep.ObjLink.CodeAtomLoaded,
    ``AtomSep.ObjLink.RODataAtomLoaded,
    ``AtomSep.ObjLink.GotSlotFrozen,
    ``AtomSep.ObjLink.VeneerLoaded,
    ``AtomSep.ObjLink.RWDataAtomInit,
    ``AtomSep.ObjLink.BssDataAtomInit,
    ``AtomSep.ptsTo,
    ``AtomSep.ptsToUninit,
    ``AtomSep.protNoneRange,
    ``AtomSep.anonRange,
    ``AtomSep.codeAt,
    ``AtomSep.regsOwn,
    ``AtomSep.tpidrOwn,
    ``AtomSep.brkOwn,
    ``AtomSep.physMem,
    ``AtomSep.fdCredit,
    ``AtomSep.vaSlots,
    ``AtomSep.vaSlotsAt,
    ``AtomSep.vmaToken,
    ``AtomSep.vmaTokenAt,
    ``AtomSep.sigActionsOwn,
    ``AtomSep.sigAltStackOwn,
    ``AtomSep.sigMaskOwn,
    ``AtomSep.sigPendingOwn,
    ``AtomSep.exclFuel,
    ``AtomSep.stdinStream,
    ``AtomSep.stdoutStream,
    ``AtomSep.stderrStream,
    ``AtomSep.fdOwn,
    ``AtomSep.fsEntries,
    ``AtomSep.StackBelow,
    ``AtomSep.Process.ExecveStackLayout,
    ``AtomSep.pure,
    ``AtomSep.pers,
    ``AtomSep.bupd,
    ``AtomSep.sepExists,
    ``AtomSep.sepForall,
    ``AtomSep.sepOr,
    ``AtomSep.sepAnd,
    ``AtomSep.sepImp,
    ``AtomSep.memPool
  ]
  codeAtomId := ``AtomSep.ObjLink.CodeAtom.id
  codeAtomMk := ``AtomSep.ObjLink.CodeAtom.mk
  codeAtomRelocs := ``AtomSep.ObjLink.CodeAtom.relocs
  objDataAtomId := ``AtomSep.ObjLink.ObjDataAtom.id
  objDataAtomMk := ``AtomSep.ObjLink.ObjDataAtom.mk
  objDataAtomRelocs := ``AtomSep.ObjLink.ObjDataAtom.relocs
  relocSiteTarget := ``AtomSep.ObjLink.RelocSite.target
  codeAtomLoaded := ``AtomSep.ObjLink.CodeAtomLoaded
  instPersCodeAtomLoaded := ``AtomSep.ObjLink.instSepPersistentCodeAtomLoaded
  codeAtomMaskThm := ``AtomSep.ObjLink.codeAtomLoaded_maskDeadSyms
  roDataAtomLoaded := ``AtomSep.ObjLink.RODataAtomLoaded
  instPersRODataAtomLoaded := ``AtomSep.ObjLink.instSepPersistentRODataAtomLoaded
  roDataAtomMaskThm := ``AtomSep.ObjLink.roDataAtomLoaded_maskDeadSyms
  gotSlotFrozen := ``AtomSep.ObjLink.GotSlotFrozen
  instPersGotSlotFrozen := ``AtomSep.ObjLink.instSepPersistentGotSlotFrozen
  gotSlotMaskThm := ``AtomSep.ObjLink.gotSlotFrozen_maskDeadSyms
  rwDataAtomInit := ``AtomSep.ObjLink.RWDataAtomInit
  rwDataAtomMaskThm := ``AtomSep.ObjLink.rwDataAtomInit_maskDeadSyms
  bssDataAtomInit := ``AtomSep.ObjLink.BssDataAtomInit
  bssDataAtomMaskThm := ``AtomSep.ObjLink.bssDataAtomInit_maskDeadSyms
  persistentEntailsSepConj := ``AtomSep.Process.persistent_entails_sepConj
  projStepLeft := ``AtomSep.Process.proj_step_left
  projStepRight := ``AtomSep.Process.proj_step_right
  sepList := ``AtomSep.Process.sepList
  sepListNilIntro := ``AtomSep.Process.sepList_nil_intro
  sepListSingletonIntro := ``AtomSep.Process.sepList_singleton_intro
  sepListAppendIntro := ``AtomSep.Process.sepList_append_intro
  sepListNilElim := ``AtomSep.Process.sepList_nil_elim
  sepListSingletonElim := ``AtomSep.Process.sepList_singleton_elim
  sepListAppendElim := ``AtomSep.Process.sepList_append_elim
  sepListPullHere := ``AtomSep.Process.sepList_pull_here
  sepListPullThere := ``AtomSep.Process.sepList_pull_there
  sepListPermNil := ``AtomSep.Process.sepList_perm_nil
  sepListPermCons := ``AtomSep.Process.sepList_perm_cons
  carveLeafRawRoSlice := ``AtomSep.Process.carve_leaf_rawRoSlice
  carveLeafRawRelroSlice := ``AtomSep.Process.carve_leaf_rawRelroSlice
  carveLeafCodeSliceFast := ``AtomSep.Process.carve_leaf_codeSlice_fast
  carveLeafCodePhdrAndRealizesFast := ``AtomSep.Process.carve_leaf_codePhdrAndRealizes_fast
  carveLeafRoDataSlice := ``AtomSep.Process.carve_leaf_roDataSlice
  carveLeafRelroDataAtom := ``AtomSep.Process.carve_leaf_relroDataAtom
  carveLeafGotSlotRo := ``AtomSep.Process.carve_leaf_gotSlot_ro
  carveLeafGotSlotRw := ``AtomSep.Process.carve_leaf_gotSlot_rw
  carveLeafRwDataAtom := ``AtomSep.Process.carve_leaf_rwDataAtom
  carveLeafBssDataAtom := ``AtomSep.Process.carve_leaf_bssDataAtom
  carveLeafBssInFileSlice := ``AtomSep.Process.carve_leaf_bssInFileSlice
  carveLeafEq := ``AtomSep.Process.carve_leaf_eq
  carveMergeAdj := ``AtomSep.Process.carve_merge_adj
  carveMergeWp := ``AtomSep.Process.carve_merge_wp
  carveMergePb := ``AtomSep.Process.carve_merge_pb
  carveMergeBp := ``AtomSep.Process.carve_merge_bp
  carveMergeWb := ``AtomSep.Process.carve_merge_wb
  carveMergeBw := ``AtomSep.Process.carve_merge_bw
  carveMergeBb := ``AtomSep.Process.carve_merge_bb
  carveRootBoth := ``AtomSep.Process.carve_root_both
  carveRootPers := ``AtomSep.Process.carve_root_pers
  carveRootRw := ``AtomSep.Process.carve_root_rw
  carveRootEmpty := ``AtomSep.Process.carve_root_empty
  eMachine := 183
  parseOkOfFastCheckElfDesc := ``AtomSep.Process.parse_ok_of_fastCheckElfDesc
  checkElfHeaderAndParseSound := ``AtomSep.Process.checkElfHeaderAndParse_sound
  fastCheckElfDesc := ``AtomSep.Process.fastCheckElfDesc
  hdrEqOfFastBytesEq := ``AtomSep.Process.hdr_eq_of_fastBytesEq
  checkSliceTree := ``AtomSep.Process.checkSliceTree
  allSlicesMatch := ``AtomSep.Process.AllSlicesMatch
  checkSliceTreeSound := ``AtomSep.Process.checkSliceTree_sound
  allSlicesMatchLeft := ``AtomSep.Process.AllSlicesMatch.left
  allSlicesMatchRight := ``AtomSep.Process.AllSlicesMatch.right
  allSlicesMatchLeafLen := ``AtomSep.Process.AllSlicesMatch.leaf_len
  allSlicesMatchLeafEq := ``AtomSep.Process.AllSlicesMatch.leaf_eq
  stackBaseMin := ``Arm64.Process.STACK_BASE_MIN
  stackBaseMinVal := Arm64.Process.STACK_BASE_MIN
  word32OfBytesLE := ``Arm64.word32OfBytesLE
  checkNoPtTls := ``AtomSep.Process.checkNoPtTls
  phdrNoPtTlsOfBool := ``AtomSep.Process.phdr_no_pt_tls_of_bool
  mkFastAtomAddrEq := mkFastAtomAddrEqArm64
  mkFastGotSlotEq := mkFastGotSlotEqArm64
  buildDeadBytesList? := buildDeadBytesListArm64?
  mkFastNoDeadSymTargetProof := mkFastNoDeadSymTargetProofArm64
  mkFastNoDeadSymRelocsProof := mkFastNoDeadSymRelocsProofArm64

/-- Close `⊢ Ctx ⊢ Target` for any persistent `Ctx` by fast binary-tree projection. -/
def extractLoadedCtxCore (mvarId : MVarId) : MetaM Unit :=
  StaticCarveCore.extractLoadedCtxCore arm64StaticCarveOps mvarId

/-- Prove `⊢ Ctx ⊢ Target` by fast persistent binary-tree projection (`extractLoadedCtxCore`). -/
syntax (name := extractLoadedCtxTac) "extract_loaded_ctx" : tactic

@[tactic extractLoadedCtxTac]
def evalExtractLoadedCtx : Tactic := fun _ =>
  withMainContext do
    extractLoadedCtxCore (← getMainGoal)
    replaceMainGoal []

/-- Close `⊢ Src ⊢ Target` for linear writable initializations by key-indexed list permutation. -/
def extractWritableInitCore (mvarId : MVarId) : MetaM Unit :=
  StaticCarveCore.extractWritableInitCore arm64StaticCarveOps mvarId

/-- Prove `⊢ Src ⊢ Target` for linear writable initializations (`extractWritableInitCore`). -/
syntax (name := extractWritableInitTac) "extract_writable_init" : tactic

@[tactic extractWritableInitTac]
def evalExtractWritableInit : Tactic := fun _ =>
  withMainContext do
    extractWritableInitCore (← getMainGoal)
    replaceMainGoal []

/-! ### `elab_static_carve` Auxiliary Term Elaborators & Command Frontend -/

syntax (name := staticCarveBv64Term) "__static_carve_bv64% " num : term

@[term_elab staticCarveBv64Term]
def elabStaticCarveBv64Term : Term.TermElab := fun stx _ => do
  match stx with
  | `(__static_carve_bv64% $n:num) => return Arm64.IncludeBytes.bv64Expr n.getNat
  | _ => throwUnsupportedSyntax

syntax (name := staticCarvePropTerm) "__static_carve_prop% " num ppSpace ident (ppSpace ident)? : term

@[term_elab staticCarvePropTerm]
def elabStaticCarvePropTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__static_carve_prop% $kindNum:num $cfgId:ident $[$plId?:ident]?) =>
    elabStaticCarvePropCore arm64StaticCarveOps kindNum.getNat cfgId plId?
  | _ => throwUnsupportedSyntax

syntax (name := staticCarveIntervalsTerm) "__static_carve_intervals% " ident : term

@[term_elab staticCarveIntervalsTerm]
def elabStaticCarveIntervalsTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__static_carve_intervals% $cfgId:ident) =>
    elabStaticCarveIntervalsCore cfgId
  | _ => throwUnsupportedSyntax

syntax (name := staticCarveDescConstTerm) "__static_carve_desc_const% " ident : term

@[term_elab staticCarveDescConstTerm]
def elabStaticCarveDescConstTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__static_carve_desc_const% $stemId:ident) =>
    elabStaticCarveDescConstCore stemId
  | _ => throwUnsupportedSyntax

syntax (name := staticCarveSliceTreeTerm) "__static_carve_slice_tree% " num ppSpace ident : term

@[term_elab staticCarveSliceTreeTerm]
def elabStaticCarveSliceTreeTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__static_carve_slice_tree% $idxNum:num $cfgId:ident) =>
    elabStaticCarveSliceTreeCore idxNum.getNat cfgId
  | _ => throwUnsupportedSyntax

syntax (name := staticCarveParseProofTerm)
  "__static_carve_parse_proof% " ident ppSpace ident ppSpace ident : term

@[term_elab staticCarveParseProofTerm]
def elabStaticCarveParseProofTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__static_carve_parse_proof% $stemId:ident $elfId:ident $cfgId:ident) =>
    elabStaticCarveParseProofCore arm64StaticCarveOps stemId elfId cfgId
  | _ => throwUnsupportedSyntax

syntax (name := staticCarveHdrEqTerm)
  "__static_carve_hdr_eq% " ident ppSpace ident ppSpace ident : term

@[term_elab staticCarveHdrEqTerm]
def elabStaticCarveHdrEqTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__static_carve_hdr_eq% $stemId:ident $elfId:ident $cfgId:ident) =>
    elabStaticCarveHdrEqCore arm64StaticCarveOps stemId elfId cfgId
  | _ => throwUnsupportedSyntax

syntax (name := staticCarveBuildProofTerm)
  "__static_carve_proof% " ident ppSpace ident ppSpace ident ppSpace ident ppSpace ident
    ppSpace ident ppSpace ident ppSpace term:max ppSpace ident ppSpace ident
    (ppSpace ident ppSpace term:max)? : term

@[term_elab staticCarveBuildProofTerm]
def elabStaticCarveBuildProofTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__static_carve_proof% $stemId:ident $cfgId:ident $elfBytesT:ident $hdrEqT:ident
        $imgT:ident $inputsT:ident $s0T:ident $s0MemT:term $hparseT:ident $hloadT:ident
        $[$maskedPlId?:ident $deadListT?:term]?) =>
    elabStaticCarveBuildProofCore arm64StaticCarveOps stemId cfgId elfBytesT hdrEqT
      imgT inputsT s0T s0MemT hparseT hloadT maskedPlId? deadListT?
  | _ => throwUnsupportedSyntax

/-- Synthesize `<stem>_parse_ok`, `<stem>LoadedCtx` (+ `SepPersistent` instance),
    `<stem>WritableInit`, `<stem>_carve_static`, `<stem>_world_init`, optional
    `<stem>PhdrBytes_length` / `<stem>PhdrBytes_no_pt_tls`, and `<stem>LoadedCtx_extract` /
    `<stem>WritableInit_extract` from a generated `StaticElfConfig`.

    When the optional `masking [s1, s2, ...]` clause is supplied, also synthesizes
    `<stem>Pl := AtomSep.ObjLink.maskDeadSyms <origPl> [s1, s2, ...]` and
    `<stem>Pl_masked_zero`, validates that no carved atom or GOT slot references any masked
    symbol, and emits `<stem>LoadedCtx`, `<stem>WritableInit`, and `<stem>_carve_static`
    directly over `<stem>Pl`. -/
syntax (name := elabStaticCarveCmd)
  "elab_static_carve " ident " from " ident " using " ident
  (" masking " "[" term,* "]")? : command

/-- Raise `maxRecDepth` in `opts` to at least `floor`, preserving any higher outer setting. -/
def maxRecDepthWithFloor (opts : Options) (floor : Nat) : Nat :=
  StaticCarveCore.maxRecDepthWithFloor opts floor

private def arm64StaticCarveHooks : StaticCarveCmdHooks where
  mkBv64Term v := do
    let lit := Syntax.mkNumLit (toString v)
    `(__static_carve_bv64% $lit)
  mkPropTerm kind cfgRef plId? := do
    let kindLit := Syntax.mkNumLit (toString kind)
    match plId? with
    | none => `(__static_carve_prop% $kindLit $cfgRef)
    | some plId => `(__static_carve_prop% $kindLit $cfgRef $plId)
  mkIntervalsTerm cfgRef := `(__static_carve_intervals% $cfgRef)
  mkDescConstTerm stemId := `(__static_carve_desc_const% $stemId)
  mkSliceTreeTerm runIdx cfgRef := do
    let idxLit := Syntax.mkNumLit (toString runIdx)
    `(__static_carve_slice_tree% $idxLit $cfgRef)
  mkHdrEqTerm stemId elfRef cfgRef := `(__static_carve_hdr_eq% $stemId $elfRef $cfgRef)
  mkExactReflTrueTac := `(tactic| exact_refl_true)
  mkFastPlTac := `(tactic| fast_pl)
  emitParseOk stemId elfRef cfgRef cfg recDepth200k := do
    let stemStr := stemId.getId.toString
    let parseOkId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}_parse_ok")
    let entryLit := Syntax.mkNumLit (toString cfg.entryVaddrNat)
    let phdrVLit := Syntax.mkNumLit (toString cfg.phdrVaddrNat)
    let phnumLit := Syntax.mkNumLit (toString cfg.ePhnum)
    elabCommand (← `(command|
      set_option maxRecDepth $recDepth200k in
      theorem $parseOkId :
          ∃ img,
            Arm64.Process.ElfImage.parse $elfRef = Except.ok img ∧
            img.WellFormed = true ∧
            img.entry = (__static_carve_bv64% $entryLit) ∧
            img.phdrVaddr = (__static_carve_bv64% $phdrVLit) ∧
            img.phent = 56 ∧
            img.phnum = $phnumLit ∧
            img.brkStart.toNat ≤ Arm64.Process.STACK_BASE_MIN :=
        __static_carve_parse_proof% $stemId $elfRef $cfgRef
    ))
  emitCarveAndWorldInit stemId elfRef cfgRef hdrEqId loadedCtxId writableInitId _cfg plRef? carveRecDepth := do
    let stemStr := stemId.getId.toString
    let carveStaticId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}_carve_static")
    let worldInitId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}_world_init")
    let carveProofT ← match plRef? with
      | none =>
        `(__static_carve_proof% $stemId $cfgRef $elfRef $hdrEqId img inputs s0 (s0.mem) hparse hload)
      | some (plId, deadTerms) =>
        `(__static_carve_proof% $stemId $cfgRef $elfRef $hdrEqId img inputs s0 (s0.mem) hparse hload
            $plId ([$deadTerms,*] : List String))
    elabCommand (← `(command|
      set_option maxRecDepth $carveRecDepth in
      theorem $carveStaticId {img : Arm64.Process.ElfImage}
          {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
          (hparse : Arm64.Process.ElfImage.parse $elfRef = Except.ok img)
          (hload : Arm64.Process.ElfImage.loadState img inputs = Except.ok s0) :
          AtomSep.memPool s0.mem (fun a => decide (a.toNat < Arm64.Process.STACK_BASE_MIN)) ⊢
            |==> ($loadedCtxId ∗ $writableInitId) :=
        $carveProofT
    ))
    elabCommand (← `(command|
      theorem $worldInitId {img : Arm64.Process.ElfImage}
          {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
          {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
          (hparse : Arm64.Process.ElfImage.parse $elfRef = Except.ok img)
          (hentry : img.entry = entry)
          (hphdr : img.phdrVaddr = phdrVaddr)
          (hphent : img.phent = 56)
          (hphnum : img.phnum = ePhnum)
          (hbrk : img.brkStart.toNat ≤ Arm64.Process.STACK_BASE_MIN)
          (hvalid : inputs.Valid)
          (hload : Arm64.Process.ElfImage.loadState img inputs = Except.ok s0) :
          AtomSep.fullStateWorld s0 ⊢
            |==> ($loadedCtxId ∗
                  AtomSep.regsOwn (AtomSep.Process.initMachineRegs s0.sp) ∗
                  AtomSep.Process.ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
                  AtomSep.StackBelow s0.sp
                    (s0.sp.toNat - AtomSep.Process.execveStackBaseNat inputs) ∗
                  $writableInitId ∗
                  AtomSep.tpidrOwn .full 0#64 ∗
                  AtomSep.brkOwn img.brkStart img.brkStart ∗
                  AtomSep.physMem inputs.init.physMemAvail ∗
                  AtomSep.fdCredit (Arm64.FsState.maxOpenFds - 3) ∗
                  AtomSep.vaSlots 3998 ∗
                  AtomSep.sigAltStackOwn {} ∗
                  AtomSep.stdinStream inputs.stdin ∗
                  AtomSep.fdOwn 1#64 .full AtomSep.stdioOutFdEntry ∗
                  AtomSep.fdOwn 2#64 .full AtomSep.stdioOutFdEntry ∗
                  AtomSep.stdoutStream [] ∗
                  AtomSep.stderrStream [] ∗
                  AtomSep.fsEntries .full (Arm64.Process.initFsState inputs).entries) :=
        AtomSep.Process.world_init_of_carve_static (fun hp hl => $carveStaticId hp hl)
          hparse hentry hphdr hphent hphnum hbrk hvalid hload
    ))
    let worldInitAtId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}_world_init_at")
    elabCommand (← `(command|
      theorem $worldInitAtId (g : AtomSep.VaGranularity) {img : Arm64.Process.ElfImage}
          {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
          {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
          (hparse : Arm64.Process.ElfImage.parse $elfRef = Except.ok img)
          (hentry : img.entry = entry)
          (hphdr : img.phdrVaddr = phdrVaddr)
          (hphent : img.phent = 56)
          (hphnum : img.phnum = ePhnum)
          (hbrk : img.brkStart.toNat ≤ Arm64.Process.STACK_BASE_MIN)
          (hvalid : inputs.Valid)
          (hload : Arm64.Process.ElfImage.loadState img inputs = Except.ok s0) :
          AtomSep.fullStateWorldAt g s0 ⊢
            |==> ($loadedCtxId ∗
                  AtomSep.regsOwn (AtomSep.Process.initMachineRegs s0.sp) ∗
                  AtomSep.Process.ExecveStackLayout s0.sp inputs phdrVaddr 56 ePhnum entry ∗
                  AtomSep.StackBelow s0.sp
                    (s0.sp.toNat - AtomSep.Process.execveStackBaseNat inputs) ∗
                  $writableInitId ∗
                  AtomSep.tpidrOwn .full 0#64 ∗
                  AtomSep.brkOwn img.brkStart img.brkStart ∗
                  AtomSep.physMem inputs.init.physMemAvail ∗
                  AtomSep.fdCredit (Arm64.FsState.maxOpenFds - 3) ∗
                  AtomSep.vaSlotsAt g g.initSupply ∗
                  AtomSep.sigAltStackOwn {} ∗
                  AtomSep.stdinStream inputs.stdin ∗
                  AtomSep.fdOwn 1#64 .full AtomSep.stdioOutFdEntry ∗
                  AtomSep.fdOwn 2#64 .full AtomSep.stdioOutFdEntry ∗
                  AtomSep.stdoutStream [] ∗
                  AtomSep.stderrStream [] ∗
                  AtomSep.fsEntries .full (Arm64.Process.initFsState inputs).entries) :=
        AtomSep.Process.world_init_of_carve_static_at g (fun hp hl => $carveStaticId hp hl)
          hparse hentry hphdr hphent hphnum hbrk hvalid hload
    ))
  emitExtractHelpers stemId loadedCtxId writableInitId := do
    let stemStr := stemId.getId.toString
    let loadedExtractId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}LoadedCtx_extract")
    let writableExtractId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}WritableInit_extract")
    elabCommand (← `(command|
      theorem $loadedExtractId (P : AtomSep.SepProp)
          (h : $loadedCtxId ⊢ P := by extract_loaded_ctx) :
          $loadedCtxId ⊢ P :=
        h
    ))
    elabCommand (← `(command|
      theorem $writableExtractId (P : AtomSep.SepProp)
          (h : $writableInitId ⊢ P := by extract_writable_init) :
          $writableInitId ⊢ P :=
        h
    ))

@[command_elab elabStaticCarveCmd]
def elabStaticCarve : CommandElab := fun stx => do
  match stx with
  | `(elab_static_carve $stemId:ident from $elfBytesId:ident using $cfgId:ident) =>
    elabStaticCarveCmdCore arm64StaticCarveOps arm64StaticCarveHooks stemId elfBytesId cfgId none
  | `(elab_static_carve $stemId:ident from $elfBytesId:ident using $cfgId:ident masking [$deadTerms,*]) =>
    elabStaticCarveCmdCore arm64StaticCarveOps arm64StaticCarveHooks stemId elfBytesId cfgId (some deadTerms)
  | _ => throwUnsupportedSyntax

end AtomSep.Process
end
