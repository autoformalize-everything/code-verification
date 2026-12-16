/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Core.ObjUnit
public import ProofLib.Process.ElfInit
public import ProofLib.Process.FastElfCore
public import ProofLib.Pure.Bytes
public import ProofLib.Process.FastElfRelocCore
public meta import ProofLib.Process.FastElfCore
public meta import Lean

/-!
# Kernel-Speed AArch64 ELF64 Loader, `ByteTree` / `SliceTree` Carver, & `AtomId` Lookup (`ProofLib.Process.FastElf`)

- **Layer / Role**: Untrusted whole-binary static linking infrastructure (`ProofLib.Process`,
  kernel-checked definitions and soundness theorems).
- **Purpose & Key Exports**:
  1. Re-exports the ISA-agnostic pure ELF64 core (`ProofLib.Process.FastElfCore`): WHNF guards,
     `exact_refl_true`, bounded-depth strided list & closed-lambda `BitVec 8` primitives,
     `ByteTree`, `FastSegDesc` / `FastElfDesc`, `checkSortedSubslices` / `checkSegDescSubslices`,
     and `SliceTree` / `AllSlicesMatch`.
  2. Instantiates `FastElfCore` at `Arm64.Process.arm64ElfCfg` (`fastWellFormedDesc`,
     `fastParseDesc`, `fastCheckElfDesc`, `fastCheckElfParse`,
     `Arm64.Process.ElfImage.exists_parse_of_fastCheckDesc`,
     `Arm64.Process.ElfImage.exists_parse_of_fastCheck`, `parse_ok_of_fastCheckElfDesc`).
  3. Separation-logic carving bridges over `checkSortedSubslices` (`sepList`,
     `codeAt_of_checkSortedSubslices_*`, `ptsTo_discarded_of_checkSortedSubslices_*`,
     `ptsTo_full_carve_of_checkSortedSubslices`).
  4. `AtomId`-indexed membership and property lookup (`findById`, `forall_of_findById`,
     `mem_of_findById`, `AtomIdTree`) and AArch64-specific `ObjLink` realization & `PT_LOAD`
     checkers.
-/

public noncomputable section

set_option autoImplicit false

namespace AtomSep.Process

open Arm64 Arm64.Process AtomSep.ObjLink

/-! ## 1–4. ISA-Agnostic FastElf Core Re-Exports & AArch64 `arm64ElfCfg` Instantiations -/

/-- Close a boolean equality goal definitionally equal to `true = true` by assigning
    `@Eq.refl Bool true` directly, deferring reduction to Lean's parallel C++ kernel. -/
syntax (name := exactReflTrueTac) "exact_refl_true" : tactic

@[tactic exactReflTrueTac]
meta def evalExactReflTrue : Lean.Elab.Tactic.Tactic := FastElfCore.evalExactReflTrue

export FastElfCore (
  withNat withNat_eq withList withList_eq withBV64 withBV64_eq
  drop4Raw pairStep
  drop8StepRaw drop16Raw drop32Raw drop64Raw drop128Raw drop256Raw drop512Raw
  drop1024Raw drop2048Raw drop4096Raw drop8192Raw drop16384Raw drop32768Raw drop65536Raw
  drop64Raw_eq iterDropRaw fastDrop fastDrop_eq_drop
  countBlocks fastLen fastLen_eq_length fastLenAndDrop fastLenAndDrop_eq
  drop4B drop8B drop32B seqB drop16B drop24B
  d64B d128B d256B d512B d1024B d2048B d4096B d8192B d16384B d32768B d65536B
  drop4B_eq_drop drop8B_eq_drop drop16B_eq_drop drop24B_eq_drop d64B_eq
  drop1IterB fastDropBytes fastDropBytes_eq_drop
  fastLenBytes fastLenBytes_eq_length fastLenAndDropBytes fastLenAndDropBytes_eq
  fastTakeAux fastTake fastTake_eq_take
  fastBytesEq fastBytesEq_iff fastBytesEq_sound
  fastGet? fastGet?_eq_getElem? fastGet?_mem
  ByteTree
  FastSegDesc FastElfDesc insertSegDescSorted
  drop8Raw drop24Raw drop2B drop3B appBytesBool headU16NonZeroB headU32B
  fastSymStepB fastCheckSymtabEntries fastFindSymtabShdr fastCheckSymAndStrSlice
  fastCheckSymtabWithSh
  fastSegListEq fastSegmentsMatch hdr_eq_of_fastBytesEq
  skipBytes skipBytes_eq skipBytes_sound
  matchPrefixAt matchPrefixAt_of_prefix matchPrefixAt_sound
  scanSubslices checkSortedSubslices checkSortedSubslices_mem_sound checkSortedSubslices_get?_sound
  matchSegSliceAt scanSegDescSubslices checkSegDescSubslices
  checkSortedSubslices_of_checkSegDescSubslices
  SliceTree MatchStepRes
  fastMatchBytesRaw match16B pairMatch
  match32B match64B match128B match256B match512B match1024B match2048B match4096B
  match8192B match16384B match32768B match65536B match131072B match262144B
  iterMatch fastMatchBytes fastMatchBytes_sound fastMatchBytes_of_prefix
  fastMatchBytes_isSome_eq_beq
  scanSliceTreeCPS checkSliceTree AllSlicesMatch checkSliceTree_sound
)

namespace ByteTree
export FastElfCore.ByteTree (
  leaf node size toList WF toList_length extractSlice extractSlice_eq_drop_take
  getByte readU16LE readU32LE readU64LE
)
end ByteTree

namespace FastSegDesc
export FastElfCore.FastSegDesc (
  mk start perm regionSize fileStart fileLen padLen nonAnonLen
  toBytes toRegion ValidFor toBytes_length toBytes_eq_append beq
)
end FastSegDesc

namespace FastElfDesc
export FastElfCore.FastElfDesc (
  mk entry phdrVaddr phent phnum segments brkStart toElfImage beq
)
end FastElfDesc

namespace SliceTree
export FastElfCore.SliceTree (empty leaf node)
end SliceTree

namespace MatchStepRes
export FastElfCore.MatchStepRes (fail done more)
end MatchStepRes

/-- `O(1)` AArch64 descriptor mirror of `regionAlignedValid`. -/
abbrev fastRegionAlignedValidDesc (d : FastSegDesc) : Bool :=
  FastElfCore.fastRegionAlignedValidDescFor arm64ElfCfg d

abbrev fastRegionsDisjointDesc (ds : List FastSegDesc) : Bool :=
  FastElfCore.fastRegionsDisjointDescFor arm64ElfCfg ds

abbrev fastEntryInExecDesc (entry : BitVec 64) (segs : List FastSegDesc) : Bool :=
  FastElfCore.fastEntryInExecDescFor arm64ElfCfg entry segs

/-- `O(|segments|)` AArch64 descriptor mirror of `ElfImage.WellFormed`. -/
abbrev fastWellFormedDesc (desc : FastElfDesc) : Bool :=
  FastElfCore.fastWellFormedDescFor arm64ElfCfg desc

theorem fastWellFormedDesc_eq {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (hv : ∀ d ∈ desc.segments, d.ValidFor bytes.length) :
    fastWellFormedDesc desc = (desc.toElfImage bytes).WellFormed :=
  FastElfCore.fastWellFormedDescFor_eq arm64ElfCfg hv

/-- Parse and validate a single 56-byte AArch64 program header into a scalar `FastSegDesc`. -/
abbrev fastParseProgramHeader (fileSize : Nat) (ph : List (BitVec 8))
    (ePhoff ePhBytes : Nat) (accSegs : List FastSegDesc) (accPhdrVaddr : BitVec 64)
    (accMaxEnd : Nat) : Option (List FastSegDesc × BitVec 64 × Nat) :=
  FastElfCore.fastParseProgramHeaderFor arm64ElfCfg fileSize ph ePhoff ePhBytes
    accSegs accPhdrVaddr accMaxEnd

/-- Tail-recursively parse `ePhnum` 56-byte AArch64 program headers into `FastSegDesc` records. -/
abbrev fastParseProgramHeaders (fileSize ePhoff ePhBytes : Nat)
    (n : Nat) (phTable : List (BitVec 8)) (segs : List FastSegDesc) (phdr : BitVec 64)
    (mx : Nat) : Option (List FastSegDesc × BitVec 64 × Nat) :=
  FastElfCore.fastParseProgramHeadersFor arm64ElfCfg fileSize ePhoff ePhBytes n phTable segs phdr mx

/-- Parse and validate `bytes` into an AArch64 scalar `FastElfDesc`. -/
abbrev fastParseDesc (bytes : List (BitVec 8)) : Option FastElfDesc :=
  FastElfCore.fastParseDescFor arm64ElfCfg bytes

/-- Zero-segment-scan scalar AArch64 ELF64 parse checker against a `FastElfDesc`. -/
abbrev fastCheckElfDesc (bytes : List (BitVec 8)) (desc : FastElfDesc) : Bool :=
  FastElfCore.fastCheckElfDescFor arm64ElfCfg bytes desc

theorem _root_.Arm64.Process.ElfImage.exists_parse_of_fastCheckDesc
    {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (h : fastCheckElfDesc bytes desc = true) :
    ∃ syms : List (String × BitVec 64),
      ElfImage.parse bytes = .ok { desc.toElfImage bytes with symbols := syms } :=
  FastElfCore.exists_parseFor_of_fastCheckDesc h

/-- Every segment descriptor in `desc.segments` satisfies `d.ValidFor bytes.length` once
    `fastCheckElfDesc bytes desc = true`. -/
theorem FastSegDesc.validFor_of_fastCheckDesc
    {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (hp : fastCheckElfDesc bytes desc = true)
    {d : FastSegDesc} (hmem : d ∈ desc.segments) :
    d.ValidFor bytes.length :=
  FastElfCore.FastSegDesc.validFor_of_fastCheckDescFor hp hmem

/-- Indexed variant of `FastSegDesc.validFor_of_fastCheckDesc`. -/
theorem FastSegDesc.validFor_of_fastCheckDesc_get?
    {bytes : List (BitVec 8)} {desc : FastElfDesc} {segIdx : Nat} {d : FastSegDesc}
    (hp : fastCheckElfDesc bytes desc = true)
    (hseg : fastGet? desc.segments segIdx = some d) :
    d.ValidFor bytes.length :=
  FastElfCore.FastSegDesc.validFor_of_fastCheckDescFor_get? hp hseg

/-- Tail-recursive boolean checker verifying that `ElfImage.parse bytes` succeeds and equals
    `{ imgBase with symbols := syms }` for some `.symtab` list `syms`. -/
abbrev fastCheckElfParse (bytes : List (BitVec 8)) (imgBase : ElfImage) : Bool :=
  FastElfCore.fastCheckElfParseFor arm64ElfCfg bytes imgBase

theorem fastCheckElfParse_of_fastCheckDesc
    {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (h : fastCheckElfDesc bytes desc = true) :
    fastCheckElfParse bytes (desc.toElfImage bytes) = true :=
  FastElfCore.fastCheckElfParseFor_of_fastCheckDesc h

theorem _root_.Arm64.Process.ElfImage.exists_parse_of_fastCheck
    {bytes : List (BitVec 8)} {imgBase : ElfImage}
    (h : fastCheckElfParse bytes imgBase = true) :
    ∃ syms : List (String × BitVec 64),
      ElfImage.parse bytes = .ok { imgBase with symbols := syms } :=
  FastElfCore.exists_parseFor_of_fastCheck h

/-- Direct summary bridge for static carving: `fastCheckElfDesc` yields a well-formed `ElfImage`
    with the descriptor's exact scalar header fields and `brkStart ≤ bound`. -/
theorem parse_ok_of_fastCheckElfDesc
    {bytes : List (BitVec 8)} {desc : FastElfDesc} {bound : Nat}
    (hcheck : fastCheckElfDesc bytes desc = true)
    (hbrk : decide (desc.brkStart.toNat ≤ bound) = true) :
    ∃ img,
      ElfImage.parse bytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = desc.entry ∧
      img.phdrVaddr = desc.phdrVaddr ∧
      img.phent = desc.phent ∧
      img.phnum = desc.phnum ∧
      img.brkStart.toNat ≤ bound :=
  FastElfCore.parseFor_ok_of_fastCheckElfDesc hcheck hbrk

/-! ### Iris / `SepProp` Subslice Carving Bridges -/

/-- Right-nested separating conjunction of a list of `SepProp` assertions. -/
@[expose] def sepList : List AtomSep.SepProp → AtomSep.SepProp
  | [] => AtomSep.emp
  | P :: Ps => P ∗ sepList Ps

@[simp] theorem sepList_nil : sepList [] = AtomSep.emp := rfl

@[simp] theorem sepList_cons (P : AtomSep.SepProp) (Ps : List AtomSep.SepProp) :
    sepList (P :: Ps) = (P ∗ sepList Ps) := rfl

theorem sepList_append : ∀ (xs ys : List AtomSep.SepProp),
    sepList (xs ++ ys) = (sepList xs ∗ sepList ys)
  | [], ys => by simp [AtomSep.emp_sepConj]
  | P :: Ps, ys => by simp [sepList_append Ps ys, AtomSep.sepConj_assoc]

/-- Extract a persistent executable subslice `codeAt (segStart + off) slice` from
    `codeAt segStart segBytes` via `checkSortedSubslices`. -/
theorem codeAt_of_checkSortedSubslices_mem {segStart : BitVec 64}
    {segBytes : List (BitVec 8)} {items : List (Nat × List (BitVec 8))}
    (h : checkSortedSubslices segBytes items = true)
    (hbound : segBytes.length ≤ 2 ^ 64)
    {off : Nat} {slice : List (BitVec 8)}
    (hmem : (off, slice) ∈ items) :
    AtomSep.codeAt segStart segBytes ⊢ AtomSep.codeAt (segStart + BitVec.ofNat 64 off) slice := by
  rcases checkSortedSubslices_mem_sound h hmem with ⟨hbnd, htake⟩
  rw [← htake]
  exact AtomSep.ObjLink.codeAt_subslice hbnd hbound

/-- Indexed variant of `codeAt_of_checkSortedSubslices_mem`. -/
theorem codeAt_of_checkSortedSubslices_get? {segStart : BitVec 64}
    {segBytes : List (BitVec 8)} {items : List (Nat × List (BitVec 8))}
    {idx off : Nat} {slice : List (BitVec 8)}
    (h : checkSortedSubslices segBytes items = true)
    (hbound : segBytes.length ≤ 2 ^ 64)
    (hget : fastGet? items idx = some (off, slice)) :
    AtomSep.codeAt segStart segBytes ⊢ AtomSep.codeAt (segStart + BitVec.ofNat 64 off) slice :=
  codeAt_of_checkSortedSubslices_mem h hbound (fastGet?_mem hget)

/-- Extract a persistent read-only subslice `ptsTo (segStart + off) .discarded slice` from
    `ptsTo segStart .discarded segBytes` via `checkSortedSubslices`. -/
theorem ptsTo_discarded_of_checkSortedSubslices_mem {segStart : BitVec 64}
    {segBytes : List (BitVec 8)} {items : List (Nat × List (BitVec 8))}
    (h : checkSortedSubslices segBytes items = true)
    (hbound : segBytes.length ≤ 2 ^ 64)
    {off : Nat} {slice : List (BitVec 8)}
    (hmem : (off, slice) ∈ items) :
    AtomSep.ptsTo segStart .discarded segBytes ⊢
      AtomSep.ptsTo (segStart + BitVec.ofNat 64 off) .discarded slice := by
  rcases checkSortedSubslices_mem_sound h hmem with ⟨hbnd, htake⟩
  rw [← htake]
  exact AtomSep.ObjLink.ptsTo_discarded_subslice hbnd hbound

/-- Indexed variant of `ptsTo_discarded_of_checkSortedSubslices_mem`. -/
theorem ptsTo_discarded_of_checkSortedSubslices_get? {segStart : BitVec 64}
    {segBytes : List (BitVec 8)} {items : List (Nat × List (BitVec 8))}
    {idx off : Nat} {slice : List (BitVec 8)}
    (h : checkSortedSubslices segBytes items = true)
    (hbound : segBytes.length ≤ 2 ^ 64)
    (hget : fastGet? items idx = some (off, slice)) :
    AtomSep.ptsTo segStart .discarded segBytes ⊢
      AtomSep.ptsTo (segStart + BitVec.ofNat 64 off) .discarded slice :=
  ptsTo_discarded_of_checkSortedSubslices_mem h hbound (fastGet?_mem hget)

private theorem scanSubslices_ptsTo_carve_sound (segStart : BitVec 64) (dq : AtomSep.Dfrac) :
    ∀ (items : List (Nat × List (BitVec 8))) (pos : Nat) (rem : List (BitVec 8)),
      rem.length ≤ 2 ^ 64 →
      scanSubslices pos rem items = true →
      AtomSep.ptsTo (segStart + BitVec.ofNat 64 pos) dq rem ⊢
        sepList (items.map fun (off, slice) => AtomSep.ptsTo (segStart + BitVec.ofNat 64 off) dq slice)
  | [], _, _, _, _ => AtomSep.affine_elim _
  | (off, slice) :: rest, pos, rem, hrem_bnd, hscan => by
    simp only [scanSubslices, withNat_eq] at hscan
    by_cases hle : pos ≤ off
    · simp only [hle, ↓reduceIte] at hscan
      cases hskip : skipBytes (off - pos) rem with
      | none => simp [hskip] at hscan
      | some rem1 =>
        simp only [hskip] at hscan
        rcases skipBytes_sound (off - pos) hskip with ⟨pfx, hpfx_len, rfl⟩
        cases hmatch : matchPrefixAt off slice rem1 with
        | none => simp [hmatch] at hscan
        | some pair =>
          rcases pair with ⟨endPos, rem2⟩
          simp only [hmatch] at hscan
          rcases matchPrefixAt_sound slice hmatch with ⟨rfl, rfl⟩
          have hpfx_bnd : pfx.length + (slice ++ rem2).length ≤ 2 ^ 64 := by
            simpa [List.length_append] using hrem_bnd
          have hsl_bnd : slice.length + rem2.length ≤ 2 ^ 64 := by
            simp only [List.length_append] at hrem_bnd; omega
          have hrem2_bnd : rem2.length ≤ 2 ^ 64 := by omega
          have hstep1 :
              AtomSep.ptsTo (segStart + BitVec.ofNat 64 pos) dq (pfx ++ (slice ++ rem2)) ⊢
                AtomSep.ptsTo (segStart + BitVec.ofNat 64 off) dq (slice ++ rem2) := by
            rw [AtomSep.ptsTo_append hpfx_bnd, hpfx_len, BitVec.add_assoc, ← BitVec.ofNat_add,
              show pos + (off - pos) = off by omega]
            exact AtomSep.sepConj_elim_right _ _
          have hstep2 :
              AtomSep.ptsTo (segStart + BitVec.ofNat 64 off) dq (slice ++ rem2) =
                (AtomSep.ptsTo (segStart + BitVec.ofNat 64 off) dq slice ∗
                 AtomSep.ptsTo (segStart + BitVec.ofNat 64 (off + slice.length)) dq rem2) := by
            rw [AtomSep.ptsTo_append hsl_bnd, BitVec.add_assoc, ← BitVec.ofNat_add]
          refine AtomSep.Entails.trans hstep1 ?_
          rw [hstep2]
          exact AtomSep.sepConj_mono_right _
            (scanSubslices_ptsTo_carve_sound segStart dq rest (off + slice.length) rem2 hrem2_bnd hscan)
    · simp [hle] at hscan

/-- Carve arbitrarily many sorted, non-overlapping sub-slices out of `ptsTo segStart .full segBytes`
    in a single linear scan, dropping unmentioned padding gaps via affine elimination. -/
theorem ptsTo_full_carve_of_checkSortedSubslices {segStart : BitVec 64}
    {segBytes : List (BitVec 8)} {items : List (Nat × List (BitVec 8))}
    (h : checkSortedSubslices segBytes items = true)
    (hbound : segBytes.length ≤ 2 ^ 64) :
    AtomSep.ptsTo segStart .full segBytes ⊢
      sepList (items.map fun (off, slice) =>
        AtomSep.ptsTo (segStart + BitVec.ofNat 64 off) .full slice) := by
  have h0 := scanSubslices_ptsTo_carve_sound segStart .full items 0 segBytes hbound h
  simpa [BitVec.add_zero] using h0

end AtomSep.Process


/-! ## 5. AArch64 `ObjLink` Realization & `PT_LOAD` Witness Checkers

`AtomId`-indexed lookup (`findById`, `forall_of_findById`, `mem_of_findById`, `AtomIdTree`,
`forall_of_atomIdTree`), WHNF-guarded byte/word/relocation primitives (`headWord4`, `drop1`,
`drop1B`, `drop4`, `drop8`, `relocsNonDecFor`, `fastRelocsNonDecFor`, `dropRelocsBeforeFor`,
`headRelocAtFor`, `matchWord4AndCont`, `MatchNRes`, `fastMatchN`, `matchLE32AndCont`,
`matchLE64AndCont`), and architecture-neutral data-atom & `PT_LOAD` checkers live in
`ProofLib.Process.FastElfRelocCore`. This section provides AArch64 code-relocation checkers
and backward-compatible specializations. -/

namespace AtomSep.ObjLink

open AtomSep.Process (withNat withNat_eq withList withList_eq
  fastLen fastLen_eq_length fastLenBytes fastLenBytes_eq_length
  fastDrop fastDrop_eq_drop fastDropBytes fastDropBytes_eq_drop
  d64B d64B_eq drop4B drop4B_eq_drop drop8B drop8B_eq_drop
  fastMatchBytes fastMatchBytes_sound fastMatchBytes_of_prefix fastMatchBytes_isSome_eq_beq)

/-- Check whether AArch64 `relocs` is sorted in non-decreasing byte-offset order. -/
abbrev relocsNonDec : List RelocSite → Bool :=
  relocsNonDecFor arm64RelocArch

/-- Step result for block-strided non-decreasing relocation-offset verification. -/
abbrev RelocsNonDecRes := RelocsNonDecResFor RelocSite

abbrev relocsNonDecFromRaw : List RelocSite → Nat → Bool :=
  relocsNonDecFromRawFor arm64RelocArch

abbrev relocsNonDecStep1 (prevOff : Nat) (cur : List RelocSite) : RelocsNonDecRes :=
  relocsNonDecStep1For arm64RelocArch prevOff cur

abbrev pairRelocsNonDec (step : Nat → List RelocSite → RelocsNonDecRes)
    (prevOff : Nat) (cur : List RelocSite) : RelocsNonDecRes :=
  pairRelocsNonDecFor step prevOff cur

abbrev relocsNonDec2     (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec2For arm64RelocArch p c
abbrev relocsNonDec4     (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec4For arm64RelocArch p c
abbrev relocsNonDec8     (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec8For arm64RelocArch p c
abbrev relocsNonDec16    (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec16For arm64RelocArch p c
abbrev relocsNonDec32    (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec32For arm64RelocArch p c
abbrev relocsNonDec64    (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec64For arm64RelocArch p c
abbrev relocsNonDec128   (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec128For arm64RelocArch p c
abbrev relocsNonDec256   (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec256For arm64RelocArch p c
abbrev relocsNonDec512   (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec512For arm64RelocArch p c
abbrev relocsNonDec1024  (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec1024For arm64RelocArch p c
abbrev relocsNonDec2048  (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec2048For arm64RelocArch p c
abbrev relocsNonDec4096  (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec4096For arm64RelocArch p c
abbrev relocsNonDec8192  (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec8192For arm64RelocArch p c
abbrev relocsNonDec16384 (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec16384For arm64RelocArch p c
abbrev relocsNonDec32768 (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec32768For arm64RelocArch p c
abbrev relocsNonDec65536 (p : Nat) (c : List RelocSite) : RelocsNonDecRes := relocsNonDec65536For arm64RelocArch p c

abbrev iterRelocsNonDec (step : Nat → List RelocSite → RelocsNonDecRes)
    (n : Nat) (prevOff : Nat) (cur : List RelocSite) : RelocsNonDecRes :=
  iterRelocsNonDecFor step n prevOff cur

abbrev fastRelocsNonDec (relocs : List RelocSite) : Bool :=
  fastRelocsNonDecFor arm64RelocArch relocs

abbrev dropRelocsBefore (minOff : Nat) : List RelocSite → List RelocSite :=
  dropRelocsBeforeFor arm64RelocArch minOff

abbrev headRelocAt (off : Nat) : List RelocSite → Option RelocSite :=
  headRelocAtFor arm64RelocArch off

/-- `O(1)` mirror of `relaxableAdrpAddAt` given pre-looked-up `(r1Opt, r2Opt)` and `(w0, w1)`. -/
@[expose] def fastRelaxableAdrpAddOpt (r1Opt r2Opt : Option RelocSite) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  @Option.rec RelocSite (fun _ => Option (BitVec 32 × RelocSite)) none
    (fun r1 =>
      if r1.kind != .adrpHi21 then none
      else
        @Option.rec RelocSite (fun _ => Option (BitVec 32 × RelocSite)) none
          (fun r2 =>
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
              none)
          r2Opt)
    r1Opt

private theorem fastRelaxableAdrpAddOpt_eq (atom : CodeAtom) (off : Nat)
    {r1Opt r2Opt : Option RelocSite}
    (hr1 : r1Opt = relocSiteAt atom.relocs off)
    (hr2 : r2Opt = relocSiteAt atom.relocs (off + 4)) :
    fastRelaxableAdrpAddOpt r1Opt r2Opt
      (headWord4 (atom.bytes.drop off)) (headWord4 (atom.bytes.drop (off + 4))) =
      relaxableAdrpAddAt atom off := by
  subst hr1; subst hr2
  unfold fastRelaxableAdrpAddOpt relaxableAdrpAddAt
  rw [headWord4_drop, headWord4_drop]
  cases relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    dsimp only
    by_cases hk : (r1.kind != .adrpHi21) = true
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases relocSiteAt atom.relocs (off + 4) <;> rfl

/-- `O(1)` mirror of `relaxableGotPairAt` given pre-looked-up `(r1Opt, r2Opt)` and `(w0, w1)`. -/
@[expose] def fastRelaxableGotPairOpt (r1Opt r2Opt : Option RelocSite) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  @Option.rec RelocSite (fun _ => Option (BitVec 32 × RelocSite)) none
    (fun r1 =>
      if r1.kind != .adrGotPage || r1.addend != 0 then none
      else
        @Option.rec RelocSite (fun _ => Option (BitVec 32 × RelocSite)) none
          (fun r2 =>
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
              none)
          r2Opt)
    r1Opt

private theorem fastRelaxableGotPairOpt_eq (atom : CodeAtom) (off : Nat)
    {r1Opt r2Opt : Option RelocSite}
    (hr1 : r1Opt = relocSiteAt atom.relocs off)
    (hr2 : r2Opt = relocSiteAt atom.relocs (off + 4)) :
    fastRelaxableGotPairOpt r1Opt r2Opt
      (headWord4 (atom.bytes.drop off)) (headWord4 (atom.bytes.drop (off + 4))) =
      relaxableGotPairAt atom off := by
  subst hr1; subst hr2
  unfold fastRelaxableGotPairOpt relaxableGotPairAt
  rw [headWord4_drop, headWord4_drop]
  cases relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    dsimp only
    by_cases hk : (r1.kind != .adrGotPage || r1.addend != 0) = true
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases relocSiteAt atom.relocs (off + 4) <;> rfl

@[expose] def fastRelaxableAdrpAddAt (relocs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  fastRelaxableAdrpAddOpt (relocSiteAt relocs off) (relocSiteAt relocs (off + 4)) w0 w1

@[expose] def fastRelaxableGotPairAt (relocs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  fastRelaxableGotPairOpt (relocSiteAt relocs off) (relocSiteAt relocs (off + 4)) w0 w1

/-- `O(1)` mirror of `relaxableTlsIePairAt` given pre-looked-up `(r1Opt, r2Opt)` and `(w0, w1)`. -/
@[expose] def fastRelaxableTlsIePairOpt (r1Opt r2Opt : Option RelocSite) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  @Option.rec RelocSite (fun _ => Option (BitVec 32 × RelocSite)) none
    (fun r1 =>
      if r1.kind != .tlsieAdrGottprelPage21 || r1.addend != 0 then none
      else
        @Option.rec RelocSite (fun _ => Option (BitVec 32 × RelocSite)) none
          (fun r2 =>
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
              none)
          r2Opt)
    r1Opt

private theorem fastRelaxableTlsIePairOpt_eq (atom : CodeAtom) (off : Nat)
    {r1Opt r2Opt : Option RelocSite}
    (hr1 : r1Opt = relocSiteAt atom.relocs off)
    (hr2 : r2Opt = relocSiteAt atom.relocs (off + 4)) :
    fastRelaxableTlsIePairOpt r1Opt r2Opt
      (headWord4 (atom.bytes.drop off)) (headWord4 (atom.bytes.drop (off + 4))) =
      relaxableTlsIePairAt atom off := by
  subst hr1; subst hr2
  unfold fastRelaxableTlsIePairOpt relaxableTlsIePairAt
  rw [headWord4_drop, headWord4_drop]
  cases relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    dsimp only
    by_cases hk : (r1.kind != .tlsieAdrGottprelPage21 || r1.addend != 0) = true
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases relocSiteAt atom.relocs (off + 4) <;> rfl

@[expose] def fastRelaxableTlsIePairAt (relocs : List RelocSite) (off : Nat) (w0 w1 : BitVec 32) :
    Option (BitVec 32 × RelocSite) :=
  fastRelaxableTlsIePairOpt (relocSiteAt relocs off) (relocSiteAt relocs (off + 4)) w0 w1


private theorem codeAtomRealizesWords_no_relocs (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) :
    ∀ (n off : Nat) (cs es : List (BitVec 8)),
      (∀ m, off ≤ m → relocSiteAt atom.relocs m = none) →
      cs.length = 4 * n →
      es.length = 4 * n →
      codeAtomRealizesWords atom pl base n off cs es = (es == cs)
  | 0, _, cs, es, _, hcs, hes => by
    rw [List.eq_nil_of_length_eq_zero hcs, List.eq_nil_of_length_eq_zero hes]; rfl
  | 1, off, cs, es, hnone, hcs, hes => by
    simp only [codeAtomRealizesWords, hnone off (Nat.le_refl off)]
    rw [word32_zero_beq_eq_take4_beq (by omega) (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  | k' + 2, off, cs, es, hnone, hcs, hes => by
    have hn0 : relocSiteAt atom.relocs off = none := hnone off (Nat.le_refl off)
    have hra : relaxableAdrpAddAt atom off = none := by unfold relaxableAdrpAddAt; rw [hn0]
    have hrg : relaxableGotPairAt atom off = none := by unfold relaxableGotPairAt; rw [hn0]
    have hrt : relaxableTlsIePairAt atom off = none := by unfold relaxableTlsIePairAt; rw [hn0]
    simp only [codeAtomRealizesWords, hra, hrg, hrt, hn0]
    rw [word32_zero_beq_eq_take4_beq (by omega) (by omega)]
    have ih := codeAtomRealizesWords_no_relocs atom pl base (k' + 1) (off + 4)
      (cs.drop 4) (es.drop 4)
      (fun m hm => hnone m (by omega))
      (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega)
    rw [ih, list_beq_split4 (by omega) (by omega)]

export FastElfCore (withBV64 withBV64_eq)

@[expose] def withBV32 {α : Type} (x : BitVec 32) (k : BitVec 32 → α) : α :=
  withNat x.toNat fun v => k (BitVec.ofNat 32 v)

@[simp] private theorem withBV32_eq {α : Type} (x : BitVec 32) (k : BitVec 32 → α) :
    withBV32 x k = k x := by
  simp [withBV32]

@[expose] def fastSingleRelocRealizesWord (atomId : AtomId) (pl : LinkPlacement)
    (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite) : Bool :=
  match r.kind with
  | .call26 | .jump26 =>
    if pl.isUndefWeakTarget r.target then
      wElf == Arm64.Obj.branchWord w0 pc (pc + 4#64) || wElf == nopWord
    else
      withBV64 ((pl.veneerAt atomId off).getD (pl.resolveTarget r.target r.addend)) fun dest =>
      branchInRangeBV pc dest && wElf == Arm64.Obj.branchWord w0 pc dest
  | .adrpHi21 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    adrpInRangeBV pc t && wElf == Arm64.Obj.adrpWord w0 pc t
  | .adrpHi21Nc =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    wElf == Arm64.Obj.adrpWord w0 pc t
  | .addLo12 | .ldst8Lo12 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    wElf == Arm64.Obj.lo12Word 0 w0 t
  | .ldst16Lo12 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    lo12AlignedBV 1 t && wElf == Arm64.Obj.lo12Word 1 w0 t
  | .ldst32Lo12 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    lo12AlignedBV 2 t && wElf == Arm64.Obj.lo12Word 2 w0 t
  | .ldst64Lo12 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    lo12AlignedBV 3 t && wElf == Arm64.Obj.lo12Word 3 w0 t
  | .ldst128Lo12 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    lo12AlignedBV 4 t && wElf == Arm64.Obj.lo12Word 4 w0 t
  | .condbr19 | .ldPrelLo19 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    imm19InRangeBV pc t && wElf == Arm64.Obj.imm19Word w0 pc t
  | .tstbr14 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    tstbr14InRangeBV pc t && wElf == Arm64.Obj.tstbr14Word w0 pc t
  | .adrPrelLo21 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    adrInRangeBV pc t && wElf == Arm64.Obj.adrWord w0 pc t
  | .prel32 =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    prel32InRangeBV pc t && wElf == (t - pc).setWidth 32
  | .adrGotPage =>
    withBV64 (pl.gotSlot r.target) fun g =>
    adrpInRangeBV pc g && wElf == Arm64.Obj.adrpWord w0 pc g
  | .ld64GotLo12Nc =>
    withBV64 (pl.gotSlot r.target) fun g =>
    lo12AlignedBV 3 g && wElf == Arm64.Obj.lo12Word 3 w0 g
  | .tlsieAdrGottprelPage21 =>
    withBV64 (pl.gotSlot r.target) fun g =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    (g != 0#64 && adrpInRangeBV pc g && wElf == Arm64.Obj.adrpWord w0 pc g) ||
      (tlsIeInRangeBV t && wElf == Arm64.Obj.tlsieMovzWord w0 t)
  | .tlsieLd64GottprelLo12Nc =>
    withBV64 (pl.gotSlot r.target) fun g =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    (g != 0#64 && lo12AlignedBV 3 g && wElf == Arm64.Obj.lo12Word 3 w0 g) ||
      (tlsIeInRangeBV t && wElf == Arm64.Obj.tlsieMovkWord w0 t)
  | .abs64 | .abs32 =>
    false
  | other =>
    withBV64 (pl.resolveTarget r.target r.addend) fun t =>
    wElf == patchRelocWord other w0 pc t

private theorem fastSingleRelocRealizesWord_eq (atomId : AtomId) (pl : LinkPlacement)
    (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite) :
    fastSingleRelocRealizesWord atomId pl pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold fastSingleRelocRealizesWord singleRelocRealizesWord
  cases r.kind <;> simp only [withBV64_eq]

@[expose] def stepRelocPair (atomId : AtomId) (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 w1 wElf1 : BitVec 32) (r1Opt r2Opt : Option RelocSite)
    (on8 : Unit → Bool) (on4 : Unit → Bool) : Bool :=
  @Option.rec (BitVec 32 × RelocSite) (fun _ => Bool)
    (@Option.rec (BitVec 32 × RelocSite) (fun _ => Bool)
      (@Option.rec (BitVec 32 × RelocSite) (fun _ => Bool)
        (let wordOk :=
           @Option.rec RelocSite (fun _ => Bool)
             (Nat.beq wElf0.toFin.val w0.toFin.val)
             (fun r => fastSingleRelocRealizesWord atomId pl pc off w0 wElf0 r)
             r1Opt
         @Bool.rec (fun _ => Bool) false (on4 ()) wordOk)
        (fun p =>
          let r1 := p.2
          let unrelaxedTlsIe :=
            withBV64 (pl.gotSlot r1.target) fun g =>
            g != 0#64 &&
            adrpInRangeBV pc g &&
            lo12AlignedBV 3 g &&
            wElf0 == Arm64.Obj.adrpWord w0 pc g &&
            wElf1 == Arm64.Obj.lo12Word 3 w1 g
          let relaxedTlsIe :=
            withBV64 (pl.targetBase r1.target) fun s =>
            tlsIeInRangeBV s &&
            wElf0 == Arm64.Obj.tlsieMovzWord w0 s &&
            wElf1 == Arm64.Obj.tlsieMovkWord w1 s
          @Bool.rec (fun _ => Bool) false (on8 ()) (unrelaxedTlsIe || relaxedTlsIe))
        (fastRelaxableTlsIePairOpt r1Opt r2Opt w0 w1))
      (fun p =>
        let rd := p.1
        let r1 := p.2
        let unrelaxedGot :=
          withBV64 (pl.gotSlot r1.target) fun g =>
          adrpInRangeBV pc g &&
          lo12AlignedBV 3 g &&
          wElf0 == Arm64.Obj.adrpWord w0 pc g &&
          wElf1 == Arm64.Obj.lo12Word 3 w1 g
        let relaxedGot :=
          withBV64 (pl.targetBase r1.target) fun s =>
          (adrpInRangeBV pc s &&
            wElf0 == Arm64.Obj.adrpWord w0 pc s &&
            wElf1 == Arm64.Obj.lo12Word 0 (Arm64.Obj.ldrToAddWord w1) s) ||
          (adrInRangeBV (pc + 4#64) s &&
            wElf0 == nopWord &&
            wElf1 == Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) s)
        @Bool.rec (fun _ => Bool) false (on8 ()) (unrelaxedGot || relaxedGot))
      (fastRelaxableGotPairOpt r1Opt r2Opt w0 w1))
    (fun p =>
      let rd := p.1
      let r1 := p.2
      withBV64 (pl.resolveTarget r1.target r1.addend) fun t =>
      let unrelaxed :=
        adrpInRangeBV pc t &&
        wElf0 == Arm64.Obj.adrpWord w0 pc t &&
        wElf1 == Arm64.Obj.lo12Word 0 w1 t
      let relaxed :=
        adrInRangeBV (pc + 4#64) t &&
        wElf0 == nopWord &&
        wElf1 == Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) t
      @Bool.rec (fun _ => Bool) false (on8 ()) (unrelaxed || relaxed))
    (fastRelaxableAdrpAddOpt r1Opt r2Opt w0 w1)


private theorem stepRelocPair_eq (atom : CodeAtom) (pl : LinkPlacement) (base : BitVec 64)
    (slice : List (BitVec 8)) (k' off : Nat)
    {r1Opt r2Opt : Option RelocSite} {on8 on4 : Unit → Bool}
    (hr1 : r1Opt = relocSiteAt atom.relocs off)
    (hr2 : r2Opt = relocSiteAt atom.relocs (off + 4))
    (h8 : on8 () = codeAtomRealizesWords atom pl base k' (off + 8)
      (atom.bytes.drop (off + 8)) (slice.drop (off + 8)))
    (h4 : on4 () = codeAtomRealizesWords atom pl base (k' + 1) (off + 4)
      (atom.bytes.drop (off + 4)) (slice.drop (off + 4))) :
    stepRelocPair atom.id pl (base + BitVec.ofNat 64 off) off
      (headWord4 (atom.bytes.drop off)) (headWord4 (slice.drop off))
      (headWord4 (atom.bytes.drop (off + 4))) (headWord4 (slice.drop (off + 4)))
      r1Opt r2Opt on8 on4 =
    codeAtomRealizesWords atom pl base (k' + 2) off (atom.bytes.drop off) (slice.drop off) := by
  unfold stepRelocPair codeAtomRealizesWords
  have hd4a : (atom.bytes.drop off).drop 4 = atom.bytes.drop (off + 4) := by
    rw [List.drop_drop, Nat.add_comm]
  have hd4s : (slice.drop off).drop 4 = slice.drop (off + 4) := by
    rw [List.drop_drop, Nat.add_comm]
  have hd8a' : (atom.bytes.drop off).drop 8 = atom.bytes.drop (off + 8) := by
    rw [List.drop_drop, Nat.add_comm]
  have hd8s' : (slice.drop off).drop 8 = slice.drop (off + 8) := by
    rw [List.drop_drop, Nat.add_comm]
  have hw1a : headWord4 (atom.bytes.drop (off + 4)) =
      Arm64.word32OfBytesLE (atom.bytes.drop off) 4 := by rw [← hd4a, headWord4_drop]
  have hw1s : headWord4 (slice.drop (off + 4)) =
      Arm64.word32OfBytesLE (slice.drop off) 4 := by rw [← hd4s, headWord4_drop]
  rw [fastRelaxableAdrpAddOpt_eq atom off hr1 hr2, fastRelaxableGotPairOpt_eq atom off hr1 hr2,
      fastRelaxableTlsIePairOpt_eq atom off hr1 hr2,
      hd8a', hd8s', hd4a, hd4s, hw1a, hw1s, h8, h4]
  simp only [headWord4_eq_word32_zero, hr1, withBV64_eq, fastSingleRelocRealizesWord_eq]
  cases relaxableAdrpAddAt atom off with
  | some p => cases p; exact bool_rec_false_eq_and _ _
  | none =>
    cases relaxableGotPairAt atom off with
    | some p =>
      cases p
      dsimp only
      rw [← Bool.or_assoc]
      exact bool_rec_false_eq_and _ _
    | none =>
      cases relaxableTlsIePairAt atom off with
      | some p => cases p; exact bool_rec_false_eq_and _ _
      | none =>
        cases relocSiteAt atom.relocs off with
        | none => dsimp only; rw [bv32_nat_beq_eq]; exact bool_rec_false_eq_and _ _
        | some r => exact bool_rec_false_eq_and _ _

@[expose] def fastCodeWordsLoopStep (atomId : AtomId) (relocs : List RelocSite)
    (pl : LinkPlacement) (base : BitVec 64)
    (ih : Nat → Nat → List (BitVec 8) → List (BitVec 8) → Bool)
    (wordsRem off : Nat) (cs es : List (BitVec 8)) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun m _ =>
      @Nat.rec (fun _ => Bool)
        (withBV64 (base + BitVec.ofNat 64 off) fun pc =>
         withBV32 (headWord4 cs) fun w0 =>
         withBV32 (headWord4 es) fun wElf0 =>
         @Option.rec RelocSite (fun _ => Bool)
           (Nat.beq wElf0.toFin.val w0.toFin.val)
           (fun r => fastSingleRelocRealizesWord atomId pl pc off w0 wElf0 r)
           (relocSiteAt relocs off))
        (fun k' _ =>
          withBV64 (base + BitVec.ofNat 64 off) fun pc =>
          withList (drop4B cs) fun cs4 =>
          withList (drop4B es) fun es4 =>
          withNat (off + 4) fun off4 =>
          withBV32 (headWord4 cs) fun w0 =>
          withBV32 (headWord4 es) fun wElf0 =>
          withBV32 (headWord4 cs4) fun w1 =>
          withBV32 (headWord4 es4) fun wElf1 =>
          stepRelocPair atomId pl pc off w0 wElf0 w1 wElf1
            (relocSiteAt relocs off) (relocSiteAt relocs off4)
            (fun () =>
              withList (drop4B cs4) fun cs8 =>
              withList (drop4B es4) fun es8 =>
              withNat (off + 8) fun off8 =>
              ih k' off8 cs8 es8)
            (fun () => ih (k' + 1) off4 cs4 es4))
        m)
    wordsRem

/-- Streaming fallback mirror of `codeAtomRealizesWords` compiled directly to `Nat.rec` on `fuel`. -/
@[expose] def fastCodeWordsLoop (atomId : AtomId) (relocs : List RelocSite)
    (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → Nat → List (BitVec 8) → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → List (BitVec 8) → List (BitVec 8) → Bool)
    (fun wordsRem _ _ _ => Nat.beq wordsRem 0)
    (fun _ ih => fastCodeWordsLoopStep atomId relocs pl base ih)

private theorem fastCodeWordsLoop_eq (atom : CodeAtom) (pl : LinkPlacement) (base : BitVec 64)
    (slice : List (BitVec 8)) :
    ∀ (fuel wordsRem off : Nat),
      wordsRem ≤ fuel →
      fastCodeWordsLoop atom.id atom.relocs pl base fuel wordsRem off
        (atom.bytes.drop off) (slice.drop off) =
      codeAtomRealizesWords atom pl base wordsRem off (atom.bytes.drop off) (slice.drop off)
  | 0, wordsRem, _, hle => by
    have hw : wordsRem = 0 := by omega
    subst hw; rfl
  | _ + 1, 0, _, _ => rfl
  | fuel + 1, 1, off, _ => by
    change fastCodeWordsLoopStep atom.id atom.relocs pl base
      (fastCodeWordsLoop atom.id atom.relocs pl base fuel) 1 off
      (atom.bytes.drop off) (slice.drop off) = _
    unfold fastCodeWordsLoopStep
    simp only [withBV64_eq, withBV32_eq, fastSingleRelocRealizesWord_eq,
      codeAtomRealizesWords, headWord4_eq_word32_zero, bv32_nat_beq_eq]
    cases relocSiteAt atom.relocs off <;> rfl
  | fuel + 1, k' + 2, off, hle => by
    change fastCodeWordsLoopStep atom.id atom.relocs pl base
      (fastCodeWordsLoop atom.id atom.relocs pl base fuel) (k' + 2) off
      (atom.bytes.drop off) (slice.drop off) = _
    unfold fastCodeWordsLoopStep
    dsimp only
    simp only [withBV64_eq, withBV32_eq, withList_eq, withNat_eq, drop4B_eq_drop]
    have hd4a : (atom.bytes.drop off).drop 4 = atom.bytes.drop (off + 4) := by
      rw [List.drop_drop, Nat.add_comm]
    have hd4s : (slice.drop off).drop 4 = slice.drop (off + 4) := by
      rw [List.drop_drop, Nat.add_comm]
    have hd8a : (atom.bytes.drop (off + 4)).drop 4 = atom.bytes.drop (off + 8) := by
      rw [List.drop_drop, Nat.add_assoc]
    have hd8s : (slice.drop (off + 4)).drop 4 = slice.drop (off + 8) := by
      rw [List.drop_drop, Nat.add_assoc]
    rw [hd4a, hd4s]
    refine stepRelocPair_eq atom pl base slice k' off rfl rfl ?_ ?_
    · rw [hd8a, hd8s]
      exact fastCodeWordsLoop_eq atom pl base slice fuel k' (off + 8) (by omega)
    · exact fastCodeWordsLoop_eq atom pl base slice fuel (k' + 1) (off + 4) (by omega)

@[expose] def fastCodeWordsSortedStep (atomId : AtomId) (pl : LinkPlacement) (base : BitVec 64)
    (ih : Nat → Nat → List RelocSite → List (BitVec 8) → List (BitVec 8) → Bool)
    (wordsRem off : Nat) (cur : List RelocSite) (cs es : List (BitVec 8)) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun m _ =>
      @List.rec RelocSite (fun _ => Bool)
        (fastMatchBytes es cs).isSome
        (fun r _ _ =>
          @Bool.rec (fun _ => Bool)
            (withNat (off + 4) fun off4 =>
              matchWord4AndCont cs es (fun cs4 es4 =>
                ih m off4 (dropRelocsBefore off4 cur) cs4 es4))
            (@Nat.rec (fun _ => Bool)
              (withBV64 (base + BitVec.ofNat 64 off) fun pc =>
               withBV32 (headWord4 cs) fun w0 =>
               withBV32 (headWord4 es) fun wElf0 =>
               fastSingleRelocRealizesWord atomId pl pc off w0 wElf0 r)
              (fun k' _ =>
                withBV64 (base + BitVec.ofNat 64 off) fun pc =>
                withList (drop4B cs) fun cs4 =>
                withList (drop4B es) fun es4 =>
                withNat (off + 4) fun off4 =>
                withBV32 (headWord4 cs) fun w0 =>
                withBV32 (headWord4 es) fun wElf0 =>
                withBV32 (headWord4 cs4) fun w1 =>
                withBV32 (headWord4 es4) fun wElf1 =>
                let cur4 := dropRelocsBefore off4 cur
                stepRelocPair atomId pl pc off w0 wElf0 w1 wElf1
                  (some r) (headRelocAt off4 cur4)
                  (fun () =>
                    withList (drop4B cs4) fun cs8 =>
                    withList (drop4B es4) fun es8 =>
                    withNat (off + 8) fun off8 =>
                    ih k' off8 (dropRelocsBefore off8 cur4) cs8 es8)
                  (fun () => ih (k' + 1) off4 cur4 cs4 es4))
              m)
            (Nat.beq r.offset off))
        cur)
    wordsRem

/-- Sorted-relocation `O(|atom| + |relocs|)` code-word realization loop compiled directly to
    `Nat.rec` + `List.rec` + `Bool.rec` (`0` `Nat.brecOn`, `0` `.match_1`). -/
@[expose] def fastCodeWordsSorted (atomId : AtomId) (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → Nat → List RelocSite → List (BitVec 8) → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → List RelocSite → List (BitVec 8) → List (BitVec 8) → Bool)
    (fun wordsRem _ _ _ _ => Nat.beq wordsRem 0)
    (fun _ ih => fastCodeWordsSortedStep atomId pl base ih)

private theorem fastCodeWordsSorted_eq (atom : CodeAtom) (pl : LinkPlacement) (base : BitVec 64)
    (slice : List (BitVec 8)) (hnd : relocsNonDec atom.relocs = true) :
    ∀ (fuel wordsRem off : Nat),
      wordsRem ≤ fuel →
      (atom.bytes.drop off).length = 4 * wordsRem →
      (slice.drop off).length = 4 * wordsRem →
      fastCodeWordsSorted atom.id pl base fuel wordsRem off
        (dropRelocsBefore off atom.relocs) (atom.bytes.drop off) (slice.drop off) =
      codeAtomRealizesWords atom pl base wordsRem off (atom.bytes.drop off) (slice.drop off)
  | 0, wordsRem, _, hle, _, _ => by
    have hw : wordsRem = 0 := by omega
    subst hw; rfl
  | _ + 1, 0, _, _, _, _ => rfl
  | fuel + 1, m + 1, off, hle, hca, hcs => by
    change fastCodeWordsSortedStep atom.id pl base
      (fastCodeWordsSorted atom.id pl base fuel) (m + 1) off
      (dropRelocsBefore off atom.relocs) (atom.bytes.drop off) (slice.drop off) = _
    unfold fastCodeWordsSortedStep
    dsimp only
    have hhead := headRelocAtFor_dropRelocsBeforeFor_eq (off := off) hnd
    cases hd : dropRelocsBeforeFor arm64RelocArch off atom.relocs with
    | nil =>
      have hd' : dropRelocsBefore off atom.relocs = [] := hd
      rw [hd']
      dsimp only
      rw [fastMatchBytes_isSome_eq_beq (by omega)]
      refine (codeAtomRealizesWords_no_relocs atom pl base (m + 1) off _ _ ?_ hca hcs).symm
      intro q hq
      change relocSiteAtFor arm64RelocArch atom.relocs q = none
      rw [← relocSiteAtFor_dropRelocsBeforeFor (arch := arm64RelocArch) hq atom.relocs, hd]; rfl
    | cons r rest =>
      have hd' : dropRelocsBefore off atom.relocs = r :: rest := hd
      rw [hd']
      rw [hd] at hhead
      have hd4a : (atom.bytes.drop off).drop 4 = atom.bytes.drop (off + 4) := by
        rw [List.drop_drop, Nat.add_comm]
      have hd4s : (slice.drop off).drop 4 = slice.drop (off + 4) := by
        rw [List.drop_drop, Nat.add_comm]
      have hcur4 : dropRelocsBefore (off + 4) (r :: rest) =
          dropRelocsBefore (off + 4) atom.relocs := by
        change dropRelocsBeforeFor arm64RelocArch (off + 4) (r :: rest) =
          dropRelocsBeforeFor arm64RelocArch (off + 4) atom.relocs
        rw [← hd, dropRelocsBeforeFor_idem_le (by omega)]
      dsimp only
      cases hbeq : Nat.beq r.offset off
      · change @Bool.rec (fun _ => Option RelocSite) none (some r) (Nat.beq r.offset off) =
            relocSiteAt atom.relocs off at hhead
        rw [hbeq] at hhead
        have hn0 : relocSiteAt atom.relocs off = none := hhead.symm
        dsimp only
        rw [withNat_eq, matchWord4AndCont_eq _ (by omega) (by omega), hcur4, hd4a, hd4s]
        rw [fastCodeWordsSorted_eq atom pl base slice hnd fuel m (off + 4) (by omega)
          (by rw [← hd4a, List.length_drop]; omega)
          (by rw [← hd4s, List.length_drop]; omega)]
        cases m with
        | zero => simp [codeAtomRealizesWords, hn0]
        | succ k' =>
          have hra : relaxableAdrpAddAt atom off = none := by unfold relaxableAdrpAddAt; rw [hn0]
          have hrg : relaxableGotPairAt atom off = none := by unfold relaxableGotPairAt; rw [hn0]
          have hrt : relaxableTlsIePairAt atom off = none := by unfold relaxableTlsIePairAt; rw [hn0]
          simp [codeAtomRealizesWords, hra, hrg, hrt, hn0, hd4a, hd4s]
      · change @Bool.rec (fun _ => Option RelocSite) none (some r) (Nat.beq r.offset off) =
            relocSiteAt atom.relocs off at hhead
        rw [hbeq] at hhead
        have hr0 : relocSiteAt atom.relocs off = some r := hhead.symm
        cases m with
        | zero =>
          dsimp only
          simp only [withBV64_eq, withBV32_eq, fastSingleRelocRealizesWord_eq]
          unfold codeAtomRealizesWords
          rw [hr0, headWord4_eq_word32_zero, headWord4_eq_word32_zero]
          rfl
        | succ k' =>
          dsimp only
          simp only [withBV64_eq, withBV32_eq, withList_eq, withNat_eq, drop4B_eq_drop, hd4a, hd4s, hcur4]
          have hd8a : (atom.bytes.drop (off + 4)).drop 4 = atom.bytes.drop (off + 8) := by
            rw [List.drop_drop, Nat.add_assoc]
          have hd8s : (slice.drop (off + 4)).drop 4 = slice.drop (off + 8) := by
            rw [List.drop_drop, Nat.add_assoc]
          have hcur8 : dropRelocsBefore (off + 8) (dropRelocsBefore (off + 4) atom.relocs) =
              dropRelocsBefore (off + 8) atom.relocs :=
            dropRelocsBeforeFor_idem_le (by omega) _
          refine stepRelocPair_eq atom pl base slice k' off hr0.symm
            (headRelocAtFor_dropRelocsBeforeFor_eq hnd) ?_ ?_
          · rw [hd8a, hd8s, hcur8]
            exact fastCodeWordsSorted_eq atom pl base slice hnd fuel k' (off + 8) (by omega)
              (by rw [← hd8a, ← hd4a, List.length_drop, List.length_drop]; omega)
              (by rw [← hd8s, ← hd4s, List.length_drop, List.length_drop]; omega)
          · exact fastCodeWordsSorted_eq atom pl base slice hnd fuel (k' + 1) (off + 4) (by omega)
              (by rw [← hd4a, List.length_drop]; omega)
              (by rw [← hd4s, List.length_drop]; omega)

@[expose] def fastCodeAtomRealizesSliceWithBaseAndLen (base : BitVec 64) (cLen : Nat)
    (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes slice) fun sLen =>
  withNat (cLen / 4) fun nWords =>
  let align := Nat.max atom.align 4
  cLen % 4 == 0 &&
  sLen == cLen &&
  base.toNat % align == 0 &&
  decide (base.toNat + cLen ≤ 2 ^ 48) &&
  atom.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ cLen)) &&
  (bif relocsNonDec atom.relocs then
     fastCodeWordsSorted atom.id pl base nWords nWords 0
       (dropRelocsBefore 0 atom.relocs) atom.bytes slice
   else
     fastCodeWordsLoop atom.id atom.relocs pl base nWords nWords 0 atom.bytes slice)

/-- `O(|atom| + |relocs|)` WHNF-guarded mirror of `codeAtomRealizesSlice`. -/
@[expose] def fastCodeAtomRealizesSlice (atom : CodeAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes atom.bytes) fun cLen =>
  withBV64 (pl.atomAddr atom.id) fun base =>
  fastCodeAtomRealizesSliceWithBaseAndLen base cLen atom pl slice

theorem fastCodeAtomRealizesSlice_eq (atom : CodeAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) :
    fastCodeAtomRealizesSlice atom pl slice = codeAtomRealizesSlice atom pl slice := by
  unfold fastCodeAtomRealizesSlice fastCodeAtomRealizesSliceWithBaseAndLen codeAtomRealizesSlice
  simp only [withNat_eq, withBV64_eq, fastLenBytes_eq_length]
  cases hc : (atom.bytes.length % 4 == 0)
  · simp [Bool.false_and]
  · cases hs : (slice.length == atom.bytes.length)
    · simp [Bool.false_and]
    · have hmod : atom.bytes.length % 4 = 0 := beq_iff_eq.mp hc
      have hslen : slice.length = atom.bytes.length := beq_iff_eq.mp hs
      cases hnd : relocsNonDec atom.relocs
      · simp only [Bool.cond_false]
        have h := fastCodeWordsLoop_eq atom pl (pl.atomAddr atom.id) slice
          (atom.bytes.length / 4) (atom.bytes.length / 4) 0 (Nat.le_refl _)
        simp only [List.drop_zero] at h
        rw [h]
      · simp only [Bool.cond_true]
        have h := fastCodeWordsSorted_eq atom pl (pl.atomAddr atom.id) slice hnd
          (atom.bytes.length / 4) (atom.bytes.length / 4) 0 (Nat.le_refl _)
          (by simp; omega) (by simp; omega)
        simp only [List.drop_zero] at h
        rw [h]

theorem fastCodeAtomRealizesSlice_sound {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (h : fastCodeAtomRealizesSlice atom pl slice = true) :
    codeAtomRealizesSlice atom pl slice = true := by
  rwa [← fastCodeAtomRealizesSlice_eq]


/-- Bounded-depth AArch64 mirror of `elf64HeaderOk` using `fastLenBytes`. -/
abbrev fastElf64HeaderOk (hdrBytes : List (BitVec 8)) (ePhnum : Nat) : Bool :=
  FastElfCore.fastElf64HeaderOkFor 183 hdrBytes ePhnum

export FastElfCore (fastAnyProgramHeaderStep fastAnyProgramHeader)

/-- WHNF-guarded mirror of `phdrMapsFileSlice`. -/
abbrev fastPhdrMapsFileSlice (hdrBytes : List (BitVec 8))
    (ePhnum fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) : Bool :=
  fastPhdrMapsFileSliceFor 183 hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags

theorem fastPhdrMapsFileSlice_eq (hdrBytes : List (BitVec 8))
    (ePhnum fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) :
    fastPhdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags =
      phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags :=
  fastPhdrMapsFileSliceFor_eq 183 hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags

theorem fastPhdrMapsFileSlice_sound {hdrBytes : List (BitVec 8)}
    {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len wantFlags forbidFlags : Nat}
    (h : fastPhdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true) :
    phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true :=
  fastPhdrMapsFileSliceFor_sound h

/-- `O(|atom| + |relocs|)` WHNF-guarded mirror of `checkPhdrSliceCodeAtom`. -/
@[expose] def fastCheckPhdrSliceCodeAtom (hdrBytes : List (BitVec 8)) (fileOff : Nat)
    (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withNat (Arm64.Process.listReadU16LE hdrBytes 56) fun ePhnum =>
  withNat (fastLenBytes atom.bytes) fun cLen =>
  withBV64 (pl.atomAddr atom.id) fun base =>
  let noVeneers := !atom.relocs.any (fun r =>
    (r.kind == .call26 || r.kind == .jump26) &&
    (pl.veneerAt atom.id r.offset).isSome &&
    !pl.isUndefWeakTarget r.target)
  noVeneers &&
  fastPhdrMapsFileSlice hdrBytes ePhnum fileOff base cLen 5 2 &&
  fastCodeAtomRealizesSliceWithBaseAndLen base cLen atom pl slice

theorem fastCheckPhdrSliceCodeAtom_sound {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true := by
  have hnv :
      (!atom.relocs.any (fun r =>
        (r.kind == .call26 || r.kind == .jump26) &&
        (pl.veneerAt atom.id r.offset).isSome &&
        !pl.isUndefWeakTarget r.target)) =
      (!atom.relocs.any (fun r =>
        (r.kind == .call26 || r.kind == .jump26) &&
        !pl.isUndefWeakTarget r.target &&
        (pl.veneerAt atom.id r.offset).isSome)) := by
    congr 2
    funext r
    simp only [Bool.and_assoc]
    rw [Bool.and_comm (pl.veneerAt atom.id r.offset).isSome]
  have h1 : fastCheckPhdrSliceCodeAtom hdrBytes fileOff atom pl slice =
      (let ePhnum := Arm64.Process.listReadU16LE hdrBytes 56
       let noVeneers := !atom.relocs.any (fun r =>
         (r.kind == .call26 || r.kind == .jump26) &&
         !pl.isUndefWeakTarget r.target &&
         (pl.veneerAt atom.id r.offset).isSome)
       noVeneers &&
       fastPhdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.bytes.length 5 2 &&
       fastCodeAtomRealizesSlice atom pl slice) := by
    unfold fastCheckPhdrSliceCodeAtom fastCodeAtomRealizesSlice
    simp only [withNat_eq, withBV64_eq, fastLenBytes_eq_length, hnv]
  rw [h1] at h
  unfold checkPhdrSliceCodeAtom
  simp only [fastPhdrMapsFileSlice_eq, fastCodeAtomRealizesSlice_eq] at h
  exact h


/-! ### AArch64 Specializations of Architecture-Neutral Data-Atom & `PT_LOAD` Checkers -/

abbrev fastDataBytesSortedRaw (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64) :
    List RelocSite → Nat → List (BitVec 8) → List (BitVec 8) → Bool :=
  fastDataBytesSortedRawFor arm64RelocArch atomSize pl base

abbrev DataRelocRes := DataRelocResFor RelocSite

abbrev fastDataBytesSorted (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (relocs : List RelocSite) (off : Nat) (ar sr : List (BitVec 8)) : Bool :=
  fastDataBytesSortedFor arm64RelocArch atomSize pl base relocs off ar sr

abbrev fastDataBytesLoopStep (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (ih : Nat → List RelocSite → List (BitVec 8) → List (BitVec 8) → Bool)
    (off : Nat) (cur : List RelocSite) (atomRest sliceRest : List (BitVec 8)) : Bool :=
  fastDataBytesLoopStepFor arm64RelocArch atomSize pl base ih off cur atomRest sliceRest

abbrev fastDataBytesLoop (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → List RelocSite → List (BitVec 8) → List (BitVec 8) → Bool :=
  fastDataBytesLoopFor arm64RelocArch atomSize pl base

abbrev fastDataAtomRealizesSliceWithBase (base : BitVec 64) (atom : ObjDataAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  fastDataAtomRealizesSliceWithBaseFor arm64RelocArch base atom pl slice

/-- `O(|atom| + |relocs|)` WHNF-guarded mirror of `dataAtomRealizesSlice`. -/
abbrev fastDataAtomRealizesSlice (atom : ObjDataAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) : Bool :=
  fastDataAtomRealizesSliceFor arm64RelocArch atom pl slice

theorem fastDataAtomRealizesSlice_eq (atom : ObjDataAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) :
    fastDataAtomRealizesSlice atom pl slice = dataAtomRealizesSlice atom pl slice := by
  rw [dataAtomRealizesSlice_eq_for]
  exact fastDataAtomRealizesSliceFor_eq arm64RelocArch atom pl slice

theorem fastDataAtomRealizesSlice_sound {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (h : fastDataAtomRealizesSlice atom pl slice = true) :
    dataAtomRealizesSlice atom pl slice = true := by
  rw [dataAtomRealizesSlice_eq_for]
  exact fastDataAtomRealizesSliceFor_sound h

/-- `O(|atom|)` WHNF-guarded mirror of `checkPhdrSliceRODataAtom`. -/
abbrev fastCheckPhdrSliceRODataAtom (hdrBytes : List (BitVec 8))
    (fileOff : Nat) (atom : ObjDataAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  fastCheckPhdrSliceRODataAtomFor arm64RelocArch hdrBytes fileOff atom pl slice

theorem fastCheckPhdrSliceRODataAtom_sound {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true :=
  fastCheckPhdrSliceRODataAtomFor_sound h

/-- `O(ePhnum)` WHNF-guarded mirror of `checkPhdrBssDataAtom`. -/
abbrev fastCheckPhdrBssDataAtom (hdrBytes : List (BitVec 8))
    (atom : ObjDataAtom) (pl : LinkPlacement) : Bool :=
  fastCheckPhdrBssDataAtomFor arm64RelocArch hdrBytes atom pl

theorem fastCheckPhdrBssDataAtom_sound {hdrBytes : List (BitVec 8)}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (h : fastCheckPhdrBssDataAtom hdrBytes atom pl = true) :
    checkPhdrBssDataAtom hdrBytes atom pl = true :=
  fastCheckPhdrBssDataAtomFor_sound h

/-! ### Pre-Parsed `PT_LOAD` Witness Checkers (`O(1)` Header Validation Per Module) -/

export FastElfCore (
  ParsedPtLoad parsePtLoads parsedEntryMapsFileSlice parsedEntryMapsBssRange
  parsedPtLoadEq parsedPtLoadsEq parsedPtLoadEq_eq_true parsedPtLoadsEq_eq_true
  fastPhdrMapsWithLoads
)

namespace ParsedPtLoad
export FastElfCore.ParsedPtLoad (mk pFlags pOffset pVaddr pFilesz pMemsz)
end ParsedPtLoad

/-- Validated AArch64 ELF64 header and pre-parsed `PT_LOAD` table witness for `hdrBytes`. -/
abbrev ParsedPhdrValid (hdrBytes : List (BitVec 8)) (ePhnum : Nat)
    (loads : List ParsedPtLoad) : Prop :=
  ParsedPhdrValidFor 183 hdrBytes ePhnum loads

abbrev fastCheckParsedPhdrValid (hdrBytes : List (BitVec 8)) (ePhnum : Nat)
    (loads : List ParsedPtLoad) : Bool :=
  fastCheckParsedPhdrValidFor 183 hdrBytes ePhnum loads

theorem fastParsedPhdrValid_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad}
    (h : fastCheckParsedPhdrValid hdrBytes ePhnum loads = true) :
    ParsedPhdrValid hdrBytes ePhnum loads :=
  fastParsedPhdrValidFor_sound h

theorem fastPhdrMapsWithLoads_eq {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    (fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) :
    fastPhdrMapsWithLoads loads fileOff vaddr len wantFlags forbidFlags =
      phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags :=
  fastPhdrMapsWithLoadsFor_eq hv fileOff vaddr len wantFlags forbidFlags

theorem fastPhdrMapsWithLoads_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {vaddr : BitVec 64} {len wantFlags forbidFlags : Nat}
    (h : fastPhdrMapsWithLoads loads fileOff vaddr len wantFlags forbidFlags = true) :
    phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true :=
  fastPhdrMapsWithLoadsFor_sound hv h

@[expose] def fastCheckCodeAtomWithLoads (loads : List ParsedPtLoad) (fileOff : Nat)
    (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes atom.bytes) fun cLen =>
  withBV64 (pl.atomAddr atom.id) fun base =>
  let noVeneers := !atom.relocs.any (fun r =>
    (r.kind == .call26 || r.kind == .jump26) &&
    (pl.veneerAt atom.id r.offset).isSome &&
    !pl.isUndefWeakTarget r.target)
  noVeneers &&
  loads.any (parsedEntryMapsFileSlice fileOff base cLen 5 2) &&
  fastCodeAtomRealizesSliceWithBaseAndLen base cLen atom pl slice

theorem fastCheckCodeAtomWithLoads_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckCodeAtomWithLoads loads fileOff atom pl slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true := by
  have hnv :
      (!atom.relocs.any (fun r =>
        (r.kind == .call26 || r.kind == .jump26) &&
        (pl.veneerAt atom.id r.offset).isSome &&
        !pl.isUndefWeakTarget r.target)) =
      (!atom.relocs.any (fun r =>
        (r.kind == .call26 || r.kind == .jump26) &&
        !pl.isUndefWeakTarget r.target &&
        (pl.veneerAt atom.id r.offset).isSome)) := by
    congr 2
    funext r
    simp only [Bool.and_assoc]
    rw [Bool.and_comm (pl.veneerAt atom.id r.offset).isSome]
  have h1 : fastCheckCodeAtomWithLoads loads fileOff atom pl slice =
      (let noVeneers := !atom.relocs.any (fun r =>
         (r.kind == .call26 || r.kind == .jump26) &&
         !pl.isUndefWeakTarget r.target &&
         (pl.veneerAt atom.id r.offset).isSome)
       noVeneers &&
       fastPhdrMapsWithLoads loads fileOff (pl.atomAddr atom.id) atom.bytes.length 5 2 &&
       fastCodeAtomRealizesSlice atom pl slice) := by
    unfold fastCheckCodeAtomWithLoads fastPhdrMapsWithLoads fastCodeAtomRealizesSlice
    simp only [withNat_eq, withBV64_eq, fastLenBytes_eq_length, hnv]
  rw [h1] at h
  unfold checkPhdrSliceCodeAtom
  dsimp only
  rw [hv.phnum_eq]
  simp only [fastPhdrMapsWithLoads_eq hv, fastCodeAtomRealizesSlice_eq] at h
  exact h


abbrev fastCheckRODataAtomWithLoads (loads : List ParsedPtLoad)
    (fileOff : Nat) (atom : ObjDataAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  fastCheckRODataAtomWithLoadsFor arm64RelocArch loads fileOff atom pl slice

theorem fastCheckRODataAtomWithLoads_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckRODataAtomWithLoads loads fileOff atom pl slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true :=
  fastCheckRODataAtomWithLoadsFor_sound hv h

abbrev fastCheckBssAtomWithLoads (loads : List ParsedPtLoad)
    (atom : ObjDataAtom) (pl : LinkPlacement) : Bool :=
  fastCheckBssAtomWithLoadsFor arm64RelocArch loads atom pl

theorem fastCheckBssAtomWithLoads_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (h : fastCheckBssAtomWithLoads loads atom pl = true) :
    checkPhdrBssDataAtom hdrBytes atom pl = true :=
  fastCheckBssAtomWithLoadsFor_sound hv h

end AtomSep.ObjLink

end
