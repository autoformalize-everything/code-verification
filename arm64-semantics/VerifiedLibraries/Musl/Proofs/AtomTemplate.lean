/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate

/-!
# Generalized Relocated `CodeAtom` & `ObjDataAtom` Template Matcher (`VerifiedLibraries.Musl.Proofs.AtomTemplate`)

Generalizes `NoRelocTemplate` to multi-atom and symbol/atom-relocated musl library bundles (such as
`strchr`/`__strchrnul` and the `snprintf`/`vsnprintf`/`vfprintf`/`printf_core` family):
- `remapTargetRef` / `remapReloc` / `remapAtomPlacement`: rewrites canonical `AtomId`s in a
  `LinkPlacement` via an arbitrary `idMap : AtomId → AtomId` while preserving all symbol addresses
  and weak-binding flags.
- `matchesCodeAtomTemplate` / `matchesRODataAtomTemplate`: decidable (`by decide`) byte,
  relocation-shape, and alignment matchers between a canonical library atom and any caller atom.
- `codeAtomLoaded_of_matchesCodeAtomTemplate` / `roDataAtomLoaded_of_matchesRODataAtomTemplate`:
  entailment transport from caller `CodeAtomLoaded` / `RODataAtomLoaded` to canonical templates
  under `remapAtomPlacement idMap pl`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

public section

/-- Rewrite any `.atom` target reference through `idMap`, leaving `.sym` references unchanged. -/
@[expose] def remapTargetRef (idMap : AtomId → AtomId) : TargetRef → TargetRef
  | .atom id secOff => .atom (idMap id) secOff
  | .sym name weak => .sym name weak

/-- Rewrite a `RelocSite`'s target through `idMap`. -/
@[expose] def remapReloc (idMap : AtomId → AtomId) (r : RelocSite) : RelocSite :=
  { r with target := remapTargetRef idMap r.target }

/-- Remap canonical `AtomId` addresses, veneers, and GOT slots onto caller `AtomId`s via `idMap`,
    preserving all symbol addresses and undefined-weak flags. -/
@[expose] def remapAtomPlacement (idMap : AtomId → AtomId) (pl : LinkPlacement) : LinkPlacement where
  atomAddr cid := pl.atomAddr (idMap cid)
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot t := pl.gotSlot (remapTargetRef idMap t)
  veneerAt cid off := pl.veneerAt (idMap cid) off

/-- Decidable injectivity check for `remapTargetRef idMap` across all pairs of relocation targets in
    `relocs` (sufficient to preserve adjacent-pair relocation equality in `relaxable*PairAt`). -/
@[expose] def remapRelocTargetsInjective (idMap : AtomId → AtomId) (relocs : List RelocSite) :
    Bool :=
  relocs.all fun r1 =>
    relocs.all fun r2 =>
      (remapTargetRef idMap r1.target == remapTargetRef idMap r2.target) ==
        (r1.target == r2.target)

/-- Decidable check that `atom` matches canonical `CodeAtom` template `canon` under `idMap`:
    identical bytes, remapped relocations, injective target remapping on `canon.relocs`,
    `idMap canon.id = atom.id`, and caller alignment divisible by canonical alignment. -/
@[expose] def matchesCodeAtomTemplate (idMap : AtomId → AtomId) (canon atom : CodeAtom) : Bool :=
  (idMap canon.id == atom.id) &&
  (atom.bytes == canon.bytes) &&
  (atom.relocs == canon.relocs.map (remapReloc idMap)) &&
  remapRelocTargetsInjective idMap canon.relocs &&
  (Nat.max atom.align 4 % Nat.max canon.align 4 == 0)

/-- Decidable check that `atom` matches a zero-relocation canonical `ObjDataAtom` template `canon`
    under `idMap`. -/
@[expose] def matchesRODataAtomTemplate (idMap : AtomId → AtomId) (canon atom : ObjDataAtom) :
    Bool :=
  (idMap canon.id == atom.id) &&
  (atom.size == canon.size) &&
  (atom.bytes == canon.bytes) &&
  atom.relocs.isEmpty &&
  canon.relocs.isEmpty &&
  (Nat.max atom.align 1 % Nat.max canon.align 1 == 0)

end

private theorem relocSiteAt_map (idMap : AtomId → AtomId) (relocs : List RelocSite) (off : Nat) :
    relocSiteAt (relocs.map (remapReloc idMap)) off =
      (relocSiteAt relocs off).map (remapReloc idMap) := by
  induction relocs with
  | nil => rfl
  | cons r rs ih =>
    unfold relocSiteAt at ih ⊢
    simp only [List.map_cons, List.find?_cons]
    have hoff : (remapReloc idMap r).offset = r.offset := rfl
    rw [hoff]
    cases h : (r.offset == off)
    · simpa using ih
    · rfl

private theorem relocSiteAt_mem {relocs : List RelocSite} {off : Nat} {r : RelocSite}
    (h : relocSiteAt relocs off = some r) : r ∈ relocs :=
  List.mem_of_find?_eq_some h

private theorem remapTargetRef_beq_of_inj {idMap : AtomId → AtomId} {relocs : List RelocSite}
    (hinj : remapRelocTargetsInjective idMap relocs = true)
    {r1 r2 : RelocSite} (h1 : r1 ∈ relocs) (h2 : r2 ∈ relocs) :
    (remapTargetRef idMap r1.target == remapTargetRef idMap r2.target) =
      (r1.target == r2.target) := by
  unfold remapRelocTargetsInjective at hinj
  have h1' := List.all_eq_true.mp hinj r1 h1
  have h2' := List.all_eq_true.mp h1' r2 h2
  exact beq_iff_eq.mp h2'

private theorem remapAtomPlacement_targetBase (idMap : AtomId → AtomId) (pl : LinkPlacement)
    (t : TargetRef) :
    (remapAtomPlacement idMap pl).targetBase t = pl.targetBase (remapTargetRef idMap t) := by
  cases t <;> rfl

private theorem remapAtomPlacement_resolveTarget (idMap : AtomId → AtomId) (pl : LinkPlacement)
    (t : TargetRef) (a : Int) :
    (remapAtomPlacement idMap pl).resolveTarget t a =
      pl.resolveTarget (remapTargetRef idMap t) a := by
  unfold LinkPlacement.resolveTarget
  rw [remapAtomPlacement_targetBase]

private theorem remapAtomPlacement_isUndefWeakTarget (idMap : AtomId → AtomId) (pl : LinkPlacement)
    (t : TargetRef) :
    (remapAtomPlacement idMap pl).isUndefWeakTarget t =
      pl.isUndefWeakTarget (remapTargetRef idMap t) := by
  cases t <;> rfl

private theorem singleRelocRealizesWord_remap (idMap : AtomId → AtomId) (pl : LinkPlacement)
    (cid : AtomId) (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite) :
    singleRelocRealizesWord cid (remapAtomPlacement idMap pl) pc off w0 wElf r =
      singleRelocRealizesWord (idMap cid) pl pc off w0 wElf (remapReloc idMap r) := by
  unfold singleRelocRealizesWord remapReloc
  simp only [remapAtomPlacement_resolveTarget, remapAtomPlacement_isUndefWeakTarget]
  cases r.kind <;> rfl

private theorem relaxableAdrpAddAt_remap {idMap : AtomId → AtomId} {canon atom : CodeAtom}
    (hBytes : atom.bytes = canon.bytes)
    (hRelocs : atom.relocs = canon.relocs.map (remapReloc idMap))
    (hinj : remapRelocTargetsInjective idMap canon.relocs = true)
    (off : Nat) :
    relaxableAdrpAddAt atom off =
      (relaxableAdrpAddAt canon off).map (fun p => (p.1, remapReloc idMap p.2)) := by
  unfold relaxableAdrpAddAt
  rw [hBytes, hRelocs, relocSiteAt_map, relocSiteAt_map]
  cases h1 : relocSiteAt canon.relocs off with
  | none => rfl
  | some r1 =>
    simp only [Option.map_some, remapReloc]
    by_cases hk1 : (r1.kind != .adrpHi21) = true
    · simp [hk1]
    · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
      cases h2 : relocSiteAt canon.relocs (off + 4) with
      | none => rfl
      | some r2 =>
        simp only [Option.map_some, remapReloc]
        rw [remapTargetRef_beq_of_inj hinj (relocSiteAt_mem h1) (relocSiteAt_mem h2)]
        by_cases hc :
            (r2.kind == .addLo12 && r1.target == r2.target && r1.addend == r2.addend &&
              isAdrpWord (Arm64.word32OfBytesLE canon.bytes off) &&
              isAdrpWord (0x90000000#32 ||| Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) &&
              isAddImm64Word (Arm64.word32OfBytesLE canon.bytes (off + 4)) &&
              (Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) ==
                (Arm64.word32OfBytesLE canon.bytes (off + 4) &&& 0x1f#32) &&
              (Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) ==
                (Arm64.word32OfBytesLE canon.bytes (off + 4) >>> 5 &&& 0x1f#32) &&
              (Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) != 0x1f#32) = true
        · simp [hc]
        · simp [hc]

private theorem relaxableGotPairAt_remap {idMap : AtomId → AtomId} {canon atom : CodeAtom}
    (hBytes : atom.bytes = canon.bytes)
    (hRelocs : atom.relocs = canon.relocs.map (remapReloc idMap))
    (hinj : remapRelocTargetsInjective idMap canon.relocs = true)
    (off : Nat) :
    relaxableGotPairAt atom off =
      (relaxableGotPairAt canon off).map (fun p => (p.1, remapReloc idMap p.2)) := by
  unfold relaxableGotPairAt
  rw [hBytes, hRelocs, relocSiteAt_map, relocSiteAt_map]
  cases h1 : relocSiteAt canon.relocs off with
  | none => rfl
  | some r1 =>
    simp only [Option.map_some, remapReloc]
    by_cases hk1 : (r1.kind != .adrGotPage || r1.addend != 0) = true
    · simp [hk1]
    · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
      cases h2 : relocSiteAt canon.relocs (off + 4) with
      | none => rfl
      | some r2 =>
        simp only [Option.map_some, remapReloc]
        rw [remapTargetRef_beq_of_inj hinj (relocSiteAt_mem h1) (relocSiteAt_mem h2)]
        by_cases hc :
            (r2.kind == .ld64GotLo12Nc && r1.target == r2.target && r2.addend == 0 &&
              isAdrpWord (Arm64.word32OfBytesLE canon.bytes off) &&
              Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE canon.bytes (off + 4)) &&
              (Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) ==
                (Arm64.word32OfBytesLE canon.bytes (off + 4) &&& 0x1f#32) &&
              (Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) ==
                (Arm64.word32OfBytesLE canon.bytes (off + 4) >>> 5 &&& 0x1f#32) &&
              (Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) != 0x1f#32) = true
        · simp [hc]
        · simp [hc]

private theorem relaxableTlsIePairAt_remap {idMap : AtomId → AtomId} {canon atom : CodeAtom}
    (hBytes : atom.bytes = canon.bytes)
    (hRelocs : atom.relocs = canon.relocs.map (remapReloc idMap))
    (hinj : remapRelocTargetsInjective idMap canon.relocs = true)
    (off : Nat) :
    relaxableTlsIePairAt atom off =
      (relaxableTlsIePairAt canon off).map (fun p => (p.1, remapReloc idMap p.2)) := by
  unfold relaxableTlsIePairAt
  rw [hBytes, hRelocs, relocSiteAt_map, relocSiteAt_map]
  cases h1 : relocSiteAt canon.relocs off with
  | none => rfl
  | some r1 =>
    simp only [Option.map_some, remapReloc]
    by_cases hk1 : (r1.kind != .tlsieAdrGottprelPage21 || r1.addend != 0) = true
    · simp [hk1]
    · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
      cases h2 : relocSiteAt canon.relocs (off + 4) with
      | none => rfl
      | some r2 =>
        simp only [Option.map_some, remapReloc]
        rw [remapTargetRef_beq_of_inj hinj (relocSiteAt_mem h1) (relocSiteAt_mem h2)]
        by_cases hc :
            (r2.kind == .tlsieLd64GottprelLo12Nc && r1.target == r2.target && r2.addend == 0 &&
              isAdrpWord (Arm64.word32OfBytesLE canon.bytes off) &&
              Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE canon.bytes (off + 4)) &&
              (Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) ==
                (Arm64.word32OfBytesLE canon.bytes (off + 4) &&& 0x1f#32) &&
              (Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) ==
                (Arm64.word32OfBytesLE canon.bytes (off + 4) >>> 5 &&& 0x1f#32) &&
              (Arm64.word32OfBytesLE canon.bytes off &&& 0x1f#32) != 0x1f#32) = true
        · simp [hc]
        · simp [hc]

private theorem remapAtomPlacement_gotSlot (idMap : AtomId → AtomId) (pl : LinkPlacement)
    (t : TargetRef) :
    (remapAtomPlacement idMap pl).gotSlot t = pl.gotSlot (remapTargetRef idMap t) := rfl

private theorem codeAtomRealizesWords_remap {idMap : AtomId → AtomId} {canon atom : CodeAtom}
    {pl : LinkPlacement} (base : BitVec 64)
    (hId : idMap canon.id = atom.id)
    (hBytes : atom.bytes = canon.bytes)
    (hRelocs : atom.relocs = canon.relocs.map (remapReloc idMap))
    (hinj : remapRelocTargetsInjective idMap canon.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords canon (remapAtomPlacement idMap pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => intro _ _ _; rfl
    | 1 =>
      intro off atomRest sliceRest
      unfold codeAtomRealizesWords
      rw [hRelocs, relocSiteAt_map]
      cases relocSiteAt canon.relocs off with
      | none => rfl
      | some r =>
        simp only [Option.map_some]
        rw [singleRelocRealizesWord_remap, hId]
    | k' + 2 =>
      intro off atomRest sliceRest
      unfold codeAtomRealizesWords
      rw [relaxableAdrpAddAt_remap hBytes hRelocs hinj off]
      cases relaxableAdrpAddAt canon off with
      | some p =>
        simp only [Option.map_some, remapReloc, remapAtomPlacement_resolveTarget]
        rw [ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]
      | none =>
        simp only [Option.map_none]
        rw [relaxableGotPairAt_remap hBytes hRelocs hinj off]
        cases relaxableGotPairAt canon off with
        | some p =>
          simp only [Option.map_some, remapReloc, remapAtomPlacement_targetBase, remapAtomPlacement_gotSlot]
          rw [ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]
        | none =>
          simp only [Option.map_none]
          rw [relaxableTlsIePairAt_remap hBytes hRelocs hinj off]
          cases relaxableTlsIePairAt canon off with
          | some p =>
            simp only [Option.map_some, remapReloc, remapAtomPlacement_targetBase, remapAtomPlacement_gotSlot]
            rw [ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]
          | none =>
            simp only [Option.map_none]
            have hTail :
                codeAtomRealizesWords canon (remapAtomPlacement idMap pl) base (k' + 1)
                  (off + 4) (atomRest.drop 4) (sliceRest.drop 4) =
                codeAtomRealizesWords atom pl base (k' + 1)
                  (off + 4) (atomRest.drop 4) (sliceRest.drop 4) :=
              ih (k' + 1) (by omega) (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
            rw [hTail, hRelocs, relocSiteAt_map]
            cases relocSiteAt canon.relocs off with
            | none => rfl
            | some r =>
              simp only [Option.map_some]
              rw [singleRelocRealizesWord_remap, hId]

private theorem dataAtomRealizesBytes_noReloc_eq (a b : ObjDataAtom) (pl1 pl2 : LinkPlacement)
    (base : BitVec 64) (hsize : a.size = b.size) (hrel1 : a.relocs = []) (hrel2 : b.relocs = []) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes a pl1 base fuel off atomRest sliceRest =
        dataAtomRealizesBytes b pl2 base fuel off atomRest sliceRest := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; unfold dataAtomRealizesBytes; simp [hsize]
  | succ fuel ih =>
    intro off atomRest sliceRest
    unfold dataAtomRealizesBytes
    rw [hsize]
    split
    · rfl
    · unfold relocSiteAt
      rw [hrel1, hrel2]
      dsimp only [List.find?]
      rw [ih (off + 1)]

public section

/-- Transport `CodeAtomLoaded atom pl` onto a relocated canonical template `canon` under
    `remapAtomPlacement idMap pl` when `matchesCodeAtomTemplate idMap canon atom = true`. -/
theorem codeAtomLoaded_of_matchesCodeAtomTemplate
    {idMap : AtomId → AtomId} {canon atom : CodeAtom} {pl : LinkPlacement}
    (hMatch : matchesCodeAtomTemplate idMap canon atom = true := by decide) :
    CodeAtomLoaded atom pl ⊢ CodeAtomLoaded canon (remapAtomPlacement idMap pl) := by
  unfold matchesCodeAtomTemplate at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨hId, hBytes⟩, hRelocs⟩, hInj⟩, hAlign⟩ := hMatch
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hReal => ?_
  have hAddr : (remapAtomPlacement idMap pl).atomAddr canon.id = pl.atomAddr atom.id := by
    simp [remapAtomPlacement, hId]
  rw [hAddr]
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ Entails.rfl
  unfold codeAtomRealizesSlice at hReal ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hReal ⊢
  obtain ⟨⟨⟨⟨⟨hLen4, hSliceLen⟩, hBaseMod⟩, hBound⟩, hRelBounds⟩, hWords⟩ := hReal
  rw [hAddr]
  refine ⟨⟨⟨⟨⟨by rw [← hBytes]; exact hLen4, by rw [← hBytes]; exact hSliceLen⟩, ?_⟩,
    by rw [← hBytes]; exact hBound⟩, ?_⟩, ?_⟩
  · have hDiv : Nat.max canon.align 4 ∣ Nat.max atom.align 4 := Nat.dvd_of_mod_eq_zero hAlign
    have hBaseDiv : Nat.max atom.align 4 ∣ (pl.atomAddr atom.id).toNat :=
      Nat.dvd_of_mod_eq_zero hBaseMod
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hDiv hBaseDiv)
  · rw [hRelocs, List.all_map, hBytes] at hRelBounds
    exact hRelBounds
  · rw [← hBytes, codeAtomRealizesWords_remap (pl.atomAddr atom.id) hId hBytes hRelocs hInj]
    exact hWords

/-- Transport `RODataAtomLoaded atom pl` onto a zero-relocation canonical template `canon` under
    `remapAtomPlacement idMap pl` when `matchesRODataAtomTemplate idMap canon atom = true`. -/
theorem roDataAtomLoaded_of_matchesRODataAtomTemplate
    {idMap : AtomId → AtomId} {canon atom : ObjDataAtom} {pl : LinkPlacement}
    (hMatch : matchesRODataAtomTemplate idMap canon atom = true := by decide) :
    RODataAtomLoaded atom pl ⊢ RODataAtomLoaded canon (remapAtomPlacement idMap pl) := by
  unfold matchesRODataAtomTemplate at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨⟨⟨⟨hId, hSize⟩, hBytes⟩, hRelAtom⟩, hRelCanon⟩, hAlign⟩ := hMatch
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hReal => ?_
  have hAddr : (remapAtomPlacement idMap pl).atomAddr canon.id = pl.atomAddr atom.id := by
    simp [remapAtomPlacement, hId]
  rw [hAddr]
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ Entails.rfl
  unfold dataAtomRealizesSlice at hReal ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hReal ⊢
  obtain ⟨⟨⟨hSliceLen, hBaseMod⟩, hBound⟩, hDataBytes⟩ := hReal
  rw [hAddr]
  refine ⟨⟨⟨by rw [← hSize]; exact hSliceLen, ?_⟩, by rw [← hSize]; exact hBound⟩, ?_⟩
  · have hDiv : Nat.max canon.align 1 ∣ Nat.max atom.align 1 := Nat.dvd_of_mod_eq_zero hAlign
    have hBaseDiv : Nat.max atom.align 1 ∣ (pl.atomAddr atom.id).toNat :=
      Nat.dvd_of_mod_eq_zero hBaseMod
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hDiv hBaseDiv)
  · rw [← hSize, ← hBytes,
      dataAtomRealizesBytes_noReloc_eq canon atom (remapAtomPlacement idMap pl) pl
        (pl.atomAddr atom.id) hSize.symm hRelCanon hRelAtom]
    exact hDataBytes

end

end VerifiedLibraries.Musl
