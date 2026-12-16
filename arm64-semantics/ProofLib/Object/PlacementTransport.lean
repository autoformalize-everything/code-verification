/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit
public import ProofLib.Object.PlacementTransportCore
import ProofLib.IPM.Arm64

/-!
# AArch64 Cross-ELF Placement Pullback & Atom-Ownership Transport (`ProofLib.Object.PlacementTransport`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.Object`, AArch64 instantiation of
  `ProofLib.Object.PlacementTransportCore`).
- **Purpose & Key Exports**:
  1. Re-exports ISA-neutral lookup helpers, target remappers, and placement pullbacks from
     `ProofLib.Object.PlacementTransportCore`, specialized to AArch64 `RelocSite` (`remapReloc`,
     `remapReloc0`).
  2. AArch64 pair-relaxation and compatibility checkers (`isRelaxPairHead`, `nonGotRelocs`,
     `retaggableRelocs`, `relocPairTargetsAgree`, `relocCallAddendFolds`, `relocMatchesTarget`,
     `relocsMatchTarget`) plus `RelocCompat`.
  3. Separation-logic transport and retagging theorems for `CodeAtomLoaded`, `CodeAtomRangeLoaded`,
     `RODataAtomLoaded`, `RWDataAtomInit`, `BssDataAtomInit`, `GotSlotFrozen`, and `VeneerLoaded`.
-/

set_option autoImplicit false

public section

namespace AtomSep.ObjLink

open Arm64 Arm64.Obj Arm64.Process AtomSep

/-! ## 1. AArch64 Relocation Remapper Specializations -/

/-- Map a canonical AArch64 `RelocSite` under `(idMap, symMap, addrShift)` with signed shift `delta`. -/
abbrev remapReloc (idMap : AtomId → AtomId) (symMap : String → String := id)
    (addrShift : AtomId → BitVec 64 := fun _ => 0#64) (delta : Int := 0)
    (r : RelocSite) : RelocSite :=
  remapRelocFor arm64RelocArch idMap symMap addrShift delta r

/-- Zero-shift AArch64 `RelocSite` remapper reducing definitionally (`rfl`) on closed relocations. -/
abbrev remapReloc0 (idMap : AtomId → AtomId) (symMap : String → String := id)
    (r : RelocSite) : RelocSite :=
  remapReloc0For arm64RelocArch idMap symMap r

@[simp] theorem remapReloc_offset (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (r : RelocSite) :
    (remapReloc idMap symMap addrShift delta r).offset = ((r.offset : Int) + delta).toNat := rfl

@[simp] theorem remapReloc_kind (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (r : RelocSite) :
    (remapReloc idMap symMap addrShift delta r).kind = r.kind := rfl

@[simp] theorem remapReloc_target (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (r : RelocSite) :
    (remapReloc idMap symMap addrShift delta r).target = remapTarget idMap symMap r.target := rfl

@[simp] theorem remapReloc_addend (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (r : RelocSite) :
    (remapReloc idMap symMap addrShift delta r).addend =
      r.addend + targetAddrShift addrShift r.target := rfl

@[simp] theorem remapReloc0_offset (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    (remapReloc0 idMap symMap r).offset = r.offset := rfl

@[simp] theorem remapReloc0_kind (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    (remapReloc0 idMap symMap r).kind = r.kind := rfl

@[simp] theorem remapReloc0_target (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    (remapReloc0 idMap symMap r).target = remapTarget idMap symMap r.target := rfl

@[simp] theorem remapReloc0_addend (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    (remapReloc0 idMap symMap r).addend = r.addend := rfl

theorem remapReloc_zero_eq (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    remapReloc idMap symMap (fun _ => 0#64) 0 r = remapReloc0 idMap symMap r :=
  remapRelocFor_zero_eq arm64RelocArch idMap symMap r

@[simp] theorem pullPlacement_resolveTarget_remapReloc (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) (addrShift : AtomId → BitVec 64)
    (delta : Int) (r : RelocSite) :
    (pullPlacement pl idMap symMap addrShift).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc idMap symMap addrShift delta r).target
        (remapReloc idMap symMap addrShift delta r).addend :=
  pullPlacement_resolveTarget_remapRelocFor arm64RelocArch pl idMap symMap addrShift delta r

/-! ## 2. AArch64 Pair-Relaxation Checkers & Relational `RelocCompat` -/

/-- Whether `kind` can initiate a linker-relaxable two-instruction pair. -/
@[expose] def isRelaxPairHead : RelocKind → Bool
  | .adrpHi21 | .adrGotPage | .tlsieAdrGottprelPage21 => true
  | _ => false

/-- Check that `r` shares its target and addend with an optional adjacent `+4` site. -/
abbrev optRelocSameTargetAddend (r : RelocSite) : Option RelocSite → Bool :=
  optRelocSameTargetAddendFor arm64RelocArch r

/-- Check that every relocation in `rels` is non-GOT / non-TLS-IE and every `.adrpHi21` shares
    its target and addend with any adjacent `+4` relocation. -/
@[expose] def nonGotRelocs (rels : List RelocSite) : Bool :=
  rels.all (fun r => !r.kind.isGotOrTlsIe) &&
  rels.all (fun r => if r.kind == .adrpHi21 then optRelocSameTargetAddend r (relocSiteAt rels (r.offset + 4)) else true)

/-- Check that every relocation in `rels` is either non-GOT / non-TLS-IE or a `.sym`-targeted
    GOT / TLS-IE relocation, and every relaxable pair head agrees on target and addend with any
    adjacent `+4` relocation. -/
abbrev retaggableRelocs (rels : List RelocSite) : Bool :=
  retaggableRelocsFor arm64RelocArch rels

/-- Helper comparing adjacent `+4` relocation pairs between two lists. -/
@[expose] def optPairTargetsAgree (r₁ r₂ : RelocSite) : Option RelocSite → Option RelocSite → Bool
  | some n₁, some n₂ => ((r₁.target == n₁.target) == (r₂.target == n₂.target)) && ((r₁.addend == n₁.addend) == (r₂.addend == n₂.addend))
  | none, none => true
  | _, _ => false

/-- Computable check that relaxable two-instruction pairs and GOT/TLS-IE zero-addend guards behave
    identically on aligned relocation lists `rels₁` and `rels₂`. -/
@[expose] def relocPairTargetsAgree (rels₁ rels₂ : List RelocSite) : Bool :=
  (rels₁.zip rels₂).all fun (r₁, r₂) =>
    (!r₁.kind.isGotOrTlsIe || ((r₁.addend == 0) == (r₂.addend == 0))) &&
    if isRelaxPairHead r₁.kind then
      optPairTargetsAgree r₁ r₂ (relocSiteAt rels₁ (r₁.offset + 4)) (relocSiteAt rels₂ (r₂.offset + 4))
    else true

theorem optPairTargetsAgree_eq_for (r₁ r₂ : RelocSite) (o₁ o₂ : Option RelocSite) :
    optPairTargetsAgree r₁ r₂ o₁ o₂ = optPairTargetsAgreeFor arm64RelocArch r₁ r₂ o₁ o₂ := by
  cases o₁ <;> cases o₂ <;> rfl

theorem relocPairTargetsAgree_eq_for (rels₁ rels₂ : List RelocSite) :
    relocPairTargetsAgree rels₁ rels₂ = relocPairTargetsAgreeFor arm64RelocArch rels₁ rels₂ := by
  unfold relocPairTargetsAgree relocPairTargetsAgreeFor
  congr 1
  funext ⟨r₁, r₂⟩
  simp only [optPairTargetsAgree_eq_for, relocSiteAt_eq_for]
  rfl

/-- Check whether two `.call26`/`.jump26` relocations on `.atom` targets fold non-negative
    addends into `secOff` with the same effective byte offset. -/
abbrev relocCallAddendFolds (k : RelocKind) (t₁ : TargetRef) (a₁ : Int)
    (t₂ : TargetRef) (a₂ : Int) : Bool :=
  relocCallAddendFoldsFor arm64RelocArch k t₁ a₁ t₂ a₂

/-- Computable check that `r₁` and `r₂` match under `(idMap, symMap)` (with offset-shifting
    `idMap : AtomId → AtomId × Nat`), allowing non-negative `.call26`/`.jump26` addends on
    `.atom` targets to fold into `secOff`. -/
abbrev relocMatchesTarget (idMap : AtomId → AtomId × Nat)
    (symMap : String → String := id) (r₁ r₂ : RelocSite) : Bool :=
  relocMatchesTargetFor arm64RelocArch idMap symMap r₁ r₂

/-- Pointwise computable check that `rels₁` and `rels₂` match under `relocMatchesTarget`. -/
abbrev relocsMatchTarget (idMap : AtomId → AtomId × Nat)
    (symMap : String → String := id) : List RelocSite → List RelocSite → Bool :=
  relocsMatchTargetFor arm64RelocArch idMap symMap

/-- General relational compatibility of two AArch64 relocation sites `(r₁, r₂)` under placements
    `(pl₁, pl₂)` and owning atom IDs `(atomId₁, atomId₂)`. -/
@[expose] def RelocCompat (pl₁ pl₂ : LinkPlacement) (atomId₁ atomId₂ : AtomId)
    (r₁ r₂ : RelocSite) : Prop :=
  r₁.offset = r₂.offset ∧ r₁.kind = r₂.kind ∧
  pl₁.resolveTarget r₁.target r₁.addend = pl₂.resolveTarget r₂.target r₂.addend ∧
  (r₁.kind = .call26 ∨ r₁.kind = .jump26 →
    pl₁.isUndefWeakTarget r₁.target = pl₂.isUndefWeakTarget r₂.target ∧
    pl₁.veneerAt atomId₁ r₁.offset = pl₂.veneerAt atomId₂ r₂.offset) ∧
  (r₁.kind.isGotOrTlsIe = true → pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target)

private theorem arm64_isCallOrJump_iff (k : RelocKind) :
    arm64RelocArch.isCallOrJump k = true ↔ (k = .call26 ∨ k = .jump26) := by
  cases k <;> simp

private theorem arm64_call_not_got (k : RelocKind)
    (h : arm64RelocArch.isCallOrJump k = true) : arm64RelocArch.isGotOrTlsIe k = false := by
  cases k <;> simp [RelocKind.isGotOrTlsIe] at h ⊢

private theorem relocCompat_to_for {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId}
    {r₁ r₂ : RelocSite} (h : RelocCompat pl₁ pl₂ id₁ id₂ r₁ r₂) :
    RelocCompatFor arm64RelocArch pl₁ pl₂ id₁ id₂ r₁ r₂ :=
  ⟨h.1, h.2.1, h.2.2.1, fun hc => h.2.2.2.1 ((arm64_isCallOrJump_iff r₁.kind).mp hc), h.2.2.2.2⟩

private theorem relocCompat_of_for {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId}
    {r₁ r₂ : RelocSite} (h : RelocCompatFor arm64RelocArch pl₁ pl₂ id₁ id₂ r₁ r₂) :
    RelocCompat pl₁ pl₂ id₁ id₂ r₁ r₂ :=
  ⟨h.1, h.2.1, h.2.2.1, fun hc => h.2.2.2.1 ((arm64_isCallOrJump_iff r₁.kind).mpr hc), h.2.2.2.2⟩

theorem retaggableRelocs_of_nonGot {rels : List RelocSite} (h : nonGotRelocs rels = true) :
    retaggableRelocs rels = true := by
  unfold nonGotRelocs at h; unfold retaggableRelocs retaggableRelocsFor
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨fun r hr => by simp [h.1 r hr], fun r hr => ?_⟩
  have hng := h.1 r hr
  cases hk : r.kind <;> simp [hk, RelocKind.isGotOrTlsIe] at hng
  all_goals
    have h2 := h.2 r hr
    simp only [hk, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h2 ⊢
    try exact h2

theorem relocPairTargetsAgree_refl (rels : List RelocSite) :
    relocPairTargetsAgree rels rels = true := by
  rw [relocPairTargetsAgree_eq_for]
  exact relocPairTargetsAgreeFor_refl arm64RelocArch rels

theorem relocPairTargetsAgree_of_retaggable (idMap : AtomId → AtomId)
    (symMap : String → String := id) (addrShift : AtomId → BitVec 64 := fun _ => 0#64)
    (delta : Int := 0) {rels : List RelocSite}
    (hret : retaggableRelocs rels = true) (hge : ∀ r ∈ rels, 0 ≤ (r.offset : Int) + delta) :
    relocPairTargetsAgree (rels.map (remapReloc idMap symMap addrShift delta)) rels = true := by
  rw [relocPairTargetsAgree_eq_for]
  exact relocPairTargetsAgreeFor_of_retaggable arm64RelocArch idMap symMap addrShift delta hret hge

/-! ## 3. AArch64 Shifted Word-Loop Transport Engine -/

private theorem singleRelocRealizesWord_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {r₁ r₂ : RelocSite} {pc : BitVec 64}
    {off₁ off₂ : Nat} {w0 wElf : BitVec 32}
    (hrc : RelocCompatShiftFor arm64RelocArch pl₁ pl₂ id₁ id₂ delta r₁ r₂)
    (ho₁ : r₁.offset = off₁) (ho₂ : r₂.offset = off₂) :
    singleRelocRealizesWord id₁ pl₁ pc off₁ w0 wElf r₁ =
      singleRelocRealizesWord id₂ pl₂ pc off₂ w0 wElf r₂ := by
  rcases r₁ with ⟨o₁, k₁, t₁, a₁⟩
  rcases r₂ with ⟨o₂, k₂, t₂, a₂⟩
  rcases hrc with ⟨_, _, hkind, hres, hcall, hgot⟩
  change k₁ = k₂ at hkind; subst hkind
  change o₁ = off₁ at ho₁; change o₂ = off₂ at ho₂
  unfold singleRelocRealizesWord
  dsimp only
  rw [hres]
  cases k₁ with
  | call26 =>
    obtain ⟨hwk, hven⟩ := hcall rfl
    rw [ho₁, ho₂] at hven; simp only [hwk, hven]
  | jump26 =>
    obtain ⟨hwk, hven⟩ := hcall rfl
    rw [ho₁, ho₂] at hven; simp only [hwk, hven]
  | adrGotPage | ld64GotLo12Nc | tlsieAdrGottprelPage21 | tlsieLd64GottprelLo12Nc =>
    simp only [hgot rfl]
  | _ => rfl

private theorem relaxableAdrpAddWords_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {rels₁ rels₂ : List RelocSite}
    (hfor : ListForall₂ (RelocCompatShiftFor arm64RelocArch pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    (hpairs : relocPairTargetsAgree rels₁ rels₂ = true)
    {off : Nat} (hoff : 0 ≤ (off : Int) + delta) (w0 w1 : BitVec 32) :
    (relaxableAdrpAddWords rels₁ ((off : Int) + delta).toNat w0 w1 = none ∧
      relaxableAdrpAddWords rels₂ off w0 w1 = none) ∨
    (∃ rd r₁ r₂, relaxableAdrpAddWords rels₁ ((off : Int) + delta).toNat w0 w1 = some (rd, r₁) ∧
      relaxableAdrpAddWords rels₂ off w0 w1 = some (rd, r₂) ∧
      RelocCompatShiftFor arm64RelocArch pl₁ pl₂ id₁ id₂ delta r₁ r₂) := by
  unfold relaxableAdrpAddWords
  rcases relocSiteAtFor_of_compatShift hfor hoff with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, hmem⟩
  · left; simp [relocSiteAt, h1, h2]
  · simp only [relocSiteAt, h1, h2]
    have hk : r₁.kind = r₂.kind := hrc.2.2.1; rw [hk]
    by_cases hki : (r₂.kind != .adrpHi21) = true
    · left; simp [hki]
    · simp only [Bool.not_eq_true] at hki; rw [hki]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h4 : ((off : Int) + delta).toNat + 4 = (((off + 4 : Nat) : Int) + delta).toNat := by omega
      rw [h4]
      rcases relocSiteAtFor_of_compatShift hfor (off := off + 4) (by omega) with
        ⟨n1, n2⟩ | ⟨s₁, s₂, n1, n2, hsrc, _⟩
      · left; simp only [n1, n2, and_self]
      · simp only [n1, n2]
        have hpa := List.all_eq_true.mp hpairs (r₁, r₂) hmem
        have hr2k : r₂.kind = .adrpHi21 := by simpa [bne] using hki
        have hsk : s₁.kind = s₂.kind := hsrc.2.2.1
        have ho1 : r₁.offset = ((off : Int) + delta).toNat := (relocSiteAtFor_some h1).2
        have ho2 : r₂.offset = off := (relocSiteAtFor_some h2).2
        simp only [Bool.and_eq_true, hk, hr2k, isRelaxPairHead, ↓reduceIte, ho1, ho2, h4,
          relocSiteAt_eq_for, n1, n2, optPairTargetsAgree, beq_iff_eq] at hpa
        rw [hsk, hpa.2.1, hpa.2.2]
        split
        · right; exact ⟨_, r₁, r₂, rfl, rfl, hrc⟩
        · left; exact ⟨rfl, rfl⟩

private theorem relaxableGotPairWords_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {rels₁ rels₂ : List RelocSite}
    (hfor : ListForall₂ (RelocCompatShiftFor arm64RelocArch pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    (hpairs : relocPairTargetsAgree rels₁ rels₂ = true)
    {off : Nat} (hoff : 0 ≤ (off : Int) + delta) (w0 w1 : BitVec 32) :
    (relaxableGotPairWords rels₁ ((off : Int) + delta).toNat w0 w1 = none ∧
      relaxableGotPairWords rels₂ off w0 w1 = none) ∨
    (∃ rd r₁ r₂, relaxableGotPairWords rels₁ ((off : Int) + delta).toNat w0 w1 = some (rd, r₁) ∧
      relaxableGotPairWords rels₂ off w0 w1 = some (rd, r₂) ∧
      RelocCompatShiftFor arm64RelocArch pl₁ pl₂ id₁ id₂ delta r₁ r₂ ∧
      r₁.kind = .adrGotPage ∧ r₁.addend = 0 ∧ r₂.addend = 0) := by
  unfold relaxableGotPairWords
  rcases relocSiteAtFor_of_compatShift hfor hoff with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, hmem⟩
  · left; simp [relocSiteAt, h1, h2]
  · simp only [relocSiteAt, h1, h2]
    have hk : r₁.kind = r₂.kind := hrc.2.2.1; rw [hk]
    by_cases hkind : r₂.kind = .adrGotPage
    · have hpa := List.all_eq_true.mp hpairs (r₁, r₂) hmem
      simp only [Bool.and_eq_true, hk, hkind, RelocKind.isGotOrTlsIe, isRelaxPairHead, Bool.not_true,
        Bool.false_or, ↓reduceIte, beq_iff_eq] at hpa
      have hadd1 : (r₁.addend != 0) = (r₂.addend != 0) := by simp only [bne, hpa.1]
      rw [hadd1]
      by_cases hki : (r₂.kind != .adrGotPage || r₂.addend != 0) = true
      · left; simp [hki]
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hki
        have hr2a0 : r₂.addend = 0 := hki.2
        have hr1a0 : r₁.addend = 0 := by simpa [hr2a0] using hpa.1
        simp only [hkind, hr2a0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        have h4 : ((off : Int) + delta).toNat + 4 = (((off + 4 : Nat) : Int) + delta).toNat := by omega
        rw [h4]
        rcases relocSiteAtFor_of_compatShift hfor (off := off + 4) (by omega) with
          ⟨n1, n2⟩ | ⟨s₁, s₂, n1, n2, hsrc, hsmem⟩
        · left; simp only [n1, n2, and_self]
        · simp only [n1, n2]
          have hsk : s₁.kind = s₂.kind := hsrc.2.2.1
          have ho1 : r₁.offset = ((off : Int) + delta).toNat := (relocSiteAtFor_some h1).2
          have ho2 : r₂.offset = off := (relocSiteAtFor_some h2).2
          have hpa2 := hpa.2
          simp only [ho1, ho2, h4, relocSiteAt_eq_for, n1, n2, optPairTargetsAgree, Bool.and_eq_true, beq_iff_eq] at hpa2
          by_cases hsk2 : s₂.kind = .ld64GotLo12Nc
          · have hspa := List.all_eq_true.mp hpairs (s₁, s₂) hsmem
            simp only [Bool.and_eq_true, hsk, hsk2, RelocKind.isGotOrTlsIe,
              Bool.not_true, Bool.false_or, beq_iff_eq] at hspa
            rw [hsk, hpa2.1, hspa.1]
            split
            · right; exact ⟨_, r₁, r₂, rfl, rfl, hrc, hk.trans hkind, hr1a0, hr2a0⟩
            · left; exact ⟨rfl, rfl⟩
          · rw [hsk, beq_false_of_ne hsk2]; left; simp
    · left; simp [bne_iff_ne.mpr hkind]

private theorem relaxableTlsIePairWords_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {rels₁ rels₂ : List RelocSite}
    (hfor : ListForall₂ (RelocCompatShiftFor arm64RelocArch pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    (hpairs : relocPairTargetsAgree rels₁ rels₂ = true)
    {off : Nat} (hoff : 0 ≤ (off : Int) + delta) (w0 w1 : BitVec 32) :
    (relaxableTlsIePairWords rels₁ ((off : Int) + delta).toNat w0 w1 = none ∧
      relaxableTlsIePairWords rels₂ off w0 w1 = none) ∨
    (∃ rd r₁ r₂, relaxableTlsIePairWords rels₁ ((off : Int) + delta).toNat w0 w1 = some (rd, r₁) ∧
      relaxableTlsIePairWords rels₂ off w0 w1 = some (rd, r₂) ∧
      RelocCompatShiftFor arm64RelocArch pl₁ pl₂ id₁ id₂ delta r₁ r₂ ∧
      r₁.kind = .tlsieAdrGottprelPage21 ∧ r₁.addend = 0 ∧ r₂.addend = 0) := by
  unfold relaxableTlsIePairWords
  rcases relocSiteAtFor_of_compatShift hfor hoff with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, hmem⟩
  · left; simp [relocSiteAt, h1, h2]
  · simp only [relocSiteAt, h1, h2]
    have hk : r₁.kind = r₂.kind := hrc.2.2.1; rw [hk]
    by_cases hkind : r₂.kind = .tlsieAdrGottprelPage21
    · have hpa := List.all_eq_true.mp hpairs (r₁, r₂) hmem
      simp only [Bool.and_eq_true, hk, hkind, RelocKind.isGotOrTlsIe, isRelaxPairHead, Bool.not_true,
        Bool.false_or, ↓reduceIte, beq_iff_eq] at hpa
      have hadd1 : (r₁.addend != 0) = (r₂.addend != 0) := by simp only [bne, hpa.1]
      rw [hadd1]
      by_cases hki : (r₂.kind != .tlsieAdrGottprelPage21 || r₂.addend != 0) = true
      · left; simp [hki]
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hki
        have hr2a0 : r₂.addend = 0 := hki.2
        have hr1a0 : r₁.addend = 0 := by simpa [hr2a0] using hpa.1
        simp only [hkind, hr2a0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        have h4 : ((off : Int) + delta).toNat + 4 = (((off + 4 : Nat) : Int) + delta).toNat := by omega
        rw [h4]
        rcases relocSiteAtFor_of_compatShift hfor (off := off + 4) (by omega) with
          ⟨n1, n2⟩ | ⟨s₁, s₂, n1, n2, hsrc, hsmem⟩
        · left; simp only [n1, n2, and_self]
        · simp only [n1, n2]
          have hsk : s₁.kind = s₂.kind := hsrc.2.2.1
          have ho1 : r₁.offset = ((off : Int) + delta).toNat := (relocSiteAtFor_some h1).2
          have ho2 : r₂.offset = off := (relocSiteAtFor_some h2).2
          have hpa2 := hpa.2
          simp only [ho1, ho2, h4, relocSiteAt_eq_for, n1, n2, optPairTargetsAgree, Bool.and_eq_true, beq_iff_eq] at hpa2
          by_cases hsk2 : s₂.kind = .tlsieLd64GottprelLo12Nc
          · have hspa := List.all_eq_true.mp hpairs (s₁, s₂) hsmem
            simp only [Bool.and_eq_true, hsk, hsk2, RelocKind.isGotOrTlsIe,
              Bool.not_true, Bool.false_or, beq_iff_eq] at hspa
            rw [hsk, hpa2.1, hspa.1]
            split
            · right; exact ⟨_, r₁, r₂, rfl, rfl, hrc, hk.trans hkind, hr1a0, hr2a0⟩
            · left; exact ⟨rfl, rfl⟩
          · rw [hsk, beq_false_of_ne hsk2]; left; simp
    · left; simp [bne_iff_ne.mpr hkind]

private theorem codeRangeRealizesWords_eq_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {rels₁ rels₂ : List RelocSite} {base₁ base₂ : BitVec 64}
    (hfor : ListForall₂ (RelocCompatShiftFor arm64RelocArch pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    (hpairs : relocPairTargetsAgree rels₁ rels₂ = true)
    (hpc : ∀ o : Nat, 0 ≤ (o : Int) + delta →
      base₁ + BitVec.ofNat 64 ((o : Int) + delta).toNat = base₂ + BitVec.ofNat 64 o) :
    ∀ (k off : Nat) (atomRest sliceRest : List (BitVec 8)),
      0 ≤ (off : Int) + delta →
      codeRangeRealizesWords id₁ rels₁ pl₁ base₁ k ((off : Int) + delta).toNat atomRest sliceRest =
      codeRangeRealizesWords id₂ rels₂ pl₂ base₂ k off atomRest sliceRest := by
  intro k
  refine Nat.strongRecOn (motive := fun n =>
    ∀ (off : Nat) (atomRest sliceRest : List (BitVec 8)), 0 ≤ (off : Int) + delta →
      codeRangeRealizesWords id₁ rels₁ pl₁ base₁ n ((off : Int) + delta).toNat atomRest sliceRest =
      codeRangeRealizesWords id₂ rels₂ pl₂ base₂ n off atomRest sliceRest) k ?_
  intro n ih off atomRest sliceRest hoff
  match n with
  | 0 => rfl
  | 1 =>
    simp only [codeRangeRealizesWords, hpc off hoff]
    rcases relocSiteAtFor_of_compatShift hfor hoff with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, _⟩
    · simp [relocSiteAt, h1, h2]
    · simp only [relocSiteAt, h1, h2]
      exact singleRelocRealizesWord_of_compatShift hrc (relocSiteAtFor_some h1).2 (relocSiteAtFor_some h2).2
  | k' + 2 =>
    simp only [codeRangeRealizesWords, hpc off hoff]
    have h8 : ((off : Int) + delta).toNat + 8 = (((off + 8 : Nat) : Int) + delta).toNat := by omega
    rcases relaxableAdrpAddWords_of_compatShift hfor hpairs hoff
        (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2, hrc⟩
    · simp only [h1, h2]
      rcases relaxableGotPairWords_of_compatShift hfor hpairs hoff
          (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) with
        ⟨g1, g2⟩ | ⟨_, r₁, r₂, g1, g2, hrc, hk1, ha1, ha2⟩
      · simp only [g1, g2]
        rcases relaxableTlsIePairWords_of_compatShift hfor hpairs hoff
            (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) with
          ⟨t1, t2⟩ | ⟨_, r₁, r₂, t1, t2, hrc, hk1, ha1, ha2⟩
        · simp only [t1, t2]
          have h4 : ((off : Int) + delta).toNat + 4 = (((off + 4 : Nat) : Int) + delta).toNat := by omega
          rw [h4]
          have hih := ih (k' + 1) (by omega) (off + 4) (atomRest.drop 4) (sliceRest.drop 4) (by omega)
          rcases relocSiteAtFor_of_compatShift hfor hoff with ⟨s1, s2⟩ | ⟨r₁, r₂, s1, s2, hrc, _⟩
          · simp only [relocSiteAt, s1, s2, hih]
          · simp only [relocSiteAt, s1, s2]
            rw [singleRelocRealizesWord_of_compatShift hrc (relocSiteAtFor_some s1).2 (relocSiteAtFor_some s2).2, hih]
        · have htb : pl₁.targetBase r₁.target = pl₂.targetBase r₂.target := by
            have hres : pl₁.resolveTarget r₁.target r₁.addend = pl₂.resolveTarget r₂.target r₂.addend := hrc.2.2.2.1
            rw [ha1, ha2, LinkPlacement.resolveTarget_zero, LinkPlacement.resolveTarget_zero] at hres; exact hres
          have hgt : pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target :=
            hrc.2.2.2.2.2 (by dsimp only [arm64RelocArch]; rw [hk1]; rfl)
          simp only [t1, t2, htb, hgt, h8, ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8) (by omega)]
      · have htb : pl₁.targetBase r₁.target = pl₂.targetBase r₂.target := by
          have hres : pl₁.resolveTarget r₁.target r₁.addend = pl₂.resolveTarget r₂.target r₂.addend := hrc.2.2.2.1
          rw [ha1, ha2, LinkPlacement.resolveTarget_zero, LinkPlacement.resolveTarget_zero] at hres; exact hres
        have hgt : pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target :=
          hrc.2.2.2.2.2 (by dsimp only [arm64RelocArch]; rw [hk1]; rfl)
        simp only [g1, g2, htb, hgt, h8, ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8) (by omega)]
    · simp only [h1, h2, hrc.2.2.2.1, h8, ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8) (by omega)]

private theorem codeRangeRealizesWords_eq_codeAtomRealizesWords (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (k off : Nat) (atomRest sliceRest : List (BitVec 8)),
      atomRest = atom.bytes.drop off → off + 4 * k ≤ atom.bytes.length →
      codeRangeRealizesWords atom.id atom.relocs pl base k off atomRest sliceRest =
        codeAtomRealizesWords atom pl base k off atomRest sliceRest := by
  intro k
  refine Nat.strongRecOn (motive := fun n =>
    ∀ (off : Nat) (atomRest sliceRest : List (BitVec 8)),
      atomRest = atom.bytes.drop off → off + 4 * n ≤ atom.bytes.length →
      codeRangeRealizesWords atom.id atom.relocs pl base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest) k ?_
  intro n ih off atomRest sliceRest hrest hlen
  match n with
  | 0 => rfl
  | 1 => rfl
  | k' + 2 =>
    simp only [codeRangeRealizesWords, codeAtomRealizesWords]
    have hw0 : word32OfBytesLE atomRest 0 = word32OfBytesLE atom.bytes off := by rw [hrest]; simp [word32OfBytesLE]
    have hw1 : word32OfBytesLE atomRest 4 = word32OfBytesLE atom.bytes (off + 4) := by
      rw [hrest]; simp [word32OfBytesLE, List.getD_eq_getElem?_getD, Nat.add_assoc]
    have hadrp : relaxableAdrpAddWords atom.relocs off (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) =
        relaxableAdrpAddAt atom off := by rw [hw0, hw1]; rfl
    have hgot : relaxableGotPairWords atom.relocs off (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) =
        relaxableGotPairAt atom off := by rw [hw0, hw1]; rfl
    have htls : relaxableTlsIePairWords atom.relocs off (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) =
        relaxableTlsIePairAt atom off := by rw [hw0, hw1]; rfl
    have h8 := ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8) (by rw [hrest, List.drop_drop, Nat.add_comm]) (by omega)
    have h4 := ih (k' + 1) (by omega) (off + 4) (atomRest.drop 4) (sliceRest.drop 4) (by rw [hrest, List.drop_drop, Nat.add_comm]) (by omega)
    rw [hadrp]; cases relaxableAdrpAddAt atom off with
    | some _ => dsimp only; rw [h8]
    | none =>
      rw [hgot]; cases relaxableGotPairAt atom off with
      | some _ => dsimp only; rw [h8]
      | none =>
        rw [htls]; cases relaxableTlsIePairAt atom off with
        | some _ => dsimp only; rw [h8]
        | none => dsimp only; rw [h4]

/-! ## 4. Core `CodeAtomLoaded` & `CodeAtomRangeLoaded` Transport Theorems -/

/-- General equality of `CodeAtomLoaded` across arbitrary compatible placements `(pl₁, pl₂)`. -/
theorem CodeAtomLoaded.eq_of_transport {real canon : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : real.align = canon.align) (hbytes : real.bytes = canon.bytes)
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true) :
    CodeAtomLoaded real pl₁ = CodeAtomLoaded canon pl₂ := by
  have hrels' := hrels.imp fun _ _ h => relocCompat_to_for h
  refine CodeAtomLoadedG.eq_of_realizes (Prop_ := SepProp) (arch := arm64RelocArch) haddr fun slice => ?_
  unfold codeAtomRealizesSlice; dsimp only
  have hrel_all : ∀ n, (real.relocs.all fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) =
      (canon.relocs.all fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) :=
    relocs_all_offset_of_compatFor (arch := arm64RelocArch) hrels' 4
  rw [haddr, halign, hrel_all]
  by_cases hm : (canon.bytes.length % 4 == 0) = true
  · have hle_c : 0 + 4 * (canon.bytes.length / 4) ≤ canon.bytes.length := by simp only [beq_iff_eq] at hm; omega
    have hw_r := codeRangeRealizesWords_eq_codeAtomRealizesWords real pl₁ (pl₂.atomAddr canon.id)
      (real.bytes.length / 4) 0 real.bytes slice (by simp) (by rw [hbytes]; exact hle_c)
    have hw_c := codeRangeRealizesWords_eq_codeAtomRealizesWords canon pl₂ (pl₂.atomAddr canon.id)
      (canon.bytes.length / 4) 0 canon.bytes slice (by simp) hle_c
    have hw_eq := codeRangeRealizesWords_eq_of_compatShift
      (hrels'.imp fun _ _ h => relocCompatShiftFor_zero_of_compat h) hpairs
      (base₁ := pl₂.atomAddr canon.id) (base₂ := pl₂.atomAddr canon.id)
      (fun _ _ => by simp) (canon.bytes.length / 4) 0 canon.bytes slice (by omega)
    simp only [Int.natCast_zero, Int.add_zero, Int.toNat_zero] at hw_eq
    rw [← hw_r, ← hw_c, hbytes, hw_eq]
  · simp [hbytes, hm]

/-- General entailment transport of `CodeAtomLoaded` across arbitrary compatible placements
    `(pl₁, pl₂)`, allowing `real` to have stricter alignment (`canon.align.max 4 ∣ real.align.max 4`). -/
theorem CodeAtomLoaded.transport {real canon : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : Nat.max real.align 4 % Nat.max canon.align 4 = 0)
    (hbytes : real.bytes = canon.bytes) (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true) :
    CodeAtomLoaded real pl₁ ⊢ CodeAtomLoaded canon pl₂ := by
  have hrels' := hrels.imp fun _ _ h => relocCompat_to_for h
  refine CodeAtomLoadedG.transport_of_realizes (Prop_ := SepProp) (arch := arm64RelocArch) haddr fun slice hreal => ?_
  unfold codeAtomRealizesSlice at hreal ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
  obtain ⟨⟨⟨⟨⟨hm, hslen⟩, hal_r⟩, hbnd_r⟩, hrel_r⟩, hwords_r⟩ := hreal
  have hle_c : 0 + 4 * (canon.bytes.length / 4) ≤ canon.bytes.length := by rw [← hbytes]; omega
  have hw_r := codeRangeRealizesWords_eq_codeAtomRealizesWords real pl₁ (pl₁.atomAddr real.id)
    (real.bytes.length / 4) 0 real.bytes slice (by simp) (by omega)
  have hw_c := codeRangeRealizesWords_eq_codeAtomRealizesWords canon pl₂ (pl₂.atomAddr canon.id)
    (canon.bytes.length / 4) 0 canon.bytes slice (by simp) hle_c
  have hw_eq := codeRangeRealizesWords_eq_of_compatShift
    (hrels'.imp fun _ _ h => relocCompatShiftFor_zero_of_compat h) hpairs
    (base₁ := pl₁.atomAddr real.id) (base₂ := pl₂.atomAddr canon.id)
    (fun _ _ => by simp [haddr]) (canon.bytes.length / 4) 0 canon.bytes slice (by omega)
  simp only [Int.natCast_zero, Int.add_zero, Int.toNat_zero] at hw_eq
  have hal_c : (pl₂.atomAddr canon.id).toNat % Nat.max canon.align 4 = 0 := by
    rw [← haddr]
    exact Nat.dvd_iff_mod_eq_zero.mp
      (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign) (Nat.dvd_iff_mod_eq_zero.mpr hal_r))
  have hrel_all : ∀ n, (real.relocs.all fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) =
      (canon.relocs.all fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) :=
    relocs_all_offset_of_compatFor (arch := arm64RelocArch) hrels' 4
  refine ⟨⟨⟨⟨⟨by rw [← hbytes]; exact hm, by rw [← hbytes]; exact hslen⟩, hal_c⟩,
    by rw [← haddr, ← hbytes]; exact hbnd_r⟩,
    by rw [← hrel_all, ← hbytes]; exact hrel_r⟩,
    by rw [← hw_c, ← hw_eq, ← hbytes, hw_r, hwords_r]⟩

/-- `CodeAtomLoaded` depends only on `id`, `align`, `bytes`, and `relocs` (`debugName` is ignored). -/
theorem CodeAtomLoaded.eq_of_fields {a b : CodeAtom} (pl : LinkPlacement)
    (hid : a.id = b.id := by rfl) (halign : a.align = b.align := by decide)
    (hbytes : a.bytes = b.bytes := by decide) (hrels : a.relocs = b.relocs := by decide) :
    CodeAtomLoaded a pl = CodeAtomLoaded b pl :=
  CodeAtomLoaded.eq_of_transport halign hbytes (by rw [hid])
    (by rw [hrels]; exact ListForall₂.of_refl fun _ _ => ⟨rfl, rfl, rfl, fun _ => ⟨rfl, by rw [hid]⟩, fun _ => rfl⟩)
    (by rw [hrels]; exact relocPairTargetsAgree_refl b.relocs)

/-- Retag `CodeAtomLoaded real pl` to `CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`
    as an equality when `real` and `canon` have identical alignment. -/
theorem CodeAtomLoaded.retag_eq {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign : real.align = canon.align := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl = CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift) :=
  CodeAtomLoaded.eq_of_transport halign hbytes (by simp [pullPlacement, hid, hshift0])
    ((forall₂_relocCompatFor_remap0 arm64RelocArch pl idMap symMap addrShift hid hshift0 hrels).imp
      fun _ _ h => relocCompat_of_for h)
    hpairs

/-- Retag `CodeAtomLoaded real pl` into `CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem CodeAtomLoaded.retag {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign : Nat.max real.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl ⊢ CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift) :=
  CodeAtomLoaded.transport halign hbytes (by simp [pullPlacement, hid, hshift0])
    ((forall₂_relocCompatFor_remap0 arm64RelocArch pl idMap symMap addrShift hid hshift0 hrels).imp
      fun _ _ h => relocCompat_of_for h)
    hpairs

/-- Zero-shift equality retag onto `pullPlacement0 pl idMap symMap`. -/
theorem CodeAtomLoaded.retag0_eq {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide) (halign : real.align = canon.align := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap) := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl = CodeAtomLoaded canon (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact CodeAtomLoaded.retag_eq hid rfl halign hbytes
    (by rw [hrels]; exact List.map_congr_left fun r _ => (remapReloc_zero_eq idMap symMap r).symm) hpairs

/-- Zero-shift entailment retag onto `pullPlacement0 pl idMap symMap`. -/
theorem CodeAtomLoaded.retag0 {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide)
    (halign : Nat.max real.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap) := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl ⊢ CodeAtomLoaded canon (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact CodeAtomLoaded.retag hid rfl halign hbytes
    (by rw [hrels]; exact List.map_congr_left fun r _ => (remapReloc_zero_eq idMap symMap r).symm) hpairs

/-- Transport `CodeAtomLoaded atom pl` unchanged across `pullPlacement pl idMap symMap addrShift`
    when `atom.id` and all relocation targets are fixed with zero shift. -/
theorem CodeAtomLoaded.pull_unchanged {atom : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : idMap atom.id = atom.id) (hshift0 : addrShift atom.id = 0#64)
    (hrels : ∀ r ∈ atom.relocs,
      (∀ id secOff, r.target = .atom id secOff → idMap id = id ∧ addrShift id = 0#64) ∧
      (∀ name weak, r.target = .sym name weak → symMap name = name)) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (pullPlacement pl idMap symMap addrShift) :=
  CodeAtomLoaded.eq_of_transport rfl rfl (by simp [pullPlacement, hid, hshift0])
    ((forall₂_relocCompatFor_unchanged arm64RelocArch pl idMap symMap addrShift hid hshift0 hrels).imp
      fun _ _ h => relocCompat_of_for h)
    (relocPairTargetsAgree_refl atom.relocs)

/-- Zero-shift specialization of `CodeAtomLoaded.pull_unchanged` onto `pullPlacement0`. -/
theorem CodeAtomLoaded.pull0_unchanged {atom : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : idMap atom.id = atom.id)
    (hrels : ∀ r ∈ atom.relocs,
      (∀ id secOff, r.target = .atom id secOff → idMap id = id) ∧
      (∀ name weak, r.target = .sym name weak → symMap name = name)) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact CodeAtomLoaded.pull_unchanged hid rfl fun r hr =>
    ⟨fun id secOff ht => ⟨(hrels r hr).1 id secOff ht, rfl⟩, (hrels r hr).2⟩

/-- Convert `[0, endOff)` range ownership (`endOff = atom.bytes.length`) into full `CodeAtomLoaded`. -/
theorem CodeAtomRangeLoaded.zero_to_full {atom : CodeAtom} {pl : LinkPlacement} {endOff : Nat}
    (hend : endOff = atom.bytes.length := by decide)
    (hlen4 : atom.bytes.length % 4 = 0 := by decide)
    (hrels_in : atom.relocs.all
      (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ atom.bytes.length)) = true := by decide) :
    CodeAtomRangeLoaded atom pl 0 endOff ⊢ CodeAtomLoaded atom pl := by
  subst hend
  unfold CodeAtomRangeLoaded CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (by simpa using Entails.rfl)
  unfold codeAtomRangeRealizesSlice at hreal; unfold codeAtomRealizesSlice
  simp only [Nat.zero_mod, beq_self_eq_true, Nat.zero_le, decide_true, Nat.sub_zero,
    Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hslen⟩, hal⟩, hbnd⟩, _⟩, hwords⟩ := hreal
  have hrb : atom.rangeBytes 0 atom.bytes.length = atom.bytes := by
    unfold CodeAtom.rangeBytes codeRangeBytesFor; simp [Nat.sub_zero]
  rw [hrb, codeRangeRealizesWords_eq_codeAtomRealizesWords atom pl (pl.atomAddr atom.id)
      (atom.bytes.length / 4) 0 atom.bytes slice (by simp) (by omega)] at hwords
  exact ⟨⟨⟨⟨⟨hlen4, hslen⟩, hal⟩, hbnd⟩, hrels_in⟩, hwords⟩

/-- Transport a shifted sub-range `CodeAtomRangeLoaded realSub pl realStart realEnd` into
    `CodeAtomRangeLoaded canonSub (pullPlacement pl idMap symMap addrShift) startOff endOff`
    for any signed shift `delta : Int` (positive, zero, or negative). -/
theorem CodeAtomRangeLoaded.retag_shift {realSub canonSub : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    {realStart realEnd startOff endOff : Nat} {delta : Int}
    (hstart : (realStart : Int) = (startOff : Int) + delta)
    (hend : (realEnd : Int) = (endOff : Int) + delta)
    (hid : realSub.id = idMap canonSub.id := by decide)
    (hshift : (addrShift canonSub.id).toInt = delta := by decide)
    (halign_dvd : Nat.max realSub.align 4 % Nat.max canonSub.align 4 = 0 := by decide)
    (hdelta_align : delta % (Nat.max canonSub.align 4 : Int) = 0 := by decide)
    (hdelta4 : delta % 4 = 0 := by decide)
    (hbytes : realSub.rangeBytes realStart realEnd = canonSub.rangeBytes startOff endOff := by decide)
    (hrels : realSub.relocs = canonSub.relocs.map (remapReloc idMap symMap addrShift delta) := by decide)
    (hrels_ge : canonSub.relocs.all (fun r => decide (0 ≤ (r.offset : Int) + delta)) = true := by decide)
    (hpairs : relocPairTargetsAgree realSub.relocs canonSub.relocs = true := by decide)
    (hbase_ge : 0 ≤ ((pl.atomAddr realSub.id).toNat : Int) + delta := by omega) :
    CodeAtomRangeLoaded realSub pl realStart realEnd ⊢
      CodeAtomRangeLoaded canonSub (pullPlacement pl idMap symMap addrShift) startOff endOff := by
  unfold CodeAtomRangeLoaded
  have hstart_ge : 0 ≤ (startOff : Int) + delta := by omega
  have hrealStart_eq : realStart = ((startOff : Int) + delta).toNat := by omega
  have hrels_ge' : ∀ r ∈ canonSub.relocs, 0 ≤ (r.offset : Int) + delta :=
    fun r hr => by simpa using List.all_eq_true.mp hrels_ge r hr
  have hpc : ∀ o : Nat, 0 ≤ (o : Int) + delta →
      pl.atomAddr realSub.id + BitVec.ofNat 64 ((o : Int) + delta).toNat =
        (pullPlacement pl idMap symMap addrShift).atomAddr canonSub.id + BitVec.ofNat 64 o := by
    intro o ho; simp only [pullPlacement, hid]
    have hbv : BitVec.ofNat 64 ((o : Int) + delta).toNat = addrShift canonSub.id + BitVec.ofNat 64 o := by
      have h1 : BitVec.ofNat 64 ((o : Int) + delta).toNat = BitVec.ofInt 64 ((o : Int) + delta) := by
        rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg ho]
      rw [h1, BitVec.ofInt_add, ← hshift, BitVec.ofInt_toInt]
      exact BitVec.add_comm (BitVec.ofNat 64 o) (addrShift canonSub.id)
    rw [hbv, BitVec.add_assoc]
  have hstart_addr : (pullPlacement pl idMap symMap addrShift).atomAddr canonSub.id + BitVec.ofNat 64 startOff =
      pl.atomAddr realSub.id + BitVec.ofNat 64 realStart := by rw [hrealStart_eq]; exact (hpc startOff hstart_ge).symm
  refine sepExists_elim fun subSlice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ subSlice)
  refine pure_sepConj_intro_left ?_ (by rw [hstart_addr]; exact Entails.rfl)
  unfold codeAtomRangeRealizesSlice at hreal ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs4, he4⟩, hle_r⟩, hrlen_r⟩, hslen⟩, hal_r⟩, hbnd_r⟩, hrels_r⟩, hwords_r⟩ := hreal
  have hdiff : realEnd - realStart = endOff - startOff := by omega
  have hbase_toNat : ((pullPlacement pl idMap symMap addrShift).atomAddr canonSub.id).toNat =
      (((pl.atomAddr realSub.id).toNat : Int) + delta).toNat := by
    simp only [pullPlacement, ← hid]
    have hsum : pl.atomAddr realSub.id + addrShift canonSub.id =
        BitVec.ofNat 64 (((pl.atomAddr realSub.id).toNat : Int) + delta).toNat := by
      have h1 : BitVec.ofNat 64 (((pl.atomAddr realSub.id).toNat : Int) + delta).toNat =
          BitVec.ofInt 64 (((pl.atomAddr realSub.id).toNat : Int) + delta) := by
        rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hbase_ge]
      rw [h1, BitVec.ofInt_add, ← hshift, BitVec.ofInt_toInt]
      change pl.atomAddr realSub.id + addrShift canonSub.id =
        BitVec.ofNat 64 (pl.atomAddr realSub.id).toNat + addrShift canonSub.id
      simp [BitVec.ofNat_toNat]
    rw [hsum, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hfor := forall₂_remapRelocFor arm64RelocArch pl idMap symMap addrShift hid hshift hrels_ge'
  rw [← hrels] at hfor
  have hwords_c := codeRangeRealizesWords_eq_of_compatShift hfor hpairs hpc
    ((endOff - startOff) / 4) startOff (canonSub.rangeBytes startOff endOff) subSlice hstart_ge
  rw [hbytes, hdiff, hrealStart_eq] at hwords_r
  have hal_c : ((pullPlacement pl idMap symMap addrShift).atomAddr canonSub.id).toNat %
      Nat.max canonSub.align 4 = 0 := by
    rw [hbase_toNat]
    have hb_mod : (pl.atomAddr realSub.id).toNat % Nat.max canonSub.align 4 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign_dvd) (Nat.dvd_iff_mod_eq_zero.mpr hal_r))
    have hmod_int : (((pl.atomAddr realSub.id).toNat : Int) + delta) % (Nat.max canonSub.align 4 : Int) = 0 := by
      rw [Int.add_emod, ← Int.natCast_emod, hb_mod, hdelta_align]; simp
    have hto : ((((pl.atomAddr realSub.id).toNat : Int) + delta).toNat : Int) =
        ((pl.atomAddr realSub.id).toNat : Int) + delta := Int.toNat_of_nonneg hbase_ge
    have hcast : (((((pl.atomAddr realSub.id).toNat : Int) + delta).toNat % Nat.max canonSub.align 4 : Nat) : Int) = 0 := by
      rw [Int.natCast_emod, hto]; exact hmod_int
    exact Int.ofNat.inj hcast
  have hrels_c : (canonSub.relocs.all fun r =>
      decide (r.offset < startOff ∨ endOff ≤ r.offset ∨ (r.offset % 4 == 0 ∧ r.offset + 4 ≤ endOff))) = true := by
    rw [List.all_eq_true]; intro r hr
    have hr_ge := hrels_ge' r hr
    rw [hrels, List.all_eq_true] at hrels_r
    have hr' := hrels_r (remapReloc idMap symMap addrShift delta r) (List.mem_map_of_mem hr)
    rw [decide_eq_true_eq] at hr' ⊢
    simp only [remapReloc_offset, beq_iff_eq] at hr' ⊢
    have htoNat : (((r.offset : Int) + delta).toNat : Int) = (r.offset : Int) + delta :=
      Int.toNat_of_nonneg hr_ge
    rcases hr' with hlt | hge | ⟨hmod, hle⟩
    · left; omega
    · right; left; omega
    · right; right; refine ⟨?_, by omega⟩
      have hm4 : ((r.offset : Int) + delta) % 4 = 0 := by
        rw [← htoNat]
        have hcast : ((((r.offset : Int) + delta).toNat : Int) % (4 : Nat)) =
            ((((r.offset : Int) + delta).toNat % 4 : Nat) : Int) := (Int.natCast_emod _ 4).symm
        change (((r.offset : Int) + delta).toNat : Int) % (4 : Nat) = 0
        rw [hcast, hmod]; rfl
      omega
  exact ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by rw [← hbytes, hrlen_r, hdiff]⟩, by omega⟩,
    hal_c⟩, by rw [hbase_toNat]; omega⟩, hrels_c⟩, by rw [← hwords_c, hwords_r]⟩

/-- Transport a shifted sub-range `CodeAtomRangeLoaded realSub pl realStart realEnd` directly
    into full `CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem CodeAtomRangeLoaded.retag_shift_to_full {realSub canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    {realStart realEnd : Nat} {delta : Int}
    (hstart : (realStart : Int) = delta) (hend : (realEnd : Int) = (canon.bytes.length : Int) + delta)
    (hid : realSub.id = idMap canon.id := by decide) (hshift : (addrShift canon.id).toInt = delta := by decide)
    (halign_dvd : Nat.max realSub.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hdelta_align : delta % (Nat.max canon.align 4 : Int) = 0 := by decide)
    (hdelta4 : delta % 4 = 0 := by decide) (hlen4 : canon.bytes.length % 4 = 0 := by decide)
    (hbytes : realSub.rangeBytes realStart realEnd = canon.bytes := by decide)
    (hrels : realSub.relocs = canon.relocs.map (remapReloc idMap symMap addrShift delta) := by decide)
    (hrels_in : canon.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ canon.bytes.length)) = true := by decide)
    (hrels_ge : canon.relocs.all (fun r => decide (0 ≤ (r.offset : Int) + delta)) = true := by decide)
    (hpairs : relocPairTargetsAgree realSub.relocs canon.relocs = true := by decide)
    (hbase_ge : 0 ≤ ((pl.atomAddr realSub.id).toNat : Int) + delta := by omega) :
    CodeAtomRangeLoaded realSub pl realStart realEnd ⊢
      CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift) := by
  have hrb_c : canon.rangeBytes 0 canon.bytes.length = canon.bytes := by
    unfold CodeAtom.rangeBytes codeRangeBytesFor; simp [Nat.sub_zero]
  exact Entails.trans
    (CodeAtomRangeLoaded.retag_shift (startOff := 0) (endOff := canon.bytes.length)
      (by simpa using hstart) hend hid hshift halign_dvd hdelta_align hdelta4
      (by rw [hrb_c]; exact hbytes) hrels hrels_ge hpairs hbase_ge)
    (CodeAtomRangeLoaded.zero_to_full rfl hlen4 hrels_in)

/-- Transport a zero-based prefix `CodeAtomRangeLoaded realSub pl 0 realEnd`
    (`realEnd = canon.bytes.length`) directly into full
    `CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem CodeAtomRangeLoaded.retag_prefix {realSub canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    {realEnd : Nat}
    (hend : realEnd = canon.bytes.length := by decide)
    (hid : realSub.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign_dvd : Nat.max realSub.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hlen4 : canon.bytes.length % 4 = 0 := by decide)
    (hbytes : realSub.rangeBytes 0 canon.bytes.length = canon.bytes := by decide)
    (hrels : realSub.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide)
    (hrels_in : canon.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ canon.bytes.length)) = true := by decide)
    (hpairs : relocPairTargetsAgree realSub.relocs canon.relocs = true := by decide) :
    CodeAtomRangeLoaded realSub pl 0 realEnd ⊢
      CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift) := by
  subst hend
  exact CodeAtomRangeLoaded.retag_shift_to_full (delta := 0) rfl (by simp) hid (by rw [hshift0]; rfl)
    halign_dvd (by simp) rfl hlen4 hbytes hrels hrels_in
    (by rw [List.all_eq_true]; intro _ _; simp) hpairs (by omega)

/-! ## 5. Data, BSS, GOT, & Veneer Transport Wrappers -/

/-- General equality of `RODataAtomLoaded` across arbitrary compatible placements `(pl₁, pl₂)`. -/
theorem RODataAtomLoaded.eq_of_transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : real.align = canon.align) (hsize : real.size = canon.size)
    (hbytes : real.bytes = canon.bytes) (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs) :
    RODataAtomLoaded real pl₁ = RODataAtomLoaded canon pl₂ := by
  rw [roDataAtomLoaded_eq_G, roDataAtomLoaded_eq_G]
  exact RODataAtomLoadedG.eq_of_transport (Prop_ := SepProp) halign hsize hbytes haddr
    (hrels.imp fun _ _ h => relocCompat_to_for h)

/-- General entailment transport of `RODataAtomLoaded`, allowing alignment weakening. -/
theorem RODataAtomLoaded.transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0)
    (hsize : real.size = canon.size) (hbytes : real.bytes = canon.bytes)
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs) :
    RODataAtomLoaded real pl₁ ⊢ RODataAtomLoaded canon pl₂ := by
  rw [roDataAtomLoaded_eq_G, roDataAtomLoaded_eq_G]
  exact RODataAtomLoadedG.transport (Prop_ := SepProp) halign hsize hbytes haddr
    (hrels.imp fun _ _ h => relocCompat_to_for h)

/-- Retag `RODataAtomLoaded real pl` into `RODataAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem RODataAtomLoaded.retag {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide) :
    RODataAtomLoaded real pl ⊢ RODataAtomLoaded canon (pullPlacement pl idMap symMap addrShift) := by
  rw [roDataAtomLoaded_eq_G, roDataAtomLoaded_eq_G]
  exact RODataAtomLoadedG.retag (Prop_ := SepProp) hid hshift0 halign hsize hbytes hrels

/-- Zero-shift specialization of `RODataAtomLoaded.retag` onto `pullPlacement0`. -/
theorem RODataAtomLoaded.retag0 {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap) := by decide) :
    RODataAtomLoaded real pl ⊢ RODataAtomLoaded canon (pullPlacement0 pl idMap symMap) := by
  rw [roDataAtomLoaded_eq_G, roDataAtomLoaded_eq_G]
  exact RODataAtomLoadedG.retag0 (Prop_ := SepProp) hid halign hsize hbytes hrels

/-- Transport `RODataAtomLoaded atom pl` unchanged across `pullPlacement pl idMap symMap addrShift`. -/
theorem RODataAtomLoaded.pull_unchanged {atom : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : idMap atom.id = atom.id) (hshift0 : addrShift atom.id = 0#64)
    (hrels : ∀ r ∈ atom.relocs,
      (∀ id secOff, r.target = .atom id secOff → idMap id = id ∧ addrShift id = 0#64) ∧
      (∀ name weak, r.target = .sym name weak → symMap name = name)) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (pullPlacement pl idMap symMap addrShift) := by
  rw [roDataAtomLoaded_eq_G, roDataAtomLoaded_eq_G]
  exact RODataAtomLoadedG.pull_unchanged (Prop_ := SepProp) hid hshift0 hrels

/-- Zero-shift specialization of `RODataAtomLoaded.pull_unchanged` onto `pullPlacement0`. -/
theorem RODataAtomLoaded.pull0_unchanged {atom : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : idMap atom.id = atom.id)
    (hrels : ∀ r ∈ atom.relocs,
      (∀ id secOff, r.target = .atom id secOff → idMap id = id) ∧
      (∀ name weak, r.target = .sym name weak → symMap name = name)) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (pullPlacement0 pl idMap symMap) := by
  rw [roDataAtomLoaded_eq_G, roDataAtomLoaded_eq_G]
  exact RODataAtomLoadedG.pull0_unchanged (Prop_ := SepProp) hid hrels

/-- Project a contiguous byte subslice `[off, off + len)` out of a relocation-free
    `RODataAtomLoaded atom pl` as persistent `ptsTo`. -/
theorem RODataAtomLoaded.to_ptsTo_slice {atom : ObjDataAtom} {pl : LinkPlacement} {off len : Nat}
    (hnorel : atom.relocs = [] := by decide) (hlen : atom.bytes.length = atom.size := by decide)
    (hsub : off + len ≤ atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded ((atom.bytes.drop off).take len) := by
  rw [roDataAtomLoaded_eq_G]
  exact RODataAtomLoadedG.to_ptsTo_slice (Prop_ := SepProp) hnorel hlen hsub

/-- Extract a relocation-free canonical `RODataAtomLoaded canon pl₂` from byte offset `off`
    inside a larger relocation-free `RODataAtomLoaded real pl₁`. -/
theorem RODataAtomLoaded.extract_subslice_retag {real canon : ObjDataAtom}
    {pl₁ pl₂ : LinkPlacement} {off : Nat}
    (haddr : pl₂.atomAddr canon.id = pl₁.atomAddr real.id + BitVec.ofNat 64 off)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hoff_align : off % Nat.max canon.align 1 = 0 := by decide)
    (hr_norel : real.relocs = [] := by decide) (hc_norel : canon.relocs = [] := by decide)
    (hr_len : real.bytes.length = real.size := by decide) (hc_len : canon.bytes.length = canon.size := by decide)
    (hsub : off + canon.size ≤ real.size := by decide)
    (hbytes : (real.bytes.drop off).take canon.size = canon.bytes := by decide) :
    RODataAtomLoaded real pl₁ ⊢ RODataAtomLoaded canon pl₂ := by
  rw [roDataAtomLoaded_eq_G, roDataAtomLoaded_eq_G]
  exact RODataAtomLoadedG.extract_subslice_retag (Prop_ := SepProp) haddr halign hoff_align
    hr_norel hc_norel hr_len hc_len hsub hbytes

/-- General equality of `RWDataAtomInit` across arbitrary compatible placements `(pl₁, pl₂)`. -/
theorem RWDataAtomInit.eq_of_transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : real.align = canon.align) (hsize : real.size = canon.size)
    (hbytes : real.bytes = canon.bytes) (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs) :
    RWDataAtomInit real pl₁ = RWDataAtomInit canon pl₂ := by
  rw [rwDataAtomInit_eq_G, rwDataAtomInit_eq_G]
  exact RWDataAtomInitG.eq_of_transport (Prop_ := SepProp) halign hsize hbytes haddr
    (hrels.imp fun _ _ h => relocCompat_to_for h)

/-- General entailment transport of `RWDataAtomInit`, allowing alignment weakening. -/
theorem RWDataAtomInit.transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0)
    (hsize : real.size = canon.size) (hbytes : real.bytes = canon.bytes)
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs) :
    RWDataAtomInit real pl₁ ⊢ RWDataAtomInit canon pl₂ := by
  rw [rwDataAtomInit_eq_G, rwDataAtomInit_eq_G]
  exact RWDataAtomInitG.transport (Prop_ := SepProp) halign hsize hbytes haddr
    (hrels.imp fun _ _ h => relocCompat_to_for h)

/-- Retag `RWDataAtomInit real pl` into `RWDataAtomInit canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem RWDataAtomInit.retag {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide) :
    RWDataAtomInit real pl ⊢ RWDataAtomInit canon (pullPlacement pl idMap symMap addrShift) := by
  rw [rwDataAtomInit_eq_G, rwDataAtomInit_eq_G]
  exact RWDataAtomInitG.retag (Prop_ := SepProp) hid hshift0 halign hsize hbytes hrels

/-- Zero-shift specialization of `RWDataAtomInit.retag` onto `pullPlacement0`. -/
theorem RWDataAtomInit.retag0 {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap) := by decide) :
    RWDataAtomInit real pl ⊢ RWDataAtomInit canon (pullPlacement0 pl idMap symMap) := by
  rw [rwDataAtomInit_eq_G, rwDataAtomInit_eq_G]
  exact RWDataAtomInitG.retag0 (Prop_ := SepProp) hid halign hsize hbytes hrels

/-- General equality of `BssDataAtomInit` when atom addresses and sizes match. -/
theorem BssDataAtomInit.eq_of_transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id) (hsize : real.size = canon.size) :
    BssDataAtomInit real pl₁ = BssDataAtomInit canon pl₂ :=
  BssDataAtomInitG.eq_of_transport (Prop_ := SepProp) (arch := arm64RelocArch) haddr hsize

/-- Retag `BssDataAtomInit real pl` into `BssDataAtomInit canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem BssDataAtomInit.retag {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (hsize : real.size = canon.size := by decide) :
    BssDataAtomInit real pl ⊢ BssDataAtomInit canon (pullPlacement pl idMap symMap addrShift) :=
  BssDataAtomInitG.retag (Prop_ := SepProp) (arch := arm64RelocArch) hid hshift0 hsize

/-- Zero-shift specialization of `BssDataAtomInit.retag` onto `pullPlacement0`. -/
theorem BssDataAtomInit.retag0 {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide) (hsize : real.size = canon.size := by decide) :
    BssDataAtomInit real pl ⊢ BssDataAtomInit canon (pullPlacement0 pl idMap symMap) :=
  BssDataAtomInitG.retag0 (Prop_ := SepProp) (arch := arm64RelocArch) hid hsize

/-- General transport of `GotSlotFrozen` across placements with matching slot and target base. -/
theorem GotSlotFrozen.transport {pl₁ pl₂ : LinkPlacement} {tgt₁ tgt₂ : TargetRef}
    (hgot : pl₁.gotSlot tgt₁ = pl₂.gotSlot tgt₂) (htgt : pl₁.targetBase tgt₁ = pl₂.targetBase tgt₂) :
    GotSlotFrozen pl₁ tgt₁ ⊢ GotSlotFrozen pl₂ tgt₂ :=
  GotSlotFrozenG.transport (Prop_ := SepProp) hgot htgt

/-- Pull `GotSlotFrozen` back across `pullPlacement` whenever `tgtCanon` has zero address shift. -/
theorem GotSlotFrozen.pull {pl : LinkPlacement} {idMap : AtomId → AtomId}
    {symMap : String → String} {addrShift : AtomId → BitVec 64}
    {tgtReal tgtCanon : TargetRef}
    (htgt : tgtReal = remapTarget idMap symMap tgtCanon := by decide)
    (hshift0 : targetAddrShift addrShift tgtCanon = 0 := by decide) :
    GotSlotFrozen pl tgtReal ⊢
      GotSlotFrozen (pullPlacement pl idMap symMap addrShift) tgtCanon :=
  GotSlotFrozenG.pull (Prop_ := SepProp) htgt hshift0

/-- Pull `GotSlotFrozen` back across zero-shift `pullPlacement0`. -/
theorem GotSlotFrozen.pull0 {pl : LinkPlacement} {idMap : AtomId → AtomId}
    {symMap : String → String} {tgtReal tgtCanon : TargetRef}
    (htgt : tgtReal = remapTarget idMap symMap tgtCanon := by decide) :
    GotSlotFrozen pl tgtReal ⊢ GotSlotFrozen (pullPlacement0 pl idMap symMap) tgtCanon :=
  GotSlotFrozenG.pull0 (Prop_ := SepProp) htgt

/-- Pull `GotSlotFrozen` back across offset-shifting `pullPlacementOff`. -/
theorem GotSlotFrozen.pullOff {pl : LinkPlacement} {idMap : AtomId → AtomId × Nat}
    {symMap : String → String} {tgtReal tgtCanon : TargetRef}
    (htgt : tgtReal = remapTargetOff idMap symMap tgtCanon := by decide) :
    GotSlotFrozen pl tgtReal ⊢ GotSlotFrozen (pullPlacementOff pl idMap symMap) tgtCanon :=
  GotSlotFrozenG.pullOff (Prop_ := SepProp) htgt

/-- Transport `VeneerLoaded` across equal veneer and target virtual addresses. -/
theorem VeneerLoaded.transport {v₁ v₂ t₁ t₂ : BitVec 64} (hv : v₁ = v₂) (ht : t₁ = t₂) :
    VeneerLoaded v₁ t₁ ⊢ VeneerLoaded v₂ t₂ :=
  VeneerLoadedG.transport (Prop_ := SepProp) hv ht

/-! ## 6. Offset-Shifting Pullback Transport (`pullPlacementOff` + `.call26`/`.jump26` Folding) -/

/-- Equality transport of `CodeAtomLoaded` across `pullPlacementOff` with `.call26`/`.jump26` folding. -/
theorem CodeAtomLoaded.pullOff_eq {idMap : AtomId → AtomId × Nat} {symMap : String → String}
    {real canon : CodeAtom} {pl : LinkPlacement}
    (hid : idMap canon.id = (real.id, 0) := by decide) (halign : real.align = canon.align := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hm : relocsMatchTarget idMap symMap real.relocs canon.relocs = true := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl = CodeAtomLoaded canon (pullPlacementOff pl idMap symMap) :=
  CodeAtomLoaded.eq_of_transport halign hbytes (by simp [pullPlacementOff, hid])
    ((forall₂_of_relocsMatchTargetFor arm64_call_not_got hid hm).imp fun _ _ h => relocCompat_of_for h)
    hpairs

/-- Entailment transport of `CodeAtomLoaded` across `pullPlacementOff` with `.call26`/`.jump26` folding. -/
theorem CodeAtomLoaded.pullOff {idMap : AtomId → AtomId × Nat} {symMap : String → String}
    {real canon : CodeAtom} {pl : LinkPlacement}
    (hid : idMap canon.id = (real.id, 0) := by decide)
    (halign : Nat.max real.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hm : relocsMatchTarget idMap symMap real.relocs canon.relocs = true := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl ⊢ CodeAtomLoaded canon (pullPlacementOff pl idMap symMap) :=
  CodeAtomLoaded.transport halign hbytes (by simp [pullPlacementOff, hid])
    ((forall₂_of_relocsMatchTargetFor arm64_call_not_got hid hm).imp fun _ _ h => relocCompat_of_for h)
    hpairs

/-- Transport of relocation-free `RODataAtomLoaded` across `pullPlacementOff`. -/
theorem RODataAtomLoaded.pullOff_noRelocs {idMap : AtomId → AtomId × Nat}
    {symMap : String → String} {real canon : ObjDataAtom} {pl : LinkPlacement}
    (hid : idMap canon.id = (real.id, 0) := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hr₁ : real.relocs = [] := by decide) (hr₂ : canon.relocs = [] := by decide) :
    RODataAtomLoaded real pl ⊢ RODataAtomLoaded canon (pullPlacementOff pl idMap symMap) := by
  rw [roDataAtomLoaded_eq_G, roDataAtomLoaded_eq_G]
  exact RODataAtomLoadedG.pullOff_noRelocs (Prop_ := SepProp) hid halign hsize hbytes hr₁ hr₂

end AtomSep.ObjLink

end
