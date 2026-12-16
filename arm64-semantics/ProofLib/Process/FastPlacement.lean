/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.FastElf
public import ProofLib.Process.FastPlacementCore
public meta import ProofLib.Process.FastPlacementCore

/-!
# Linear-Time AArch64 Placement Congruence & `fast_pl` Tactic (`ProofLib.Process.FastPlacement`)

- **Layer / Role**: Untrusted AArch64 static-linking proof infrastructure (`ProofLib.Process`, 0 TCB).
- **Purpose & Key Exports**:
  1. Re-exports the ISA-agnostic congruence lemmas, `O(L)` MetaM string proof builders, and
     `fast_pl` tactic from `ProofLib.Process.FastPlacementCore`.
  2. Specializes scalar, `.bss`, and `DataRelocsSim` congruence wrappers to AArch64 (`EM_AARCH64`,
     `arm64RelocArch`).
  3. Provides AArch64 code-atom relocation simulation (`CodeRelocsSim`, `CodeRelocsSimAdj`,
     `codeRelocsSim_of_adj`, `fastCodeAtomRealizesSlice_of_sim{,_adj}`,
     `fastCheckCodeAtomWithLoads_of_sim{,_adj}`, `fastCheckPhdrSliceCodeAtom_of_sim{,_adj}`) covering
     direct branches, GOT/TLS-IE relocations, and relaxable 2-instruction pairs.
-/

set_option autoImplicit false

namespace AtomSep.ObjLink

public section

/-! ## 1. AArch64 Scalar, `.bss`, & Data-Atom Congruence Specializations -/

theorem fastPhdrMapsWithLoads_of_addr {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {vaddr v : BitVec 64} {len wantFlags forbidFlags : Nat}
    (haddr : vaddr = v)
    (h : fastPhdrMapsWithLoads loads fileOff v len wantFlags forbidFlags = true) :
    phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true :=
  fastPhdrMapsWithLoadsFor_of_addr hv haddr h

theorem fastPhdrMapsFileSlice_of_addr {hdrBytes : List (BitVec 8)}
    {ePhnum fileOff : Nat} {vaddr v : BitVec 64} {len wantFlags forbidFlags : Nat}
    (haddr : vaddr = v)
    (h : fastPhdrMapsFileSlice hdrBytes ePhnum fileOff v len wantFlags forbidFlags = true) :
    phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true :=
  fastPhdrMapsFileSliceFor_of_addr haddr h

theorem fastCheckBssAtomWithLoads_of_addr {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {atom : ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64}
    (hbase : pl.atomAddr atom.id = base)
    (h : fastCheckBssAtomWithLoads loads { atom with id := ⟨"", 0⟩ }
          { atomAddr := fun _ => base } = true) :
    checkPhdrBssDataAtom hdrBytes atom pl = true :=
  fastCheckBssAtomWithLoadsFor_of_addr (arch := arm64RelocArch) hv hbase h

theorem fastCheckPhdrBssDataAtom_of_addr {hdrBytes : List (BitVec 8)}
    {atom : ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64}
    (hbase : pl.atomAddr atom.id = base)
    (h : fastCheckPhdrBssDataAtom hdrBytes { atom with id := ⟨"", 0⟩ }
          { atomAddr := fun _ => base } = true) :
    checkPhdrBssDataAtom hdrBytes atom pl = true :=
  fastCheckPhdrBssDataAtomFor_of_addr (arch := arm64RelocArch) hbase h

/-- Pointwise relocation-equivalence between `rs₁` under `pl₁` and `rs₂` under `pl₂` for AArch64
    data atoms. -/
abbrev DataRelocsSim (pl₁ pl₂ : LinkPlacement) : List RelocSite → List RelocSite → Prop :=
  DataRelocsSimFor arm64RelocArch pl₁ pl₂

theorem dataAtomRealizesSlice_congr {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs rs₂) :
    dataAtomRealizesSlice atom pl₁ slice =
      dataAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice := by
  rw [dataAtomRealizesSlice_eq_for, dataAtomRealizesSlice_eq_for]
  exact dataAtomRealizesSliceFor_congr (arch := arm64RelocArch) hbase hrel

theorem fastDataAtomRealizesSlice_of_sim {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs rs₂)
    (h : fastDataAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    dataAtomRealizesSlice atom pl₁ slice = true := by
  rw [dataAtomRealizesSlice_eq_for]
  exact fastDataAtomRealizesSliceFor_of_sim (arch := arm64RelocArch) hbase hrel h

theorem fastCheckRODataAtomWithLoads_of_sim {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs rs₂)
    (h : fastCheckRODataAtomWithLoads loads fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl₁ slice = true :=
  fastCheckRODataAtomWithLoadsFor_of_sim (arch := arm64RelocArch) hv hbase hrel h

theorem fastCheckPhdrSliceRODataAtom_of_sim {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs rs₂)
    (h : fastCheckPhdrSliceRODataAtom hdrBytes fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl₁ slice = true :=
  fastCheckPhdrSliceRODataAtomFor_of_sim (arch := arm64RelocArch) hbase hrel h

/-! ## 3. Code-Atom Relocation Simulation & Congruence -/

/-- Whether `k` is a direct 26-bit branch/call relocation (`call26` or `jump26`). -/
@[expose] def isBranch26Kind : Arm64.Obj.RelocKind → Bool
  | .call26 | .jump26 => true
  | _ => false

/-- Whether `k` consults `pl.gotSlot`. -/
@[expose] def isGotRelocKind : Arm64.Obj.RelocKind → Bool
  | .adrGotPage | .ld64GotLo12Nc | .tlsieAdrGottprelPage21 | .tlsieLd64GottprelLo12Nc => true
  | _ => false

/-- Whether `k` can start a relaxable 2-instruction sequence (`ADRP+ADD`, GOT, or TLS IE). -/
@[expose] def isRelaxPairHeadKind : Arm64.Obj.RelocKind → Bool
  | .adrpHi21 | .adrGotPage | .tlsieAdrGottprelPage21 => true
  | _ => false

/-- Target-equality agreement with the immediately following relocation at `r.offset + 4`,
    required only for relaxable 2-instruction pair heads. -/
@[expose] def relaxNextTargetEq (all₁ all₂ : List RelocSite) (r₁ r₂ : RelocSite) : Prop :=
  match isRelaxPairHeadKind r₁.kind, relocSiteAt all₁ (r₁.offset + 4), relocSiteAt all₂ (r₂.offset + 4) with
  | true, some r₁', some r₂' => (r₁.target == r₁'.target) = (r₂.target == r₂'.target)
  | _, _, _ => True

/-- Pointwise relocation-equivalence for code atoms: every relocation site agrees in offset, kind,
    addend, and placement outputs, and every relaxable 2-instruction pair head agrees in target
    equality with its `+4` partner. -/
@[expose] def CodeRelocsSim (id₁ : AtomId) (pl₁ : LinkPlacement)
    (id₂ : AtomId) (pl₂ : LinkPlacement) (all₁ all₂ : List RelocSite) :
    List RelocSite → List RelocSite → Prop
  | [], [] => True
  | r₁ :: rs₁, r₂ :: rs₂ =>
    r₁.offset = r₂.offset ∧
    r₁.kind = r₂.kind ∧
    r₁.addend = r₂.addend ∧
    pl₁.targetBase r₁.target = pl₂.targetBase r₂.target ∧
    (match isBranch26Kind r₁.kind with
     | true => pl₁.isUndefWeakTarget r₁.target = pl₂.isUndefWeakTarget r₂.target
     | false => True) ∧
    (match isGotRelocKind r₁.kind with
     | true => pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target
     | false => True) ∧
    (match isBranch26Kind r₁.kind with
     | true => pl₁.veneerAt id₁ r₁.offset = pl₂.veneerAt id₂ r₂.offset
     | false => True) ∧
    relaxNextTargetEq all₁ all₂ r₁ r₂ ∧
    CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂
  | _, _ => False

private structure CodeRelocSiteMatch (id₁ : AtomId) (pl₁ : LinkPlacement)
    (id₂ : AtomId) (pl₂ : LinkPlacement) (all₁ all₂ : List RelocSite)
    (r₁ r₂ : RelocSite) : Prop where
  offset_eq : r₁.offset = r₂.offset
  kind_eq : r₁.kind = r₂.kind
  addend_eq : r₁.addend = r₂.addend
  targetBase_eq : pl₁.targetBase r₁.target = pl₂.targetBase r₂.target
  undefWeak_eq : isBranch26Kind r₁.kind = true →
    pl₁.isUndefWeakTarget r₁.target = pl₂.isUndefWeakTarget r₂.target
  gotSlot_eq : isGotRelocKind r₁.kind = true →
    pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target
  veneer_eq : isBranch26Kind r₁.kind = true →
    pl₁.veneerAt id₁ r₁.offset = pl₂.veneerAt id₂ r₂.offset
  relaxNext_eq : relaxNextTargetEq all₁ all₂ r₁ r₂

private theorem relocSiteAt_codeRelocsSim {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {all₁ all₂ : List RelocSite} (off : Nat) :
    ∀ {rs₁ rs₂ : List RelocSite}, CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂ →
      match relocSiteAt rs₁ off, relocSiteAt rs₂ off with
      | none, none => True
      | some r₁, some r₂ =>
        r₁.offset = off ∧ CodeRelocSiteMatch id₁ pl₁ id₂ pl₂ all₁ all₂ r₁ r₂
      | _, _ => False
  | [], [], _ => trivial
  | r₁ :: rs₁, r₂ :: rs₂,
      ⟨hoff, hkind, hadd, htgt, hwk, hgot, hven, hnext, hrest⟩ => by
    unfold relocSiteAt
    simp only [List.find?_cons, hoff]
    cases hbeq : (r₂.offset == off)
    · exact relocSiteAt_codeRelocsSim off hrest
    · have ho : r₁.offset = off := hoff.trans (beq_iff_eq.mp hbeq)
      refine ⟨ho, ⟨hoff, hkind, hadd, htgt, ?_, ?_, ?_, hnext⟩⟩
      · intro hk; rw [hk] at hwk; exact hwk
      · intro hk; rw [hk] at hgot; exact hgot
      · intro hk; rw [hk] at hven; exact hven

private theorem singleRelocRealizesWord_of_match {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {all₁ all₂ : List RelocSite}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r₁ r₂ : RelocSite}
    (ho : r₁.offset = off)
    (hm : CodeRelocSiteMatch id₁ pl₁ id₂ pl₂ all₁ all₂ r₁ r₂) :
    singleRelocRealizesWord id₁ pl₁ pc off w0 wElf r₁ =
      singleRelocRealizesWord id₂ pl₂ pc off w0 wElf r₂ := by
  unfold singleRelocRealizesWord
  have hres : pl₁.resolveTarget r₁.target r₁.addend = pl₂.resolveTarget r₂.target r₂.addend := by
    unfold LinkPlacement.resolveTarget
    rw [hm.targetBase_eq, hm.addend_eq]
  rw [hres]
  cases hk1 : r₁.kind with
  | call26 =>
    have hk2 : r₂.kind = .call26 := hm.kind_eq.symm.trans hk1
    have hwk := hm.undefWeak_eq (by simp [isBranch26Kind, hk1])
    have hven := hm.veneer_eq (by simp [isBranch26Kind, hk1])
    rw [ho] at hven
    rw [← hm.offset_eq, ho] at hven
    simp only [hk2, hwk, hven]
  | jump26 =>
    have hk2 : r₂.kind = .jump26 := hm.kind_eq.symm.trans hk1
    have hwk := hm.undefWeak_eq (by simp [isBranch26Kind, hk1])
    have hven := hm.veneer_eq (by simp [isBranch26Kind, hk1])
    rw [ho] at hven
    rw [← hm.offset_eq, ho] at hven
    simp only [hk2, hwk, hven]
  | adrGotPage =>
    have hk2 : r₂.kind = .adrGotPage := hm.kind_eq.symm.trans hk1
    have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
    simp only [hk2, hgot]
  | ld64GotLo12Nc =>
    have hk2 : r₂.kind = .ld64GotLo12Nc := hm.kind_eq.symm.trans hk1
    have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
    simp only [hk2, hgot]
  | tlsieAdrGottprelPage21 =>
    have hk2 : r₂.kind = .tlsieAdrGottprelPage21 := hm.kind_eq.symm.trans hk1
    have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
    simp only [hk2, hgot]
  | tlsieLd64GottprelLo12Nc =>
    have hk2 : r₂.kind = .tlsieLd64GottprelLo12Nc := hm.kind_eq.symm.trans hk1
    have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
    simp only [hk2, hgot]
  | _ =>
    rw [← hm.kind_eq, hk1]

private theorem relaxableAdrpAddAt_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} (off : Nat)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    match relaxableAdrpAddAt atom off,
          relaxableAdrpAddAt { atom with id := id₂, relocs := rs₂ } off with
    | none, none => True
    | some (rd₁, r₁), some (rd₂, r₂) =>
      rd₁ = rd₂ ∧ CodeRelocSiteMatch atom.id pl₁ id₂ pl₂ atom.relocs rs₂ r₁ r₂
    | _, _ => False := by
  unfold relaxableAdrpAddAt
  dsimp only
  have hs1 := relocSiteAt_codeRelocsSim off hrel
  cases h1 : relocSiteAt atom.relocs off with
  | none =>
    cases h2 : relocSiteAt rs₂ off with
    | none => trivial
    | some _ => rw [h1, h2] at hs1; exact False.elim hs1
  | some r₁ =>
    cases h2 : relocSiteAt rs₂ off with
    | none => rw [h1, h2] at hs1; exact False.elim hs1
    | some r₂ =>
      rw [h1, h2] at hs1
      rcases hs1 with ⟨ho1, hm1⟩
      dsimp only
      rw [hm1.kind_eq]
      by_cases hk : r₂.kind != .adrpHi21
      · simp only [hk, ↓reduceIte]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hk1 : r₁.kind = .adrpHi21 := by
          rw [hm1.kind_eq]; simpa using hk
        have hs2 := relocSiteAt_codeRelocsSim (off + 4) hrel
        cases h1' : relocSiteAt atom.relocs (off + 4) with
        | none =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => trivial
          | some _ => rw [h1', h2'] at hs2; exact False.elim hs2
        | some r₁' =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => rw [h1', h2'] at hs2; exact False.elim hs2
          | some r₂' =>
            rw [h1', h2'] at hs2
            rcases hs2 with ⟨_, hm2⟩
            have hteq : (r₁.target == r₁'.target) = (r₂.target == r₂'.target) := by
              have hn := hm1.relaxNext_eq
              unfold relaxNextTargetEq at hn
              rw [hk1, ho1, ← hm1.offset_eq, ho1] at hn
              simp only [isRelaxPairHeadKind, h1', h2'] at hn
              exact hn
            dsimp only
            simp only [hm2.kind_eq, hteq, hm1.addend_eq, hm2.addend_eq]
            cases hcond : (r₂'.kind == .addLo12 && r₂.target == r₂'.target && r₂.addend == r₂'.addend &&
                isAdrpWord (Arm64.word32OfBytesLE atom.bytes off) &&
                isAdrpWord (0x90000000#32 ||| Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) &&
                isAddImm64Word (Arm64.word32OfBytesLE atom.bytes (off + 4)) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE atom.bytes (off + 4) >>> 5) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) != 0x1f#32)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · exact ⟨rfl, hm1⟩

private theorem relaxableGotPairAt_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} (off : Nat)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    match relaxableGotPairAt atom off,
          relaxableGotPairAt { atom with id := id₂, relocs := rs₂ } off with
    | none, none => True
    | some (rd₁, r₁), some (rd₂, r₂) =>
      rd₁ = rd₂ ∧ r₁.kind = .adrGotPage ∧
        CodeRelocSiteMatch atom.id pl₁ id₂ pl₂ atom.relocs rs₂ r₁ r₂
    | _, _ => False := by
  unfold relaxableGotPairAt
  dsimp only
  have hs1 := relocSiteAt_codeRelocsSim off hrel
  cases h1 : relocSiteAt atom.relocs off with
  | none =>
    cases h2 : relocSiteAt rs₂ off with
    | none => trivial
    | some _ => rw [h1, h2] at hs1; exact False.elim hs1
  | some r₁ =>
    cases h2 : relocSiteAt rs₂ off with
    | none => rw [h1, h2] at hs1; exact False.elim hs1
    | some r₂ =>
      rw [h1, h2] at hs1
      rcases hs1 with ⟨ho1, hm1⟩
      dsimp only
      rw [hm1.kind_eq, hm1.addend_eq]
      by_cases hk : (r₂.kind != .adrGotPage || r₂.addend != 0)
      · simp only [hk, ↓reduceIte]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hk1 : r₁.kind = .adrGotPage := by
          rw [hm1.kind_eq]; simp at hk; exact hk.1
        have hs2 := relocSiteAt_codeRelocsSim (off + 4) hrel
        cases h1' : relocSiteAt atom.relocs (off + 4) with
        | none =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => trivial
          | some _ => rw [h1', h2'] at hs2; exact False.elim hs2
        | some r₁' =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => rw [h1', h2'] at hs2; exact False.elim hs2
          | some r₂' =>
            rw [h1', h2'] at hs2
            rcases hs2 with ⟨_, hm2⟩
            have hteq : (r₁.target == r₁'.target) = (r₂.target == r₂'.target) := by
              have hn := hm1.relaxNext_eq
              unfold relaxNextTargetEq at hn
              rw [hk1, ho1, ← hm1.offset_eq, ho1] at hn
              simp only [isRelaxPairHeadKind, h1', h2'] at hn
              exact hn
            dsimp only
            simp only [hm2.kind_eq, hteq, hm2.addend_eq]
            cases hcond : (r₂'.kind == .ld64GotLo12Nc && r₂.target == r₂'.target && r₂'.addend == 0 &&
                isAdrpWord (Arm64.word32OfBytesLE atom.bytes off) &&
                Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE atom.bytes (off + 4)) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE atom.bytes (off + 4) >>> 5) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) != 0x1f#32)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · exact ⟨rfl, hk1, hm1⟩

private theorem relaxableTlsIePairAt_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} (off : Nat)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    match relaxableTlsIePairAt atom off,
          relaxableTlsIePairAt { atom with id := id₂, relocs := rs₂ } off with
    | none, none => True
    | some (rd₁, r₁), some (rd₂, r₂) =>
      rd₁ = rd₂ ∧ r₁.kind = .tlsieAdrGottprelPage21 ∧
        CodeRelocSiteMatch atom.id pl₁ id₂ pl₂ atom.relocs rs₂ r₁ r₂
    | _, _ => False := by
  unfold relaxableTlsIePairAt
  dsimp only
  have hs1 := relocSiteAt_codeRelocsSim off hrel
  cases h1 : relocSiteAt atom.relocs off with
  | none =>
    cases h2 : relocSiteAt rs₂ off with
    | none => trivial
    | some _ => rw [h1, h2] at hs1; exact False.elim hs1
  | some r₁ =>
    cases h2 : relocSiteAt rs₂ off with
    | none => rw [h1, h2] at hs1; exact False.elim hs1
    | some r₂ =>
      rw [h1, h2] at hs1
      rcases hs1 with ⟨ho1, hm1⟩
      dsimp only
      rw [hm1.kind_eq, hm1.addend_eq]
      by_cases hk : (r₂.kind != .tlsieAdrGottprelPage21 || r₂.addend != 0)
      · simp only [hk, ↓reduceIte]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hk1 : r₁.kind = .tlsieAdrGottprelPage21 := by
          rw [hm1.kind_eq]; simp at hk; exact hk.1
        have hs2 := relocSiteAt_codeRelocsSim (off + 4) hrel
        cases h1' : relocSiteAt atom.relocs (off + 4) with
        | none =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => trivial
          | some _ => rw [h1', h2'] at hs2; exact False.elim hs2
        | some r₁' =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => rw [h1', h2'] at hs2; exact False.elim hs2
          | some r₂' =>
            rw [h1', h2'] at hs2
            rcases hs2 with ⟨_, hm2⟩
            have hteq : (r₁.target == r₁'.target) = (r₂.target == r₂'.target) := by
              have hn := hm1.relaxNext_eq
              unfold relaxNextTargetEq at hn
              rw [hk1, ho1, ← hm1.offset_eq, ho1] at hn
              simp only [isRelaxPairHeadKind, h1', h2'] at hn
              exact hn
            dsimp only
            simp only [hm2.kind_eq, hteq, hm2.addend_eq]
            cases hcond : (r₂'.kind == .tlsieLd64GottprelLo12Nc && r₂.target == r₂'.target && r₂'.addend == 0 &&
                isAdrpWord (Arm64.word32OfBytesLE atom.bytes off) &&
                Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE atom.bytes (off + 4)) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE atom.bytes (off + 4) >>> 5) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) != 0x1f#32)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · exact ⟨rfl, hk1, hm1⟩

private theorem codeAtomRealizesWords_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {base : BitVec 64}
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    ∀ (n off : Nat) (ar sr : List (BitVec 8)),
      codeAtomRealizesWords atom pl₁ base n off ar sr =
        codeAtomRealizesWords { atom with id := id₂, relocs := rs₂ } pl₂ base n off ar sr
  | 0, _, _, _ => rfl
  | 1, off, ar, sr => by
    unfold codeAtomRealizesWords
    dsimp only
    have hs := relocSiteAt_codeRelocsSim off hrel
    cases h1 : relocSiteAt atom.relocs off with
    | none =>
      cases h2 : relocSiteAt rs₂ off with
      | none => rfl
      | some _ => rw [h1, h2] at hs; exact False.elim hs
    | some _ =>
      cases h2 : relocSiteAt rs₂ off with
      | none => rw [h1, h2] at hs; exact False.elim hs
      | some _ => rw [h1, h2] at hs; exact singleRelocRealizesWord_of_match hs.1 hs.2
  | k' + 2, off, ar, sr => by
    unfold codeAtomRealizesWords
    dsimp only
    have ha := relaxableAdrpAddAt_congr off hrel
    cases ha1 : relaxableAdrpAddAt atom off with
    | none =>
      cases ha2 : relaxableAdrpAddAt { atom with id := id₂, relocs := rs₂ } off with
      | none =>
        have hg := relaxableGotPairAt_congr off hrel
        cases hg1 : relaxableGotPairAt atom off with
        | none =>
          cases hg2 : relaxableGotPairAt { atom with id := id₂, relocs := rs₂ } off with
          | none =>
            have ht := relaxableTlsIePairAt_congr off hrel
            cases ht1 : relaxableTlsIePairAt atom off with
            | none =>
              cases ht2 : relaxableTlsIePairAt { atom with id := id₂, relocs := rs₂ } off with
              | none =>
                have hs := relocSiteAt_codeRelocsSim off hrel
                have hword :
                    (match relocSiteAt atom.relocs off with
                     | none => Arm64.word32OfBytesLE sr 0 == Arm64.word32OfBytesLE ar 0
                     | some r => singleRelocRealizesWord atom.id pl₁
                         (base + BitVec.ofNat 64 off) off
                         (Arm64.word32OfBytesLE ar 0) (Arm64.word32OfBytesLE sr 0) r) =
                    (match relocSiteAt rs₂ off with
                     | none => Arm64.word32OfBytesLE sr 0 == Arm64.word32OfBytesLE ar 0
                     | some r => singleRelocRealizesWord id₂ pl₂
                         (base + BitVec.ofNat 64 off) off
                         (Arm64.word32OfBytesLE ar 0) (Arm64.word32OfBytesLE sr 0) r) := by
                  cases h1 : relocSiteAt atom.relocs off with
                  | none =>
                    cases h2 : relocSiteAt rs₂ off with
                    | none => rfl
                    | some _ => rw [h1, h2] at hs; exact False.elim hs
                  | some _ =>
                    cases h2 : relocSiteAt rs₂ off with
                    | none => rw [h1, h2] at hs; exact False.elim hs
                    | some _ => rw [h1, h2] at hs; exact singleRelocRealizesWord_of_match hs.1 hs.2
                dsimp only
                congr 1
                exact codeAtomRealizesWords_congr (id₂ := id₂) hrel (k' + 1) (off + 4) (ar.drop 4) (sr.drop 4)
              | some _ => rw [ht1, ht2] at ht; exact False.elim ht
            | some p1 =>
              cases ht2 : relaxableTlsIePairAt { atom with id := id₂, relocs := rs₂ } off with
              | none => rw [ht1, ht2] at ht; exact False.elim ht
              | some p2 =>
                rcases p1 with ⟨rd1, r1⟩; rcases p2 with ⟨rd2, r2⟩
                rw [ht1, ht2] at ht
                rcases ht with ⟨_, hk1, hm⟩
                have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
                dsimp only
                rw [hm.targetBase_eq, hgot,
                  codeAtomRealizesWords_congr (id₂ := id₂) hrel k' (off + 8) (ar.drop 8) (sr.drop 8)]
          | some _ => rw [hg1, hg2] at hg; exact False.elim hg
        | some p1 =>
          cases hg2 : relaxableGotPairAt { atom with id := id₂, relocs := rs₂ } off with
          | none => rw [hg1, hg2] at hg; exact False.elim hg
          | some p2 =>
            rcases p1 with ⟨rd1, r1⟩; rcases p2 with ⟨rd2, r2⟩
            rw [hg1, hg2] at hg
            rcases hg with ⟨hrd, hk1, hm⟩
            have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
            dsimp only
            rw [hrd, hm.targetBase_eq, hgot,
              codeAtomRealizesWords_congr (id₂ := id₂) hrel k' (off + 8) (ar.drop 8) (sr.drop 8)]
      | some _ => rw [ha1, ha2] at ha; exact False.elim ha
    | some p1 =>
      cases ha2 : relaxableAdrpAddAt { atom with id := id₂, relocs := rs₂ } off with
      | none => rw [ha1, ha2] at ha; exact False.elim ha
      | some p2 =>
        rcases p1 with ⟨rd1, r1⟩; rcases p2 with ⟨rd2, r2⟩
        rw [ha1, ha2] at ha
        rcases ha with ⟨hrd, hm⟩
        have hres : pl₁.resolveTarget r1.target r1.addend = pl₂.resolveTarget r2.target r2.addend := by
          unfold LinkPlacement.resolveTarget
          rw [hm.targetBase_eq, hm.addend_eq]
        dsimp only
        rw [hrd, hres,
          codeAtomRealizesWords_congr (id₂ := id₂) hrel k' (off + 8) (ar.drop 8) (sr.drop 8)]

private theorem relocs_all_offset_congr {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {all₁ all₂ : List RelocSite} (len : Nat) :
    ∀ {rs₁ rs₂ : List RelocSite}, CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂ →
      rs₁.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) =
        rs₂.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len))
  | [], [], _ => rfl
  | r₁ :: rs₁, r₂ :: rs₂, ⟨hoff, _, _, _, _, _, _, _, hrest⟩ => by
    simp only [List.all_cons, hoff, relocs_all_offset_congr len hrest]

private theorem relocs_noVeneers_congr {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {all₁ all₂ : List RelocSite} :
    ∀ {rs₁ rs₂ : List RelocSite}, CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂ →
      rs₁.any (fun r =>
        (r.kind == .call26 || r.kind == .jump26) &&
        !pl₁.isUndefWeakTarget r.target &&
        (pl₁.veneerAt id₁ r.offset).isSome) =
      rs₂.any (fun r =>
        (r.kind == .call26 || r.kind == .jump26) &&
        !pl₂.isUndefWeakTarget r.target &&
        (pl₂.veneerAt id₂ r.offset).isSome)
  | [], [], _ => rfl
  | r₁ :: rs₁, r₂ :: rs₂, ⟨hoff, hkind, _, _, hwk, _, hven, _, hrest⟩ => by
    simp only [List.any_cons, relocs_noVeneers_congr hrest]
    congr 1
    rw [← hkind]
    cases hk1 : r₁.kind with
    | call26 =>
      simp only [isBranch26Kind, hk1] at hwk hven
      simp only [← hoff, hwk, hven]
    | jump26 =>
      simp only [isBranch26Kind, hk1] at hwk hven
      simp only [← hoff, hwk, hven]
    | _ =>
      rfl

theorem codeAtomRealizesSlice_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    codeAtomRealizesSlice atom pl₁ slice =
      codeAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice := by
  unfold codeAtomRealizesSlice
  dsimp only
  rw [hbase, relocs_all_offset_congr atom.bytes.length hrel,
    codeAtomRealizesWords_congr (id₂ := id₂) hrel]

theorem fastCodeAtomRealizesSlice_of_sim {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂)
    (h : fastCodeAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    codeAtomRealizesSlice atom pl₁ slice = true := by
  rw [codeAtomRealizesSlice_congr hbase hrel]
  exact fastCodeAtomRealizesSlice_sound h

theorem fastCheckCodeAtomWithLoads_of_sim {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂)
    (h : fastCheckCodeAtomWithLoads loads fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl₁ slice = true := by
  have h2 := fastCheckCodeAtomWithLoads_sound hv h
  unfold checkPhdrSliceCodeAtom at h2 ⊢
  dsimp only at h2 ⊢
  rw [hbase, relocs_noVeneers_congr hrel, codeAtomRealizesSlice_congr hbase hrel]
  exact h2

theorem fastCheckPhdrSliceCodeAtom_of_sim {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂)
    (h : fastCheckPhdrSliceCodeAtom hdrBytes fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl₁ slice = true := by
  have h2 := fastCheckPhdrSliceCodeAtom_sound h
  unfold checkPhdrSliceCodeAtom at h2 ⊢
  dsimp only at h2 ⊢
  rw [hbase, relocs_noVeneers_congr hrel, codeAtomRealizesSlice_congr hbase hrel]
  exact h2

/-! ### `O(R)` Adjacent-Pair Simulation for Offset-Sorted Code Relocations -/

/-- Check that every consecutive pair of relocations is strictly ascending with gap `≥ 4`. -/
@[expose] def relocsStrictAsc4 : List RelocSite → Bool
  | [] => true
  | [_] => true
  | r₁ :: r₂ :: rs => Nat.ble (r₁.offset + 4) r₂.offset && relocsStrictAsc4 (r₂ :: rs)

/-- `O(1)`-per-relocation variant of `CodeRelocsSim` for strictly-ascending (`relocsStrictAsc4`)
    relocation lists: checks target agreement of a relaxable 2-instruction pair head only against
    the immediately following list element (`rs₁.head?` / `rs₂.head?`), avoiding `O(R²)`
    `relocSiteAt` scans during elaboration on functions with hundreds or thousands of relocations. -/
@[expose] def CodeRelocsSimAdj (id₁ : AtomId) (pl₁ : LinkPlacement)
    (id₂ : AtomId) (pl₂ : LinkPlacement) :
    List RelocSite → List RelocSite → Prop
  | [], [] => True
  | r₁ :: rs₁, r₂ :: rs₂ =>
    r₁.offset = r₂.offset ∧
    r₁.kind = r₂.kind ∧
    r₁.addend = r₂.addend ∧
    pl₁.targetBase r₁.target = pl₂.targetBase r₂.target ∧
    (match isBranch26Kind r₁.kind with
     | true => pl₁.isUndefWeakTarget r₁.target = pl₂.isUndefWeakTarget r₂.target
     | false => True) ∧
    (match isGotRelocKind r₁.kind with
     | true => pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target
     | false => True) ∧
    (match isBranch26Kind r₁.kind with
     | true => pl₁.veneerAt id₁ r₁.offset = pl₂.veneerAt id₂ r₂.offset
     | false => True) ∧
    (match isRelaxPairHeadKind r₁.kind, rs₁, rs₂ with
     | true, r₁' :: _, r₂' :: _ =>
       match Nat.beq r₂'.offset (r₂.offset + 4) with
       | true => (r₁.target == r₁'.target) = (r₂.target == r₂'.target)
       | false => True
     | _, _, _ => True) ∧
    CodeRelocsSimAdj id₁ pl₁ id₂ pl₂ rs₁ rs₂
  | _, _ => False

private theorem relocsStrictAsc4_of_sim_adj {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} :
    ∀ {rs₁ rs₂ : List RelocSite},
      CodeRelocsSimAdj id₁ pl₁ id₂ pl₂ rs₁ rs₂ →
      relocsStrictAsc4 rs₂ = true →
      relocsStrictAsc4 rs₁ = true
  | [], [], _, _ => rfl
  | [_], [_], _, _ => rfl
  | r₁ :: r₁' :: t₁, r₂ :: r₂' :: t₂,
      ⟨hoff, _, _, _, _, _, _, _, hrest⟩, hsort => by
    simp only [relocsStrictAsc4, Bool.and_eq_true] at hsort ⊢
    have hoff' : r₁'.offset = r₂'.offset := hrest.1
    refine ⟨by rw [hoff, hoff']; exact hsort.1, relocsStrictAsc4_of_sim_adj hrest hsort.2⟩
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
  | [_], _ :: _ :: _, ⟨_, _, _, _, _, _, _, _, h⟩, _ => False.elim h
  | _ :: _ :: _, [_], ⟨_, _, _, _, _, _, _, _, h⟩, _ => False.elim h

private theorem relocSiteAt_eq_none_of_lt {off : Nat} :
    ∀ {rs : List RelocSite}, relocsStrictAsc4 rs = true →
      (∀ r, rs.head? = some r → off < r.offset) →
      relocSiteAt rs off = none
  | [], _, _ => rfl
  | [r], _, hlt => by
    unfold relocSiteAt
    have h : off < r.offset := hlt r rfl
    have hne : (r.offset == off) = false := beq_false_of_ne (by omega)
    simp [hne]
  | r₁ :: r₂ :: rs, hsort, hlt => by
    simp only [relocsStrictAsc4, Bool.and_eq_true, Nat.ble_eq] at hsort
    have h1 : off < r₁.offset := hlt r₁ rfl
    have hne : (r₁.offset == off) = false := beq_false_of_ne (by omega)
    unfold relocSiteAt
    simp only [List.find?_cons, hne]
    exact relocSiteAt_eq_none_of_lt hsort.2 (fun r hr => by
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      omega)

private theorem relocSiteAt_append_of_pfx_lt {off : Nat} :
    ∀ {pfx suf : List RelocSite}, (∀ r ∈ pfx, r.offset < off) →
      relocSiteAt (pfx ++ suf) off = relocSiteAt suf off
  | [], _, _ => rfl
  | r :: pfx, suf, hlt => by
    have hr : r.offset < off := hlt r (List.mem_cons_self ..)
    have hne : (r.offset == off) = false := beq_false_of_ne (by omega)
    unfold relocSiteAt
    simp only [List.cons_append, List.find?_cons, hne]
    exact relocSiteAt_append_of_pfx_lt (fun x hx => hlt x (List.mem_cons_of_mem _ hx))

private theorem relocsStrictAsc4_head_lt_mem :
    ∀ {r : RelocSite} {t : List RelocSite},
      relocsStrictAsc4 (r :: t) = true → ∀ s ∈ t, r.offset < s.offset
  | _, [], _, _, hmem => nomatch hmem
  | r₁, r₂ :: t, hsort, s, hmem => by
    simp only [relocsStrictAsc4, Bool.and_eq_true, Nat.ble_eq] at hsort
    cases List.mem_cons.mp hmem with
    | inl heq => subst heq; omega
    | inr htail =>
      have h2 := relocsStrictAsc4_head_lt_mem hsort.2 s htail
      omega

private theorem codeRelocsSim_of_adj_aux {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} :
    ∀ {pfx₁ suf₁ pfx₂ suf₂ : List RelocSite},
      (∀ r ∈ pfx₁, ∀ s ∈ suf₁, r.offset < s.offset) →
      (∀ r ∈ pfx₂, ∀ s ∈ suf₂, r.offset < s.offset) →
      relocsStrictAsc4 suf₂ = true →
      CodeRelocsSimAdj id₁ pl₁ id₂ pl₂ suf₁ suf₂ →
      CodeRelocsSim id₁ pl₁ id₂ pl₂ (pfx₁ ++ suf₁) (pfx₂ ++ suf₂) suf₁ suf₂
  | _, [], _, [], _, _, _, _ => trivial
  | _, [], _, _ :: _, _, _, _, h => False.elim h
  | _, _ :: _, _, [], _, _, _, h => False.elim h
  | pfx₁, r₁ :: t₁, pfx₂, r₂ :: t₂, hpfx₁, hpfx₂, hsort₂, hadj => by
    have hsort₁ : relocsStrictAsc4 (r₁ :: t₁) = true :=
      relocsStrictAsc4_of_sim_adj hadj hsort₂
    rcases hadj with ⟨hoff, hkind, hadd, htgt, hwk, hgot, hven, hnext, hrest⟩
    have hrelNext : relaxNextTargetEq (pfx₁ ++ r₁ :: t₁) (pfx₂ ++ r₂ :: t₂) r₁ r₂ := by
      unfold relaxNextTargetEq
      have hp1 : relocSiteAt (pfx₁ ++ r₁ :: t₁) (r₁.offset + 4) = relocSiteAt t₁ (r₁.offset + 4) := by
        rw [relocSiteAt_append_of_pfx_lt (fun x hx => by
          have := hpfx₁ x hx r₁ (List.mem_cons_self ..); omega)]
        unfold relocSiteAt
        have hne : (r₁.offset == r₁.offset + 4) = false := beq_false_of_ne (by omega)
        simp [hne]
      have hp2 : relocSiteAt (pfx₂ ++ r₂ :: t₂) (r₂.offset + 4) = relocSiteAt t₂ (r₂.offset + 4) := by
        rw [relocSiteAt_append_of_pfx_lt (fun x hx => by
          have := hpfx₂ x hx r₂ (List.mem_cons_self ..); omega)]
        unfold relocSiteAt
        have hne : (r₂.offset == r₂.offset + 4) = false := beq_false_of_ne (by omega)
        simp [hne]
      rw [hp1, hp2]
      cases hk : isRelaxPairHeadKind r₁.kind
      · trivial
      · cases t₁ with
        | nil =>
          cases t₂ with
          | nil => trivial
          | cons _ _ => exact False.elim hrest
        | cons r₁' u₁ =>
          cases t₂ with
          | nil => exact False.elim hrest
          | cons r₂' u₂ =>
            simp only [relocsStrictAsc4, Bool.and_eq_true, Nat.ble_eq] at hsort₁ hsort₂
            have hoff' : r₁'.offset = r₂'.offset := hrest.1
            cases hbeq : Nat.beq r₂'.offset (r₂.offset + 4)
            · have hne2 : r₂'.offset ≠ r₂.offset + 4 := by
                intro heq; rw [heq, Nat.beq_refl] at hbeq; cases hbeq
              have hnone1 : relocSiteAt (r₁' :: u₁) (r₁.offset + 4) = none :=
                relocSiteAt_eq_none_of_lt hsort₁.2 (fun r hr => by
                  simp only [List.head?_cons, Option.some.injEq] at hr; subst hr; omega)
              have hnone2 : relocSiteAt (r₂' :: u₂) (r₂.offset + 4) = none :=
                relocSiteAt_eq_none_of_lt hsort₂.2 (fun r hr => by
                  simp only [List.head?_cons, Option.some.injEq] at hr; subst hr; omega)
              simp only [hnone1, hnone2]
            · have heq2 : r₂'.offset = r₂.offset + 4 := Nat.eq_of_beq_eq_true hbeq
              have heq1 : r₁'.offset = r₁.offset + 4 := by omega
              have hsome1 : relocSiteAt (r₁' :: u₁) (r₁.offset + 4) = some r₁' := by
                unfold relocSiteAt; simp [heq1]
              have hsome2 : relocSiteAt (r₂' :: u₂) (r₂.offset + 4) = some r₂' := by
                unfold relocSiteAt; simp [heq2]
              simp only [hsome1, hsome2]
              simp only [hk, hbeq] at hnext
              exact hnext
    have hsort₂_tail : relocsStrictAsc4 t₂ = true := by
      cases t₂ with
      | nil => rfl
      | cons r₂' u₂ =>
        simp only [relocsStrictAsc4, Bool.and_eq_true] at hsort₂
        exact hsort₂.2
    have hrec := codeRelocsSim_of_adj_aux
      (pfx₁ := pfx₁ ++ [r₁]) (suf₁ := t₁) (pfx₂ := pfx₂ ++ [r₂]) (suf₂ := t₂)
      (fun x hx s hs => by
        cases List.mem_append.mp hx with
        | inl h1 => exact hpfx₁ x h1 s (List.mem_cons_of_mem _ hs)
        | inr h2 =>
          simp only [List.mem_singleton] at h2; subst h2
          exact relocsStrictAsc4_head_lt_mem hsort₁ s hs)
      (fun x hx s hs => by
        cases List.mem_append.mp hx with
        | inl h1 => exact hpfx₂ x h1 s (List.mem_cons_of_mem _ hs)
        | inr h2 =>
          simp only [List.mem_singleton] at h2; subst h2
          exact relocsStrictAsc4_head_lt_mem hsort₂ s hs)
      hsort₂_tail hrest
    simp only [List.append_assoc, List.singleton_append] at hrec
    exact ⟨hoff, hkind, hadd, htgt, hwk, hgot, hven, hrelNext, hrec⟩

theorem codeRelocsSim_of_adj {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {rs₁ rs₂ : List RelocSite}
    (hsort : relocsStrictAsc4 rs₂ = true)
    (hadj : CodeRelocsSimAdj id₁ pl₁ id₂ pl₂ rs₁ rs₂) :
    CodeRelocsSim id₁ pl₁ id₂ pl₂ rs₁ rs₂ rs₁ rs₂ :=
  codeRelocsSim_of_adj_aux (pfx₁ := []) (pfx₂ := [])
    (fun _ h => nomatch h) (fun _ h => nomatch h) hsort hadj

theorem fastCodeAtomRealizesSlice_of_sim_adj {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hsort : relocsStrictAsc4 rs₂ = true)
    (hrel : CodeRelocsSimAdj atom.id pl₁ id₂ pl₂ atom.relocs rs₂)
    (h : fastCodeAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    codeAtomRealizesSlice atom pl₁ slice = true :=
  fastCodeAtomRealizesSlice_of_sim hbase (codeRelocsSim_of_adj hsort hrel) h

theorem fastCheckCodeAtomWithLoads_of_sim_adj {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hsort : relocsStrictAsc4 rs₂ = true)
    (hrel : CodeRelocsSimAdj atom.id pl₁ id₂ pl₂ atom.relocs rs₂)
    (h : fastCheckCodeAtomWithLoads loads fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl₁ slice = true :=
  fastCheckCodeAtomWithLoads_of_sim hv hbase (codeRelocsSim_of_adj hsort hrel) h

theorem fastCheckPhdrSliceCodeAtom_of_sim_adj {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hsort : relocsStrictAsc4 rs₂ = true)
    (hrel : CodeRelocsSimAdj atom.id pl₁ id₂ pl₂ atom.relocs rs₂)
    (h : fastCheckPhdrSliceCodeAtom hdrBytes fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl₁ slice = true :=
  fastCheckPhdrSliceCodeAtom_of_sim hbase (codeRelocsSim_of_adj hsort hrel) h


/-! ## 4. `noDeadSymTarget` / `noDeadSymRelocs` Backward-Compatible Lemmas -/

theorem noDeadSymTarget_sym_of_bytes {dead : List String} {deadBytes : List (List UInt8)}
    {s : String} {bs : List UInt8} {weak : Bool}
    (hdead : StrBytesListEq dead deadBytes)
    (hs : s.toByteArray.data.toList = bs)
    (hnot : u8BytesListContains bs deadBytes = false) :
    noDeadSymTarget dead (.sym s weak) = true := by
  unfold noDeadSymTarget
  dsimp only
  rw [list_contains_str_of_bytes hs hdead, hnot]
  rfl

theorem noDeadSymRelocs_nil (dead : List String) : noDeadSymRelocs dead [] = true :=
  noDeadSymRelocsFor_nil arm64RelocArch dead

theorem noDeadSymRelocs_cons {dead : List String} {r : RelocSite} {rs : List RelocSite}
    (hr : noDeadSymTarget dead r.target = true)
    (hrs : noDeadSymRelocs dead rs = true) :
    noDeadSymRelocs dead (r :: rs) = true :=
  noDeadSymRelocsFor_cons hr hrs

end

end AtomSep.ObjLink
