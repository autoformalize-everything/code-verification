/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.Types
public import ProofLib.Object.ElfSliceCore
public import ProofLib.Object.ElfSliceRelocCore
public import Arm64.Trusted.Process.Loader
public meta import ProofLib.Object.ElfSliceRelocCore

/-!
# Soundness Bridges for `AtomSep.ObjLink` ELF64 Slice & Relocation Checkers (`ProofLib.Object.ElfSlice`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.Object`, kernel-checked theorems).
- **Purpose & Key Exports**: Bridges the fast computable `Bool` checkers in `ProofLib.Object.Types`
  to `Arm64.Process.ElfImage.parse` and `Arm64.Process.ElfImage.loadState` (`phdrMapsFileSlice_sound`,
  `phdrMapsFileSlice_rx_sound`, `phdrMapsFileSlice_ro_sound`, `phdrMapsFileSlice_ro_strict_sound`,
  `phdrMapsFileSlice_rw_sound`, `checkPhdrBssDataAtom_sound`, `checkPhdrSliceCodeAtom_sound`,
  `checkPhdrSliceRODataAtom_sound`), per-offset instruction-word extraction theorems for
  `codeAtomRealizesSlice` (`codeAtomRealizesSlice_adrpAdd`, `codeAtomRealizesSlice_gotPair`,
  `codeAtomRealizesSlice_noReloc`, `codeAtomRealizesSlice_singleReloc`), data-atom and veneer
  realization lemmas (`dataAtomRealizesSlice_reloc`, `dataAtomRealizesSlice_byte`,
  `dataAtomRealizesSlice_noRelocs`, `veneerRealizesSlice_sound`), and
  interval disjointness (`rangesDisjointIn_sound`, `rangesDisjointIn_addr_ne`).
-/

public section

namespace AtomSep.ObjLink

/-! ## 1–2. ISA-Agnostic Interval Disjointness & AArch64 `PT_LOAD` Soundness Wrappers -/

private theorem arm64_loadState_memLoaded {img : Arm64.Process.ElfImage}
    {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
    (hload : img.loadState inputs = Except.ok s0) :
    ElfMemLoadedFor Arm64.Process.arm64ElfCfg img inputs s0.mem := by
  unfold Arm64.Process.ElfImage.loadState at hload
  cases hnwf : img.WellFormed
  · simp [hnwf, Bind.bind, Except.bind] at hload
  · cases hdirs : (inputs.dirs.any (fun d => Arm64.hasLeadingSlash d || Arm64.hasDotDot d))
    · cases hfiles : (inputs.files.any (fun (p, bs) =>
          Arm64.hasLeadingSlash p || Arm64.hasDotDot p ||
            !decide (bs.length ≤ Arm64.MAX_LFS_FILESIZE)))
      · simp only [hnwf, hdirs, hfiles, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
        cases hstk : Arm64.Process.buildInitialStack img inputs with
        | error _ => simp [hstk, Bind.bind, Except.bind] at hload
        | ok pair =>
          rcases pair with ⟨sp, stackRegion⟩
          simp only [hstk, Bind.bind, Except.bind, pure, Except.pure] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          exact ⟨hnwf, stackRegion, _, _, by rw [← hs0]⟩
      · simp [hnwf, hdirs, hfiles, Bind.bind, Except.bind] at hload
    · simp [hnwf, hdirs, Bind.bind, Except.bind] at hload

/-- Any slice validated by `phdrMapsFileSlice` against a parsed `ElfImage` has exact length `len`. -/
theorem phdrMapsFileSlice_slice_length {elfBytes : List (BitVec 8)} {img : Arm64.Process.ElfImage}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64}
    {len wantFlags forbidFlags : Nat}
    (hparse : Arm64.Process.ElfImage.parse elfBytes = Except.ok img)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true) :
    slice.length = len :=
  phdrMapsFileSlice_slice_length_for (eMachine := 183) hparse hhdr hslice hcheck

/-- General soundness of `phdrMapsFileSlice` against `ElfImage.parse` and `ElfImage.loadState`. -/
theorem phdrMapsFileSlice_sound {elfBytes : List (BitVec 8)} {img : Arm64.Process.ElfImage}
    {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64}
    {len wantFlags forbidFlags : Nat}
    (hparse : Arm64.Process.ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    s0.mem.readBytes vaddr len = slice ∧
    ∃ pFlags : Nat,
      (pFlags &&& wantFlags) = wantFlags ∧
      (pFlags &&& forbidFlags) = 0 ∧
      ∀ (i : Nat) (hi : i < len),
        let a := vaddr + BitVec.ofNat 64 i
        s0.mem.perm a = some
          { r := (pFlags &&& 4) != 0
            w := (pFlags &&& 2) != 0
            x := (pFlags &&& 1) != 0 } ∧
        s0.mem.isLazyFree a = false ∧
        s0.mem.read8 a = slice[i]'(by
          rw [phdrMapsFileSlice_slice_length hparse hhdr hslice hcheck]; exact hi) :=
  phdrMapsFileSlice_sound_for (eMachine := 183) hparse (arm64_loadState_memLoaded hload)
    hhdr hslice hcheck

/-- RX (`PF_R | PF_X`, non-`PF_W`: `wantFlags = 5, forbidFlags = 2`) soundness of `phdrMapsFileSlice`. -/
theorem phdrMapsFileSlice_rx_sound {elfBytes : List (BitVec 8)} {img : Arm64.Process.ElfImage}
    {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : Arm64.Process.ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2 = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    s0.mem.readBytes vaddr len = slice ∧
    ∀ (i : Nat) (hi : i < len),
      let a := vaddr + BitVec.ofNat 64 i
      s0.mem.perm a = some .rx ∧
      s0.mem.isLazyFree a = false ∧
      s0.mem.read8 a = slice[i]'(by
        have := (phdrMapsFileSlice_sound hparse hload hhdr hslice hcheck).2.1
        omega) :=
  phdrMapsFileSlice_rx_sound_for (eMachine := 183) hparse (arm64_loadState_memLoaded hload)
    hhdr hslice hcheck

/-- Read-only (`PF_R`, non-`PF_W`: `wantFlags = 4, forbidFlags = 2`) soundness of `phdrMapsFileSlice`,
    covering both dedicated `PF_R` segments (`Perm.ro`) and `--no-rosegment` `PF_R | PF_X` segments (`Perm.rx`). -/
theorem phdrMapsFileSlice_ro_sound {elfBytes : List (BitVec 8)} {img : Arm64.Process.ElfImage}
    {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : Arm64.Process.ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 4 2 = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    s0.mem.readBytes vaddr len = slice ∧
    ∀ (i : Nat) (hi : i < len),
      let a := vaddr + BitVec.ofNat 64 i
      (s0.mem.perm a = some .ro ∨ s0.mem.perm a = some .rx) ∧
      s0.mem.Frozen a ∧
      s0.mem.isLazyFree a = false ∧
      s0.mem.read8 a = slice[i]'(by
        have := (phdrMapsFileSlice_sound hparse hload hhdr hslice hcheck).2.1
        omega) :=
  phdrMapsFileSlice_ro_sound_for (eMachine := 183) hparse (arm64_loadState_memLoaded hload)
    hhdr hslice hcheck

/-- Strict `PF_R` (`wantFlags = 4, forbidFlags = 3`, excluding `PF_W | PF_X`) soundness of `phdrMapsFileSlice`. -/
theorem phdrMapsFileSlice_ro_strict_sound {elfBytes : List (BitVec 8)} {img : Arm64.Process.ElfImage}
    {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : Arm64.Process.ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 4 3 = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    s0.mem.readBytes vaddr len = slice ∧
    ∀ (i : Nat) (hi : i < len),
      let a := vaddr + BitVec.ofNat 64 i
      s0.mem.perm a = some .ro ∧
      s0.mem.isLazyFree a = false ∧
      s0.mem.read8 a = slice[i]'(by
        have := (phdrMapsFileSlice_sound hparse hload hhdr hslice hcheck).2.1
        omega) :=
  phdrMapsFileSlice_ro_strict_sound_for (eMachine := 183) hparse (arm64_loadState_memLoaded hload)
    hhdr hslice hcheck

/-- RW (`PF_R | PF_W`, non-`PF_X`: `wantFlags = 6, forbidFlags = 1`) soundness of `phdrMapsFileSlice`. -/
theorem phdrMapsFileSlice_rw_sound {elfBytes : List (BitVec 8)} {img : Arm64.Process.ElfImage}
    {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : Arm64.Process.ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 6 1 = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    s0.mem.readBytes vaddr len = slice ∧
    ∀ (i : Nat) (hi : i < len),
      let a := vaddr + BitVec.ofNat 64 i
      s0.mem.perm a = some .rw ∧
      s0.mem.isLazyFree a = false ∧
      s0.mem.read8 a = slice[i]'(by
        have := (phdrMapsFileSlice_sound hparse hload hhdr hslice hcheck).2.1
        omega) :=
  phdrMapsFileSlice_rw_sound_for (eMachine := 183) hparse (arm64_loadState_memLoaded hload)
    hhdr hslice hcheck

/-- Soundness of `checkPhdrBssDataAtom` against `ElfImage.parse` and `ElfImage.loadState`:
    every byte of the `.bss` atom is mapped `Perm.rw`, non-`lazyFree`, and zero-initialized. -/
theorem checkPhdrBssDataAtom_sound {elfBytes : List (BitVec 8)} {img : Arm64.Process.ElfImage}
    {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat} {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : Arm64.Process.ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hcheck : checkPhdrBssDataAtom hdrBytes atom pl = true) :
    let base := pl.atomAddr atom.id
    base.toNat + atom.size ≤ img.brkStart.toNat ∧
    base.toNat % Nat.max atom.align 1 = 0 ∧
    s0.mem.readBytes base atom.size = List.replicate atom.size 0#8 ∧
    ∀ (i : Nat), i < atom.size →
      let a := base + BitVec.ofNat 64 i
      s0.mem.perm a = some .rw ∧
      s0.mem.isLazyFree a = false ∧
      s0.mem.read8 a = 0#8 :=
  checkPhdrBssDataAtomFor_sound hparse (arm64_loadState_memLoaded hload) hhdr hcheck

/-! ## 3. Per-Offset Instruction Extraction (`codeAtomRealizesSlice`) -/

private theorem drop_drop_eq {α : Type} : ∀ (a b : Nat) (xs : List α),
    (xs.drop a).drop b = xs.drop (a + b)
  | 0, _, _ => by simp only [List.drop_zero, Nat.zero_add]
  | _ + 1, _, [] => by simp only [List.drop_nil]
  | a + 1, b, _ :: xs => by
    simp only [List.drop_succ_cons, Nat.succ_add]
    exact drop_drop_eq a b xs

private theorem word32OfBytesLE_drop_zero (xs : List (BitVec 8)) (off : Nat) :
    Arm64.word32OfBytesLE (xs.drop off) 0 = Arm64.word32OfBytesLE xs off := by
  simpa only [Nat.add_zero] using word32OfBytesLE_drop xs off 0

/-- Equivalence between computable `branchInRangeBV` and `Arm64.Obj.BranchInRange`. -/
theorem branchInRangeBV_iff (place target : BitVec 64) :
    branchInRangeBV place target = true ↔ Arm64.Obj.BranchInRange place target := by
  unfold branchInRangeBV inSigned Arm64.Obj.BranchInRange
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

/-- Equivalence between computable `adrpInRangeBV` and `Arm64.Obj.AdrpInRange`. -/
theorem adrpInRangeBV_iff (place target : BitVec 64) :
    adrpInRangeBV place target = true ↔ Arm64.Obj.AdrpInRange place target := by
  unfold adrpInRangeBV inSigned Arm64.Obj.AdrpInRange
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Equivalence between computable `adrInRangeBV` and `Arm64.Obj.AdrInRange`. -/
theorem adrInRangeBV_iff (place target : BitVec 64) :
    adrInRangeBV place target = true ↔ Arm64.Obj.AdrInRange place target := by
  unfold adrInRangeBV inSigned Arm64.Obj.AdrInRange
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Equivalence between computable `lo12AlignedBV` and `Arm64.Obj.Lo12Aligned`. -/
theorem lo12AlignedBV_iff (scale : Nat) (target : BitVec 64) :
    lo12AlignedBV scale target = true ↔ Arm64.Obj.Lo12Aligned scale target := by
  unfold lo12AlignedBV Arm64.Obj.Lo12Aligned
  simp only [beq_iff_eq]

/-- Equivalence between computable `imm19InRangeBV` and `Arm64.Obj.Imm19InRange`. -/
theorem imm19InRangeBV_iff (place target : BitVec 64) :
    imm19InRangeBV place target = true ↔ Arm64.Obj.Imm19InRange place target := by
  unfold imm19InRangeBV inSigned Arm64.Obj.Imm19InRange
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

/-- Equivalence between computable `tstbr14InRangeBV` and `Arm64.Obj.TstBr14InRange`. -/
theorem tstbr14InRangeBV_iff (place target : BitVec 64) :
    tstbr14InRangeBV place target = true ↔ Arm64.Obj.TstBr14InRange place target := by
  unfold tstbr14InRangeBV inSigned Arm64.Obj.TstBr14InRange
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

/-- Equivalence between computable `prel32InRangeBV` and `Arm64.Obj.Prel32InRange`. -/
theorem prel32InRangeBV_iff (place target : BitVec 64) :
    prel32InRangeBV place target = true ↔ Arm64.Obj.Prel32InRange place target := by
  unfold prel32InRangeBV inSigned Arm64.Obj.Prel32InRange
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Equivalence between computable `tlsIeInRangeBV` and `Arm64.Obj.TlsIeInRange`. -/
theorem tlsIeInRangeBV_iff (target : BitVec 64) :
    tlsIeInRangeBV target = true ↔ Arm64.Obj.TlsIeInRange target := by
  unfold tlsIeInRangeBV Arm64.Obj.tlsIeInRange Arm64.Obj.TlsIeInRange
  simp only [decide_eq_true_eq]

/-- Any `RelocSite` returned by `relocSiteAt relocs off` belongs to `relocs` at offset `off`. -/
theorem relocSiteAt_some {relocs : List RelocSite} {off : Nat} {r : RelocSite}
    (h : relocSiteAt relocs off = some r) : r ∈ relocs ∧ r.offset = off :=
  relocSiteAtFor_some (arch := arm64RelocArch) h

/-- Unpack `relaxableAdrpAddAt atom off = some (rd, r1)` into its `off` and `off + 4` relocations. -/
theorem relaxableAdrpAddAt_some {atom : CodeAtom} {off : Nat} {rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableAdrpAddAt atom off = some (rd, r1)) :
    relocSiteAt atom.relocs off = some r1 ∧
    r1.kind = .adrpHi21 ∧
    ∃ r2, relocSiteAt atom.relocs (off + 4) = some r2 ∧
      r2.kind = .addLo12 ∧ r1.target = r2.target ∧ r1.addend = r2.addend := by
  unfold relaxableAdrpAddAt at h
  cases hr1 : relocSiteAt atom.relocs off with
  | none => rw [hr1] at h; cases h
  | some r1' =>
    rw [hr1] at h
    dsimp only at h
    cases hk1 : (r1'.kind != .adrpHi21)
    · rw [hk1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr2 : relocSiteAt atom.relocs (off + 4) with
      | none => rw [hr2] at h; cases h
      | some r2 =>
        rw [hr2] at h
        dsimp only at h
        split at h
        · rename_i hcond
          injection h with hpair
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hcond
          have hk1_eq : r1'.kind = .adrpHi21 := bne_eq_false_iff_eq.mp hk1
          exact ⟨rfl, hk1_eq, r2, rfl, hcond.1, hcond.2.1, hcond.2.2.1⟩
        · cases h
    · rw [hk1] at h
      simp only [↓reduceIte] at h
      cases h

/-- Unpack `relaxableGotPairAt atom off = some (rd, r1)` into its `off` and `off + 4` relocations. -/
theorem relaxableGotPairAt_some {atom : CodeAtom} {off : Nat} {rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableGotPairAt atom off = some (rd, r1)) :
    relocSiteAt atom.relocs off = some r1 ∧
    r1.kind = .adrGotPage ∧
    r1.addend = 0 ∧
    ∃ r2, relocSiteAt atom.relocs (off + 4) = some r2 ∧
      r2.kind = .ld64GotLo12Nc ∧ r1.target = r2.target ∧ r2.addend = 0 := by
  unfold relaxableGotPairAt at h
  cases hr1 : relocSiteAt atom.relocs off with
  | none => rw [hr1] at h; cases h
  | some r1' =>
    rw [hr1] at h
    dsimp only at h
    cases hk1 : (r1'.kind != .adrGotPage || r1'.addend != 0)
    · rw [hk1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr2 : relocSiteAt atom.relocs (off + 4) with
      | none => rw [hr2] at h; cases h
      | some r2 =>
        rw [hr2] at h
        dsimp only at h
        split at h
        · rename_i hcond
          injection h with hpair
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hcond
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hk1
          exact ⟨rfl, hk1.1, hk1.2, r2, rfl, hcond.1, hcond.2.1, hcond.2.2.1⟩
        · cases h
    · rw [hk1] at h
      simp only [↓reduceIte] at h
      cases h

/-- Unpack `relaxableTlsIePairAt atom off = some (rd, r1)` into its `off` and `off + 4` relocations. -/
theorem relaxableTlsIePairAt_some {atom : CodeAtom} {off : Nat} {rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableTlsIePairAt atom off = some (rd, r1)) :
    relocSiteAt atom.relocs off = some r1 ∧
    r1.kind = .tlsieAdrGottprelPage21 ∧
    r1.addend = 0 ∧
    ∃ r2, relocSiteAt atom.relocs (off + 4) = some r2 ∧
      r2.kind = .tlsieLd64GottprelLo12Nc ∧ r1.target = r2.target ∧ r2.addend = 0 := by
  unfold relaxableTlsIePairAt at h
  cases hr1 : relocSiteAt atom.relocs off with
  | none => rw [hr1] at h; cases h
  | some r1' =>
    rw [hr1] at h
    dsimp only at h
    cases hk1 : (r1'.kind != .tlsieAdrGottprelPage21 || r1'.addend != 0)
    · rw [hk1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr2 : relocSiteAt atom.relocs (off + 4) with
      | none => rw [hr2] at h; cases h
      | some r2 =>
        rw [hr2] at h
        dsimp only at h
        split at h
        · rename_i hcond
          injection h with hpair
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hcond
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hk1
          exact ⟨rfl, hk1.1, hk1.2, r2, rfl, hcond.1, hcond.2.1, hcond.2.2.1⟩
        · cases h
    · rw [hk1] at h
      simp only [↓reduceIte] at h
      cases h

/-- Computable check whether `off` is the second word (`off' + 4`) of a relaxable 2-instruction pair. -/
@[expose] def isRelaxableSecondWord (atom : CodeAtom) (off : Nat) : Bool :=
  decide (4 ≤ off) &&
    ((relaxableAdrpAddAt atom (off - 4)).isSome ||
      (relaxableGotPairAt atom (off - 4)).isSome ||
      (relaxableTlsIePairAt atom (off - 4)).isSome)

/-- Computable check whether `off` belongs to either word of a relaxable 2-instruction pair. -/
@[expose] def isInRelaxablePair (atom : CodeAtom) (off : Nat) : Bool :=
  (relaxableAdrpAddAt atom off).isSome ||
  (relaxableGotPairAt atom off).isSome ||
  (relaxableTlsIePairAt atom off).isSome ||
  isRelaxableSecondWord atom off

/-- Characterization of `isInRelaxablePair atom off = false`. -/
theorem isInRelaxablePair_eq_false_iff (atom : CodeAtom) (off : Nat) :
    isInRelaxablePair atom off = false ↔
      relaxableAdrpAddAt atom off = none ∧
      relaxableGotPairAt atom off = none ∧
      relaxableTlsIePairAt atom off = none ∧
      isRelaxableSecondWord atom off = false := by
  unfold isInRelaxablePair
  simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, and_assoc]

private theorem isRelaxableSecondWord_reloc {atom : CodeAtom} {off : Nat}
    (h : isRelaxableSecondWord atom off = true) :
    ∃ r2, relocSiteAt atom.relocs off = some r2 ∧
      (r2.kind = .addLo12 ∨ r2.kind = .ld64GotLo12Nc ∨ r2.kind = .tlsieLd64GottprelLo12Nc) := by
  unfold isRelaxableSecondWord at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hge, hpair⟩ := h
  have hoff_eq : (off - 4) + 4 = off := by omega
  rcases hpair with (hadrp | hgot) | htls
  · cases hp : relaxableAdrpAddAt atom (off - 4) with
    | none => rw [hp] at hadrp; cases hadrp
    | some p =>
      obtain ⟨_, _, r2, hr2, hk2, _, _⟩ := relaxableAdrpAddAt_some hp
      rw [hoff_eq] at hr2
      exact ⟨r2, hr2, Or.inl hk2⟩
  · cases hp : relaxableGotPairAt atom (off - 4) with
    | none => rw [hp] at hgot; cases hgot
    | some p =>
      obtain ⟨_, _, _, r2, hr2, hk2, _, _⟩ := relaxableGotPairAt_some hp
      rw [hoff_eq] at hr2
      exact ⟨r2, hr2, Or.inr (Or.inl hk2)⟩
  · cases hp : relaxableTlsIePairAt atom (off - 4) with
    | none => rw [hp] at htls; cases htls
    | some p =>
      obtain ⟨_, _, _, r2, hr2, hk2, _, _⟩ := relaxableTlsIePairAt_some hp
      rw [hoff_eq] at hr2
      exact ⟨r2, hr2, Or.inr (Or.inr hk2)⟩

/-- The first word of a `relaxableAdrpAddAt` pair is never the second word of an earlier pair. -/
theorem isRelaxableSecondWord_false_of_adrpAdd {atom : CodeAtom} {off : Nat}
    {rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableAdrpAddAt atom off = some (rd, r1)) :
    isRelaxableSecondWord atom off = false := by
  cases hs : isRelaxableSecondWord atom off
  · rfl
  · obtain ⟨hr1, hk1, _⟩ := relaxableAdrpAddAt_some h
    obtain ⟨r2, hr2, hk2⟩ := isRelaxableSecondWord_reloc hs
    rw [hr1] at hr2
    injection hr2 with heq
    subst heq
    rcases hk2 with h2 | h2 | h2 <;> rw [hk1] at h2 <;> cases h2

/-- The first word of a `relaxableGotPairAt` pair is never the second word of an earlier pair. -/
theorem isRelaxableSecondWord_false_of_gotPair {atom : CodeAtom} {off : Nat}
    {rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableGotPairAt atom off = some (rd, r1)) :
    isRelaxableSecondWord atom off = false := by
  cases hs : isRelaxableSecondWord atom off
  · rfl
  · obtain ⟨hr1, hk1, _⟩ := relaxableGotPairAt_some h
    obtain ⟨r2, hr2, hk2⟩ := isRelaxableSecondWord_reloc hs
    rw [hr1] at hr2
    injection hr2 with heq
    subst heq
    rcases hk2 with h2 | h2 | h2 <;> rw [hk1] at h2 <;> cases h2

/-- The first word of a `relaxableTlsIePairAt` pair is never the second word of an earlier pair. -/
theorem isRelaxableSecondWord_false_of_tlsIePair {atom : CodeAtom} {off : Nat}
    {rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableTlsIePairAt atom off = some (rd, r1)) :
    isRelaxableSecondWord atom off = false := by
  cases hs : isRelaxableSecondWord atom off
  · rfl
  · obtain ⟨hr1, hk1, _⟩ := relaxableTlsIePairAt_some h
    obtain ⟨r2, hr2, hk2⟩ := isRelaxableSecondWord_reloc hs
    rw [hr1] at hr2
    injection hr2 with heq
    subst heq
    rcases hk2 with h2 | h2 | h2 <;> rw [hk1] at h2 <;> cases h2

/-- An offset with `relocSiteAt atom.relocs off = none` is never part of any relaxable pair. -/
theorem not_inRelaxablePair_of_noReloc {atom : CodeAtom} {off : Nat}
    (hnone : relocSiteAt atom.relocs off = none) :
    relaxableAdrpAddAt atom off = none ∧
    relaxableGotPairAt atom off = none ∧
    relaxableTlsIePairAt atom off = none ∧
    isRelaxableSecondWord atom off = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt; rw [hnone]
  · unfold relaxableGotPairAt; rw [hnone]
  · unfold relaxableTlsIePairAt; rw [hnone]
  · cases hs : isRelaxableSecondWord atom off
    · rfl
    · obtain ⟨r2, hr2, _⟩ := isRelaxableSecondWord_reloc hs
      rw [hnone] at hr2
      cases hr2

/-- Alignment, length, address-space bound, and relocation-site invariants of `codeAtomRealizesSlice`. -/
theorem codeAtomRealizesSlice_bounds {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (h : codeAtomRealizesSlice atom pl slice = true) :
    atom.bytes.length % 4 = 0 ∧
    slice.length = atom.bytes.length ∧
    (pl.atomAddr atom.id).toNat % Nat.max atom.align 4 = 0 ∧
    (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 48 ∧
    ∀ r ∈ atom.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ atom.bytes.length := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro r hr
  exact h.2.2.2.2.1 r hr

private def CodeWordExtracted (atom : CodeAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) (off : Nat) : Prop :=
  let base := pl.atomAddr atom.id
  let pc := base + BitVec.ofNat 64 off
  let w0 := Arm64.word32OfBytesLE atom.bytes off
  let wElf0 := Arm64.word32OfBytesLE slice off
  match relaxableAdrpAddAt atom off with
  | some (rd, r1) =>
    let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
    let wElf1 := Arm64.word32OfBytesLE slice (off + 4)
    let t := pl.resolveTarget r1.target r1.addend
    (Arm64.Obj.AdrpInRange pc t ∧
      wElf0 = Arm64.Obj.adrpWord w0 pc t ∧
      wElf1 = Arm64.Obj.lo12Word 0 w1 t) ∨
    (Arm64.Obj.AdrInRange (pc + 4#64) t ∧
      wElf0 = nopWord ∧
      wElf1 = Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) t)
  | none =>
    match relaxableGotPairAt atom off with
    | some (rd, r1) =>
      let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
      let wElf1 := Arm64.word32OfBytesLE slice (off + 4)
      let s := pl.targetBase r1.target
      let g := pl.gotSlot r1.target
      (Arm64.Obj.AdrpInRange pc g ∧
        Arm64.Obj.Lo12Aligned 3 g ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc g ∧
        wElf1 = Arm64.Obj.lo12Word 3 w1 g) ∨
      (Arm64.Obj.AdrpInRange pc s ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc s ∧
        wElf1 = Arm64.Obj.lo12Word 0 (Arm64.Obj.ldrToAddWord w1) s) ∨
      (Arm64.Obj.AdrInRange (pc + 4#64) s ∧
        wElf0 = nopWord ∧
        wElf1 = Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) s)
    | none =>
      match relaxableTlsIePairAt atom off with
      | some (_rd, r1) =>
        let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
        let wElf1 := Arm64.word32OfBytesLE slice (off + 4)
        let s := pl.targetBase r1.target
        let g := pl.gotSlot r1.target
        (g ≠ 0#64 ∧
          Arm64.Obj.AdrpInRange pc g ∧
          Arm64.Obj.Lo12Aligned 3 g ∧
          wElf0 = Arm64.Obj.adrpWord w0 pc g ∧
          wElf1 = Arm64.Obj.lo12Word 3 w1 g) ∨
        (Arm64.Obj.TlsIeInRange s ∧
          wElf0 = Arm64.Obj.tlsieMovzWord w0 s ∧
          wElf1 = Arm64.Obj.tlsieMovkWord w1 s)
      | none =>
        match relocSiteAt atom.relocs off with
        | none => wElf0 = w0
        | some r => singleRelocRealizesWord atom.id pl pc off w0 wElf0 r = true

private theorem codeAtomRealizesWords_extract (atom : CodeAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8))
    (hrelocs : ∀ r ∈ atom.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ atom.bytes.length) :
    ∀ (n cur off : Nat),
      cur % 4 = 0 →
      cur + 4 * n = atom.bytes.length →
      cur ≤ off →
      off % 4 = 0 →
      off + 4 ≤ atom.bytes.length →
      (cur < off → isRelaxableSecondWord atom off = false) →
      codeAtomRealizesWords atom pl (pl.atomAddr atom.id) n cur
        (atom.bytes.drop cur) (slice.drop cur) = true →
      CodeWordExtracted atom pl slice off
  | 0, cur, off, _, hlen, hcur_le, _, hoff_le, _, _ => by omega
  | 1, cur, off, hcur_align, hlen, hcur_le, hoff_align, hoff_le, _, hwords => by
    have hoff_eq : off = cur := by omega
    subst hoff_eq
    have hn_adrp : relaxableAdrpAddAt atom off = none := by
      cases hp : relaxableAdrpAddAt atom off with
      | none => rfl
      | some p =>
        obtain ⟨_, _, r2, hr2, _, _, _⟩ := relaxableAdrpAddAt_some hp
        obtain ⟨hmem2, hoff2⟩ := relocSiteAt_some hr2
        have hb2 := (hrelocs r2 hmem2).2
        omega
    have hn_got : relaxableGotPairAt atom off = none := by
      cases hp : relaxableGotPairAt atom off with
      | none => rfl
      | some p =>
        obtain ⟨_, _, _, r2, hr2, _, _, _⟩ := relaxableGotPairAt_some hp
        obtain ⟨hmem2, hoff2⟩ := relocSiteAt_some hr2
        have hb2 := (hrelocs r2 hmem2).2
        omega
    have hn_tls : relaxableTlsIePairAt atom off = none := by
      cases hp : relaxableTlsIePairAt atom off with
      | none => rfl
      | some p =>
        obtain ⟨_, _, _, r2, hr2, _, _, _⟩ := relaxableTlsIePairAt_some hp
        obtain ⟨hmem2, hoff2⟩ := relocSiteAt_some hr2
        have hb2 := (hrelocs r2 hmem2).2
        omega
    unfold codeAtomRealizesWords at hwords
    dsimp only at hwords
    rw [word32OfBytesLE_drop_zero, word32OfBytesLE_drop_zero] at hwords
    unfold CodeWordExtracted
    dsimp only
    rw [hn_adrp, hn_got, hn_tls]
    cases hrel : relocSiteAt atom.relocs off with
    | none =>
      rw [hrel] at hwords
      exact beq_iff_eq.mp hwords
    | some r =>
      rw [hrel] at hwords
      exact hwords
  | k' + 2, cur, off, hcur_align, hlen, hcur_le, hoff_align, hoff_le, hnot2, hwords => by
    unfold codeAtomRealizesWords at hwords
    dsimp only at hwords
    rw [word32OfBytesLE_drop_zero, word32OfBytesLE_drop_zero] at hwords
    cases hadrp : relaxableAdrpAddAt atom cur with
    | some pair =>
      rcases pair with ⟨rd, r1⟩
      rw [hadrp] at hwords
      dsimp only at hwords
      rw [word32OfBytesLE_drop, word32OfBytesLE_drop, drop_drop_eq, drop_drop_eq] at hwords
      simp only [Bool.and_eq_true] at hwords
      obtain ⟨hpair_ok, htail⟩ := hwords
      by_cases heq : off = cur
      · subst heq
        unfold CodeWordExtracted
        dsimp only
        rw [hadrp]
        dsimp only
        simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc, beq_iff_eq,
          adrpInRangeBV_iff, adrInRangeBV_iff] at hpair_ok
        exact hpair_ok
      · have hne4 : off ≠ cur + 4 := by
          intro h4
          have hfalse := hnot2 (by omega)
          rw [h4] at hfalse
          unfold isRelaxableSecondWord at hfalse
          have hsub : (cur + 4) - 4 = cur := by omega
          have hge4 : 4 ≤ cur + 4 := by omega
          rw [decide_eq_true hge4, hsub, hadrp] at hfalse
          cases hfalse
        exact codeAtomRealizesWords_extract atom pl slice hrelocs k' (cur + 8) off
          (by omega) (by omega) (by omega) hoff_align hoff_le
          (fun hgt => hnot2 (by omega)) htail
    | none =>
      rw [hadrp] at hwords
      dsimp only at hwords
      cases hgot : relaxableGotPairAt atom cur with
      | some pair =>
        rcases pair with ⟨rd, r1⟩
        rw [hgot] at hwords
        dsimp only at hwords
        rw [word32OfBytesLE_drop, word32OfBytesLE_drop, drop_drop_eq, drop_drop_eq] at hwords
        simp only [Bool.and_eq_true] at hwords
        obtain ⟨hpair_ok, htail⟩ := hwords
        by_cases heq : off = cur
        · subst heq
          unfold CodeWordExtracted
          dsimp only
          rw [hadrp, hgot]
          dsimp only
          simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc, or_assoc, beq_iff_eq,
            adrpInRangeBV_iff, lo12AlignedBV_iff, adrInRangeBV_iff] at hpair_ok
          exact hpair_ok
        · have hne4 : off ≠ cur + 4 := by
            intro h4
            have hfalse := hnot2 (by omega)
            rw [h4] at hfalse
            unfold isRelaxableSecondWord at hfalse
            have hsub : (cur + 4) - 4 = cur := by omega
            have hge4 : 4 ≤ cur + 4 := by omega
            rw [decide_eq_true hge4, hsub, hadrp, hgot] at hfalse
            cases hfalse
          exact codeAtomRealizesWords_extract atom pl slice hrelocs k' (cur + 8) off
            (by omega) (by omega) (by omega) hoff_align hoff_le
            (fun hgt => hnot2 (by omega)) htail
      | none =>
        rw [hgot] at hwords
        dsimp only at hwords
        cases htls : relaxableTlsIePairAt atom cur with
        | some pair =>
          rcases pair with ⟨rd, r1⟩
          rw [htls] at hwords
          dsimp only at hwords
          rw [word32OfBytesLE_drop, word32OfBytesLE_drop, drop_drop_eq, drop_drop_eq] at hwords
          simp only [Bool.and_eq_true] at hwords
          obtain ⟨hpair_ok, htail⟩ := hwords
          by_cases heq : off = cur
          · subst heq
            unfold CodeWordExtracted
            dsimp only
            rw [hadrp, hgot, htls]
            dsimp only
            simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc, beq_iff_eq, bne_iff_ne,
              adrpInRangeBV_iff, lo12AlignedBV_iff, tlsIeInRangeBV_iff] at hpair_ok
            exact hpair_ok
          · have hne4 : off ≠ cur + 4 := by
              intro h4
              have hfalse := hnot2 (by omega)
              rw [h4] at hfalse
              unfold isRelaxableSecondWord at hfalse
              have hsub : (cur + 4) - 4 = cur := by omega
              have hge4 : 4 ≤ cur + 4 := by omega
              rw [decide_eq_true hge4, hsub, hadrp, hgot, htls] at hfalse
              cases hfalse
            exact codeAtomRealizesWords_extract atom pl slice hrelocs k' (cur + 8) off
              (by omega) (by omega) (by omega) hoff_align hoff_le
              (fun hgt => hnot2 (by omega)) htail
        | none =>
          rw [htls] at hwords
          dsimp only at hwords
          rw [drop_drop_eq, drop_drop_eq] at hwords
          simp only [Bool.and_eq_true] at hwords
          obtain ⟨hword_ok, htail⟩ := hwords
          by_cases heq : off = cur
          · subst heq
            unfold CodeWordExtracted
            dsimp only
            rw [hadrp, hgot, htls]
            cases hrel : relocSiteAt atom.relocs off with
            | none =>
              rw [hrel] at hword_ok
              exact beq_iff_eq.mp hword_ok
            | some r =>
              rw [hrel] at hword_ok
              exact hword_ok
          · exact codeAtomRealizesWords_extract atom pl slice hrelocs (k' + 1) (cur + 4) off
              (by omega) (by omega) (by omega) hoff_align hoff_le
              (fun hgt => hnot2 (by omega)) htail

private theorem codeAtomRealizesSlice_extract {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnot2 : isRelaxableSecondWord atom off = false) :
    CodeWordExtracted atom pl slice off := by
  obtain ⟨hlen4, _, _, _, hrelocs⟩ := codeAtomRealizesSlice_bounds hreal
  unfold codeAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hwords := hreal.2.2.2.2.2
  exact codeAtomRealizesWords_extract atom pl slice hrelocs (atom.bytes.length / 4) 0 off
    (by omega) (by omega) (by omega) hoff_align hoff_bound (fun _ => hnot2)
    (by simpa only [List.drop_zero] using hwords)

/-- Per-offset instruction-pair characterization when `relaxableAdrpAddAt atom off = some (rd, r1)`:
    `slice` realizes either unrelaxed `ADRP + ADD` or `ld.lld`-relaxed `NOP + ADR`. -/
theorem codeAtomRealizesSlice_adrpAdd {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {rd : BitVec 32} {r1 : RelocSite}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hpair : relaxableAdrpAddAt atom off = some (rd, r1)) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let w0 := Arm64.word32OfBytesLE atom.bytes off
    let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
    let wElf0 := Arm64.word32OfBytesLE slice off
    let wElf1 := Arm64.word32OfBytesLE slice (off + 4)
    let t := pl.resolveTarget r1.target r1.addend
    off % 4 = 0 ∧
    off + 8 ≤ atom.bytes.length ∧
    ((Arm64.Obj.AdrpInRange pc t ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc t ∧
        wElf1 = Arm64.Obj.lo12Word 0 w1 t) ∨
      (Arm64.Obj.AdrInRange (pc + 4#64) t ∧
        wElf0 = nopWord ∧
        wElf1 = Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) t)) := by
  dsimp only
  obtain ⟨_, _, _, _, hrelocs⟩ := codeAtomRealizesSlice_bounds hreal
  obtain ⟨hr1, _, r2, hr2, _, _, _⟩ := relaxableAdrpAddAt_some hpair
  obtain ⟨hmem1, hoff1⟩ := relocSiteAt_some hr1
  obtain ⟨hmem2, hoff2⟩ := relocSiteAt_some hr2
  have hb1 := hrelocs r1 hmem1
  have hb2 := hrelocs r2 hmem2
  have hoff_align : off % 4 = 0 := by omega
  have hoff_bound8 : off + 8 ≤ atom.bytes.length := by omega
  have hnot2 := isRelaxableSecondWord_false_of_adrpAdd hpair
  have hext := codeAtomRealizesSlice_extract hreal hoff_align (by omega) hnot2
  unfold CodeWordExtracted at hext
  dsimp only at hext
  rw [hpair] at hext
  exact ⟨hoff_align, hoff_bound8, hext⟩

/-- Per-offset instruction-pair characterization when `relaxableGotPairAt atom off = some (rd, r1)`:
    `slice` realizes unrelaxed `ADRP + LDR` (GOT), relaxed `ADRP + ADD`, or relaxed `NOP + ADR`. -/
theorem codeAtomRealizesSlice_gotPair {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {rd : BitVec 32} {r1 : RelocSite}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hpair : relaxableGotPairAt atom off = some (rd, r1)) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let w0 := Arm64.word32OfBytesLE atom.bytes off
    let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
    let wElf0 := Arm64.word32OfBytesLE slice off
    let wElf1 := Arm64.word32OfBytesLE slice (off + 4)
    let s := pl.targetBase r1.target
    let g := pl.gotSlot r1.target
    off % 4 = 0 ∧
    off + 8 ≤ atom.bytes.length ∧
    ((Arm64.Obj.AdrpInRange pc g ∧
        Arm64.Obj.Lo12Aligned 3 g ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc g ∧
        wElf1 = Arm64.Obj.lo12Word 3 w1 g) ∨
      (Arm64.Obj.AdrpInRange pc s ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc s ∧
        wElf1 = Arm64.Obj.lo12Word 0 (Arm64.Obj.ldrToAddWord w1) s) ∨
      (Arm64.Obj.AdrInRange (pc + 4#64) s ∧
        wElf0 = nopWord ∧
        wElf1 = Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) s)) := by
  dsimp only
  obtain ⟨_, _, _, _, hrelocs⟩ := codeAtomRealizesSlice_bounds hreal
  obtain ⟨hr1, _, _, r2, hr2, _, _, _⟩ := relaxableGotPairAt_some hpair
  obtain ⟨hmem1, hoff1⟩ := relocSiteAt_some hr1
  obtain ⟨hmem2, hoff2⟩ := relocSiteAt_some hr2
  have hb1 := hrelocs r1 hmem1
  have hb2 := hrelocs r2 hmem2
  have hoff_align : off % 4 = 0 := by omega
  have hoff_bound8 : off + 8 ≤ atom.bytes.length := by omega
  have hnot2 := isRelaxableSecondWord_false_of_gotPair hpair
  have hext := codeAtomRealizesSlice_extract hreal hoff_align (by omega) hnot2
  unfold CodeWordExtracted at hext
  dsimp only at hext
  have hn_adrp : relaxableAdrpAddAt atom off = none := by
    cases hp : relaxableAdrpAddAt atom off with
    | none => rfl
    | some p =>
      obtain ⟨hr1', hk1', _⟩ := relaxableAdrpAddAt_some hp
      obtain ⟨hr1_got, hk1_got, _⟩ := relaxableGotPairAt_some hpair
      rw [hr1_got] at hr1'
      injection hr1' with heq
      subst heq
      rw [hk1_got] at hk1'
      cases hk1'
  rw [hn_adrp, hpair] at hext
  exact ⟨hoff_align, hoff_bound8, hext⟩

/-- Per-offset instruction-pair characterization when `relaxableTlsIePairAt atom off = some (rd, r1)`:
    `slice` realizes either unrelaxed `ADRP + LDR` (GOTTPREL) or IE->LE `MOVZ + MOVK`. -/
theorem codeAtomRealizesSlice_tlsIePair {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {rd : BitVec 32} {r1 : RelocSite}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hpair : relaxableTlsIePairAt atom off = some (rd, r1)) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let w0 := Arm64.word32OfBytesLE atom.bytes off
    let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
    let wElf0 := Arm64.word32OfBytesLE slice off
    let wElf1 := Arm64.word32OfBytesLE slice (off + 4)
    let s := pl.targetBase r1.target
    let g := pl.gotSlot r1.target
    off % 4 = 0 ∧
    off + 8 ≤ atom.bytes.length ∧
    ((g ≠ 0#64 ∧
        Arm64.Obj.AdrpInRange pc g ∧
        Arm64.Obj.Lo12Aligned 3 g ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc g ∧
        wElf1 = Arm64.Obj.lo12Word 3 w1 g) ∨
      (Arm64.Obj.TlsIeInRange s ∧
        wElf0 = Arm64.Obj.tlsieMovzWord w0 s ∧
        wElf1 = Arm64.Obj.tlsieMovkWord w1 s)) := by
  dsimp only
  obtain ⟨_, _, _, _, hrelocs⟩ := codeAtomRealizesSlice_bounds hreal
  obtain ⟨hr1, hk1_tls, _, r2, hr2, _, _, _⟩ := relaxableTlsIePairAt_some hpair
  obtain ⟨hmem1, hoff1⟩ := relocSiteAt_some hr1
  obtain ⟨hmem2, hoff2⟩ := relocSiteAt_some hr2
  have hb1 := hrelocs r1 hmem1
  have hb2 := hrelocs r2 hmem2
  have hoff_align : off % 4 = 0 := by omega
  have hoff_bound8 : off + 8 ≤ atom.bytes.length := by omega
  have hnot2 := isRelaxableSecondWord_false_of_tlsIePair hpair
  have hext := codeAtomRealizesSlice_extract hreal hoff_align (by omega) hnot2
  unfold CodeWordExtracted at hext
  dsimp only at hext
  have hn_adrp : relaxableAdrpAddAt atom off = none := by
    cases hp : relaxableAdrpAddAt atom off with
    | none => rfl
    | some p =>
      obtain ⟨hr1', hk1', _⟩ := relaxableAdrpAddAt_some hp
      rw [hr1] at hr1'; injection hr1' with heq; subst heq
      rw [hk1_tls] at hk1'; cases hk1'
  have hn_got : relaxableGotPairAt atom off = none := by
    cases hp : relaxableGotPairAt atom off with
    | none => rfl
    | some p =>
      obtain ⟨hr1', hk1', _⟩ := relaxableGotPairAt_some hp
      rw [hr1] at hr1'; injection hr1' with heq; subst heq
      rw [hk1_tls] at hk1'; cases hk1'
  rw [hn_adrp, hn_got, hpair] at hext
  exact ⟨hoff_align, hoff_bound8, hext⟩

/-- Per-offset literal-word preservation when `relocSiteAt atom.relocs off = none`
    (automatically disjoint from any relaxable pair). -/
theorem codeAtomRealizesSlice_noReloc {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none) :
    Arm64.word32OfBytesLE slice off = Arm64.word32OfBytesLE atom.bytes off := by
  obtain ⟨hn_adrp, hn_got, hn_tls, hnot2⟩ := not_inRelaxablePair_of_noReloc hnone
  have hext := codeAtomRealizesSlice_extract hreal hoff_align hoff_bound hnot2
  unfold CodeWordExtracted at hext
  dsimp only at hext
  rw [hn_adrp, hn_got, hn_tls, hnone] at hext
  exact hext

/-- Propositional characterization of `singleRelocRealizesWord` in terms of `Arm64.Obj` predicates. -/
def SingleRelocProp (atomId : AtomId) (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf : BitVec 32) (r : RelocSite) : Prop :=
  let t := pl.resolveTarget r.target r.addend
  match r.kind with
  | .call26 | .jump26 =>
    if pl.isUndefWeakTarget r.target then
      wElf = Arm64.Obj.branchWord w0 pc (pc + 4#64) ∨ wElf = nopWord
    else
      let dest := (pl.veneerAt atomId off).getD t
      Arm64.Obj.BranchInRange pc dest ∧ wElf = Arm64.Obj.branchWord w0 pc dest
  | .adrpHi21 =>
    Arm64.Obj.AdrpInRange pc t ∧ wElf = Arm64.Obj.adrpWord w0 pc t
  | .adrpHi21Nc =>
    wElf = Arm64.Obj.adrpWord w0 pc t
  | .addLo12 | .ldst8Lo12 =>
    wElf = Arm64.Obj.lo12Word 0 w0 t
  | .ldst16Lo12 =>
    Arm64.Obj.Lo12Aligned 1 t ∧ wElf = Arm64.Obj.lo12Word 1 w0 t
  | .ldst32Lo12 =>
    Arm64.Obj.Lo12Aligned 2 t ∧ wElf = Arm64.Obj.lo12Word 2 w0 t
  | .ldst64Lo12 =>
    Arm64.Obj.Lo12Aligned 3 t ∧ wElf = Arm64.Obj.lo12Word 3 w0 t
  | .ldst128Lo12 =>
    Arm64.Obj.Lo12Aligned 4 t ∧ wElf = Arm64.Obj.lo12Word 4 w0 t
  | .condbr19 | .ldPrelLo19 =>
    Arm64.Obj.Imm19InRange pc t ∧ wElf = Arm64.Obj.imm19Word w0 pc t
  | .tstbr14 =>
    Arm64.Obj.TstBr14InRange pc t ∧ wElf = Arm64.Obj.tstbr14Word w0 pc t
  | .adrPrelLo21 =>
    Arm64.Obj.AdrInRange pc t ∧ wElf = Arm64.Obj.adrWord w0 pc t
  | .prel32 =>
    Arm64.Obj.Prel32InRange pc t ∧ wElf = (t - pc).setWidth 32
  | .adrGotPage =>
    let g := pl.gotSlot r.target
    Arm64.Obj.AdrpInRange pc g ∧ wElf = Arm64.Obj.adrpWord w0 pc g
  | .ld64GotLo12Nc =>
    let g := pl.gotSlot r.target
    Arm64.Obj.Lo12Aligned 3 g ∧ wElf = Arm64.Obj.lo12Word 3 w0 g
  | .tlsieAdrGottprelPage21 =>
    let g := pl.gotSlot r.target
    (g ≠ 0#64 ∧ Arm64.Obj.AdrpInRange pc g ∧ wElf = Arm64.Obj.adrpWord w0 pc g) ∨
      (Arm64.Obj.TlsIeInRange t ∧ wElf = Arm64.Obj.tlsieMovzWord w0 t)
  | .tlsieLd64GottprelLo12Nc =>
    let g := pl.gotSlot r.target
    (g ≠ 0#64 ∧ Arm64.Obj.Lo12Aligned 3 g ∧ wElf = Arm64.Obj.lo12Word 3 w0 g) ∨
      (Arm64.Obj.TlsIeInRange t ∧ wElf = Arm64.Obj.tlsieMovkWord w0 t)
  | .abs64 | .abs32 =>
    False
  | other =>
    wElf = patchRelocWord other w0 pc t

/-- Equivalence between computable `singleRelocRealizesWord` and propositional `SingleRelocProp`. -/
theorem singleRelocRealizesWord_iff (atomId : AtomId) (pl : LinkPlacement) (pc : BitVec 64)
    (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite) :
    singleRelocRealizesWord atomId pl pc off w0 wElf r = true ↔
      SingleRelocProp atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord SingleRelocProp
  dsimp only
  cases r.kind with
  | call26 | jump26 =>
    cases pl.isUndefWeakTarget r.target
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq]
    · simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq]
  | adrpHi21 | adrGotPage =>
    simp only [Bool.and_eq_true, adrpInRangeBV_iff, beq_iff_eq]
  | ldst16Lo12 | ldst32Lo12 | ldst64Lo12 | ldst128Lo12 | ld64GotLo12Nc =>
    simp only [Bool.and_eq_true, lo12AlignedBV_iff, beq_iff_eq]
  | tlsieAdrGottprelPage21 =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc, bne_iff_ne, adrpInRangeBV_iff,
      tlsIeInRangeBV_iff, beq_iff_eq]
  | tlsieLd64GottprelLo12Nc =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc, bne_iff_ne, lo12AlignedBV_iff,
      tlsIeInRangeBV_iff, beq_iff_eq]
  | condbr19 | ldPrelLo19 =>
    simp only [Bool.and_eq_true, imm19InRangeBV_iff, beq_iff_eq]
  | tstbr14 =>
    simp only [Bool.and_eq_true, tstbr14InRangeBV_iff, beq_iff_eq]
  | adrPrelLo21 =>
    simp only [Bool.and_eq_true, adrInRangeBV_iff, beq_iff_eq]
  | prel32 =>
    simp only [Bool.and_eq_true, prel32InRangeBV_iff, beq_iff_eq]
  | abs64 | abs32 =>
    simp only [Bool.false_eq_true]
  | adrpHi21Nc | addLo12 | ldst8Lo12 | tlsdescAdrPage21 | tlsdescLd64Lo12 | tlsdescAddLo12
  | tlsdescCall | tlsleAddTprelHi12
  | tlsleAddTprelLo12 | tlsleAddTprelLo12Nc | tlsleLdst8TprelLo12Nc | tlsleLdst16TprelLo12Nc
  | tlsleLdst32TprelLo12Nc | tlsleLdst64TprelLo12Nc | tlsleLdst128TprelLo12Nc
  | tlsleMovwTprelG1 | tlsleMovwTprelG1Nc | tlsleMovwTprelG0 | tlsleMovwTprelG0Nc =>
    simp only [beq_iff_eq]

/-- Per-offset single-relocation characterization when `relocSiteAt atom.relocs off = some r`
    and `off` is not part of a relaxable 2-instruction pair. -/
theorem codeAtomRealizesSlice_singleReloc {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {r : RelocSite}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hnot_pair : isInRelaxablePair atom off = false) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let w0 := Arm64.word32OfBytesLE atom.bytes off
    let wElf := Arm64.word32OfBytesLE slice off
    off % 4 = 0 ∧
    off + 4 ≤ atom.bytes.length ∧
    singleRelocRealizesWord atom.id pl pc off w0 wElf r = true ∧
    SingleRelocProp atom.id pl pc off w0 wElf r := by
  dsimp only
  obtain ⟨_, _, _, _, hrelocs⟩ := codeAtomRealizesSlice_bounds hreal
  obtain ⟨hmem, hoff_eq⟩ := relocSiteAt_some hrel
  have hb := hrelocs r hmem
  have hoff_align : off % 4 = 0 := by omega
  have hoff_bound : off + 4 ≤ atom.bytes.length := by omega
  obtain ⟨hn_adrp, hn_got, hn_tls, hnot2⟩ := (isInRelaxablePair_eq_false_iff atom off).mp hnot_pair
  have hext := codeAtomRealizesSlice_extract hreal hoff_align hoff_bound hnot2
  unfold CodeWordExtracted at hext
  dsimp only at hext
  rw [hn_adrp, hn_got, hn_tls, hrel] at hext
  exact ⟨hoff_align, hoff_bound, hext, (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mp hext⟩

/-! ## 4. Data-Atom, Veneer, & Combined `checkPhdrSlice*` Soundness -/

private theorem phdrMapsFileSlice_take_exact {hdrBytes : List (BitVec 8)}
    {nHdr fileOff : Nat} {vaddr : BitVec 64} {len wf ff : Nat}
    (h : phdrMapsFileSlice hdrBytes nHdr fileOff vaddr len wf ff = true) :
    hdrBytes.length ≥ 64 + 56 * nHdr ∧
    phdrMapsFileSlice (hdrBytes.take (64 + 56 * nHdr)) nHdr fileOff vaddr len wf ff = true :=
  phdrMapsFileSlice_take_exact_for (eMachine := 183) h

/-- Soundness of the combined `checkPhdrSliceCodeAtom` witness checker against `ElfImage.parse`
    and `ElfImage.loadState`. -/
theorem checkPhdrSliceCodeAtom_sound {elfBytes : List (BitVec 8)} {img : Arm64.Process.ElfImage}
    {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : Arm64.Process.ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.bytes.length)
    (hcheck : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    let base := pl.atomAddr atom.id
    base.toNat + atom.bytes.length ≤ img.brkStart.toNat ∧
    base.toNat % Nat.max atom.align 4 = 0 ∧
    atom.bytes.length % 4 = 0 ∧
    slice.length = atom.bytes.length ∧
    codeAtomRealizesSlice atom pl slice = true ∧
    (∀ r ∈ atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.isUndefWeakTarget r.target = false →
      pl.veneerAt atom.id r.offset = none) ∧
    s0.mem.readBytes base atom.bytes.length = slice ∧
    ∀ (i : Nat) (hi : i < atom.bytes.length),
      let a := base + BitVec.ofNat 64 i
      s0.mem.perm a = some .rx ∧
      s0.mem.isLazyFree a = false ∧
      s0.mem.read8 a = slice[i]'(by
        have := (codeAtomRealizesSlice_bounds (by
          unfold checkPhdrSliceCodeAtom at hcheck
          simp only [Bool.and_eq_true] at hcheck
          exact hcheck.2)).2.1
        omega) := by
  dsimp only
  unfold checkPhdrSliceCodeAtom at hcheck
  simp only [Bool.and_eq_true, and_assoc] at hcheck
  obtain ⟨hnoven, hphdr, hreal⟩ := hcheck
  obtain ⟨hlen4, hslice_len, halign, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  obtain ⟨hhdr_len, hphdr_exact⟩ := phdrMapsFileSlice_take_exact hphdr
  let nHdr := Arm64.Process.listReadU16LE hdrBytes 56
  have htake_eq : hdrBytes.take (64 + 56 * nHdr) = elfBytes.take (64 + 56 * nHdr) := by
    have hhdr_len' : (elfBytes.take (64 + 56 * ePhnum)).length ≥ 64 + 56 * nHdr := by
      rw [← hhdr]; exact hhdr_len
    have hle : 64 + 56 * nHdr ≤ 64 + 56 * ePhnum := by
      rw [List.length_take] at hhdr_len'
      omega
    rw [hhdr, List.take_take, Nat.min_eq_left hle]
  obtain ⟨hbrk, _, hrb, hpt⟩ :=
    phdrMapsFileSlice_rx_sound hparse hload htake_eq hslice hphdr_exact
  have hnoven' : ∀ r ∈ atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.isUndefWeakTarget r.target = false →
      pl.veneerAt atom.id r.offset = none := by
    simp only [Bool.not_eq_true', List.any_eq_false] at hnoven
    intro r hr hkind hweak
    have hr_ok := hnoven r hr
    cases hven : pl.veneerAt atom.id r.offset with
    | none => rfl
    | some v =>
      rcases hkind with hcall | hjump
      · rw [hcall, hweak, hven] at hr_ok
        exact False.elim (hr_ok rfl)
      · rw [hjump, hweak, hven] at hr_ok
        exact False.elim (hr_ok rfl)
  exact ⟨hbrk, halign, hlen4, hslice_len, hreal, hnoven', hrb, hpt⟩

/-- Alignment, length, and address-space bounds extracted from `dataAtomRealizesSlice`. -/
theorem dataAtomRealizesSlice_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (h : dataAtomRealizesSlice atom pl slice = true) :
    slice.length = atom.size ∧
    (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
    (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 :=
  dataAtomRealizesSliceFor_bounds (dataAtomRealizesSlice_eq_for atom pl slice ▸ h)

/-- When `atom.relocs = []`, `dataAtomRealizesSlice` implies every byte of `slice` equals
    `atom.bytes.getD i 0#8` (raw initializers zero-padded to `atom.size`). -/
theorem dataAtomRealizesSlice_noRelocs {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hnorel : atom.relocs = []) :
    slice.length = atom.size ∧
    ∀ (i : Nat) (hi : i < atom.size),
      slice[i]'(by rw [(dataAtomRealizesSlice_bounds hreal).1]; exact hi) =
        atom.bytes.getD i 0#8 :=
  dataAtomRealizesSliceFor_noRelocs (dataAtomRealizesSlice_eq_for atom pl slice ▸ hreal) hnorel

/-- When `atom.relocs = []` and `atom.bytes.length = atom.size`, `slice = atom.bytes`. -/
theorem dataAtomRealizesSlice_noRelocs_eq {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hnorel : atom.relocs = [])
    (hlen : atom.bytes.length = atom.size) :
    slice = atom.bytes :=
  dataAtomRealizesSliceFor_noRelocs_eq (dataAtomRealizesSlice_eq_for atom pl slice ▸ hreal) hnorel hlen

/-- Soundness of the combined `checkPhdrSliceRODataAtom` witness checker against `ElfImage.parse`
    and `ElfImage.loadState`. -/
theorem checkPhdrSliceRODataAtom_sound {elfBytes : List (BitVec 8)} {img : Arm64.Process.ElfImage}
    {inputs : Arm64.Process.ProcessInputs} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : Arm64.Process.ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.size)
    (hcheck : checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    let base := pl.atomAddr atom.id
    atom.kind.isReadOnly = true ∧
    base.toNat + atom.size ≤ img.brkStart.toNat ∧
    base.toNat % Nat.max atom.align 1 = 0 ∧
    slice.length = atom.size ∧
    dataAtomRealizesSlice atom pl slice = true ∧
    s0.mem.readBytes base atom.size = slice ∧
    ∀ (i : Nat) (hi : i < atom.size),
      let a := base + BitVec.ofNat 64 i
      (s0.mem.perm a = some .ro ∨ s0.mem.perm a = some .rx) ∧
      s0.mem.Frozen a ∧
      s0.mem.isLazyFree a = false ∧
      s0.mem.read8 a = slice[i]'(by
        have := (dataAtomRealizesSlice_bounds (by
          rw [dataAtomRealizesSlice_eq_for]
          unfold checkPhdrSliceRODataAtom checkPhdrSliceRODataAtomFor at hcheck
          simp only [Bool.and_eq_true] at hcheck
          exact hcheck.2)).1
        omega) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    checkPhdrSliceRODataAtomFor_sound hparse (arm64_loadState_memLoaded hload) hhdr hslice hcheck
  exact ⟨h1, h2, h3, h4, (dataAtomRealizesSlice_eq_for atom pl slice).trans h5, h6, h7⟩

/-- Byte width of a supported data-section relocation (`8` for `.abs64`, `4` for `.abs32`/`.prel32`). -/
abbrev dataRelocWidth : Arm64.Obj.RelocKind → Nat :=
  dataRelocWidthFor arm64RelocArch

/-- Computable check whether byte offset `off` lies strictly inside an earlier data relocation in `atom`. -/
abbrev isInsideDataReloc (atom : ObjDataAtom) (off : Nat) : Bool :=
  isInsideDataRelocFor arm64RelocArch atom off

/-- Propositional characterization of a data-section relocation `r` at `off`. -/
def DataRelocProp (atom : ObjDataAtom) (pl : LinkPlacement) (slice : List (BitVec 8))
    (off : Nat) (r : RelocSite) : Prop :=
  let t := pl.resolveTarget r.target r.addend
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  match r.kind with
  | .abs64 =>
    off + 8 ≤ atom.size ∧ (slice.drop off).take 8 = Arm64.leBytes64 t
  | .abs32 =>
    off + 4 ≤ atom.size ∧ (slice.drop off).take 4 = Arm64.leBytes32 (t.setWidth 32)
  | .prel32 =>
    off + 4 ≤ atom.size ∧
    Arm64.Obj.Prel32InRange pc t ∧
    (slice.drop off).take 4 = Arm64.leBytes32 ((t - pc).setWidth 32)
  | _ => False

/-- Per-offset data-relocation extraction when `relocSiteAt atom.relocs off = some r`
    and `off` does not lie strictly inside an earlier multi-byte data relocation. -/
theorem dataAtomRealizesSlice_reloc {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {r : RelocSite}
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hoff : off < atom.size)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hnot_in : isInsideDataReloc atom off = false) :
    DataRelocProp atom pl slice off r := by
  have h := dataAtomRealizesSliceFor_reloc (arch := arm64RelocArch)
    (dataAtomRealizesSlice_eq_for atom pl slice ▸ hreal) hoff hrel hnot_in
  rcases r with ⟨_, kind, _, _⟩
  cases kind <;> exact h

/-- Per-offset raw-byte extraction when `relocSiteAt atom.relocs off = none`
    and `off` does not lie strictly inside an earlier multi-byte data relocation. -/
theorem dataAtomRealizesSlice_byte {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat}
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hoff : off < atom.size)
    (hnone : relocSiteAt atom.relocs off = none)
    (hnot_in : isInsideDataReloc atom off = false) :
    slice[off]'(by rw [(dataAtomRealizesSlice_bounds hreal).1]; exact hoff) =
      atom.bytes.getD off 0#8 :=
  dataAtomRealizesSliceFor_byte (arch := arm64RelocArch)
    (dataAtomRealizesSlice_eq_for atom pl slice ▸ hreal) hoff hnone hnot_in

/-- Soundness of `veneerRealizesSlice`: characterizes either an 8-byte-aligned 16-byte
    `__AArch64AbsLongThunk` or an in-range 4-byte `B targetAddr` trampoline. -/
theorem veneerRealizesSlice_sound {veneerAddr targetAddr : BitVec 64} {slice : List (BitVec 8)}
    (h : veneerRealizesSlice veneerAddr targetAddr slice = true) :
    (veneerAddr.toNat % 8 = 0 ∧ slice = absLongThunkBytes targetAddr) ∨
    (Arm64.Obj.BranchInRange veneerAddr targetAddr ∧
      slice = Arm64.leBytes32 (Arm64.Obj.branchWord 0x14000000#32 veneerAddr targetAddr)) := by
  unfold veneerRealizesSlice at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, branchInRangeBV_iff] at h
  exact h

/-! ## 5. Subrange Realization & Byte-Slice Bridges (`codeAtomRangeRealizesSlice`) -/

/-- On a full parent `CodeAtom` (`startOff ≤ endOff ≤ atom.bytes.length`), `rangeBytes` equals
    `(atom.bytes.drop startOff).take (endOff - startOff)`. -/
theorem CodeAtom.rangeBytes_of_full (atom : CodeAtom) {startOff endOff : Nat}
    (h1 : startOff ≤ endOff) (h2 : endOff ≤ atom.bytes.length) :
    atom.rangeBytes startOff endOff = (atom.bytes.drop startOff).take (endOff - startOff) :=
  codeRangeBytesFor_of_full arm64RelocArch atom h1 h2

/-- On a pre-sliced sub-atom (`atom.bytes.length = endOff - startOff` with `startOff ≤ endOff`),
    `rangeBytes` equals `atom.bytes`. -/
theorem CodeAtom.rangeBytes_of_presliced (atom : CodeAtom) {startOff endOff : Nat}
    (h1 : startOff ≤ endOff) (h2 : atom.bytes.length = endOff - startOff) :
    atom.rangeBytes startOff endOff = atom.bytes :=
  codeRangeBytesFor_of_presliced arm64RelocArch atom h1 h2

/-- On a full parent `CodeAtom`, `wordAtRange` at `off ∈ [startOff, endOff - 4]` reads `atom.bytes` at `off`. -/
@[simp] theorem wordAtRange_eq_word32OfBytesLE_of_full (atom : CodeAtom)
    {startOff endOff off : Nat}
    (hstart : startOff ≤ off) (hoff : off + 4 ≤ endOff) (hend : endOff ≤ atom.bytes.length) :
    atom.wordAtRange startOff endOff off = Arm64.word32OfBytesLE atom.bytes off :=
  wordAtRange_eq_word32OfBytesLE_of_full_for arm64RelocArch atom hstart hoff hend

/-- On a pre-sliced sub-atom (`atom.bytes.length = endOff - startOff`), `wordAtRange` reads
    `atom.bytes` at `off - startOff`. -/
@[simp] theorem wordAtRange_eq_word32OfBytesLE_of_presliced (atom : CodeAtom)
    {startOff endOff off : Nat}
    (h1 : startOff ≤ endOff) (h2 : atom.bytes.length = endOff - startOff) :
    atom.wordAtRange startOff endOff off = Arm64.word32OfBytesLE atom.bytes (off - startOff) :=
  wordAtRange_eq_word32OfBytesLE_of_presliced_for arm64RelocArch atom h1 h2

/-- Computable check that `[startOff, endOff)` is a 4-byte-aligned subrange of `atom` that does
    not split a 2-word `ADRP+ADD` or GOT relaxation pair at `startOff` or `endOff`. -/
@[expose] def validCodeSubrange (atom : CodeAtom) (startOff endOff : Nat) : Bool :=
  startOff % 4 == 0 &&
  endOff % 4 == 0 &&
  decide (startOff ≤ endOff ∧ endOff ≤ atom.bytes.length) &&
  !isRelaxableSecondWord atom startOff &&
  !isRelaxableSecondWord atom endOff

/-- Computable check that `sub` is a faithful range-sliced sub-atom of `parent` over
    `[startOff, endOff)` (sharing `parent.id`, matching `rangeBytes`, and preserving all
    relocations in `[startOff, endOff)`). -/
@[expose] def validSlicedSubAtom (parent sub : CodeAtom) (startOff endOff : Nat) : Bool :=
  validCodeSubrange parent startOff endOff &&
  decide (parent.id = sub.id) &&
  Nat.max parent.align 4 % Nat.max sub.align 4 == 0 &&
  sub.rangeBytes startOff endOff == (parent.bytes.drop startOff).take (endOff - startOff) &&
  parent.relocs.all (fun r =>
    decide (r.offset < startOff ∨ endOff ≤ r.offset) || relocSiteAt sub.relocs r.offset == some r) &&
  sub.relocs.all (fun r =>
    decide (r.offset < startOff ∨ endOff ≤ r.offset) || relocSiteAt parent.relocs r.offset == some r)

private theorem codeRangeRealizesWords_eq_codeAtomRealizesWords (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n cur : Nat) (sliceRest : List (BitVec 8)),
      codeRangeRealizesWords atom.id atom.relocs pl base n cur (atom.bytes.drop cur) sliceRest =
        codeAtomRealizesWords atom pl base n cur (atom.bytes.drop cur) sliceRest
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | k' + 2, cur, sliceRest => by
    unfold codeRangeRealizesWords codeAtomRealizesWords
    dsimp only
    have hw0 : Arm64.word32OfBytesLE (atom.bytes.drop cur) 0 = Arm64.word32OfBytesLE atom.bytes cur :=
      word32OfBytesLE_drop_zero atom.bytes cur
    have hw1 : Arm64.word32OfBytesLE (atom.bytes.drop cur) 4 = Arm64.word32OfBytesLE atom.bytes (cur + 4) :=
      word32OfBytesLE_drop atom.bytes cur 4
    have hadrp : relaxableAdrpAddWords atom.relocs cur
        (Arm64.word32OfBytesLE (atom.bytes.drop cur) 0)
        (Arm64.word32OfBytesLE (atom.bytes.drop cur) 4) = relaxableAdrpAddAt atom cur := by
      rw [hw0, hw1]; rfl
    have hgot : relaxableGotPairWords atom.relocs cur
        (Arm64.word32OfBytesLE (atom.bytes.drop cur) 0)
        (Arm64.word32OfBytesLE (atom.bytes.drop cur) 4) = relaxableGotPairAt atom cur := by
      rw [hw0, hw1]; rfl
    have htls : relaxableTlsIePairWords atom.relocs cur
        (Arm64.word32OfBytesLE (atom.bytes.drop cur) 0)
        (Arm64.word32OfBytesLE (atom.bytes.drop cur) 4) = relaxableTlsIePairAt atom cur := by
      rw [hw0, hw1]; rfl
    rw [hadrp, hgot, htls]
    cases relaxableAdrpAddAt atom cur with
    | some pair =>
      rcases pair with ⟨rd, r1⟩
      dsimp only
      rw [drop_drop_eq cur 8 atom.bytes,
          codeRangeRealizesWords_eq_codeAtomRealizesWords atom pl base k' (cur + 8)]
    | none =>
      dsimp only
      cases relaxableGotPairAt atom cur with
      | some pair =>
        rcases pair with ⟨rd, r1⟩
        dsimp only
        rw [drop_drop_eq cur 8 atom.bytes,
            codeRangeRealizesWords_eq_codeAtomRealizesWords atom pl base k' (cur + 8)]
      | none =>
        dsimp only
        cases relaxableTlsIePairAt atom cur with
        | some pair =>
          rcases pair with ⟨rd, r1⟩
          dsimp only
          rw [drop_drop_eq cur 8 atom.bytes,
              codeRangeRealizesWords_eq_codeAtomRealizesWords atom pl base k' (cur + 8)]
        | none =>
          dsimp only
          rw [drop_drop_eq cur 4 atom.bytes,
              codeRangeRealizesWords_eq_codeAtomRealizesWords atom pl base (k' + 1) (cur + 4)]

private theorem codeRangeRealizesWords_drop (atomId : AtomId) (relocs : List RelocSite)
    (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (m n cur : Nat) (atomRest sliceRest : List (BitVec 8)),
      m ≤ n →
      (0 < m → m < n →
        relaxableAdrpAddWords relocs (cur + 4 * m - 4)
          (Arm64.word32OfBytesLE atomRest (4 * m - 4))
          (Arm64.word32OfBytesLE atomRest (4 * m)) = none ∧
        relaxableGotPairWords relocs (cur + 4 * m - 4)
          (Arm64.word32OfBytesLE atomRest (4 * m - 4))
          (Arm64.word32OfBytesLE atomRest (4 * m)) = none ∧
        relaxableTlsIePairWords relocs (cur + 4 * m - 4)
          (Arm64.word32OfBytesLE atomRest (4 * m - 4))
          (Arm64.word32OfBytesLE atomRest (4 * m)) = none) →
      codeRangeRealizesWords atomId relocs pl base n cur atomRest sliceRest = true →
      codeRangeRealizesWords atomId relocs pl base (n - m) (cur + 4 * m)
        (atomRest.drop (4 * m)) (sliceRest.drop (4 * m)) = true
  | 0, n, cur, atomRest, sliceRest, _, _, hwords => by
    simpa using hwords
  | 1, 0, _, _, _, hle, _, _ => by omega
  | 1, 1, _, _, _, _, _, _ => rfl
  | 1, k' + 2, cur, atomRest, sliceRest, _, hsplit, hwords => by
    obtain ⟨hn_a, hn_g, hn_t⟩ := hsplit (by omega) (by omega)
    simp only [Nat.mul_one, Nat.sub_self, Nat.add_sub_cancel] at hn_a hn_g hn_t
    unfold codeRangeRealizesWords at hwords
    dsimp only at hwords
    rw [hn_a, hn_g, hn_t] at hwords
    dsimp only at hwords
    simp only [Bool.and_eq_true] at hwords
    simpa using hwords.2
  | m' + 2, 0, _, _, _, hle, _, _ => by omega
  | m' + 2, 1, _, _, _, hle, _, _ => by omega
  | m' + 2, k' + 2, cur, atomRest, sliceRest, hle, hsplit, hwords => by
    unfold codeRangeRealizesWords at hwords
    dsimp only at hwords
    cases ha : relaxableAdrpAddWords relocs cur
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
    | some pair =>
      rcases pair with ⟨rd, r1⟩
      rw [ha] at hwords
      simp only [Bool.and_eq_true] at hwords
      have ih := codeRangeRealizesWords_drop atomId relocs pl base m' k' (cur + 8)
        (atomRest.drop 8) (sliceRest.drop 8) (by omega)
        (fun hm1 hm2 => by
          have hs := hsplit (by omega) (by omega)
          rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
              show cur + 8 + 4 * m' - 4 = cur + 4 * (m' + 2) - 4 by omega,
              show 8 + (4 * m' - 4) = 4 * (m' + 2) - 4 by omega,
              show 8 + 4 * m' = 4 * (m' + 2) by omega]
          exact hs)
        hwords.2
      rw [drop_drop_eq 8 (4 * m'), drop_drop_eq 8 (4 * m'),
          show (cur + 8) + 4 * m' = cur + 4 * (m' + 2) by omega,
          show 8 + 4 * m' = 4 * (m' + 2) by omega] at ih
      rw [show k' + 2 - (m' + 2) = k' - m' by omega]
      exact ih
    | none =>
      rw [ha] at hwords
      dsimp only at hwords
      cases hg : relaxableGotPairWords relocs cur
          (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
      | some pair =>
        rcases pair with ⟨rd, r1⟩
        rw [hg] at hwords
        simp only [Bool.and_eq_true] at hwords
        have ih := codeRangeRealizesWords_drop atomId relocs pl base m' k' (cur + 8)
          (atomRest.drop 8) (sliceRest.drop 8) (by omega)
          (fun hm1 hm2 => by
            have hs := hsplit (by omega) (by omega)
            rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
                show cur + 8 + 4 * m' - 4 = cur + 4 * (m' + 2) - 4 by omega,
                show 8 + (4 * m' - 4) = 4 * (m' + 2) - 4 by omega,
                show 8 + 4 * m' = 4 * (m' + 2) by omega]
            exact hs)
          hwords.2
        rw [drop_drop_eq 8 (4 * m'), drop_drop_eq 8 (4 * m'),
            show (cur + 8) + 4 * m' = cur + 4 * (m' + 2) by omega,
            show 8 + 4 * m' = 4 * (m' + 2) by omega] at ih
        rw [show k' + 2 - (m' + 2) = k' - m' by omega]
        exact ih
      | none =>
        rw [hg] at hwords
        dsimp only at hwords
        cases ht : relaxableTlsIePairWords relocs cur
            (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
        | some pair =>
          rcases pair with ⟨rd, r1⟩
          rw [ht] at hwords
          simp only [Bool.and_eq_true] at hwords
          have ih := codeRangeRealizesWords_drop atomId relocs pl base m' k' (cur + 8)
            (atomRest.drop 8) (sliceRest.drop 8) (by omega)
            (fun hm1 hm2 => by
              have hs := hsplit (by omega) (by omega)
              rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
                  show cur + 8 + 4 * m' - 4 = cur + 4 * (m' + 2) - 4 by omega,
                  show 8 + (4 * m' - 4) = 4 * (m' + 2) - 4 by omega,
                  show 8 + 4 * m' = 4 * (m' + 2) by omega]
              exact hs)
            hwords.2
          rw [drop_drop_eq 8 (4 * m'), drop_drop_eq 8 (4 * m'),
              show (cur + 8) + 4 * m' = cur + 4 * (m' + 2) by omega,
              show 8 + 4 * m' = 4 * (m' + 2) by omega] at ih
          rw [show k' + 2 - (m' + 2) = k' - m' by omega]
          exact ih
        | none =>
          rw [ht] at hwords
          simp only [Bool.and_eq_true] at hwords
          have ih := codeRangeRealizesWords_drop atomId relocs pl base (m' + 1) (k' + 1) (cur + 4)
            (atomRest.drop 4) (sliceRest.drop 4) (by omega)
            (fun _ hm2 => by
              have hs := hsplit (by omega) (by omega)
              rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
                  show cur + 4 + 4 * (m' + 1) - 4 = cur + 4 * (m' + 2) - 4 by omega,
                  show 4 + (4 * (m' + 1) - 4) = 4 * (m' + 2) - 4 by omega,
                  show 4 + 4 * (m' + 1) = 4 * (m' + 2) by omega]
              exact hs)
            hwords.2
          rw [drop_drop_eq 4 (4 * (m' + 1)), drop_drop_eq 4 (4 * (m' + 1)),
              show (cur + 4) + 4 * (m' + 1) = cur + 4 * (m' + 2) by omega,
              show 4 + 4 * (m' + 1) = 4 * (m' + 2) by omega] at ih
          rw [show k' + 2 - (m' + 2) = k' + 1 - (m' + 1) by omega]
          exact ih

private theorem codeRangeRealizesWords_take (atomId : AtomId) (relocs : List RelocSite)
    (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (m n cur : Nat) (atomRest sliceRest : List (BitVec 8)),
      m ≤ n →
      (0 < m → m < n →
        relaxableAdrpAddWords relocs (cur + 4 * m - 4)
          (Arm64.word32OfBytesLE atomRest (4 * m - 4))
          (Arm64.word32OfBytesLE atomRest (4 * m)) = none ∧
        relaxableGotPairWords relocs (cur + 4 * m - 4)
          (Arm64.word32OfBytesLE atomRest (4 * m - 4))
          (Arm64.word32OfBytesLE atomRest (4 * m)) = none ∧
        relaxableTlsIePairWords relocs (cur + 4 * m - 4)
          (Arm64.word32OfBytesLE atomRest (4 * m - 4))
          (Arm64.word32OfBytesLE atomRest (4 * m)) = none) →
      codeRangeRealizesWords atomId relocs pl base n cur atomRest sliceRest = true →
      codeRangeRealizesWords atomId relocs pl base m cur
        (atomRest.take (4 * m)) (sliceRest.take (4 * m)) = true
  | 0, _, _, _, _, _, _, _ => rfl
  | 1, 0, _, _, _, hle, _, _ => by omega
  | 1, 1, cur, atomRest, sliceRest, _, _, hwords => by
    unfold codeRangeRealizesWords at hwords ⊢
    dsimp only at hwords ⊢
    rw [word32OfBytesLE_take atomRest (by omega), word32OfBytesLE_take sliceRest (by omega)]
    exact hwords
  | 1, k' + 2, cur, atomRest, sliceRest, _, hsplit, hwords => by
    obtain ⟨hn_a, hn_g, hn_t⟩ := hsplit (by omega) (by omega)
    simp only [Nat.mul_one, Nat.sub_self, Nat.add_sub_cancel] at hn_a hn_g hn_t
    unfold codeRangeRealizesWords at hwords ⊢
    dsimp only at hwords ⊢
    rw [hn_a, hn_g, hn_t] at hwords
    dsimp only at hwords
    simp only [Bool.and_eq_true] at hwords
    rw [word32OfBytesLE_take atomRest (by omega), word32OfBytesLE_take sliceRest (by omega)]
    exact hwords.1
  | m' + 2, 0, _, _, _, hle, _, _ => by omega
  | m' + 2, 1, _, _, _, hle, _, _ => by omega
  | m' + 2, k' + 2, cur, atomRest, sliceRest, hle, hsplit, hwords => by
    unfold codeRangeRealizesWords at hwords ⊢
    dsimp only at hwords ⊢
    rw [word32OfBytesLE_take atomRest (by omega), word32OfBytesLE_take atomRest (by omega),
        word32OfBytesLE_take sliceRest (by omega), word32OfBytesLE_take sliceRest (by omega)]
    cases ha : relaxableAdrpAddWords relocs cur
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
    | some pair =>
      rcases pair with ⟨rd, r1⟩
      rw [ha] at hwords
      simp only [Bool.and_eq_true] at hwords ⊢
      refine ⟨hwords.1, ?_⟩
      rw [List.drop_take, List.drop_take, show 4 * (m' + 2) - 8 = 4 * m' by omega]
      exact codeRangeRealizesWords_take atomId relocs pl base m' k' (cur + 8)
        (atomRest.drop 8) (sliceRest.drop 8) (by omega)
        (fun hm1 hm2 => by
          have hs := hsplit (by omega) (by omega)
          rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
              show cur + 8 + 4 * m' - 4 = cur + 4 * (m' + 2) - 4 by omega,
              show 8 + (4 * m' - 4) = 4 * (m' + 2) - 4 by omega,
              show 8 + 4 * m' = 4 * (m' + 2) by omega]
          exact hs)
        hwords.2
    | none =>
      rw [ha] at hwords
      dsimp only at hwords ⊢
      cases hg : relaxableGotPairWords relocs cur
          (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
      | some pair =>
        rcases pair with ⟨rd, r1⟩
        rw [hg] at hwords
        simp only [Bool.and_eq_true] at hwords ⊢
        refine ⟨hwords.1, ?_⟩
        rw [List.drop_take, List.drop_take, show 4 * (m' + 2) - 8 = 4 * m' by omega]
        exact codeRangeRealizesWords_take atomId relocs pl base m' k' (cur + 8)
          (atomRest.drop 8) (sliceRest.drop 8) (by omega)
          (fun hm1 hm2 => by
            have hs := hsplit (by omega) (by omega)
            rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
                show cur + 8 + 4 * m' - 4 = cur + 4 * (m' + 2) - 4 by omega,
                show 8 + (4 * m' - 4) = 4 * (m' + 2) - 4 by omega,
                show 8 + 4 * m' = 4 * (m' + 2) by omega]
            exact hs)
          hwords.2
      | none =>
        rw [hg] at hwords
        dsimp only at hwords ⊢
        cases ht : relaxableTlsIePairWords relocs cur
            (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
        | some pair =>
          rcases pair with ⟨rd, r1⟩
          rw [ht] at hwords
          simp only [Bool.and_eq_true] at hwords ⊢
          refine ⟨hwords.1, ?_⟩
          rw [List.drop_take, List.drop_take, show 4 * (m' + 2) - 8 = 4 * m' by omega]
          exact codeRangeRealizesWords_take atomId relocs pl base m' k' (cur + 8)
            (atomRest.drop 8) (sliceRest.drop 8) (by omega)
            (fun hm1 hm2 => by
              have hs := hsplit (by omega) (by omega)
              rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
                  show cur + 8 + 4 * m' - 4 = cur + 4 * (m' + 2) - 4 by omega,
                  show 8 + (4 * m' - 4) = 4 * (m' + 2) - 4 by omega,
                  show 8 + 4 * m' = 4 * (m' + 2) by omega]
              exact hs)
            hwords.2
        | none =>
          rw [ht] at hwords
          simp only [Bool.and_eq_true] at hwords ⊢
          refine ⟨hwords.1, ?_⟩
          rw [List.drop_take, List.drop_take, show 4 * (m' + 2) - 4 = 4 * (m' + 1) by omega]
          exact codeRangeRealizesWords_take atomId relocs pl base (m' + 1) (k' + 1) (cur + 4)
            (atomRest.drop 4) (sliceRest.drop 4) (by omega)
            (fun _ hm2 => by
              have hs := hsplit (by omega) (by omega)
              rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
                  show cur + 4 + 4 * (m' + 1) - 4 = cur + 4 * (m' + 2) - 4 by omega,
                  show 4 + (4 * (m' + 1) - 4) = 4 * (m' + 2) - 4 by omega,
                  show 4 + 4 * (m' + 1) = 4 * (m' + 2) by omega]
              exact hs)
            hwords.2

private theorem codeRangeRealizesWords_congr_relocs (atomId : AtomId)
    (relocs₁ relocs₂ : List RelocSite) (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n cur : Nat) (atomRest sliceRest : List (BitVec 8)),
      (∀ off, cur ≤ off → off < cur + 4 * n → relocSiteAt relocs₁ off = relocSiteAt relocs₂ off) →
      codeRangeRealizesWords atomId relocs₁ pl base n cur atomRest sliceRest =
        codeRangeRealizesWords atomId relocs₂ pl base n cur atomRest sliceRest
  | 0, _, _, _, _ => rfl
  | 1, cur, atomRest, sliceRest, hrel => by
    unfold codeRangeRealizesWords
    dsimp only
    rw [hrel cur (by omega) (by omega)]
  | k' + 2, cur, atomRest, sliceRest, hrel => by
    unfold codeRangeRealizesWords
    dsimp only
    have hr0 := hrel cur (by omega) (by omega)
    have hr4 := hrel (cur + 4) (by omega) (by omega)
    have ha : relaxableAdrpAddWords relocs₁ cur
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) =
      relaxableAdrpAddWords relocs₂ cur
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) := by
      unfold relaxableAdrpAddWords; rw [hr0, hr4]
    have hg : relaxableGotPairWords relocs₁ cur
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) =
      relaxableGotPairWords relocs₂ cur
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) := by
      unfold relaxableGotPairWords; rw [hr0, hr4]
    have ht : relaxableTlsIePairWords relocs₁ cur
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) =
      relaxableTlsIePairWords relocs₂ cur
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) := by
      unfold relaxableTlsIePairWords; rw [hr0, hr4]
    rw [ha, hg, ht, hr0]
    cases relaxableAdrpAddWords relocs₂ cur
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
    | some pair =>
      rcases pair with ⟨rd, r1⟩
      dsimp only
      rw [codeRangeRealizesWords_congr_relocs atomId relocs₁ relocs₂ pl base k' (cur + 8)
          (atomRest.drop 8) (sliceRest.drop 8) (fun o h1 h2 => hrel o (by omega) (by omega))]
    | none =>
      dsimp only
      cases relaxableGotPairWords relocs₂ cur
          (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
      | some pair =>
        rcases pair with ⟨rd, r1⟩
        dsimp only
        rw [codeRangeRealizesWords_congr_relocs atomId relocs₁ relocs₂ pl base k' (cur + 8)
            (atomRest.drop 8) (sliceRest.drop 8) (fun o h1 h2 => hrel o (by omega) (by omega))]
      | none =>
        dsimp only
        cases relaxableTlsIePairWords relocs₂ cur
            (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
        | some pair =>
          rcases pair with ⟨rd, r1⟩
          dsimp only
          rw [codeRangeRealizesWords_congr_relocs atomId relocs₁ relocs₂ pl base k' (cur + 8)
              (atomRest.drop 8) (sliceRest.drop 8) (fun o h1 h2 => hrel o (by omega) (by omega))]
        | none =>
          dsimp only
          rw [codeRangeRealizesWords_congr_relocs atomId relocs₁ relocs₂ pl base (k' + 1) (cur + 4)
              (atomRest.drop 4) (sliceRest.drop 4) (fun o h1 h2 => hrel o (by omega) (by omega))]

/-- Alignment, length, address-space bound, and relocation-site invariants of
    `codeAtomRangeRealizesSlice`. -/
theorem codeAtomRangeRealizesSlice_bounds {atom : CodeAtom} {pl : LinkPlacement}
    {startOff endOff : Nat} {subSlice : List (BitVec 8)}
    (h : codeAtomRangeRealizesSlice atom pl startOff endOff subSlice = true) :
    startOff % 4 = 0 ∧
    endOff % 4 = 0 ∧
    startOff ≤ endOff ∧
    (atom.rangeBytes startOff endOff).length = endOff - startOff ∧
    subSlice.length = endOff - startOff ∧
    (pl.atomAddr atom.id).toNat % Nat.max atom.align 4 = 0 ∧
    (pl.atomAddr atom.id).toNat + endOff ≤ 2 ^ 48 ∧
    ∀ r ∈ atom.relocs,
      r.offset < startOff ∨ endOff ≤ r.offset ∨
        (r.offset % 4 = 0 ∧ r.offset + 4 ≤ endOff) := by
  unfold codeAtomRangeRealizesSlice at h
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fun r hr => h.2.2.2.2.2.2.2.1 r hr⟩

private theorem not_relaxablePair_of_not_secondWord {atom : CodeAtom} {off : Nat}
    (hge4 : 4 ≤ off) (hnot2 : isRelaxableSecondWord atom off = false) :
    relaxableAdrpAddAt atom (off - 4) = none ∧
    relaxableGotPairAt atom (off - 4) = none ∧
    relaxableTlsIePairAt atom (off - 4) = none := by
  unfold isRelaxableSecondWord at hnot2
  simp only [decide_eq_true hge4, Bool.true_and, Bool.or_eq_false_iff,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, and_assoc] at hnot2
  exact hnot2

/-- Any valid subrange `[startOff, endOff)` of a realized `CodeAtom` slice is realized by
    `((slice.drop startOff).take (endOff - startOff))`. -/
theorem codeAtomRangeRealizesSlice_of_full {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {startOff endOff : Nat}
    (hvalid : validCodeSubrange atom startOff endOff = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    codeAtomRangeRealizesSlice atom pl startOff endOff
      ((slice.drop startOff).take (endOff - startOff)) = true := by
  obtain ⟨hlen4, hslen, halign, hbound48, hrelocs⟩ := codeAtomRealizesSlice_bounds hreal
  unfold validCodeSubrange at hvalid
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at hvalid
  obtain ⟨hs4, he4, hse, hend_le, hnot2_s, hnot2_e⟩ := hvalid
  have hrbytes : atom.rangeBytes startOff endOff =
      (atom.bytes.drop startOff).take (endOff - startOff) :=
    CodeAtom.rangeBytes_of_full atom hse hend_le
  unfold codeAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hwords0 : codeRangeRealizesWords atom.id atom.relocs pl (pl.atomAddr atom.id)
      (atom.bytes.length / 4) 0 (atom.bytes.drop 0) (slice.drop 0) = true := by
    rw [codeRangeRealizesWords_eq_codeAtomRealizesWords]
    simpa only [List.drop_zero] using hreal.2.2.2.2.2
  have hdrop := codeRangeRealizesWords_drop atom.id atom.relocs pl (pl.atomAddr atom.id)
    (startOff / 4) (atom.bytes.length / 4) 0 atom.bytes slice (by omega)
    (fun hm1 _ => by
      have hp := not_relaxablePair_of_not_secondWord (by omega) hnot2_s
      have h1 : 0 + 4 * (startOff / 4) - 4 = startOff - 4 := by omega
      have h2 : 4 * (startOff / 4) - 4 = startOff - 4 := by omega
      have h3 : 4 * (startOff / 4) = startOff := by omega
      have h4 : startOff - 4 + 4 = startOff := by omega
      rw [h1, h2, h3]
      simpa only [relaxableAdrpAddAt, relaxableGotPairAt, relaxableTlsIePairAt,
        relaxableAdrpAddWords, relaxableGotPairWords, relaxableTlsIePairWords, h4] using hp)
    (by simpa only [List.drop_zero] using hwords0)
  simp only [Nat.zero_add, show 4 * (startOff / 4) = startOff by omega] at hdrop
  have htake := codeRangeRealizesWords_take atom.id atom.relocs pl (pl.atomAddr atom.id)
    ((endOff - startOff) / 4) (atom.bytes.length / 4 - startOff / 4) startOff
    (atom.bytes.drop startOff) (slice.drop startOff) (by omega)
    (fun hm1 _ => by
      have hp := not_relaxablePair_of_not_secondWord (by omega) hnot2_e
      rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
          show startOff + 4 * ((endOff - startOff) / 4) - 4 = endOff - 4 by omega,
          show startOff + (4 * ((endOff - startOff) / 4) - 4) = endOff - 4 by omega,
          show startOff + 4 * ((endOff - startOff) / 4) = endOff by omega]
      have h4 : endOff - 4 + 4 = endOff := by omega
      simpa only [relaxableAdrpAddAt, relaxableGotPairAt, relaxableTlsIePairAt,
        relaxableAdrpAddWords, relaxableGotPairWords, relaxableTlsIePairWords, h4] using hp)
    hdrop
  simp only [show 4 * ((endOff - startOff) / 4) = endOff - startOff by omega] at htake
  unfold codeAtomRangeRealizesSlice
  dsimp only
  rw [hrbytes]
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hs4, he4, hse, length_drop_take_of_le atom.bytes (by omega),
    length_drop_take_of_le slice (by omega), halign, by omega, ?_, htake⟩
  intro r hr
  have hrb := hrelocs r hr
  by_cases hlt : r.offset < startOff
  · exact Or.inl hlt
  · by_cases hge : endOff ≤ r.offset
    · exact Or.inr (Or.inl hge)
    · exact Or.inr (Or.inr ⟨hrb.1, by omega⟩)

/-- A realized subrange `[startOff, endOff)` transfers directly to a faithful sliced sub-atom `sub`. -/
theorem codeAtomRangeRealizesSlice_of_slicedSubAtom {parent sub : CodeAtom} {pl : LinkPlacement}
    {startOff endOff : Nat} {subSlice : List (BitVec 8)}
    (hsub : validSlicedSubAtom parent sub startOff endOff = true)
    (hreal : codeAtomRangeRealizesSlice parent pl startOff endOff subSlice = true) :
    codeAtomRangeRealizesSlice sub pl startOff endOff subSlice = true := by
  obtain ⟨hs4, he4, hse, hrlen, hslen, halign_p, hb48, hrel_p⟩ :=
    codeAtomRangeRealizesSlice_bounds hreal
  unfold validSlicedSubAtom validCodeSubrange at hsub
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hsub
  obtain ⟨_, _, _, hend_le, _, _, hid, hdiv, hrbytes_eq, hp_in_s, hs_in_p⟩ := hsub
  have hrbytes_p : parent.rangeBytes startOff endOff =
      (parent.bytes.drop startOff).take (endOff - startOff) :=
    CodeAtom.rangeBytes_of_full parent hse hend_le
  have hrel_eq : ∀ off, startOff ≤ off → off < endOff →
      relocSiteAt parent.relocs off = relocSiteAt sub.relocs off := by
    intro off hlo hhi
    cases hp : relocSiteAt parent.relocs off with
    | some r1 =>
      obtain ⟨hm1, ho1⟩ := relocSiteAt_some hp
      have hs1 := hp_in_s r1 hm1
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs1
      rcases hs1 with hout | hfound
      · omega
      · rw [ho1] at hfound; exact hfound.symm
    | none =>
      cases hs : relocSiteAt sub.relocs off with
      | none => rfl
      | some r2 =>
        obtain ⟨hm2, ho2⟩ := relocSiteAt_some hs
        have hp2 := hs_in_p r2 hm2
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hp2
        rcases hp2 with hout | hfound
        · omega
        · rw [ho2, hp] at hfound; cases hfound
  unfold codeAtomRangeRealizesSlice at hreal ⊢
  dsimp only at hreal ⊢
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hreal ⊢
  have hwords := hreal.2.2.2.2.2.2.2.2
  rw [← hid, hrbytes_eq, ← hrbytes_p]
  have halign_s : (pl.atomAddr parent.id).toNat % Nat.max sub.align 4 = 0 :=
    Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hdiv) (Nat.dvd_of_mod_eq_zero halign_p)
      |> Nat.mod_eq_zero_of_dvd
  refine ⟨hs4, he4, hse, hrlen, hslen, halign_s, hb48, ?_, ?_⟩
  · intro r hr
    by_cases hout : r.offset < startOff ∨ endOff ≤ r.offset
    · rcases hout with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have hp2 := hs_in_p r hr
      simp only [hout, decide_false, Bool.false_or, beq_iff_eq] at hp2
      obtain ⟨hmem_p, _⟩ := relocSiteAt_some hp2
      exact hrel_p r hmem_p
  · rw [← codeRangeRealizesWords_congr_relocs parent.id parent.relocs sub.relocs pl
        (pl.atomAddr parent.id) ((endOff - startOff) / 4) startOff
        (parent.rangeBytes startOff endOff) subSlice
        (fun o h1 h2 => hrel_eq o h1 (by omega))]
    exact hwords

private theorem relaxableAdrpAddWords_some {relocs : List RelocSite} {off : Nat}
    {w0 w1 rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableAdrpAddWords relocs off w0 w1 = some (rd, r1)) :
    relocSiteAt relocs off = some r1 ∧
    r1.kind = .adrpHi21 ∧
    ∃ r2, relocSiteAt relocs (off + 4) = some r2 ∧
      r2.kind = .addLo12 ∧ r1.target = r2.target ∧ r1.addend = r2.addend := by
  unfold relaxableAdrpAddWords at h
  cases hr1 : relocSiteAt relocs off with
  | none => rw [hr1] at h; cases h
  | some r1' =>
    rw [hr1] at h; dsimp only at h
    cases hk1 : (r1'.kind != .adrpHi21)
    · rw [hk1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr2 : relocSiteAt relocs (off + 4) with
      | none => rw [hr2] at h; cases h
      | some r2 =>
        rw [hr2] at h; dsimp only at h
        split at h
        · rename_i hcond
          injection h with hpair
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hcond
          exact ⟨rfl, bne_eq_false_iff_eq.mp hk1, r2, rfl, hcond.1, hcond.2.1, hcond.2.2.1⟩
        · cases h
    · rw [hk1] at h; simp only [↓reduceIte] at h; cases h

private theorem relaxableGotPairWords_some {relocs : List RelocSite} {off : Nat}
    {w0 w1 rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableGotPairWords relocs off w0 w1 = some (rd, r1)) :
    relocSiteAt relocs off = some r1 ∧
    r1.kind = .adrGotPage ∧
    r1.addend = 0 ∧
    ∃ r2, relocSiteAt relocs (off + 4) = some r2 ∧
      r2.kind = .ld64GotLo12Nc ∧ r1.target = r2.target ∧ r2.addend = 0 := by
  unfold relaxableGotPairWords at h
  cases hr1 : relocSiteAt relocs off with
  | none => rw [hr1] at h; cases h
  | some r1' =>
    rw [hr1] at h; dsimp only at h
    cases hk1 : (r1'.kind != .adrGotPage || r1'.addend != 0)
    · rw [hk1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr2 : relocSiteAt relocs (off + 4) with
      | none => rw [hr2] at h; cases h
      | some r2 =>
        rw [hr2] at h; dsimp only at h
        split at h
        · rename_i hcond
          injection h with hpair
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hcond
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hk1
          exact ⟨rfl, hk1.1, hk1.2, r2, rfl, hcond.1, hcond.2.1, hcond.2.2.1⟩
        · cases h
    · rw [hk1] at h; simp only [↓reduceIte] at h; cases h

private theorem relaxableTlsIePairWords_some {relocs : List RelocSite} {off : Nat}
    {w0 w1 rd : BitVec 32} {r1 : RelocSite}
    (h : relaxableTlsIePairWords relocs off w0 w1 = some (rd, r1)) :
    relocSiteAt relocs off = some r1 ∧
    r1.kind = .tlsieAdrGottprelPage21 ∧
    r1.addend = 0 ∧
    ∃ r2, relocSiteAt relocs (off + 4) = some r2 ∧
      r2.kind = .tlsieLd64GottprelLo12Nc ∧ r1.target = r2.target ∧ r2.addend = 0 := by
  unfold relaxableTlsIePairWords at h
  cases hr1 : relocSiteAt relocs off with
  | none => rw [hr1] at h; cases h
  | some r1' =>
    rw [hr1] at h; dsimp only at h
    cases hk1 : (r1'.kind != .tlsieAdrGottprelPage21 || r1'.addend != 0)
    · rw [hk1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr2 : relocSiteAt relocs (off + 4) with
      | none => rw [hr2] at h; cases h
      | some r2 =>
        rw [hr2] at h; dsimp only at h
        split at h
        · rename_i hcond
          injection h with hpair
          obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
          simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hcond
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hk1
          exact ⟨rfl, hk1.1, hk1.2, r2, rfl, hcond.1, hcond.2.1, hcond.2.2.1⟩
        · cases h
    · rw [hk1] at h; simp only [↓reduceIte] at h; cases h

private theorem isRelaxableSecondWordRange_reloc {atom : CodeAtom} {startOff endOff off : Nat}
    (h : isRelaxableSecondWordRange atom startOff endOff off = true) :
    ∃ r2, relocSiteAt atom.relocs off = some r2 ∧
      (r2.kind = .addLo12 ∨ r2.kind = .ld64GotLo12Nc ∨ r2.kind = .tlsieLd64GottprelLo12Nc) := by
  unfold isRelaxableSecondWordRange at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hge, hpair⟩ := h
  have hoff_eq : (off - 4) + 4 = off := by omega
  rcases hpair with (ha | hg) | ht
  · unfold relaxableAdrpAddAtRange at ha
    split at ha
    · cases hp : relaxableAdrpAddWords atom.relocs (off - 4) _ _ with
      | none => rw [hp] at ha; cases ha
      | some p =>
        obtain ⟨_, _, r2, hr2, hk2, _, _⟩ := relaxableAdrpAddWords_some hp
        rw [hoff_eq] at hr2
        exact ⟨r2, hr2, Or.inl hk2⟩
    · cases ha
  · unfold relaxableGotPairAtRange at hg
    split at hg
    · cases hp : relaxableGotPairWords atom.relocs (off - 4) _ _ with
      | none => rw [hp] at hg; cases hg
      | some p =>
        obtain ⟨_, _, _, r2, hr2, hk2, _, _⟩ := relaxableGotPairWords_some hp
        rw [hoff_eq] at hr2
        exact ⟨r2, hr2, Or.inr (Or.inl hk2)⟩
    · cases hg
  · unfold relaxableTlsIePairAtRange at ht
    split at ht
    · cases hp : relaxableTlsIePairWords atom.relocs (off - 4) _ _ with
      | none => rw [hp] at ht; cases ht
      | some p =>
        obtain ⟨_, _, _, r2, hr2, hk2, _, _⟩ := relaxableTlsIePairWords_some hp
        rw [hoff_eq] at hr2
        exact ⟨r2, hr2, Or.inr (Or.inr hk2)⟩
    · cases ht

private theorem codeAtomRangeRealizesSlice_drop_to {atom : CodeAtom} {pl : LinkPlacement}
    {startOff endOff off : Nat} {subSlice : List (BitVec 8)}
    (hreal : codeAtomRangeRealizesSlice atom pl startOff endOff subSlice = true)
    (hstart : startOff ≤ off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ endOff)
    (hnot2 : isRelaxableSecondWordRange atom startOff endOff off = false) :
    codeRangeRealizesWords atom.id atom.relocs pl (pl.atomAddr atom.id)
      ((endOff - off) / 4) off
      ((atom.rangeBytes startOff endOff).drop (off - startOff))
      (subSlice.drop (off - startOff)) = true := by
  obtain ⟨hs4, he4, _, _, _, _, _, _⟩ := codeAtomRangeRealizesSlice_bounds hreal
  unfold codeAtomRangeRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hwords := hreal.2.2.2.2.2.2.2.2
  have hd := codeRangeRealizesWords_drop atom.id atom.relocs pl (pl.atomAddr atom.id)
    ((off - startOff) / 4) ((endOff - startOff) / 4) startOff
    (atom.rangeBytes startOff endOff) subSlice (by omega)
    (fun hm1 _ => by
      have hge4 : startOff + 4 ≤ off := by omega
      have hb8 : startOff ≤ off - 4 ∧ (off - 4) + 8 ≤ endOff := by omega
      unfold isRelaxableSecondWordRange at hnot2
      simp only [decide_eq_true hge4, Bool.true_and, Bool.or_eq_false_iff,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, and_assoc] at hnot2
      unfold relaxableAdrpAddAtRange relaxableGotPairAtRange relaxableTlsIePairAtRange
        CodeAtom.wordAtRange at hnot2
      rw [decide_eq_true hb8] at hnot2
      simp only [↓reduceIte] at hnot2
      have h1 : startOff + 4 * ((off - startOff) / 4) - 4 = off - 4 := by omega
      have h2 : 4 * ((off - startOff) / 4) - 4 = off - 4 - startOff := by omega
      have h3 : 4 * ((off - startOff) / 4) = off - 4 + 4 - startOff := by omega
      rw [h1, h2, h3]
      exact hnot2)
    hwords
  rw [show (endOff - startOff) / 4 - (off - startOff) / 4 = (endOff - off) / 4 by omega,
      show startOff + 4 * ((off - startOff) / 4) = off by omega,
      show 4 * ((off - startOff) / 4) = off - startOff by omega] at hd
  exact hd

/-- Narrow a realized subrange `[startOff, endOff)` to `[startOff', endOff')` whenever neither
    `startOff'` nor `endOff'` splits a relaxable 2-word pair inside `[startOff, endOff)`. -/
theorem codeAtomRangeRealizesSlice_of_subrange {atom : CodeAtom} {pl : LinkPlacement}
    {startOff endOff startOff' endOff' : Nat} {subSlice : List (BitVec 8)}
    (hreal : codeAtomRangeRealizesSlice atom pl startOff endOff subSlice = true)
    (hs4' : startOff' % 4 = 0) (he4' : endOff' % 4 = 0)
    (hlo : startOff ≤ startOff') (hse' : startOff' ≤ endOff') (hhi : endOff' ≤ endOff)
    (hnot2_s : isRelaxableSecondWordRange atom startOff endOff startOff' = false)
    (hnot2_e : isRelaxableSecondWordRange atom startOff endOff endOff' = false)
    (hrbytes_eq : atom.rangeBytes startOff' endOff' =
      ((atom.rangeBytes startOff endOff).drop (startOff' - startOff)).take (endOff' - startOff')) :
    codeAtomRangeRealizesSlice atom pl startOff' endOff'
      ((subSlice.drop (startOff' - startOff)).take (endOff' - startOff')) = true := by
  obtain ⟨hs4, he4, _, hrlen, hslen, halign, hb48, hrelocs⟩ :=
    codeAtomRangeRealizesSlice_bounds hreal
  unfold codeAtomRangeRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hwords := hreal.2.2.2.2.2.2.2.2
  have hdrop := codeRangeRealizesWords_drop atom.id atom.relocs pl (pl.atomAddr atom.id)
    ((startOff' - startOff) / 4) ((endOff - startOff) / 4) startOff
    (atom.rangeBytes startOff endOff) subSlice (by omega)
    (fun hm1 hm2 => by
      have hge4 : startOff + 4 ≤ startOff' := by omega
      have hb8 : startOff ≤ startOff' - 4 ∧ (startOff' - 4) + 8 ≤ endOff := by omega
      unfold isRelaxableSecondWordRange at hnot2_s
      simp only [decide_eq_true hge4, Bool.true_and, Bool.or_eq_false_iff,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, and_assoc] at hnot2_s
      unfold relaxableAdrpAddAtRange relaxableGotPairAtRange relaxableTlsIePairAtRange
        CodeAtom.wordAtRange at hnot2_s
      rw [decide_eq_true hb8] at hnot2_s
      simp only [↓reduceIte] at hnot2_s
      rw [show startOff + 4 * ((startOff' - startOff) / 4) - 4 = startOff' - 4 by omega,
          show 4 * ((startOff' - startOff) / 4) - 4 = startOff' - 4 - startOff by omega,
          show 4 * ((startOff' - startOff) / 4) = startOff' - 4 + 4 - startOff by omega]
      exact hnot2_s)
    hwords
  rw [show startOff + 4 * ((startOff' - startOff) / 4) = startOff' by omega,
      show 4 * ((startOff' - startOff) / 4) = startOff' - startOff by omega] at hdrop
  have htake := codeRangeRealizesWords_take atom.id atom.relocs pl (pl.atomAddr atom.id)
    ((endOff' - startOff') / 4) ((endOff - startOff) / 4 - (startOff' - startOff) / 4) startOff'
    ((atom.rangeBytes startOff endOff).drop (startOff' - startOff))
    (subSlice.drop (startOff' - startOff)) (by omega)
    (fun hm1 hm2 => by
      have hge4 : startOff + 4 ≤ endOff' := by omega
      have hb8 : startOff ≤ endOff' - 4 ∧ (endOff' - 4) + 8 ≤ endOff := by omega
      unfold isRelaxableSecondWordRange at hnot2_e
      simp only [decide_eq_true hge4, Bool.true_and, Bool.or_eq_false_iff,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, and_assoc] at hnot2_e
      unfold relaxableAdrpAddAtRange relaxableGotPairAtRange relaxableTlsIePairAtRange
        CodeAtom.wordAtRange at hnot2_e
      rw [decide_eq_true hb8] at hnot2_e
      simp only [↓reduceIte] at hnot2_e
      rw [word32OfBytesLE_drop, word32OfBytesLE_drop,
          show startOff' + 4 * ((endOff' - startOff') / 4) - 4 = endOff' - 4 by omega,
          show (startOff' - startOff) + (4 * ((endOff' - startOff') / 4) - 4) =
            endOff' - 4 - startOff by omega,
          show (startOff' - startOff) + 4 * ((endOff' - startOff') / 4) =
            endOff' - 4 + 4 - startOff by omega]
      exact hnot2_e)
    hdrop
  simp only [show 4 * ((endOff' - startOff') / 4) = endOff' - startOff' by omega] at htake
  unfold codeAtomRangeRealizesSlice
  dsimp only
  rw [hrbytes_eq]
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hs4', he4', hse',
    length_drop_take_of_le (atom.rangeBytes startOff endOff) (by omega),
    length_drop_take_of_le subSlice (by omega),
    halign, by omega, ?_, htake⟩
  intro r hr
  have hrb := hrelocs r hr
  by_cases hlt : r.offset < startOff'
  · exact Or.inl hlt
  · by_cases hge : endOff' ≤ r.offset
    · exact Or.inr (Or.inl hge)
    · rcases hrb with h1 | h2 | ⟨ha4, hb4⟩
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨ha4, by omega⟩)

/-- Per-offset literal-word preservation inside `[startOff, endOff)` when
    `relocSiteAt atom.relocs off = none`. -/
theorem codeAtomRangeRealizesSlice_noReloc {atom : CodeAtom} {pl : LinkPlacement}
    {startOff endOff off : Nat} {subSlice : List (BitVec 8)}
    (hreal : codeAtomRangeRealizesSlice atom pl startOff endOff subSlice = true)
    (hstart : startOff ≤ off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ endOff)
    (hnone : relocSiteAt atom.relocs off = none) :
    Arm64.word32OfBytesLE subSlice (off - startOff) = atom.wordAtRange startOff endOff off := by
  obtain ⟨_, he4, _, _, _, _, _, _⟩ := codeAtomRangeRealizesSlice_bounds hreal
  have hnot2 : isRelaxableSecondWordRange atom startOff endOff off = false := by
    cases hs : isRelaxableSecondWordRange atom startOff endOff off
    · rfl
    · obtain ⟨r2, hr2, _⟩ := isRelaxableSecondWordRange_reloc hs
      rw [hnone] at hr2; cases hr2
  have hrem := codeAtomRangeRealizesSlice_drop_to hreal hstart hoff_align hoff_bound hnot2
  by_cases h1 : (endOff - off) / 4 = 1
  · rw [h1] at hrem
    unfold codeRangeRealizesWords at hrem; dsimp only at hrem
    rw [hnone, word32OfBytesLE_drop_zero, word32OfBytesLE_drop_zero] at hrem
    exact beq_iff_eq.mp hrem
  · have hk : (endOff - off) / 4 = ((endOff - off) / 4 - 2) + 2 := by omega
    rw [hk] at hrem
    unfold codeRangeRealizesWords at hrem; dsimp only at hrem
    have ha : relaxableAdrpAddWords atom.relocs off
        (Arm64.word32OfBytesLE ((atom.rangeBytes startOff endOff).drop (off - startOff)) 0)
        (Arm64.word32OfBytesLE ((atom.rangeBytes startOff endOff).drop (off - startOff)) 4) = none := by
      unfold relaxableAdrpAddWords; rw [hnone]
    have hg : relaxableGotPairWords atom.relocs off
        (Arm64.word32OfBytesLE ((atom.rangeBytes startOff endOff).drop (off - startOff)) 0)
        (Arm64.word32OfBytesLE ((atom.rangeBytes startOff endOff).drop (off - startOff)) 4) = none := by
      unfold relaxableGotPairWords; rw [hnone]
    have ht : relaxableTlsIePairWords atom.relocs off
        (Arm64.word32OfBytesLE ((atom.rangeBytes startOff endOff).drop (off - startOff)) 0)
        (Arm64.word32OfBytesLE ((atom.rangeBytes startOff endOff).drop (off - startOff)) 4) = none := by
      unfold relaxableTlsIePairWords; rw [hnone]
    rw [ha, hg, ht] at hrem; dsimp only at hrem
    rw [hnone, word32OfBytesLE_drop_zero, word32OfBytesLE_drop_zero] at hrem
    simp only [Bool.and_eq_true, beq_iff_eq] at hrem
    exact hrem.1

/-- Per-offset single-relocation characterization inside `[startOff, endOff)` when
    `relocSiteAt atom.relocs off = some r` and `isStandaloneRelocOffsetRange` holds. -/
theorem codeAtomRangeRealizesSlice_singleReloc {atom : CodeAtom} {pl : LinkPlacement}
    {startOff endOff off : Nat} {subSlice : List (BitVec 8)} {r : RelocSite}
    (hreal : codeAtomRangeRealizesSlice atom pl startOff endOff subSlice = true)
    (hstart : startOff ≤ off)
    (hlt_end : off < endOff)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hstand : isStandaloneRelocOffsetRange atom startOff endOff off = true) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let w0 := atom.wordAtRange startOff endOff off
    let wElf := Arm64.word32OfBytesLE subSlice (off - startOff)
    off % 4 = 0 ∧
    off + 4 ≤ endOff ∧
    singleRelocRealizesWord atom.id pl pc off w0 wElf r = true ∧
    SingleRelocProp atom.id pl pc off w0 wElf r := by
  dsimp only
  obtain ⟨_, he4, _, _, _, _, _, hrelocs⟩ := codeAtomRangeRealizesSlice_bounds hreal
  obtain ⟨hmem, hoff_eq⟩ := relocSiteAt_some hrel
  have hb : off % 4 = 0 ∧ off + 4 ≤ endOff := by
    rcases hrelocs r hmem with h1 | h2 | h3
    · omega
    · omega
    · rw [hoff_eq] at h3; exact h3
  unfold isStandaloneRelocOffsetRange at hstand
  simp only [Bool.and_eq_true, and_assoc, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hstand
  obtain ⟨hn_a, hn_g, hn_t, hnot2⟩ := hstand
  have hrem := codeAtomRangeRealizesSlice_drop_to hreal hstart hb.1 hb.2 hnot2
  have hsr : singleRelocRealizesWord atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
      (atom.wordAtRange startOff endOff off)
      (Arm64.word32OfBytesLE subSlice (off - startOff)) r = true := by
    by_cases h1 : (endOff - off) / 4 = 1
    · rw [h1] at hrem
      unfold codeRangeRealizesWords at hrem; dsimp only at hrem
      rw [hrel, word32OfBytesLE_drop_zero, word32OfBytesLE_drop_zero] at hrem
      exact hrem
    · have hk : (endOff - off) / 4 = ((endOff - off) / 4 - 2) + 2 := by omega
      have hb8 : startOff ≤ off ∧ off + 8 ≤ endOff := by omega
      unfold relaxableAdrpAddAtRange CodeAtom.wordAtRange codeWordAtRangeFor at hn_a
      unfold relaxableGotPairAtRange CodeAtom.wordAtRange codeWordAtRangeFor at hn_g
      unfold relaxableTlsIePairAtRange CodeAtom.wordAtRange codeWordAtRangeFor at hn_t
      rw [decide_eq_true hb8] at hn_a hn_g hn_t
      simp only [↓reduceIte] at hn_a hn_g hn_t
      rw [hk] at hrem
      unfold codeRangeRealizesWords at hrem; dsimp only at hrem
      rw [word32OfBytesLE_drop_zero, word32OfBytesLE_drop,
          show (off - startOff) + 4 = off + 4 - startOff by omega] at hrem
      rw [hn_a, hn_g, hn_t] at hrem; dsimp only at hrem
      rw [hrel, word32OfBytesLE_drop_zero] at hrem
      simp only [Bool.and_eq_true] at hrem
      exact hrem.1
  exact ⟨hb.1, hb.2, hsr, (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mp hsr⟩

/-- Per-offset `ADRP + ADD` (or `NOP + ADR`) pair characterization inside `[startOff, endOff)`. -/
theorem codeAtomRangeRealizesSlice_adrpAdd {atom : CodeAtom} {pl : LinkPlacement}
    {startOff endOff off : Nat} {subSlice : List (BitVec 8)} {rd : BitVec 32} {r1 : RelocSite}
    (hreal : codeAtomRangeRealizesSlice atom pl startOff endOff subSlice = true)
    (hpair : relaxableAdrpAddAtRange atom startOff endOff off = some (rd, r1)) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let w0 := atom.wordAtRange startOff endOff off
    let w1 := atom.wordAtRange startOff endOff (off + 4)
    let wElf0 := Arm64.word32OfBytesLE subSlice (off - startOff)
    let wElf1 := Arm64.word32OfBytesLE subSlice (off - startOff + 4)
    let t := pl.resolveTarget r1.target r1.addend
    off % 4 = 0 ∧
    startOff ≤ off ∧
    off + 8 ≤ endOff ∧
    ((Arm64.Obj.AdrpInRange pc t ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc t ∧
        wElf1 = Arm64.Obj.lo12Word 0 w1 t) ∨
      (Arm64.Obj.AdrInRange (pc + 4#64) t ∧
        wElf0 = nopWord ∧
        wElf1 = Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) t)) := by
  dsimp only
  obtain ⟨_, he4, _, _, _, _, _, hrelocs⟩ := codeAtomRangeRealizesSlice_bounds hreal
  unfold relaxableAdrpAddAtRange at hpair
  split at hpair
  · rename_i hb8_dec
    have hb8 : startOff ≤ off ∧ off + 8 ≤ endOff := of_decide_eq_true hb8_dec
    obtain ⟨hr1, hk1, _⟩ := relaxableAdrpAddWords_some hpair
    obtain ⟨hm1, ho1⟩ := relocSiteAt_some hr1
    have hoff_align : off % 4 = 0 := by
      rcases hrelocs r1 hm1 with h1 | h2 | h3 <;> omega
    have hnot2 : isRelaxableSecondWordRange atom startOff endOff off = false := by
      cases hs : isRelaxableSecondWordRange atom startOff endOff off
      · rfl
      · obtain ⟨r2, hr2, hk2⟩ := isRelaxableSecondWordRange_reloc hs
        rw [hr1] at hr2; injection hr2 with heq; subst heq
        rcases hk2 with h2 | h2 | h2 <;> rw [hk1] at h2 <;> cases h2
    have hrem := codeAtomRangeRealizesSlice_drop_to hreal hb8.1 hoff_align (by omega) hnot2
    obtain ⟨k', hk⟩ : ∃ k', (endOff - off) / 4 = k' + 2 := ⟨(endOff - off) / 4 - 2, by omega⟩
    rw [hk] at hrem
    unfold codeRangeRealizesWords at hrem; dsimp only at hrem
    rw [word32OfBytesLE_drop_zero (atom.rangeBytes startOff endOff),
        word32OfBytesLE_drop (atom.rangeBytes startOff endOff),
        show (off - startOff) + 4 = off + 4 - startOff by omega,
        word32OfBytesLE_drop_zero subSlice,
        word32OfBytesLE_drop subSlice] at hrem
    unfold CodeAtom.wordAtRange codeWordAtRangeFor at hpair
    rw [hpair] at hrem; dsimp only at hrem
    simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq,
      adrpInRangeBV_iff, adrInRangeBV_iff] at hrem
    exact ⟨hoff_align, hb8.1, hb8.2, hrem.1⟩
  · cases hpair

/-- Per-offset GOT pair (`ADRP + LDR` / `ADRP + ADD` / `NOP + ADR`) characterization inside
    `[startOff, endOff)`. -/
theorem codeAtomRangeRealizesSlice_gotPair {atom : CodeAtom} {pl : LinkPlacement}
    {startOff endOff off : Nat} {subSlice : List (BitVec 8)} {rd : BitVec 32} {r1 : RelocSite}
    (hreal : codeAtomRangeRealizesSlice atom pl startOff endOff subSlice = true)
    (hpair : relaxableGotPairAtRange atom startOff endOff off = some (rd, r1)) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let w0 := atom.wordAtRange startOff endOff off
    let w1 := atom.wordAtRange startOff endOff (off + 4)
    let wElf0 := Arm64.word32OfBytesLE subSlice (off - startOff)
    let wElf1 := Arm64.word32OfBytesLE subSlice (off - startOff + 4)
    let s := pl.targetBase r1.target
    let g := pl.gotSlot r1.target
    off % 4 = 0 ∧
    startOff ≤ off ∧
    off + 8 ≤ endOff ∧
    ((Arm64.Obj.AdrpInRange pc g ∧
        Arm64.Obj.Lo12Aligned 3 g ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc g ∧
        wElf1 = Arm64.Obj.lo12Word 3 w1 g) ∨
      (Arm64.Obj.AdrpInRange pc s ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc s ∧
        wElf1 = Arm64.Obj.lo12Word 0 (Arm64.Obj.ldrToAddWord w1) s) ∨
      (Arm64.Obj.AdrInRange (pc + 4#64) s ∧
        wElf0 = nopWord ∧
        wElf1 = Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) s)) := by
  dsimp only
  obtain ⟨_, he4, _, _, _, _, _, hrelocs⟩ := codeAtomRangeRealizesSlice_bounds hreal
  unfold relaxableGotPairAtRange at hpair
  split at hpair
  · rename_i hb8_dec
    have hb8 : startOff ≤ off ∧ off + 8 ≤ endOff := of_decide_eq_true hb8_dec
    obtain ⟨hr1, hk1, _, _⟩ := relaxableGotPairWords_some hpair
    obtain ⟨hm1, _⟩ := relocSiteAt_some hr1
    have hoff_align : off % 4 = 0 := by
      rcases hrelocs r1 hm1 with h1 | h2 | h3 <;> omega
    have hnot2 : isRelaxableSecondWordRange atom startOff endOff off = false := by
      cases hs : isRelaxableSecondWordRange atom startOff endOff off
      · rfl
      · obtain ⟨r2, hr2, hk2⟩ := isRelaxableSecondWordRange_reloc hs
        rw [hr1] at hr2; injection hr2 with heq; subst heq
        rcases hk2 with h2 | h2 | h2 <;> rw [hk1] at h2 <;> cases h2
    have hn_a : relaxableAdrpAddWords atom.relocs off
        (atom.wordAtRange startOff endOff off)
        (atom.wordAtRange startOff endOff (off + 4)) = none := by
      cases hp : relaxableAdrpAddWords atom.relocs off _ _ with
      | none => rfl
      | some p =>
        obtain ⟨hr1', hk1', _⟩ := relaxableAdrpAddWords_some hp
        rw [hr1] at hr1'; injection hr1' with heq; subst heq
        rw [hk1] at hk1'; cases hk1'
    have hrem := codeAtomRangeRealizesSlice_drop_to hreal hb8.1 hoff_align (by omega) hnot2
    obtain ⟨k', hk⟩ : ∃ k', (endOff - off) / 4 = k' + 2 := ⟨(endOff - off) / 4 - 2, by omega⟩
    rw [hk] at hrem
    unfold codeRangeRealizesWords at hrem; dsimp only at hrem
    rw [word32OfBytesLE_drop_zero (atom.rangeBytes startOff endOff),
        word32OfBytesLE_drop (atom.rangeBytes startOff endOff),
        show (off - startOff) + 4 = off + 4 - startOff by omega,
        word32OfBytesLE_drop_zero subSlice,
        word32OfBytesLE_drop subSlice] at hrem
    unfold CodeAtom.wordAtRange codeWordAtRangeFor at hn_a hpair
    rw [hn_a, hpair] at hrem; dsimp only at hrem
    simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc, or_assoc, beq_iff_eq,
      adrpInRangeBV_iff, lo12AlignedBV_iff, adrInRangeBV_iff] at hrem
    exact ⟨hoff_align, hb8.1, hb8.2, hrem.1⟩
  · cases hpair

/-- Per-offset TLS IE pair (`ADRP + LDR` GOTTPREL or IE->LE `MOVZ + MOVK`) characterization
    inside `[startOff, endOff)`. -/
theorem codeAtomRangeRealizesSlice_tlsIePair {atom : CodeAtom} {pl : LinkPlacement}
    {startOff endOff off : Nat} {subSlice : List (BitVec 8)} {rd : BitVec 32} {r1 : RelocSite}
    (hreal : codeAtomRangeRealizesSlice atom pl startOff endOff subSlice = true)
    (hpair : relaxableTlsIePairAtRange atom startOff endOff off = some (rd, r1)) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let w0 := atom.wordAtRange startOff endOff off
    let w1 := atom.wordAtRange startOff endOff (off + 4)
    let wElf0 := Arm64.word32OfBytesLE subSlice (off - startOff)
    let wElf1 := Arm64.word32OfBytesLE subSlice (off - startOff + 4)
    let s := pl.targetBase r1.target
    let g := pl.gotSlot r1.target
    off % 4 = 0 ∧
    startOff ≤ off ∧
    off + 8 ≤ endOff ∧
    ((g ≠ 0#64 ∧
        Arm64.Obj.AdrpInRange pc g ∧
        Arm64.Obj.Lo12Aligned 3 g ∧
        wElf0 = Arm64.Obj.adrpWord w0 pc g ∧
        wElf1 = Arm64.Obj.lo12Word 3 w1 g) ∨
      (Arm64.Obj.TlsIeInRange s ∧
        wElf0 = Arm64.Obj.tlsieMovzWord w0 s ∧
        wElf1 = Arm64.Obj.tlsieMovkWord w1 s)) := by
  dsimp only
  obtain ⟨_, he4, _, _, _, _, _, hrelocs⟩ := codeAtomRangeRealizesSlice_bounds hreal
  unfold relaxableTlsIePairAtRange at hpair
  split at hpair
  · rename_i hb8_dec
    have hb8 : startOff ≤ off ∧ off + 8 ≤ endOff := of_decide_eq_true hb8_dec
    obtain ⟨hr1, hk1, _, _⟩ := relaxableTlsIePairWords_some hpair
    obtain ⟨hm1, _⟩ := relocSiteAt_some hr1
    have hoff_align : off % 4 = 0 := by
      rcases hrelocs r1 hm1 with h1 | h2 | h3 <;> omega
    have hnot2 : isRelaxableSecondWordRange atom startOff endOff off = false := by
      cases hs : isRelaxableSecondWordRange atom startOff endOff off
      · rfl
      · obtain ⟨r2, hr2, hk2⟩ := isRelaxableSecondWordRange_reloc hs
        rw [hr1] at hr2; injection hr2 with heq; subst heq
        rcases hk2 with h2 | h2 | h2 <;> rw [hk1] at h2 <;> cases h2
    have hn_a : relaxableAdrpAddWords atom.relocs off
        (atom.wordAtRange startOff endOff off)
        (atom.wordAtRange startOff endOff (off + 4)) = none := by
      cases hp : relaxableAdrpAddWords atom.relocs off _ _ with
      | none => rfl
      | some p =>
        obtain ⟨hr1', hk1', _⟩ := relaxableAdrpAddWords_some hp
        rw [hr1] at hr1'; injection hr1' with heq; subst heq
        rw [hk1] at hk1'; cases hk1'
    have hn_g : relaxableGotPairWords atom.relocs off
        (atom.wordAtRange startOff endOff off)
        (atom.wordAtRange startOff endOff (off + 4)) = none := by
      cases hp : relaxableGotPairWords atom.relocs off _ _ with
      | none => rfl
      | some p =>
        obtain ⟨hr1', hk1', _⟩ := relaxableGotPairWords_some hp
        rw [hr1] at hr1'; injection hr1' with heq; subst heq
        rw [hk1] at hk1'; cases hk1'
    have hrem := codeAtomRangeRealizesSlice_drop_to hreal hb8.1 hoff_align (by omega) hnot2
    obtain ⟨k', hk⟩ : ∃ k', (endOff - off) / 4 = k' + 2 := ⟨(endOff - off) / 4 - 2, by omega⟩
    rw [hk] at hrem
    unfold codeRangeRealizesWords at hrem; dsimp only at hrem
    rw [word32OfBytesLE_drop_zero (atom.rangeBytes startOff endOff),
        word32OfBytesLE_drop (atom.rangeBytes startOff endOff),
        show (off - startOff) + 4 = off + 4 - startOff by omega,
        word32OfBytesLE_drop_zero subSlice,
        word32OfBytesLE_drop subSlice] at hrem
    unfold CodeAtom.wordAtRange codeWordAtRangeFor at hn_a hn_g hpair
    rw [hn_a, hn_g, hpair] at hrem; dsimp only at hrem
    simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq, bne_iff_ne,
      adrpInRangeBV_iff, lo12AlignedBV_iff, tlsIeInRangeBV_iff] at hrem
    exact ⟨hoff_align, hb8.1, hb8.2, hrem.1⟩
  · cases hpair

/-! ## 5b. Placement Congruence (`maskDeadSyms`, `rebindPlSym`) & Standalone Sub-Atom Slicing -/

/-- `singleRelocRealizesWord` is invariant under `maskDeadSyms` when `r.target` is not in `dead`. -/
theorem singleRelocRealizesWord_maskDeadSyms {atomId : AtomId} {pl : LinkPlacement}
    {dead : List String} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noDeadSymTarget dead r.target = true) :
    singleRelocRealizesWord atomId (maskDeadSyms pl dead) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [maskDeadSyms_resolveTarget_of_noDead pl dead r.target r.addend hno,
      maskDeadSyms_isUndefWeakTarget, maskDeadSyms_veneerAt, maskDeadSyms_gotSlot]

private theorem codeAtomRealizesWords_maskDeadSyms (atom : CodeAtom) (pl : LinkPlacement)
    (dead : List String) (base : BitVec 64)
    (hno : noDeadSymRelocs dead atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (maskDeadSyms pl dead) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_maskDeadSyms (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [maskDeadSyms_resolveTarget_of_noDead pl dead r1.target r1.addend hno1,
        codeAtomRealizesWords_maskDeadSyms atom pl dead base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [maskDeadSyms_targetBase_of_noDead pl dead r1.target hno1,
          maskDeadSyms_gotSlot,
          codeAtomRealizesWords_maskDeadSyms atom pl dead base hno k' (off + 8)]
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [maskDeadSyms_targetBase_of_noDead pl dead r1.target hno1,
            maskDeadSyms_gotSlot,
            codeAtomRealizesWords_maskDeadSyms atom pl dead base hno k' (off + 8)]
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (maskDeadSyms pl dead)
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt atom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt atom.relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_maskDeadSyms (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_maskDeadSyms atom pl dead base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

/-- `codeAtomRealizesSlice` is invariant under `maskDeadSyms` when no relocation in `atom`
    references any symbol in `dead`. -/
theorem codeAtomRealizesSlice_maskDeadSyms {atom : CodeAtom} {pl : LinkPlacement}
    {dead : List String} {slice : List (BitVec 8)}
    (hno : noDeadSymRelocs dead atom.relocs = true) :
    codeAtomRealizesSlice atom (maskDeadSyms pl dead) slice =
      codeAtomRealizesSlice atom pl slice := by
  unfold codeAtomRealizesSlice
  simp only [maskDeadSyms_atomAddr,
    codeAtomRealizesWords_maskDeadSyms atom pl dead (pl.atomAddr atom.id) hno]
  rfl

private theorem codeRangeRealizesWords_maskDeadSyms (atomId : AtomId) (relocs : List RelocSite)
    (pl : LinkPlacement) (dead : List String) (base : BitVec 64)
    (hno : noDeadSymRelocs dead relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeRangeRealizesWords atomId relocs (maskDeadSyms pl dead) base n off atomRest sliceRest =
        codeRangeRealizesWords atomId relocs pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeRangeRealizesWords]
    cases hrel : relocSiteAt relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_maskDeadSyms (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeRangeRealizesWords]
    cases hadrp : relaxableAdrpAddWords relocs off
        (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddWords_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [maskDeadSyms_resolveTarget_of_noDead pl dead r1.target r1.addend hno1,
        codeRangeRealizesWords_maskDeadSyms atomId relocs pl dead base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairWords relocs off
          (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairWords_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [maskDeadSyms_targetBase_of_noDead pl dead r1.target hno1,
          maskDeadSyms_gotSlot,
          codeRangeRealizesWords_maskDeadSyms atomId relocs pl dead base hno k' (off + 8)]
      | none =>
        cases htls : relaxableTlsIePairWords relocs off
            (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE atomRest 4) with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairWords_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [maskDeadSyms_targetBase_of_noDead pl dead r1.target hno1,
            maskDeadSyms_gotSlot,
            codeRangeRealizesWords_maskDeadSyms atomId relocs pl dead base hno k' (off + 8)]
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atomId (maskDeadSyms pl dead)
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atomId pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_maskDeadSyms (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeRangeRealizesWords_maskDeadSyms atomId relocs pl dead base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

/-- `codeAtomRangeRealizesSlice` is invariant under `maskDeadSyms` when no relocation in `atom`
    references any symbol in `dead`. -/
theorem codeAtomRangeRealizesSlice_maskDeadSyms {atom : CodeAtom} {pl : LinkPlacement}
    {dead : List String} {startOff endOff : Nat} {subSlice : List (BitVec 8)}
    (hno : noDeadSymRelocs dead atom.relocs = true) :
    codeAtomRangeRealizesSlice atom (maskDeadSyms pl dead) startOff endOff subSlice =
      codeAtomRangeRealizesSlice atom pl startOff endOff subSlice := by
  unfold codeAtomRangeRealizesSlice
  simp only [maskDeadSyms_atomAddr,
    codeRangeRealizesWords_maskDeadSyms atom.id atom.relocs pl dead (pl.atomAddr atom.id) hno]
  rfl

/-- `dataAtomRealizesSlice` is invariant under `maskDeadSyms` when no relocation in `atom`
    references any symbol in `dead`. -/
theorem dataAtomRealizesSlice_maskDeadSyms {atom : ObjDataAtom} {pl : LinkPlacement}
    {dead : List String} {slice : List (BitVec 8)}
    (hno : noDeadSymRelocs dead atom.relocs = true) :
    dataAtomRealizesSlice atom (maskDeadSyms pl dead) slice =
      dataAtomRealizesSlice atom pl slice := by
  rw [dataAtomRealizesSlice_eq_for, dataAtomRealizesSlice_eq_for]
  exact dataAtomRealizesSliceFor_maskDeadSyms hno

private theorem singleRelocRealizesWord_rebindSym {callerId canonId : AtomId}
    {pl : LinkPlacement} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hsym : TargetRef.casesOn r.target (fun _ _ => false) (fun _ _ => true) = true) :
    singleRelocRealizesWord canonId (rebindPlSym pl callerId canonId) pc off w0 wElf r =
      singleRelocRealizesWord callerId pl pc off w0 wElf r := by
  cases h : r.target with
  | atom _ _ => simp [h] at hsym
  | sym name weak =>
    unfold singleRelocRealizesWord
    rw [h, rebindPlSym_resolveTarget_sym, rebindPlSym_isUndefWeakTarget,
        rebindPlSym_veneerAt_self, rebindPlSym_gotSlot]

private theorem relaxableAdrpAddAt_congr {a1 a2 : CodeAtom} {off : Nat}
    (hb : a1.bytes = a2.bytes) (hr : a1.relocs = a2.relocs) :
    relaxableAdrpAddAt a1 off = relaxableAdrpAddAt a2 off := by
  unfold relaxableAdrpAddAt; rw [hb, hr]

private theorem relaxableGotPairAt_congr {a1 a2 : CodeAtom} {off : Nat}
    (hb : a1.bytes = a2.bytes) (hr : a1.relocs = a2.relocs) :
    relaxableGotPairAt a1 off = relaxableGotPairAt a2 off := by
  unfold relaxableGotPairAt; rw [hb, hr]

private theorem relaxableTlsIePairAt_congr {a1 a2 : CodeAtom} {off : Nat}
    (hb : a1.bytes = a2.bytes) (hr : a1.relocs = a2.relocs) :
    relaxableTlsIePairAt a1 off = relaxableTlsIePairAt a2 off := by
  unfold relaxableTlsIePairAt; rw [hb, hr]

private theorem codeAtomRealizesWords_rebindSym (callerAtom canonAtom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64)
    (hbytes : callerAtom.bytes = canonAtom.bytes)
    (hrelocs : callerAtom.relocs = canonAtom.relocs)
    (hall : allSymCallRelocs canonAtom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords canonAtom (rebindPlSym pl callerAtom.id canonAtom.id) base n off
          atomRest sliceRest =
        codeAtomRealizesWords callerAtom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords, hrelocs]
    cases hrel : relocSiteAt canonAtom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindSym (List.all_eq_true.mp hall r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords,
      relaxableAdrpAddAt_congr hbytes hrelocs,
      relaxableGotPairAt_congr hbytes hrelocs,
      relaxableTlsIePairAt_congr hbytes hrelocs,
      hrelocs]
    cases hadrp : relaxableAdrpAddAt canonAtom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hsym := List.all_eq_true.mp hall r1 hmem
      cases ht : r1.target with
      | atom _ _ => simp [ht] at hsym
      | sym name weak =>
        simp only [ht, rebindPlSym_resolveTarget_sym,
          codeAtomRealizesWords_rebindSym callerAtom canonAtom pl base hbytes hrelocs hall
            k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt canonAtom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hsym := List.all_eq_true.mp hall r1 hmem
        cases ht : r1.target with
        | atom _ _ => simp [ht] at hsym
        | sym name weak =>
          simp only [ht, rebindPlSym_targetBase_sym, rebindPlSym_gotSlot,
            codeAtomRealizesWords_rebindSym callerAtom canonAtom pl base hbytes hrelocs hall
              k' (off + 8)]
      | none =>
        cases htls : relaxableTlsIePairAt canonAtom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hsym := List.all_eq_true.mp hall r1 hmem
          cases ht : r1.target with
          | atom _ _ => simp [ht] at hsym
          | sym name weak =>
            simp only [ht, rebindPlSym_targetBase_sym, rebindPlSym_gotSlot,
              codeAtomRealizesWords_rebindSym callerAtom canonAtom pl base hbytes hrelocs hall
                k' (off + 8)]
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt canonAtom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord canonAtom.id
                      (rebindPlSym pl callerAtom.id canonAtom.id)
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt canonAtom.relocs off with
                | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord callerAtom.id pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt canonAtom.relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_rebindSym (List.all_eq_true.mp hall r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindSym callerAtom canonAtom pl base hbytes hrelocs hall
              (k' + 1) (off + 4) _ _)
termination_by structural n => n

/-- Transfer `codeAtomRealizesSlice` from `callerAtom` under `pl` to `canonAtom` under
    `rebindPlSym pl callerAtom.id canonAtom.id` when both atoms share identical bytes and
    symbol-only relocations and `callerAtom`'s effective alignment is a multiple of `canonAtom`'s. -/
theorem codeAtomRealizesSlice_rebindSym {callerAtom canonAtom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : callerAtom.bytes = canonAtom.bytes)
    (hrelocs : callerAtom.relocs = canonAtom.relocs)
    (halign : Nat.max callerAtom.align 4 % Nat.max canonAtom.align 4 = 0)
    (hall : allSymCallRelocs canonAtom.relocs = true)
    (hreal : codeAtomRealizesSlice callerAtom pl slice = true) :
    codeAtomRealizesSlice canonAtom (rebindPlSym pl callerAtom.id canonAtom.id) slice = true := by
  unfold codeAtomRealizesSlice at hreal ⊢
  simp only [rebindPlSym_atomAddr_self, Bool.and_eq_true, and_assoc, beq_iff_eq,
    decide_eq_true_eq] at hreal ⊢
  rcases hreal with ⟨hmod4, hslen, halign_c, hbnd, hrel_ok, hwords⟩
  have halign_k : (pl.atomAddr callerAtom.id).toNat % Nat.max canonAtom.align 4 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero halign)
      (Nat.dvd_of_mod_eq_zero halign_c))
  refine ⟨?_, ?_, halign_k, ?_, ?_, ?_⟩
  · rwa [← hbytes]
  · rwa [← hbytes]
  · rwa [← hbytes]
  · rwa [← hbytes, ← hrelocs]
  · rw [codeAtomRealizesWords_rebindSym callerAtom canonAtom pl (pl.atomAddr callerAtom.id)
          hbytes hrelocs hall, ← hbytes]
    exact hwords

private theorem codeAtomRealizesWords_noRelocs_of_words_eq (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (hrel : atom.relocs = []) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      (∀ i, i < n →
        Arm64.word32OfBytesLE sliceRest (4 * i) = Arm64.word32OfBytesLE atomRest (4 * i)) →
      codeAtomRealizesWords atom pl base n off atomRest sliceRest = true
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, hwords => by
    simp only [codeAtomRealizesWords, relocSiteAt, hrel, List.find?_nil, beq_iff_eq]
    exact hwords 0 (by omega)
  | k' + 2, off, atomRest, sliceRest, hwords => by
    simp only [codeAtomRealizesWords, relaxableAdrpAddAt, relaxableGotPairAt,
      relaxableTlsIePairAt, relocSiteAt, hrel, List.find?_nil, Bool.and_eq_true, beq_iff_eq]
    refine ⟨hwords 0 (by omega),
      codeAtomRealizesWords_noRelocs_of_words_eq atom pl base hrel (k' + 1) (off + 4)
        (atomRest.drop 4) (sliceRest.drop 4) (fun i hi => ?_)⟩
    rw [word32OfBytesLE_drop, word32OfBytesLE_drop]
    simpa only [show 4 + 4 * i = 4 * (i + 1) by omega] using hwords (i + 1) (by omega)
termination_by structural n => n

/-- Carve a standalone relocation-free `sub : CodeAtom` (with arbitrary `sub.id`) out of
    `[startOff, startOff + sub.bytes.length)` of `parent` under any `pl'` satisfying
    `pl'.atomAddr sub.id = pl.atomAddr parent.id + BitVec.ofNat 64 startOff`. -/
theorem codeAtomRealizesSlice_sliceSubAtom_noReloc {parent sub : CodeAtom}
    {pl pl' : LinkPlacement} {slice : List (BitVec 8)} {startOff : Nat}
    (haddr : pl'.atomAddr sub.id = pl.atomAddr parent.id + BitVec.ofNat 64 startOff)
    (hsubRel : sub.relocs = [])
    (hvalid :
      (startOff % 4 == 0 &&
        sub.bytes.length % 4 == 0 &&
        decide (startOff + sub.bytes.length ≤ parent.bytes.length) &&
        Nat.max parent.align 4 % Nat.max sub.align 4 == 0 &&
        startOff % Nat.max sub.align 4 == 0 &&
        sub.bytes == (parent.bytes.drop startOff).take sub.bytes.length &&
        parent.relocs.all (fun r =>
          decide (r.offset < startOff ∨ startOff + sub.bytes.length ≤ r.offset))) = true)
    (hreal : codeAtomRealizesSlice parent pl slice = true) :
    codeAtomRealizesSlice sub pl' ((slice.drop startOff).take sub.bytes.length) = true := by
  obtain ⟨_, hslen, halign_p, hb48, _⟩ := codeAtomRealizesSlice_bounds hreal
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hvalid
  obtain ⟨hs4, hlen4, hbound, hdiv_align, hstart_align, hbytes_eq, hno_rel⟩ := hvalid
  have haddr_toNat : (pl'.atomAddr sub.id).toNat = (pl.atomAddr parent.id).toNat + startOff := by
    rw [haddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt1 : startOff < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    exact Nat.mod_eq_of_lt (by omega)
  have halign_sub : (pl'.atomAddr sub.id).toNat % Nat.max sub.align 4 = 0 := by
    have hp_sub : (pl.atomAddr parent.id).toNat % Nat.max sub.align 4 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hdiv_align)
        (Nat.dvd_of_mod_eq_zero halign_p))
    rw [haddr_toNat, Nat.add_mod, hp_sub, hstart_align]
    simp
  unfold codeAtomRealizesSlice
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hlen4, length_drop_take_of_le slice (by omega), halign_sub, by omega, ?_, ?_⟩
  · intro r hr; rw [hsubRel] at hr; cases hr
  · refine codeAtomRealizesWords_noRelocs_of_words_eq sub pl' (pl'.atomAddr sub.id) hsubRel
      (sub.bytes.length / 4) 0 sub.bytes ((slice.drop startOff).take sub.bytes.length)
      (fun i hi => ?_)
    have h4i : 4 * i + 4 ≤ sub.bytes.length := by omega
    rw [word32OfBytesLE_drop_take slice h4i, hbytes_eq, word32OfBytesLE_drop_take parent.bytes h4i]
    have hnone : relocSiteAt parent.relocs (startOff + 4 * i) = none := by
      cases hr : relocSiteAt parent.relocs (startOff + 4 * i) with
      | none => rfl
      | some r =>
        obtain ⟨hmem, hoff⟩ := relocSiteAt_some hr
        have hout := hno_rel r hmem
        omega
    exact codeAtomRealizesSlice_noReloc hreal (by omega) (by omega) hnone

end AtomSep.ObjLink
end
