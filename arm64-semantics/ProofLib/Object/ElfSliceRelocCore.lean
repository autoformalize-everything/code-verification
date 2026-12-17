/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.RelocCore
public import ProofLib.Object.ElfSliceCore
public meta import Lean
public meta import AsmCore.Surface.IncludeBytes
public meta import ProofLib.Object.RelocCore

/-!
# Architecture-Parameterized Data-Atom Realization, Subrange Bridges, & `slice_atom_bytes%` (`ProofLib.Object.ElfSliceRelocCore`)

- **Layer / Role**: Untrusted, pure, ISA-agnostic object-linking soundness infrastructure
  (`ProofLib.Object`, depending only on `ProofLib.Object.RelocCore`, `ProofLib.Object.ElfSliceCore`,
  `AsmCore.Surface.IncludeBytes`, and `Lean` — zero ISA-specific and zero `Iris` imports).
- **Purpose & Key Exports**:
  1. Pure byte-slice and 32-bit little-endian word lemmas (`word32OfBytesLE_drop`,
     `word32OfBytesLE_take`, `word32OfBytesLE_drop_take`, `length_drop_take_of_le`).
  2. Generic relocation-site lookup (`relocSiteAtFor_some`) and `PT_LOAD` read-only / `.bss`
     soundness (`phdrMapsFileSlice_ro_sound_for`, `phdrMapsFileSlice_take_exact_for`,
     `checkPhdrSliceRODataAtomFor_sound`, `checkPhdrBssDataAtomFor_sound`).
  3. Generic `RelocArch`-parameterized data-atom realization soundness (`DataRelocPropFor`,
     `dataAtomRealizesSliceFor_bounds`, `dataAtomRealizesSliceFor_noRelocs`,
     `dataAtomRealizesSliceFor_noRelocs_eq`, `dataAtomRealizesSliceFor_reloc`,
     `dataAtomRealizesSliceFor_byte`, `dataAtomRealizesSliceFor_maskDeadSyms`).
  4. Subrange payload bridges (`CodeAtomFor.rangeBytes_of_full`, `CodeAtomFor.rangeBytes_of_presliced`,
     `wordAtRange_eq_word32OfBytesLE_of_full_for`, `wordAtRange_eq_word32OfBytesLE_of_presliced_for`).
  5. Compile-time byte-slice elaborator `slice_atom_bytes%` over `CodeAtomFor`, `ObjDataAtomFor`,
     or `List (BitVec 8)`.
-/

public section

set_option autoImplicit false

namespace AtomSep.ObjLink

/-! ## 1. Pure Byte-Slice & Word Helpers -/

private theorem drop_drop_eq {α : Type} : ∀ (a b : Nat) (xs : List α),
    (xs.drop a).drop b = xs.drop (a + b)
  | 0, _, _ => by simp only [List.drop_zero, Nat.zero_add]
  | _ + 1, _, [] => by simp only [List.drop_nil]
  | a + 1, b, _ :: xs => by
    simp only [List.drop_succ_cons, Nat.succ_add]
    exact drop_drop_eq a b xs

private theorem getD_drop (xs : List (BitVec 8)) (off k : Nat) :
    (xs.drop off).getD k 0#8 = xs.getD (off + k) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Reading a 32-bit little-endian word at `k` from `xs.drop off` equals reading at `off + k`. -/
theorem word32OfBytesLE_drop (xs : List (BitVec 8)) (off k : Nat) :
    AsmCore.word32OfBytesLE (xs.drop off) k = AsmCore.word32OfBytesLE xs (off + k) := by
  unfold AsmCore.word32OfBytesLE
  simp only [getD_drop, Nat.add_assoc]

/-- Exact length of `(xs.drop start).take len` whenever `start + len ≤ xs.length`. -/
theorem length_drop_take_of_le {α : Type _} (xs : List α) {start len : Nat}
    (h : start + len ≤ xs.length) :
    ((xs.drop start).take len).length = len := by
  rw [List.length_take, List.length_drop]
  omega

/-- Reading a 32-bit little-endian word inside `xs.take len` when `off + 4 ≤ len`. -/
theorem word32OfBytesLE_take (xs : List (BitVec 8)) {len off : Nat} (h : off + 4 ≤ len) :
    AsmCore.word32OfBytesLE (xs.take len) off = AsmCore.word32OfBytesLE xs off := by
  have hget : ∀ k : Nat, off + k < len → (xs.take len).getD (off + k) 0#8 = xs.getD (off + k) 0#8 := by
    intro k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  unfold AsmCore.word32OfBytesLE
  rw [show off = off + 0 from rfl]
  rw [hget 0 (by omega), show (off + 0) + 1 = off + 1 by omega, hget 1 (by omega),
      show (off + 0) + 2 = off + 2 by omega, hget 2 (by omega),
      show (off + 0) + 3 = off + 3 by omega, hget 3 (by omega)]

/-- Reading a 32-bit little-endian word from `(xs.drop start).take len` when `off + 4 ≤ len`. -/
theorem word32OfBytesLE_drop_take (xs : List (BitVec 8)) {start len off : Nat}
    (h : off + 4 ≤ len) :
    AsmCore.word32OfBytesLE ((xs.drop start).take len) off =
      AsmCore.word32OfBytesLE xs (start + off) := by
  rw [word32OfBytesLE_take _ h, word32OfBytesLE_drop]

/-- Any `arch.RelocSite` returned by `relocSiteAtFor arch relocs off` belongs to `relocs` at `off`. -/
theorem relocSiteAtFor_some {RK : Type} {arch : RelocArch RK} {relocs : List arch.RelocSite}
    {off : Nat} {r : arch.RelocSite} (h : relocSiteAtFor arch relocs off = some r) :
    r ∈ relocs ∧ arch.relOffset r = off := by
  unfold relocSiteAtFor at h
  induction relocs with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.find?] at h
    cases heq : (arch.relOffset hd == off)
    · rw [heq] at h
      obtain ⟨hmem, hoff⟩ := ih h
      exact ⟨List.mem_cons.mpr (Or.inr hmem), hoff⟩
    · rw [heq] at h
      injection h with hr
      subst hr
      exact ⟨List.mem_cons.mpr (Or.inl rfl), beq_iff_eq.mp heq⟩

/-! ## 2. Generic `PT_LOAD` Read-Only, Exact-Header, & `.bss` Soundness -/

/-- Read-only (`PF_R`, non-`PF_W`: `wantFlags = 4, forbidFlags = 2`) soundness of
    `phdrMapsFileSliceFor`, covering both `Perm.ro` and `--no-rosegment` `Perm.rx` segments. -/
theorem phdrMapsFileSlice_ro_sound_for {cfg : AsmCore.Process.ElfArchConfig} {eMachine : Nat}
    {elfBytes : List (BitVec 8)} {img : AsmCore.Process.ElfImage}
    {inputs : AsmCore.Process.ProcessInputs} {mem : AsmCore.Memory}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img)
    (hload : ElfMemLoadedFor cfg img inputs mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len 4 2 = true) :
    vaddr.toNat + len ≤ img.brkStart.toNat ∧
    slice.length = len ∧
    mem.readBytes vaddr len = slice ∧
    ∀ (i : Nat) (hi : i < len),
      let a := vaddr + BitVec.ofNat 64 i
      (mem.perm a = some AsmCore.Perm.ro ∨ mem.perm a = some AsmCore.Perm.rx) ∧
      mem.Frozen a ∧
      mem.isLazyFree a = false ∧
      mem.read8 a = slice[i]'(by
        have := (phdrMapsFileSlice_sound_for hparse hload hhdr hslice hcheck).2.1
        omega) := by
  obtain ⟨hbrk, hlen, hrb, pFlags, hwant, hforbid, hpt⟩ :=
    phdrMapsFileSlice_sound_for hparse hload hhdr hslice hcheck
  refine ⟨hbrk, hlen, hrb, ?_⟩
  intro i hi
  dsimp only
  obtain ⟨hp, hl, hb⟩ := hpt i hi
  rw [hwant, hforbid] at hp
  cases hx : ((pFlags &&& 1) != 0)
  · rw [hx] at hp
    have hp' : mem.perm (vaddr + BitVec.ofNat 64 i) = some AsmCore.Perm.ro := hp
    refine ⟨Or.inl hp', ?_, hl, hb⟩
    simp [AsmCore.Mem.Frozen, hp', AsmCore.Perm.ro, AsmCore.Perm.frozen]
  · rw [hx] at hp
    have hp' : mem.perm (vaddr + BitVec.ofNat 64 i) = some AsmCore.Perm.rx := hp
    refine ⟨Or.inr hp', ?_, hl, hb⟩
    simp [AsmCore.Mem.Frozen, hp', AsmCore.Perm.rx, AsmCore.Perm.frozen]

private theorem listGetByte_take (bs : List (BitVec 8)) {off n : Nat} (h : off < n) :
    AsmCore.Process.listGetByte (bs.take n) off = AsmCore.Process.listGetByte bs off := by
  unfold AsmCore.Process.listGetByte
  rw [List.drop_take]
  obtain ⟨m, hm⟩ : ∃ m, n - off = m + 1 := ⟨n - off - 1, by omega⟩
  rw [hm]
  cases bs.drop off <;> rfl

private theorem anyProgramHeader_take (p : List (BitVec 8) → Bool)
    (hp : ∀ (ph : List (BitVec 8)) (m : Nat), 56 ≤ m → p (ph.take m) = p ph) :
    ∀ (n : Nat) (tbl : List (BitVec 8)),
      anyProgramHeader p n (tbl.take (56 * n)) = anyProgramHeader p n tbl
  | 0, _ => rfl
  | n + 1, tbl => by
    unfold anyProgramHeader
    have hhead : p (tbl.take (56 * (n + 1))) = p tbl := hp tbl (56 * (n + 1)) (by omega)
    have hdrop : (tbl.take (56 * (n + 1))).drop 56 = (tbl.drop 56).take (56 * n) := by
      rw [List.drop_take]
      congr 1
    rw [hhead, hdrop, anyProgramHeader_take p hp n (tbl.drop 56)]

/-- Truncating `hdrBytes` to the exact `64 + 56 * nHdr` header+phdr prefix preserves
    `phdrMapsFileSliceFor`. -/
theorem phdrMapsFileSlice_take_exact_for {eMachine : Nat} {hdrBytes : List (BitVec 8)}
    {nHdr fileOff : Nat} {vaddr : BitVec 64} {len wf ff : Nat}
    (h : phdrMapsFileSliceFor eMachine hdrBytes nHdr fileOff vaddr len wf ff = true) :
    hdrBytes.length ≥ 64 + 56 * nHdr ∧
    phdrMapsFileSliceFor eMachine (hdrBytes.take (64 + 56 * nHdr)) nHdr fileOff vaddr len wf ff = true := by
  have ⟨hhdr, hany⟩ := Bool.and_eq_true _ _ |>.mp h
  have hhdr_u := hhdr
  simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hhdr_u
  have hlen : hdrBytes.length ≥ 64 + 56 * nHdr := hhdr_u.1
  have hn_pos : nHdr > 0 := hhdr_u.2.1
  refine ⟨hlen, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
  · conv =>
      lhs
      unfold elf64HeaderOkFor
      rw [List.length_take, Nat.min_eq_left hlen,
        decide_eq_true (Nat.le_refl _), ← decide_eq_true hlen,
        listGetByte_take hdrBytes (by omega),
        listGetByte_take hdrBytes (by omega),
        listGetByte_take hdrBytes (by omega),
        listGetByte_take hdrBytes (by omega),
        listGetByte_take hdrBytes (by omega),
        listGetByte_take hdrBytes (by omega),
        listReadU16LE_take hdrBytes (by omega),
        listReadU16LE_take hdrBytes (by omega),
        listReadU64LE_take hdrBytes (by omega),
        listReadU16LE_take hdrBytes (by omega),
        listReadU16LE_take hdrBytes (by omega)]
    exact hhdr
  · have hdrop : (hdrBytes.take (64 + 56 * nHdr)).drop 64 = (hdrBytes.drop 64).take (56 * nHdr) := by
      rw [List.drop_take]
      congr 1
      omega
    have hp : ∀ (ph : List (BitVec 8)) (m : Nat), 56 ≤ m →
        phdrEntryMapsFileSlice fileOff vaddr len wf ff (ph.take m) =
        phdrEntryMapsFileSlice fileOff vaddr len wf ff ph := by
      intro ph m hm
      unfold phdrEntryMapsFileSlice
      rw [listReadU32LE_take ph (by omega), listReadU32LE_take ph (by omega),
        listReadU64LE_take ph (by omega), listReadU64LE_take ph (by omega),
        listReadU64LE_take ph (by omega), listReadU64LE_take ph (by omega)]
    rw [hdrop, anyProgramHeader_take _ hp nHdr (hdrBytes.drop 64)]
    exact hany

/-- Soundness of `checkPhdrBssDataAtomFor` against `ElfImage.parseFor` and `ElfMemLoadedFor`:
    every byte of the `.bss` atom is mapped `Perm.rw`, non-`lazyFree`, and zero-initialized. -/
theorem checkPhdrBssDataAtomFor_sound {RK : Type} {arch : RelocArch RK}
    {cfg : AsmCore.Process.ElfArchConfig} {elfBytes : List (BitVec 8)}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {mem : AsmCore.Memory} {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img)
    (hload : ElfMemLoadedFor cfg img inputs mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hcheck : checkPhdrBssDataAtomFor arch hdrBytes atom pl = true) :
    let base := pl.atomAddr (arch.dataId atom)
    base.toNat + arch.dataSize atom ≤ img.brkStart.toNat ∧
    base.toNat % Nat.max (arch.dataAlign atom) 1 = 0 ∧
    mem.readBytes base (arch.dataSize atom) = List.replicate (arch.dataSize atom) 0#8 ∧
    ∀ (i : Nat), i < arch.dataSize atom →
      let a := base + BitVec.ofNat 64 i
      mem.perm a = some AsmCore.Perm.rw ∧
      mem.isLazyFree a = false ∧
      mem.read8 a = 0#8 := by
  dsimp only
  unfold checkPhdrBssDataAtomFor at hcheck
  have ⟨h1234, hany⟩ := Bool.and_eq_true _ _ |>.mp hcheck
  have ⟨h123, hhok⟩ := Bool.and_eq_true _ _ |>.mp h1234
  have ⟨h12, _⟩ := Bool.and_eq_true _ _ |>.mp h123
  have ⟨_, halignB⟩ := Bool.and_eq_true _ _ |>.mp h12
  have halign : (pl.atomAddr (arch.dataId atom)).toNat % Nat.max (arch.dataAlign atom) 1 = 0 :=
    beq_iff_eq.mp halignB
  obtain ⟨hbrk, hrb, hpt⟩ :=
    phdrBssRange_sound_for (eMachine := arch.eMachine) hparse hload hhdr hhok hany
  exact ⟨hbrk, halign, hrb, hpt⟩

/-! ## 3. Generic Data-Atom Realization Soundness & Placement Congruence -/

/-- Alignment, length, and address-space bounds extracted from `dataAtomRealizesSliceFor`. -/
theorem dataAtomRealizesSliceFor_bounds {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : dataAtomRealizesSliceFor arch atom pl slice = true) :
    slice.length = arch.dataSize atom ∧
    (pl.atomAddr (arch.dataId atom)).toNat % Nat.max (arch.dataAlign atom) 1 = 0 ∧
    (pl.atomAddr (arch.dataId atom)).toNat + arch.dataSize atom ≤ 2 ^ 48 := by
  unfold dataAtomRealizesSliceFor at h
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem headD_drop_eq_getD : ∀ (cur : Nat) (xs : List (BitVec 8)),
    (xs.drop cur).headD 0#8 = xs.getD cur 0#8
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => by simp only [List.drop_nil, List.headD_nil, List.getD_nil]
  | k + 1, _ :: tl => by
    simp only [List.drop_succ_cons, headD_drop_eq_getD k tl, List.getD_cons_succ]

private theorem tail_drop_eq : ∀ (cur : Nat) (xs : List (BitVec 8)),
    (xs.drop cur).tail = xs.drop (cur + 1)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: tl => by simp only [List.drop_succ_cons, tail_drop_eq k tl]

private theorem dataAtomRealizesBytesFor_noRelocs_loop {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) (hnorel : arch.dataRelocs atom = []) :
    ∀ (fuel cur i : Nat),
      cur + fuel = arch.dataSize atom →
      cur ≤ i →
      i < arch.dataSize atom →
      dataAtomRealizesBytesFor arch atom pl (pl.atomAddr (arch.dataId atom)) fuel cur
        ((arch.dataBytes atom).drop cur) (slice.drop cur) = true →
      slice.getD i 0#8 = (arch.dataBytes atom).getD i 0#8
  | 0, cur, i, hsum, hle, hlt, _ => by omega
  | fuel + 1, cur, i, hsum, hle, hlt, hloop => by
    unfold dataAtomRealizesBytesFor at hloop
    have hnge : ¬(cur ≥ arch.dataSize atom) := by omega
    simp only [hnge, ↓reduceIte] at hloop
    have hrel_none : relocSiteAtFor arch (arch.dataRelocs atom) cur = none := by
      rw [hnorel]; rfl
    rw [hrel_none] at hloop
    dsimp only at hloop
    rw [headD_drop_eq_getD, headD_drop_eq_getD, tail_drop_eq, tail_drop_eq] at hloop
    simp only [Bool.and_eq_true, beq_iff_eq] at hloop
    by_cases heq : i = cur
    · subst heq; exact hloop.1
    · exact dataAtomRealizesBytesFor_noRelocs_loop arch atom pl slice hnorel fuel (cur + 1) i
        (by omega) (by omega) hlt hloop.2

/-- When `arch.dataRelocs atom = []`, `dataAtomRealizesSliceFor` implies every byte of `slice`
    equals `(arch.dataBytes atom).getD i 0#8` (raw initializers zero-padded to `arch.dataSize atom`). -/
theorem dataAtomRealizesSliceFor_noRelocs {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : dataAtomRealizesSliceFor arch atom pl slice = true)
    (hnorel : arch.dataRelocs atom = []) :
    slice.length = arch.dataSize atom ∧
    ∀ (i : Nat) (hi : i < arch.dataSize atom),
      slice[i]'(by rw [(dataAtomRealizesSliceFor_bounds hreal).1]; exact hi) =
        (arch.dataBytes atom).getD i 0#8 := by
  have hslice_len := (dataAtomRealizesSliceFor_bounds hreal).1
  unfold dataAtomRealizesSliceFor at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hloop := hreal.2.2.2
  refine ⟨hslice_len, ?_⟩
  intro i hi
  have hgetD := dataAtomRealizesBytesFor_noRelocs_loop arch atom pl slice hnorel (arch.dataSize atom) 0 i
    (by omega) (by omega) hi (by simpa only [List.drop_zero] using hloop)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hgetD
  exact hgetD

/-- When `arch.dataRelocs atom = []` and `(arch.dataBytes atom).length = arch.dataSize atom`,
    `slice = arch.dataBytes atom`. -/
theorem dataAtomRealizesSliceFor_noRelocs_eq {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : dataAtomRealizesSliceFor arch atom pl slice = true)
    (hnorel : arch.dataRelocs atom = [])
    (hlen : (arch.dataBytes atom).length = arch.dataSize atom) :
    slice = arch.dataBytes atom := by
  obtain ⟨hslice_len, hpt⟩ := dataAtomRealizesSliceFor_noRelocs hreal hnorel
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have h := hpt i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at h
  exact h

/-- Soundness of `checkPhdrSliceRODataAtomFor` against `ElfImage.parseFor` and `ElfMemLoadedFor`. -/
theorem checkPhdrSliceRODataAtomFor_sound {RK : Type} {arch : RelocArch RK}
    {cfg : AsmCore.Process.ElfArchConfig} {elfBytes : List (BitVec 8)}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {mem : AsmCore.Memory} {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (hparse : AsmCore.Process.ElfImage.parseFor cfg elfBytes = Except.ok img)
    (hload : ElfMemLoadedFor cfg img inputs mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take (arch.dataSize atom))
    (hcheck : checkPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl slice = true) :
    let base := pl.atomAddr (arch.dataId atom)
    (arch.dataKind atom).isReadOnly = true ∧
    base.toNat + arch.dataSize atom ≤ img.brkStart.toNat ∧
    base.toNat % Nat.max (arch.dataAlign atom) 1 = 0 ∧
    slice.length = arch.dataSize atom ∧
    dataAtomRealizesSliceFor arch atom pl slice = true ∧
    mem.readBytes base (arch.dataSize atom) = slice ∧
    ∀ (i : Nat) (hi : i < arch.dataSize atom),
      let a := base + BitVec.ofNat 64 i
      (mem.perm a = some AsmCore.Perm.ro ∨ mem.perm a = some AsmCore.Perm.rx) ∧
      mem.Frozen a ∧
      mem.isLazyFree a = false ∧
      mem.read8 a = slice[i]'(by
        have := (dataAtomRealizesSliceFor_bounds (by
          unfold checkPhdrSliceRODataAtomFor at hcheck
          simp only [Bool.and_eq_true] at hcheck
          exact hcheck.2)).1
        omega) := by
  dsimp only
  unfold checkPhdrSliceRODataAtomFor at hcheck
  have ⟨h12, hreal⟩ := Bool.and_eq_true _ _ |>.mp hcheck
  have ⟨hro, hphdr⟩ := Bool.and_eq_true _ _ |>.mp h12
  obtain ⟨hslice_len, halign, _⟩ := dataAtomRealizesSliceFor_bounds hreal
  obtain ⟨hhdr_len, hphdr_exact⟩ := phdrMapsFileSlice_take_exact_for hphdr
  let nHdr := AsmCore.Process.listReadU16LE hdrBytes 56
  have htake_eq : hdrBytes.take (64 + 56 * nHdr) = elfBytes.take (64 + 56 * nHdr) := by
    have hhdr_len' : (elfBytes.take (64 + 56 * ePhnum)).length ≥ 64 + 56 * nHdr := by
      rw [← hhdr]; exact hhdr_len
    have hle : 64 + 56 * nHdr ≤ 64 + 56 * ePhnum := by
      rw [List.length_take] at hhdr_len'
      omega
    rw [hhdr, List.take_take, Nat.min_eq_left hle]
  obtain ⟨hbrk, _, hrb, hpt⟩ :=
    phdrMapsFileSlice_ro_sound_for hparse hload htake_eq hslice hphdr_exact
  exact ⟨hro, hbrk, halign, hslice_len, hreal, hrb, hpt⟩

/-- Propositional characterization of a data-section relocation `r` at `off`. -/
@[expose] def DataRelocPropFor {RK : Type} (arch : RelocArch RK) (atom : arch.ObjDataAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) (off : Nat) (r : arch.RelocSite) : Prop :=
  let t := pl.resolveTarget (arch.relTarget r) (arch.relAddend r)
  let pc := pl.atomAddr (arch.dataId atom) + BitVec.ofNat 64 off
  match arch.dataRelocClass (arch.relKind r) with
  | .abs64 =>
    off + 8 ≤ arch.dataSize atom ∧ (slice.drop off).take 8 = AsmCore.leBytes64 t
  | .abs32 =>
    off + 4 ≤ arch.dataSize atom ∧ (slice.drop off).take 4 = AsmCore.leBytes32 (t.setWidth 32)
  | .prel32 =>
    off + 4 ≤ arch.dataSize atom ∧
    Prel32InRangeCore pc t ∧
    (slice.drop off).take 4 = AsmCore.leBytes32 ((t - pc).setWidth 32)
  | .none => False

private theorem dataAtomRealizesBytesFor_extract {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) {off : Nat}
    (hnot_in : isInsideDataRelocFor arch atom off = false) :
    ∀ (fuel cur : Nat),
      arch.dataSize atom ≤ cur + fuel →
      cur ≤ off →
      off < arch.dataSize atom →
      dataAtomRealizesBytesFor arch atom pl (pl.atomAddr (arch.dataId atom)) fuel cur
        ((arch.dataBytes atom).drop cur) (slice.drop cur) = true →
      match relocSiteAtFor arch (arch.dataRelocs atom) off with
      | some r => DataRelocPropFor arch atom pl slice off r
      | none => slice.getD off 0#8 = (arch.dataBytes atom).getD off 0#8
  | 0, cur, hfuel, hle, hlt, _ => by omega
  | fuel + 1, cur, hfuel, hle, hlt, hloop => by
    have hnot_in' : ∀ r ∈ arch.dataRelocs atom,
        ¬(arch.relOffset r < off ∧ off < arch.relOffset r + dataRelocWidthFor arch (arch.relKind r)) := by
      unfold isInsideDataRelocFor at hnot_in
      simp only [List.any_eq_false, decide_eq_true_eq] at hnot_in
      exact hnot_in
    unfold dataAtomRealizesBytesFor at hloop
    have hnge : ¬(cur ≥ arch.dataSize atom) := by omega
    simp only [hnge, ↓reduceIte] at hloop
    cases hrel : relocSiteAtFor arch (arch.dataRelocs atom) cur with
    | none =>
      rw [hrel] at hloop
      dsimp only at hloop
      rw [headD_drop_eq_getD, headD_drop_eq_getD, tail_drop_eq, tail_drop_eq] at hloop
      simp only [Bool.and_eq_true, beq_iff_eq] at hloop
      by_cases heq : off = cur
      · subst heq
        rw [hrel]
        exact hloop.1
      · exact dataAtomRealizesBytesFor_extract arch atom pl slice hnot_in fuel (cur + 1)
          (by omega) (by omega) hlt hloop.2
    | some r =>
      rw [hrel] at hloop
      dsimp only at hloop
      obtain ⟨hmem, hoff_r⟩ := relocSiteAtFor_some hrel
      have hskip := hnot_in' r hmem
      cases hk : arch.dataRelocClass (arch.relKind r) with
      | none =>
        rw [hk] at hloop; cases hloop
      | abs64 =>
        rw [hk] at hloop; dsimp only at hloop
        rw [drop_drop_eq, drop_drop_eq] at hloop
        simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, beq_iff_eq] at hloop
        by_cases heq : off = cur
        · subst heq
          rw [hrel]
          unfold DataRelocPropFor
          dsimp only
          rw [hk]
          exact ⟨hloop.1, hloop.2.1⟩
        · have hge8 : cur + 8 ≤ off := by simp only [dataRelocWidthFor, hk] at hskip; omega
          exact dataAtomRealizesBytesFor_extract arch atom pl slice hnot_in fuel (cur + 8)
            (by omega) hge8 hlt hloop.2.2
      | abs32 =>
        rw [hk] at hloop; dsimp only at hloop
        rw [drop_drop_eq, drop_drop_eq] at hloop
        simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, beq_iff_eq] at hloop
        by_cases heq : off = cur
        · subst heq
          rw [hrel]
          unfold DataRelocPropFor
          dsimp only
          rw [hk]
          exact ⟨hloop.1, hloop.2.1⟩
        · have hge4 : cur + 4 ≤ off := by simp only [dataRelocWidthFor, hk] at hskip; omega
          exact dataAtomRealizesBytesFor_extract arch atom pl slice hnot_in fuel (cur + 4)
            (by omega) hge4 hlt hloop.2.2
      | prel32 =>
        rw [hk] at hloop; dsimp only at hloop
        rw [drop_drop_eq, drop_drop_eq] at hloop
        simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, prel32InRangeBV_iff_core,
          beq_iff_eq] at hloop
        by_cases heq : off = cur
        · subst heq
          rw [hrel]
          unfold DataRelocPropFor
          dsimp only
          rw [hk]
          exact ⟨hloop.1, hloop.2.1, hloop.2.2.1⟩
        · have hge4 : cur + 4 ≤ off := by simp only [dataRelocWidthFor, hk] at hskip; omega
          exact dataAtomRealizesBytesFor_extract arch atom pl slice hnot_in fuel (cur + 4)
            (by omega) hge4 hlt hloop.2.2.2

/-- Per-offset data-relocation extraction when `relocSiteAtFor arch (arch.dataRelocs atom) off = some r`
    and `off` does not lie strictly inside an earlier multi-byte data relocation. -/
theorem dataAtomRealizesSliceFor_reloc {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {r : arch.RelocSite}
    (hreal : dataAtomRealizesSliceFor arch atom pl slice = true)
    (hoff : off < arch.dataSize atom)
    (hrel : relocSiteAtFor arch (arch.dataRelocs atom) off = some r)
    (hnot_in : isInsideDataRelocFor arch atom off = false) :
    DataRelocPropFor arch atom pl slice off r := by
  unfold dataAtomRealizesSliceFor at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hext := dataAtomRealizesBytesFor_extract arch atom pl slice hnot_in (arch.dataSize atom) 0
    (by omega) (by omega) hoff (by simpa only [List.drop_zero] using hreal.2.2.2)
  rw [hrel] at hext
  exact hext

/-- Per-offset raw-byte extraction when `relocSiteAtFor arch (arch.dataRelocs atom) off = none`
    and `off` does not lie strictly inside an earlier multi-byte data relocation. -/
theorem dataAtomRealizesSliceFor_byte {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat}
    (hreal : dataAtomRealizesSliceFor arch atom pl slice = true)
    (hoff : off < arch.dataSize atom)
    (hnone : relocSiteAtFor arch (arch.dataRelocs atom) off = none)
    (hnot_in : isInsideDataRelocFor arch atom off = false) :
    slice[off]'(by rw [(dataAtomRealizesSliceFor_bounds hreal).1]; exact hoff) =
      (arch.dataBytes atom).getD off 0#8 := by
  have hslice_len := (dataAtomRealizesSliceFor_bounds hreal).1
  unfold dataAtomRealizesSliceFor at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have hext := dataAtomRealizesBytesFor_extract arch atom pl slice hnot_in (arch.dataSize atom) 0
    (by omega) (by omega) hoff (by simpa only [List.drop_zero] using hreal.2.2.2)
  rw [hnone] at hext
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hext
  exact hext

private theorem dataAtomRealizesBytesFor_maskDeadSyms {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (dead : List String) (base : BitVec 64)
    (hno : noDeadSymRelocsFor arch dead (arch.dataRelocs atom) = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytesFor arch atom (maskDeadSyms pl dead) base fuel off atomRest sliceRest =
        dataAtomRealizesBytesFor arch atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytesFor]
    split
    · rfl
    · cases hrel : relocSiteAtFor arch (arch.dataRelocs atom) off with
      | none =>
        rw [dataAtomRealizesBytesFor_maskDeadSyms arch atom pl dead base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAtFor_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [maskDeadSyms_resolveTarget_of_noDead pl dead (arch.relTarget r) (arch.relAddend r) hno1]
        cases arch.dataRelocClass (arch.relKind r) <;>
          simp only [dataAtomRealizesBytesFor_maskDeadSyms arch atom pl dead base hno fuel]

/-- `dataAtomRealizesSliceFor` is invariant under `maskDeadSyms` when no relocation in `atom`
    references any symbol in `dead`. -/
theorem dataAtomRealizesSliceFor_maskDeadSyms {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    {dead : List String} {slice : List (BitVec 8)}
    (hno : noDeadSymRelocsFor arch dead (arch.dataRelocs atom) = true) :
    dataAtomRealizesSliceFor arch atom (maskDeadSyms pl dead) slice =
      dataAtomRealizesSliceFor arch atom pl slice := by
  unfold dataAtomRealizesSliceFor
  simp only [maskDeadSyms_atomAddr,
    dataAtomRealizesBytesFor_maskDeadSyms arch atom pl dead (pl.atomAddr (arch.dataId atom)) hno]
  rfl

/-! ## 4. Generic `arch.CodeAtom` Subrange Payload Bridges -/

/-- On a full parent `arch.CodeAtom` (`startOff ≤ endOff ≤ (arch.codeBytes atom).length`),
    `codeRangeBytesFor` equals `((arch.codeBytes atom).drop startOff).take (endOff - startOff)`. -/
theorem codeRangeBytesFor_of_full {RK : Type} (arch : RelocArch RK) (atom : arch.CodeAtom)
    {startOff endOff : Nat} (h1 : startOff ≤ endOff) (h2 : endOff ≤ (arch.codeBytes atom).length) :
    codeRangeBytesFor arch atom startOff endOff =
      ((arch.codeBytes atom).drop startOff).take (endOff - startOff) := by
  unfold codeRangeBytesFor
  by_cases hpos : 0 < startOff
  · have hne : ((arch.codeBytes atom).length == endOff - startOff) = false :=
      beq_false_of_ne (by omega)
    simp [hpos, hne]
  · have hz : startOff = 0 := by omega
    subst hz
    simp

/-- On a pre-sliced sub-atom (`(arch.codeBytes atom).length = endOff - startOff` with
    `startOff ≤ endOff`), `codeRangeBytesFor` equals `arch.codeBytes atom`. -/
theorem codeRangeBytesFor_of_presliced {RK : Type} (arch : RelocArch RK) (atom : arch.CodeAtom)
    {startOff endOff : Nat} (h1 : startOff ≤ endOff)
    (h2 : (arch.codeBytes atom).length = endOff - startOff) :
    codeRangeBytesFor arch atom startOff endOff = arch.codeBytes atom := by
  unfold codeRangeBytesFor
  by_cases hpos : 0 < startOff
  · simp [hpos, h2]
  · have hz : startOff = 0 := by omega
    subst hz
    simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (by omega)

/-- On a full parent `arch.CodeAtom`, `codeWordAtRangeFor` at `off ∈ [startOff, endOff - 4]` reads
    `arch.codeBytes atom` at `off`. -/
@[simp] theorem wordAtRange_eq_word32OfBytesLE_of_full_for {RK : Type} (arch : RelocArch RK)
    (atom : arch.CodeAtom) {startOff endOff off : Nat}
    (hstart : startOff ≤ off) (hoff : off + 4 ≤ endOff)
    (hend : endOff ≤ (arch.codeBytes atom).length) :
    codeWordAtRangeFor arch atom startOff endOff off =
      AsmCore.word32OfBytesLE (arch.codeBytes atom) off := by
  unfold codeWordAtRangeFor
  rw [codeRangeBytesFor_of_full arch atom (by omega) hend,
      word32OfBytesLE_drop_take (arch.codeBytes atom) (by omega),
      Nat.add_sub_of_le hstart]

/-- On a pre-sliced sub-atom (`(arch.codeBytes atom).length = endOff - startOff`),
    `codeWordAtRangeFor` reads `arch.codeBytes atom` at `off - startOff`. -/
@[simp] theorem wordAtRange_eq_word32OfBytesLE_of_presliced_for {RK : Type} (arch : RelocArch RK)
    (atom : arch.CodeAtom) {startOff endOff off : Nat}
    (h1 : startOff ≤ endOff) (h2 : (arch.codeBytes atom).length = endOff - startOff) :
    codeWordAtRangeFor arch atom startOff endOff off =
      AsmCore.word32OfBytesLE (arch.codeBytes atom) (off - startOff) := by
  unfold codeWordAtRangeFor
  rw [codeRangeBytesFor_of_presliced arch atom h1 h2]

end AtomSep.ObjLink
end

/-! ## 5. Compile-Time Byte-Slice Extractor (`slice_atom_bytes%`) -/

@[expose] public meta section

namespace AtomSep.ObjLink

open Lean Meta Elab Term

namespace SliceAtomBytesImpl

/-- Run a `MetaM` action with elevated `maxRecDepth` so large `CodeAtomFor` byte lists unfold cleanly. -/
def withSliceRecDepth {α : Type} (k : MetaM α) : MetaM α :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 131072)) k

/-- Fast syntactic `Nat` decoder before falling back to `whnf`. -/
partial def evalNatFast? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  match c.rawNatLit? with
  | some n => some n
  | none =>
    if c.isConstOf ``Nat.zero then some 0
    else if c.isAppOfArity ``Nat.succ 1 then (evalNatFast? (c.getArg! 0)).map (· + 1)
    else if c.isAppOfArity ``OfNat.ofNat 3 then evalNatFast? (c.getArg! 1)
    else none

/-- Evaluate a compile-time `Nat` expression, unfolding `abbrev` / `@[expose]` / local constants. -/
partial def evalGroundNat (label : String) (e0 : Expr) : MetaM Nat :=
  withSliceRecDepth do
    if let some n := evalNatFast? e0 then
      return n
    let mut e := (← instantiateMVars e0).cleanupAnnotations
    let env ← getEnv
    for _ in [0 : 32] do
      if let some n := evalNatFast? e then
        return n
      let fn := e.getAppFn
      if let .const nm lvls := fn then
        if let some (.defnInfo dval) := env.find? nm then
          e := (dval.value.instantiateLevelParams dval.levelParams lvls).beta e.getAppArgs
          continue
      break
    let w ← withTransparency .all <| whnf e
    if let some n := evalNatFast? w then
      return n
    throwError "slice_atom_bytes%: expected concrete `{label} : Nat`, got `{e0}`"

/-- Decode a single ground `BitVec 8` element in `BitVec.ofNat`, `BitVec.ofFin`, or `OfNat.ofNat` form. -/
def decodeGroundByte (e0 : Expr) : MetaM UInt8 := do
  let c := e0.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 then
    if let some n := evalNatFast? (c.getArg! 1) then
      return (n % 256).toUInt8
  if c.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := evalNatFast? (c.getArg! 1) then
      return (n % 256).toUInt8
  if c.isAppOfArity ``BitVec.ofFin 2 then
    let fk := (c.getArg! 1).cleanupAnnotations
    if fk.isAppOfArity ``Fin.mk 3 then
      if let some n := evalNatFast? (fk.getArg! 1) then
        return (n % 256).toUInt8
    if fk.isAppOfArity ``OfNat.ofNat 3 then
      if let some n := evalNatFast? (fk.getArg! 1) then
        return (n % 256).toUInt8
  let w ← withSliceRecDepth <| withTransparency .all <| whnf c
  let wc := w.cleanupAnnotations
  if wc.isAppOfArity ``BitVec.ofFin 2 then
    let fk ← withSliceRecDepth <| withTransparency .all <| whnf (wc.getArg! 1)
    let fkc := fk.cleanupAnnotations
    if fkc.isAppOfArity ``Fin.mk 3 then
      let n ← evalGroundNat "byte" (fkc.getArg! 1)
      return (n % 256).toUInt8
  if wc.isAppOfArity ``BitVec.ofNat 2 then
    let n ← evalGroundNat "byte" (wc.getArg! 1)
    return (n % 256).toUInt8
  if wc.isAppOfArity ``OfNat.ofNat 3 then
    let n ← evalGroundNat "byte" (wc.getArg! 1)
    return (n % 256).toUInt8
  let toNatW ← withSliceRecDepth <| withTransparency .all <|
    whnf (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 8) wc)
  if let some n := evalNatFast? toNatW then
    return (n % 256).toUInt8
  throwError "slice_atom_bytes%: non-constant byte element `{e0}`"

/-- Unfold top-level constant definitions (including `abbrev`, `@[expose]`, and local `def`s) on `e`. -/
def unfoldConstHeadOnce? (e : Expr) : MetaM (Option Expr) := do
  let c := e.cleanupAnnotations
  if let .const nm lvls := c.getAppFn then
    if let some (.defnInfo dval) := (← getEnv).find? nm then
      return some ((dval.value.instantiateLevelParams dval.levelParams lvls).beta c.getAppArgs)
  return none

/-- Extract the `List (BitVec 8)` payload expression from a concrete `CodeAtom`, `ObjDataAtom`,
    parameterized `CodeAtomFor`, `ObjDataAtomFor`, or `List (BitVec 8)`. -/
def resolveSliceSourceBytes (src0 : Expr) : MetaM Expr := do
  let ty ← withSliceRecDepth <| withTransparency .all <| whnf (← inferType src0)
  if ty.isConstOf `AtomSep.ObjLink.CodeAtom then
    let mut cur := src0
    for _ in [0 : 16] do
      let c := cur.cleanupAnnotations
      if c.isAppOfArity `AtomSep.ObjLink.CodeAtom.mk 5 then
        return c.getArg! 3
      if let some next ← unfoldConstHeadOnce? c then
        cur := next
      else
        break
    return mkApp (mkConst `AtomSep.ObjLink.CodeAtom.bytes) cur
  if ty.isConstOf `AtomSep.ObjLink.ObjDataAtom then
    let mut cur := src0
    for _ in [0 : 16] do
      let c := cur.cleanupAnnotations
      if c.isAppOfArity `AtomSep.ObjLink.ObjDataAtom.mk 7 then
        return c.getArg! 5
      if let some next ← unfoldConstHeadOnce? c then
        cur := next
      else
        break
    return mkApp (mkConst `AtomSep.ObjLink.ObjDataAtom.bytes) cur
  if ty.isAppOfArity ``CodeAtomFor 1 then
    let rk := ty.getArg! 0
    let mut cur := src0
    for _ in [0 : 16] do
      let c := cur.cleanupAnnotations
      if c.isAppOfArity ``CodeAtomFor.mk 6 then
        return c.getArg! 4
      if let some next ← unfoldConstHeadOnce? c then
        cur := next
      else
        break
    return mkApp2 (mkConst ``CodeAtomFor.bytes) rk cur
  if ty.isAppOfArity ``ObjDataAtomFor 1 then
    let rk := ty.getArg! 0
    let mut cur := src0
    for _ in [0 : 16] do
      let c := cur.cleanupAnnotations
      if c.isAppOfArity ``ObjDataAtomFor.mk 8 then
        return c.getArg! 6
      if let some next ← unfoldConstHeadOnce? c then
        cur := next
      else
        break
    return mkApp2 (mkConst ``ObjDataAtomFor.bytes) rk cur
  if ty.isAppOfArity ``List 1 then
    return src0
  throwError "slice_atom_bytes%: expected `CodeAtom`, `ObjDataAtom`, `CodeAtomFor`, `ObjDataAtomFor`, or `List (BitVec 8)`, got expression of type `{ty}`"

/-- Iteratively stream a ground `List (BitVec 8)` spine in `O(1)` stack depth and extract `[start, start + len)`. -/
def extractByteSlice (bytesRoot : Expr) (start len : Nat) : MetaM ByteArray := do
  let mut work : Array Expr := #[bytesRoot]
  let mut idx : Nat := 0
  let mut out : ByteArray := ByteArray.emptyWithCapacity len
  let endIdx := start + len
  while !work.isEmpty do
    let top0 := work.back!
    work := work.pop
    let cur := top0.cleanupAnnotations
    if cur.isAppOfArity ``List.nil 1 then
      continue
    if cur.isAppOfArity ``List.cons 3 then
      let hd := cur.getArg! 1
      let tl := cur.getArg! 2
      work := work.push tl
      if start ≤ idx && idx < endIdx then
        let b ← decodeGroundByte hd
        out := out.push b
      else if idx == 0 then
        let _ ← decodeGroundByte hd
      idx := idx + 1
      continue
    if cur.isAppOfArity ``HAppend.hAppend 6 then
      work := work.push (cur.getArg! 5)
      work := work.push (cur.getArg! 4)
      continue
    if cur.isAppOfArity ``List.append 3 then
      work := work.push (cur.getArg! 2)
      work := work.push (cur.getArg! 1)
      continue
    if cur.isAppOfArity ``List.flatten 2 then
      let mut outer := cur.getArg! 1
      let mut chunks : Array Expr := #[]
      let mut ok := true
      while ok do
        let c := outer.cleanupAnnotations
        if c.isAppOfArity ``List.nil 1 then
          break
        else if c.isAppOfArity ``List.cons 3 then
          chunks := chunks.push (c.getArg! 1)
          outer := c.getArg! 2
        else
          ok := false
      if ok then
        for i in [:chunks.size] do
          work := work.push chunks[chunks.size - 1 - i]!
        continue
    if let some next ← unfoldConstHeadOnce? cur then
      work := work.push next
      continue
    let w ← withSliceRecDepth <| withTransparency .all <| whnf cur
    let wc := w.cleanupAnnotations
    if wc == cur then
      throwError "slice_atom_bytes%: byte list did not reduce to `List.cons`/`List.nil` at index {idx}: `{cur}`"
    work := work.push wc
  if endIdx > idx then
    throwError "slice_atom_bytes%: requested byte range [{start}, {endIdx}) exceeds source byte length {idx}"
  return out

/-- `bs` as a `List (BitVec 8)` term of bounded spine depth: chunks of at most 128 bytes joined
    via `List.flatten` (grouped recursively into batches of at most 32 chunks when `chunks.length > 32`),
    definitionally equal to `AsmCore.IncludeBytes.toListExpr bs` without exceeding default
    `maxRecDepth` on medium or multi-page regions. -/
def toChunkedListExpr (bs : ByteArray) : Expr := Id.run do
  let chunk := 128
  if bs.size ≤ chunk then return AsmCore.IncludeBytes.toListExpr bs
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (mkConst ``List [Level.zero]) bv8
  let numChunks := (bs.size + chunk - 1) / chunk
  let mut cur : Array Expr := Array.mkEmpty numChunks
  for k in [:numChunks] do
    cur := cur.push (AsmCore.IncludeBytes.toListExpr (bs.extract (k * chunk) ((k + 1) * chunk)))
  let maxGroup := 32
  while cur.size > maxGroup do
    let numGroups := (cur.size + maxGroup - 1) / maxGroup
    let mut next : Array Expr := Array.mkEmpty numGroups
    for g in [:numGroups] do
      let slice := (cur.extract (g * maxGroup) ((g + 1) * maxGroup)).toList
      next := next.push (mkApp2 (mkConst ``List.flatten [Level.zero]) bv8
        (AsmCore.IncludeBytes.listExpr listBv8 slice))
    cur := next
  return mkApp2 (mkConst ``List.flatten [Level.zero]) bv8
    (AsmCore.IncludeBytes.listExpr listBv8 cur.toList)

end SliceAtomBytesImpl

/-- Compile-time byte-slice extractor `slice_atom_bytes% <atomOrBytes> <startByte> <byteLen>`:
    evaluates `(bytes.drop startByte).take byteLen` at elaboration time—unfolding `abbrev` and
    exposed constants and decoding `OfNat.ofNat`, `BitVec.ofNat`, and `BitVec.ofFin` byte
    forms—and splices the resulting `List (BitVec 8)` literal directly into the term. -/
syntax (name := sliceAtomBytes) "slice_atom_bytes% " term:max ppSpace term:max ppSpace term:max : term

@[term_elab sliceAtomBytes]
def elabSliceAtomBytes : TermElab := fun stx _ => do
  match stx with
  | `(slice_atom_bytes% $srcStx:term $startStx:term $lenStx:term) =>
    let startExpr ← elabTerm startStx (some (mkConst ``Nat))
    let lenExpr ← elabTerm lenStx (some (mkConst ``Nat))
    let srcExpr ← elabTerm srcStx none
    synthesizeSyntheticMVarsNoPostponing
    let start ← SliceAtomBytesImpl.evalGroundNat "startByte" (← instantiateMVars startExpr)
    let len ← SliceAtomBytesImpl.evalGroundNat "byteLen" (← instantiateMVars lenExpr)
    let bytesExpr ← SliceAtomBytesImpl.resolveSliceSourceBytes (← instantiateMVars srcExpr)
    let sliceBa ← SliceAtomBytesImpl.extractByteSlice bytesExpr start len
    return SliceAtomBytesImpl.toChunkedListExpr sliceBa
  | _ => throwUnsupportedSyntax

end AtomSep.ObjLink

end
