/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import Specs.Dsl.Linux
public import ProofLib.Process.FastElf
public import ProofLib.Process.FastElfRelocCore
public import ProofLib.Logic.DslBridge

/-!
# Fast Kernel Symbol-Lookup Certificates for `Specs.Dsl.findSymbolAddr?`

Provides AArch64 and `Specs.Dsl` soundness bridges over the architecture-neutral byte-level
ELF64 `.symtab` and `.rodata` checkers in `ProofLib.Process.FastElfRelocCore`:
- `elfImage_parse_symbols` and `findSymbolAddr_of_fastCheckSymbol`
- `elfFrozenDom_of_fastHasRoSegment` and `frozenSegments_below_of_fastAllFrozenBelow`
- `fastFindRustSymEntry`, `fastCheckRustSym`, `findUniqueSymAddr_of_fastCheckUniqueSym`,
  `findUniqueSymAddr_of_fastCheckUniqueSymsBatch`, and `findRustSymAddr_of_fastCheckRustSym`
-/

set_option autoImplicit false

namespace AtomSep.DslBridge

open Arm64 Arm64.Process AtomSep.Process

private theorem char_ofNat_toNat_lt256 {n : Nat} (hn : n < 256) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := Or.inl (by omega)
  simp only [Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux, Char.toNat]
  rfl

public section

theorem elfImage_parse_symbols {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img) :
    parseSymtab elfBytes elfBytes.length (listReadU64LE elfBytes 40)
      (listReadU16LE elfBytes 58) (listReadU16LE elfBytes 60) = .ok img.symbols :=
  elfImage_parseFor_symbols hparse

/-- Soundness of `fastCheckSymbol`: derives `Specs.Dsl.findSymbolAddr? img sym = some expected`
    from `ElfImage.parse elfBytes = .ok img` and a fast kernel check `fastCheckSymbol = true`. -/
theorem findSymbolAddr_of_fastCheckSymbol {elfBytes : List (BitVec 8)} {img : ElfImage}
    {target : List (BitVec 8)} {expected : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastCheckSymbol elfBytes target expected = true) :
    Specs.Dsl.findSymbolAddr? img
      (String.ofList (target.map (fun b => Char.ofNat b.toNat))) = some expected :=
  findSymbolAddrFor_of_fastCheckSymbol hparse hcheck

/-- Any address inside a verified `Perm.ro` `PT_LOAD` segment lies in `elfFrozenDom img`. -/
theorem elfFrozenDom_of_fastHasRoSegment {elfBytes : List (BitVec 8)} {img : ElfImage}
    {segStart segLen : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastHasRoSegment elfBytes segStart segLen = true) :
    ∀ a : BitVec 64, segStart ≤ a.toNat → a.toNat < segStart + segLen →
      elfFrozenDom img a = true := by
  obtain ⟨reg, hmem, hperm, hstart, hlen⟩ := hasRoSegmentFor_of_fastHasRoSegment hparse hcheck
  intro a hlo hhi
  unfold elfFrozenDom
  rw [List.any_eq_true]
  refine ⟨reg, hmem, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨Or.inr hperm, by omega, by omega⟩

/-- Soundness of `fastAllFrozenBelow`: every `Perm.rx` or `Perm.ro` segment in `img.segments`
    lies strictly below `hi`. -/
theorem frozenSegments_below_of_fastAllFrozenBelow {elfBytes : List (BitVec 8)} {img : ElfImage}
    {hi : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastAllFrozenBelow elfBytes hi = true) :
    ∀ reg ∈ img.segments, (reg.perm = Perm.rx ∨ reg.perm = Perm.ro) →
      reg.start.toNat + reg.bytes.length ≤ hi :=
  frozenSegmentsFor_below_of_fastAllFrozenBelow hparse hcheck

/-! ## Fast Full-`.symtab` Rust v0 Demangling Checker (`fastCheckRustSym`) & `Specs.Dsl` Bridges -/

/-- Fast byte-level scan of all `n` `SHT_SYMTAB` entries (`STB_LOCAL` + `STB_GLOBAL`/`STB_WEAK`),
    confirming that **exactly one** defined `STT_FUNC` entry demangles via
    `Specs.Dsl.demangleRustV0Chars` to `targetChars` with `st_value = expected`. Non-`_R` entries
    are short-circuited in O(1) at the byte level without allocating characters or invoking the
    demangler. -/
@[expose] noncomputable def fastFindRustSymEntry (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) (targetChars : List Char) (expected : BitVec 64) :
    Nat → List (BitVec 8) → Bool → Bool
  | 0, _, found => found
  | n + 1, sym, found =>
    withList (fastDropBytes 24 sym) fun nextSym =>
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      withNat (listReadU32LE sym 0) fun stName =>
      if stName == 0 then
        fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym found
      else if stName ≥ strSize then
        false
      else
        withList (tailTreeDrop tree strtab stName) fun s =>
        match s with
        | 0x5f#8 :: 0x52#8 :: _ =>
          withNat (strSize - stName) fun rem =>
          match readStrtabChars rem s [] with
          | none => false
          | some cs =>
            if Specs.Dsl.demangleRustV0Chars cs == some targetChars then
              if found then false
              else
                BitVec.ofNat 64 (listReadU64LE sym 8) == expected &&
                fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym true
            else
              fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym found
        | _ =>
          fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym found
    else
      fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym found

/-- Fast kernel checker verifying that `SHT_SYMTAB` in `bytes` (across all `STB_LOCAL`,
    `STB_GLOBAL`, and `STB_WEAK` entries) defines **uniquely** one `STT_FUNC` symbol whose Rust v0
    demangled path (`Specs.Dsl.demangleRustV0`) equals `rustPath` at address `expected`. -/
@[expose] noncomputable def fastCheckRustSym (bytes : List (BitVec 8))
    (rustPath : String) (expected : BitVec 64) : Bool :=
  withNat (listReadU64LE bytes 40) fun eShoff =>
  withNat (listReadU16LE bytes 58) fun eShentsize =>
  withNat (listReadU16LE bytes 60) fun eShnum =>
  if eShoff == 0 || eShnum == 0 || eShentsize != 64 then false
  else
    withList (fastDropBytes eShoff bytes) fun shTable =>
    match fastFindSymtabShdr eShnum shTable with
    | none => false
    | some (_shFlags, shOffset, shSize, shLink, _shInfo, shEntsize) =>
      if shEntsize != 24 || shSize % 24 != 0 || shLink ≥ eShnum then false
      else
        withNat (shSize / 24) fun totalEntries =>
        withList (fastDropBytes (shLink * 64) shTable) fun strSh =>
        withNat (listReadU32LE strSh 4) fun strType =>
        withNat (listReadU64LE strSh 24) fun strOffset =>
        withNat (listReadU64LE strSh 32) fun strSize =>
        if strType != 3 || strSize == 0 then false
        else
          withList (fastDropBytes shOffset bytes) fun symtab =>
          withList (fastDropBytes strOffset bytes) fun strtab =>
          match buildTailTree 12 strtab with
          | (tree, _) =>
            if (tailTreeDrop tree strtab (strSize - 1)).head? != some 0#8 then false
            else
              withList rustPath.toList fun targetChars =>
              fastFindRustSymEntry tree strtab strSize targetChars expected totalEntries
                symtab false

end

private theorem demangleRustV0Chars_of_ne (c0 c1 : Char) (tail : List Char)
    (h : c0 ≠ '_' ∨ c1 ≠ 'R') :
    Specs.Dsl.demangleRustV0Chars (c0 :: c1 :: tail) = none := by
  unfold Specs.Dsl.demangleRustV0Chars
  split
  · next _ _ heq =>
    injection heq with h0 hrest
    injection hrest with h1 _
    rcases h with hne | hne
    · exact absurd h0 hne
    · exact absurd h1 hne
  · rfl

private theorem demangleRustV0_eq_none_of_not_prefix_R {rem : Nat} {s : List (BitVec 8)}
    {name : String}
    (hread : readStrtabCString rem s [] = some name)
    (hnot : ∀ b0 b1 bs, s = b0 :: b1 :: bs → ¬ (b0 = 0x5f#8 ∧ b1 = 0x52#8)) :
    Specs.Dsl.demangleRustV0 name = none := by
  rw [readStrtabCString_eq_map_chars] at hread
  cases hc : readStrtabChars rem s [] with
  | none => rw [hc] at hread; cases hread
  | some cs =>
    rw [hc] at hread
    simp only [Option.map_some, Option.some.injEq] at hread
    subst hread
    unfold Specs.Dsl.demangleRustV0
    rw [String.toList_ofList]
    have hnone : Specs.Dsl.demangleRustV0Chars cs = none := by
      cases rem with
      | zero => simp [readStrtabChars] at hc
      | succ rem1 =>
        cases s with
        | nil => simp [readStrtabChars] at hc
        | cons b0 bs =>
          unfold readStrtabChars at hc
          cases hb0 : (b0 == 0#8) with
          | true =>
            simp only [hb0, ↓reduceIte, List.reverse_nil, Option.some.injEq] at hc
            subst hc; rfl
          | false =>
            simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hc
            cases rem1 with
            | zero => simp [readStrtabChars] at hc
            | succ rem2 =>
              cases bs with
              | nil => simp [readStrtabChars] at hc
              | cons b1 bs' =>
                unfold readStrtabChars at hc
                cases hb1 : (b1 == 0#8) with
                | true =>
                  simp only [hb1, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
                    Option.some.injEq] at hc
                  subst hc
                  simp [Specs.Dsl.demangleRustV0Chars]
                | false =>
                  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hc
                  obtain ⟨tail, ht⟩ := readStrtabChars_prefix_len rem2 bs'
                    [Char.ofNat b1.toNat, Char.ofNat b0.toNat] cs hc
                  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                    List.cons_append] at ht
                  subst ht
                  have hne := hnot b0 b1 bs' rfl
                  have hchar : Char.ofNat b0.toNat ≠ '_' ∨ Char.ofNat b1.toNat ≠ 'R' := by
                    by_cases h0 : b0 = 0x5f#8
                    · right
                      have h1 : b1 ≠ 0x52#8 := fun h => hne ⟨h0, h⟩
                      intro heq
                      apply h1
                      have hnat : b1.toNat = 0x52 := by
                        have := congrArg Char.toNat heq
                        rw [char_ofNat_toNat_lt256 b1.isLt] at this
                        exact this
                      exact BitVec.eq_of_toNat_eq hnat
                    · left
                      intro heq
                      apply h0
                      have hnat : b0.toNat = 0x5f := by
                        have := congrArg Char.toNat heq
                        rw [char_ofNat_toNat_lt256 b0.isLt] at this
                        exact this
                      exact BitVec.eq_of_toNat_eq hnat
                  exact demangleRustV0Chars_of_ne _ _ tail hchar
    simp [hnone]

private theorem demangleRustV0_ofList_beq_iff (cs : List Char) (rustPath : String) :
    (Specs.Dsl.demangleRustV0 (String.ofList cs) == some rustPath) =
      (Specs.Dsl.demangleRustV0Chars cs == some rustPath.toList) := by
  unfold Specs.Dsl.demangleRustV0
  rw [String.toList_ofList]
  cases h : Specs.Dsl.demangleRustV0Chars cs with
  | none => rfl
  | some out =>
    simp only [Option.map_some]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Option.some.injEq]
    constructor
    · intro heq
      have := congrArg String.toList heq
      simpa only [String.toList_ofList] using this
    · intro heq
      rw [heq, String.ofList_toList]

private theorem fastFindUniqueSymEntry_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (target : List (BitVec 8)) (expected : BitVec 64)
    (hstr : (strtab.drop (strSize - 1)).head? = some 0#8) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (found : Bool) (acc : List (BitVec 64)),
      ((found = false ∧ acc = []) ∨ (found = true ∧ acc = [expected])) →
      fastFindUniqueSymEntry (buildTailTree 12 strtab).1 strtab strSize target expected
        n sym found = true →
      Specs.Dsl.symtabMatchingFuncAddrs strtab strSize
        (fun name => name == String.ofList (target.map (fun b => Char.ofNat b.toNat)))
        n sym acc = some [expected]
  | 0, _, found, acc, hacc, hf => by
    unfold fastFindUniqueSymEntry at hf
    subst hf
    rcases hacc with ⟨hfalse, _⟩ | ⟨_, rfl⟩
    · cases hfalse
    · rfl
  | n + 1, sym, found, acc, hacc, hf => by
    let targetStr := String.ofList (target.map (fun b => Char.ofNat b.toNat))
    unfold fastFindUniqueSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold Specs.Dsl.symtabMatchingFuncAddrs
    dsimp only at hf ⊢
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact fastFindUniqueSymEntry_sound strtab strSize target expected hstr n (sym.drop 24)
        found acc hacc hf
    | true =>
      simp only [hc1, ↓reduceIte] at hf ⊢
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hf ⊢
        exact fastFindUniqueSymEntry_sound strtab strSize target expected hstr n (sym.drop 24)
          found acc hacc hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hf ⊢
          cases hmatch : cstrMatches (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target with
          | true =>
            simp only [hmatch, ↓reduceIte] at hf
            have hread := cstrMatches_sound (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target [] hmatch
            simp only [List.reverse_nil, List.nil_append] at hread
            rw [hread]
            dsimp only
            simp only [beq_self_eq_true, ↓reduceIte]
            cases found with
            | true => simp at hf
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hf
              rcases hacc with ⟨_, rfl⟩ | ⟨habs, _⟩
              · rw [hf.1]
                exact fastFindUniqueSymEntry_sound strtab strSize target expected hstr
                  n (sym.drop 24) true [expected] (Or.inr ⟨rfl, rfl⟩) hf.2
              · cases habs
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hf
            cases hdiff : cstrDiffers (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target with
            | false => simp [hdiff] at hf
            | true =>
              simp only [hdiff, ↓reduceIte] at hf
              have hdrop_last :
                  ((strtab.drop (listReadU32LE sym 0)).drop
                    ((strSize - listReadU32LE sym 0) - 1)).head? = some 0#8 := by
                rw [List.drop_drop,
                  show listReadU32LE sym 0 + (strSize - listReadU32LE sym 0 - 1) = strSize - 1
                    by omega]
                exact hstr
              obtain ⟨name, hread⟩ := readStrtabCString_isSome_of_last_zero_core
                (strSize - listReadU32LE sym 0) (strtab.drop (listReadU32LE sym 0)) []
                (by omega) hdrop_last
              rw [hread]
              have hne : name ≠ targetStr := cstrDiffers_sound hread hdiff
              have hbeq : (name == targetStr) = false := beq_false_of_ne hne
              dsimp only
              change Specs.Dsl.symtabMatchingFuncAddrs strtab strSize
                  (fun name => name == targetStr) n (sym.drop 24)
                  (if (name == targetStr) = true then BitVec.ofNat 64 (listReadU64LE sym 8) :: acc
                   else acc) = some [expected]
              rw [hbeq]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact fastFindUniqueSymEntry_sound strtab strSize target expected hstr
                n (sym.drop 24) found acc hacc hf

private theorem fastFindRustSymEntry_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (rustPath : String) (expected : BitVec 64)
    (hstr : (strtab.drop (strSize - 1)).head? = some 0#8) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (found : Bool) (acc : List (BitVec 64)),
      ((found = false ∧ acc = []) ∨ (found = true ∧ acc = [expected])) →
      fastFindRustSymEntry (buildTailTree 12 strtab).1 strtab strSize rustPath.toList expected
        n sym found = true →
      Specs.Dsl.symtabMatchingFuncAddrs strtab strSize
        (fun name => Specs.Dsl.demangleRustV0 name == some rustPath)
        n sym acc = some [expected]
  | 0, _, found, acc, hacc, hf => by
    unfold fastFindRustSymEntry at hf
    subst hf
    rcases hacc with ⟨hfalse, _⟩ | ⟨_, rfl⟩
    · cases hfalse
    · rfl
  | n + 1, sym, found, acc, hacc, hf => by
    unfold fastFindRustSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold Specs.Dsl.symtabMatchingFuncAddrs
    dsimp only at hf ⊢
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr n (sym.drop 24)
        found acc hacc hf
    | true =>
      simp only [hc1, ↓reduceIte] at hf ⊢
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hf ⊢
        exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr n (sym.drop 24)
          found acc hacc hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hf ⊢
          have hdrop_last :
              ((strtab.drop (listReadU32LE sym 0)).drop
                ((strSize - listReadU32LE sym 0) - 1)).head? = some 0#8 := by
            rw [List.drop_drop,
              show listReadU32LE sym 0 + (strSize - listReadU32LE sym 0 - 1) = strSize - 1
                by omega]
            exact hstr
          split at hf
          · next s' hseq =>
            rw [hseq] at hf ⊢
            cases hch : readStrtabChars (strSize - listReadU32LE sym 0)
                (0x5f#8 :: 0x52#8 :: s') [] with
            | none => rw [hch] at hf; cases hf
            | some cs =>
              rw [hch] at hf
              have hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (0x5f#8 :: 0x52#8 :: s') [] = some (String.ofList cs) := by
                rw [readStrtabCString_eq_map_chars, hch]; rfl
              rw [hread]
              dsimp only
              rw [demangleRustV0_ofList_beq_iff]
              cases hdem : (Specs.Dsl.demangleRustV0Chars cs == some rustPath.toList) with
              | true =>
                simp only [hdem, ↓reduceIte] at hf ⊢
                cases found with
                | true => simp at hf
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hf
                  rcases hacc with ⟨_, rfl⟩ | ⟨habs, _⟩
                  · rw [hf.1]
                    exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr
                      n (sym.drop 24) true [expected] (Or.inr ⟨rfl, rfl⟩) hf.2
                  · cases habs
              | false =>
                simp only [hdem, Bool.false_eq_true, ↓reduceIte] at hf ⊢
                exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr
                  n (sym.drop 24) found acc hacc hf
          · next hnotR =>
            obtain ⟨name, hread⟩ := readStrtabCString_isSome_of_last_zero_core
              (strSize - listReadU32LE sym 0) (strtab.drop (listReadU32LE sym 0)) []
              (by omega) hdrop_last
            rw [hread]
            have hdem_none : Specs.Dsl.demangleRustV0 name = none := by
              refine demangleRustV0_eq_none_of_not_prefix_R hread ?_
              intro b0 b1 bs hseq hpair
              rcases hpair with ⟨rfl, rfl⟩
              exact hnotR bs hseq
            dsimp only
            rw [hdem_none]
            have hneNone : ((none : Option String) == some rustPath) = false := rfl
            rw [hneNone]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr
              n (sym.drop 24) found acc hacc hf

public section

/-- Soundness of `fastCheckUniqueSym`: derives
    `Specs.Dsl.findUniqueSymAddr? elfBytes sym = some expected` from
    `ElfImage.parse elfBytes = .ok img` and a fast kernel check `fastCheckUniqueSym = true`. -/
theorem findUniqueSymAddr_of_fastCheckUniqueSym {elfBytes : List (BitVec 8)} {img : ElfImage}
    {target : List (BitVec 8)} {expected : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastCheckUniqueSym elfBytes target expected = true) :
    Specs.Dsl.findUniqueSymAddr? elfBytes
      (String.ofList (target.map (fun b => Char.ofNat b.toNat))) = some expected := by
  unfold fastCheckUniqueSym at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop, fastFindSymtabShdr_eq_core,
    tailTreeDrop_build] at hcheck
  unfold Specs.Dsl.findUniqueSymAddr? Specs.Dsl.findUniqueFuncAddrBy?
  dsimp only at hcheck ⊢
  cases hshoff : (listReadU64LE elfBytes 40 == 0) with
  | true => simp [hshoff] at hcheck
  | false =>
  cases hsh0 : (listReadU16LE elfBytes 60 == 0) with
  | true => simp [hshoff, hsh0] at hcheck
  | false =>
    cases hshent : (listReadU16LE elfBytes 58 != 64) with
    | true => simp [hshoff, hsh0, hshent] at hcheck
    | false =>
      simp only [hshoff, hsh0, hshent, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcheck ⊢
      cases hfind : findSymtabShdr (listReadU16LE elfBytes 60)
          (elfBytes.drop (listReadU64LE elfBytes 40)) with
      | none => simp [hfind] at hcheck
      | some tup =>
        rcases tup with ⟨shFlags, shOffset, shSize, shLink, shInfo, shEntsize⟩
        have ⟨hb1, hcomp, hb2, hscomp, hb3⟩ := parseSymtab_shdr_bounds_for hparse hshoff hsh0 hshent hfind
        have hb1f : decide (listReadU64LE elfBytes 40 + listReadU16LE elfBytes 60 * 64 >
            elfBytes.length) = false := decide_eq_false hb1
        have hb2f : decide (shOffset + shSize > elfBytes.length) = false := decide_eq_false hb2
        have hb3f : decide (
            listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 24 +
            listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 32 >
            elfBytes.length) = false := decide_eq_false hb3
        simp only [hb1f, Bool.false_eq_true, ↓reduceIte]
        simp only [hfind] at hcheck
        cases hent : (shEntsize != 24) with
        | true => simp [hent] at hcheck
        | false =>
          cases hmod : (shSize % 24 != 0) with
          | true => simp [hent, hmod] at hcheck
          | false =>
            cases hlink : decide (shLink ≥ listReadU16LE elfBytes 60) with
            | true => simp [hent, hmod, hlink] at hcheck
            | false =>
              simp only [hcomp, hent, hmod, hb2f, hlink, Bool.false_or, Bool.false_eq_true,
                ↓reduceIte] at hcheck ⊢
              generalize (elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64) = strSh
                at hscomp hb3f hcheck ⊢
              cases hst : (listReadU32LE strSh 4 != 3) with
              | true => rw [hst] at hcheck; simp at hcheck
              | false =>
                cases hssz : (listReadU64LE strSh 32 == 0) with
                | true => rw [hst, hssz] at hcheck; simp at hcheck
                | false =>
                  simp only [hst, hscomp, hssz, hb3f, Bool.false_or, Bool.false_eq_true,
                    ↓reduceIte] at hcheck ⊢
                  cases hlast : (((elfBytes.drop (listReadU64LE strSh 24)).drop
                      (listReadU64LE strSh 32 - 1)).head? != some 0#8) with
                  | true => rw [hlast] at hcheck; simp at hcheck
                  | false =>
                    rw [hlast] at hcheck
                    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
                    have hlastEq : ((elfBytes.drop (listReadU64LE strSh 24)).drop
                        (listReadU64LE strSh 32 - 1)).head? = some 0#8 := by
                      simpa [bne] using hlast
                    rw [fastFindUniqueSymEntry_sound _ _ target expected hlastEq _ _ false []
                      (Or.inl ⟨rfl, rfl⟩) hcheck]

/-- Batched soundness of `fastCheckUniqueSymsBatch`: derives
    `Specs.Dsl.findUniqueSymAddr? elfBytes sym = some expected` for any `(target, expected)` in
    a single batched kernel check `fastCheckUniqueSymsBatch elfBytes targets = true`.

    Prefer closing `hbatch` via `rfl` / `Eq.refl true` (or `by decide +kernel`) rather than
    `by decide` so the ELF checker is evaluated only once in the kernel. -/
theorem findUniqueSymAddr_of_fastCheckUniqueSymsBatch {elfBytes : List (BitVec 8)}
    {img : ElfImage} {targets : List (List (BitVec 8) × BitVec 64)}
    {target : List (BitVec 8)} {expected : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbatch : fastCheckUniqueSymsBatch elfBytes targets = true)
    (hmem : (target, expected) ∈ targets) :
    Specs.Dsl.findUniqueSymAddr? elfBytes
      (String.ofList (target.map (fun b => Char.ofNat b.toNat))) = some expected :=
  findUniqueSymAddr_of_fastCheckUniqueSym hparse (fastCheckUniqueSym_of_batch hbatch hmem)

/-- Soundness of `fastCheckRustSym`: derives
    `Specs.Dsl.findRustSymAddr? elfBytes rustPath = some expected` from
    `ElfImage.parse elfBytes = .ok img` and a fast kernel check `fastCheckRustSym = true`. -/
theorem findRustSymAddr_of_fastCheckRustSym {elfBytes : List (BitVec 8)} {img : ElfImage}
    {rustPath : String} {expected : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastCheckRustSym elfBytes rustPath expected = true) :
    Specs.Dsl.findRustSymAddr? elfBytes rustPath = some expected := by
  unfold fastCheckRustSym at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop, fastFindSymtabShdr_eq_core,
    tailTreeDrop_build] at hcheck
  unfold Specs.Dsl.findRustSymAddr? Specs.Dsl.findUniqueFuncAddrBy?
  dsimp only at hcheck ⊢
  cases hshoff : (listReadU64LE elfBytes 40 == 0) with
  | true => simp [hshoff] at hcheck
  | false =>
  cases hsh0 : (listReadU16LE elfBytes 60 == 0) with
  | true => simp [hshoff, hsh0] at hcheck
  | false =>
    cases hshent : (listReadU16LE elfBytes 58 != 64) with
    | true => simp [hshoff, hsh0, hshent] at hcheck
    | false =>
      simp only [hshoff, hsh0, hshent, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcheck ⊢
      cases hfind : findSymtabShdr (listReadU16LE elfBytes 60)
          (elfBytes.drop (listReadU64LE elfBytes 40)) with
      | none => simp [hfind] at hcheck
      | some tup =>
        rcases tup with ⟨shFlags, shOffset, shSize, shLink, shInfo, shEntsize⟩
        have ⟨hb1, hcomp, hb2, hscomp, hb3⟩ := parseSymtab_shdr_bounds_for hparse hshoff hsh0 hshent hfind
        have hb1f : decide (listReadU64LE elfBytes 40 + listReadU16LE elfBytes 60 * 64 >
            elfBytes.length) = false := decide_eq_false hb1
        have hb2f : decide (shOffset + shSize > elfBytes.length) = false := decide_eq_false hb2
        have hb3f : decide (
            listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 24 +
            listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 32 >
            elfBytes.length) = false := decide_eq_false hb3
        simp only [hb1f, Bool.false_eq_true, ↓reduceIte]
        simp only [hfind] at hcheck
        cases hent : (shEntsize != 24) with
        | true => simp [hent] at hcheck
        | false =>
          cases hmod : (shSize % 24 != 0) with
          | true => simp [hent, hmod] at hcheck
          | false =>
            cases hlink : decide (shLink ≥ listReadU16LE elfBytes 60) with
            | true => simp [hent, hmod, hlink] at hcheck
            | false =>
              simp only [hcomp, hent, hmod, hb2f, hlink, Bool.false_or, Bool.false_eq_true,
                ↓reduceIte] at hcheck ⊢
              generalize (elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64) = strSh
                at hscomp hb3f hcheck ⊢
              cases hst : (listReadU32LE strSh 4 != 3) with
              | true => rw [hst] at hcheck; simp at hcheck
              | false =>
                cases hssz : (listReadU64LE strSh 32 == 0) with
                | true => rw [hst, hssz] at hcheck; simp at hcheck
                | false =>
                  simp only [hst, hscomp, hssz, hb3f, Bool.false_or, Bool.false_eq_true,
                    ↓reduceIte] at hcheck ⊢
                  cases hlast : (((elfBytes.drop (listReadU64LE strSh 24)).drop
                      (listReadU64LE strSh 32 - 1)).head? != some 0#8) with
                  | true => rw [hlast] at hcheck; simp at hcheck
                  | false =>
                    rw [hlast] at hcheck
                    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
                    have hlastEq : ((elfBytes.drop (listReadU64LE strSh 24)).drop
                        (listReadU64LE strSh 32 - 1)).head? = some 0#8 := by
                      simpa [bne] using hlast
                    rw [fastFindRustSymEntry_sound _ _ rustPath expected hlastEq _ _ false []
                      (Or.inl ⟨rfl, rfl⟩) hcheck]

end

end AtomSep.DslBridge
