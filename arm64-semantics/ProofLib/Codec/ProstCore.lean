/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.Pure.Protobuf
public import ProofLib.IPM.Core
public import ProofLib.ABI.V2.CAbiArch
import ProofLib.Pure.Bytes
import ProofLib.Logic.SepPropCore

/-!
# Architecture-Neutral Protobuf / `prost` Cursors, `BufMut`, & Loop Invariants (`ProofLib.Codec.ProstCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific and
  zero `Iris` imports).
- **Purpose**: Extracts all ISA-neutral protobuf varint/field spatial predicates, decode/encode
  loop invariants, `CAbiArch` contracts, and `[IpmLogic Prop_]` lemmas matching
  `ProofLib.Pure.Protobuf` (`AtomSep.Pure.Protobuf`):
  0. **Pure Prefix / Suffix & Address-Arithmetic Helpers**: `take_sub_length_of_append`,
     `bv64_add_ofNat_eq_of_toNat`, `bv64_toNat_add_of_le_va`, `decodeVarint_consumed_split`,
     `decodeKey_consumed_split`, `decodeLenDelim_consumed_split`, `skipField_consumed_split`,
     and `skipFieldWithTag_consumed_split`.
  1. **Read-Slice Cursors & Raw-Wire Windows**: `SliceCursorOwnG`, `SliceWindowOwnG`,
     `CursorCellLayout`, `RustSliceRefCellOwnG`, `PtrEndCellOwnG`, `CursorCellOwnG`,
     `CursorCellByLayoutG`, plus advance/rejoin, peek/unpeek, and nested sub-slice carving.
  2. **Write-Buffer Cursors**: `BufMutSliceOwnG`, `encodeTaggedLenDelim`, `VecHeaderLayout`,
     `VecHeaderOwnG`, `VecBufMutOwnG`, and `put_slice`/`put_byte`/`put_varint`/`put_key`/
     `put_len_delim`/`put_raw_len_delim` combinators.
  3. **LEB128 & Multi-Field Decode Loop Invariants + `CAbiArch` Contracts**: `VarintLoopPure`,
     `VarintLoopInvG`, `KeyReturnAbi`, `KeyOkVals`, `decodeVarintSliceCallSpecG`,
     `decodeVarintWindowCallSpecG`, `decodeVarintWindowG_of_slice`, `decodeKeyCallSpecG`,
     `skipFieldCallSpecG`, `skipFieldWithTagCallSpecG`, `encodeVarintBufCallSpecG`,
     `encodeVarintVecCallSpecG`, `protoDecodeMessage`, and `ProtoDecodeLoopInvG`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Codec.Prost

open AtomSep AtomSep.IPM AtomSep.ABI.V2 AtomSep.Pure.Protobuf

private theorem bv64_add_ofNat_add' (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## Pure Prefix / Suffix & Address-Arithmetic Bridge Helpers -/

/-- Recovering the exact consumed prefix `pref` from `(pref ++ rest)` via byte-length difference. -/
theorem take_sub_length_of_append {α : Type _} (pref rest : List α) :
    (pref ++ rest).take ((pref ++ rest).length - rest.length) = pref := by
  have hsub : (pref ++ rest).length - rest.length = pref.length := by simp
  rw [hsub, List.take_left]

/-- Pointer-addition round-trip when `p.toNat + k = q.toNat` within 64-bit bounds. -/
theorem bv64_add_ofNat_eq_of_toNat {p q : BitVec 64} {k : Nat}
    (h : p.toNat + k = q.toNat) :
    p + BitVec.ofNat 64 k = q := by
  apply BitVec.eq_of_toNat_eq
  have hq : q.toNat < 2 ^ 64 := q.isLt
  have hk : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt (by omega) |>.trans h

/-- Exact `(p + BitVec.ofNat 64 k).toNat` when `p.toNat + k ≤ vaLimit` with `vaLimit < 2 ^ 64`. -/
theorem bv64_toNat_add_of_le_va {vaLimit : Nat} {p : BitVec 64} {k : Nat}
    (hlim : vaLimit < 2 ^ 64) (h : p.toNat + k ≤ vaLimit) :
    (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
  have hk : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt (by omega)

/-- Deterministic consumed-prefix decomposition for `decodeVarint bs = some (v, rest)`. -/
theorem decodeVarint_consumed_split {bs rest : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = some (v, rest)) :
    let n := bs.length - rest.length
    bs = bs.take n ++ rest ∧
      (bs.take n).length = n ∧
      1 ≤ n ∧
      n ≤ 10 ∧
      ∀ rest', decodeVarint (bs.take n ++ rest') = some (v, rest') := by
  rcases decodeVarint_eq_some_consumed h with ⟨c, rfl, hlo, hhi, hall⟩
  dsimp only
  have htake : (c ++ rest).take ((c ++ rest).length - rest.length) = c :=
    take_sub_length_of_append c rest
  have hn : (c ++ rest).length - rest.length = c.length := by simp
  rw [htake, hn]
  exact ⟨rfl, rfl, hlo, hhi, hall⟩

/-- Deterministic consumed-prefix decomposition for `decodeKey bs = some (tag, wt, rest)`. -/
theorem decodeKey_consumed_split {bs rest : List (BitVec 8)} {tag : UInt32} {wt : WireType}
    (h : decodeKey bs = some (tag, wt, rest)) :
    let n := bs.length - rest.length
    bs = bs.take n ++ rest ∧
      (bs.take n).length = n ∧
      1 ≤ n ∧
      n ≤ 10 ∧
      ValidTag tag := by
  have hvalid : ValidTag tag := decodeKey_validTag h
  have hbounds := decodeKey_length_bounds h
  unfold decodeKey at h
  cases hvar : decodeVarint bs with
  | none => simp [hvar] at h
  | some p =>
      rcases p with ⟨val, rest'⟩
      simp only [hvar] at h
      split at h
      · split at h
        · simp at h
        · cases hwt : WireType.ofLow3? (val.setWidth 8) <;> simp [hwt] at h
          rcases h with ⟨_, _, rfl⟩
          have hv := decodeVarint_consumed_split hvar
          dsimp only at hv ⊢
          exact ⟨hv.1, hv.2.1, by omega, hbounds.2, hvalid⟩
      · simp at h

/-- Decomposition of `decodeLenDelim bs = some (payload, rest)` into length-prefix bytes,
    `payload`, and `rest`. -/
theorem decodeLenDelim_consumed_split {bs payload rest : List (BitVec 8)}
    (h : decodeLenDelim bs = some (payload, rest)) :
    ∃ (lenVal : BitVec 64) (lenBytes : List (BitVec 8)),
      decodeVarint bs = some (lenVal, payload ++ rest) ∧
      bs = lenBytes ++ payload ++ rest ∧
      lenVal.toNat = payload.length ∧
      1 ≤ lenBytes.length ∧
      lenBytes.length ≤ 10 := by
  have h' := h
  unfold decodeLenDelim at h'
  rcases hvar : decodeVarint bs with _ | ⟨lenVal, afterLen⟩
  · simp [hvar] at h'
  · simp only [hvar] at h'
    by_cases hle : lenVal.toNat ≤ afterLen.length
    · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h'
      rcases h' with ⟨hpay, hrest⟩
      have hafter : afterLen = payload ++ rest := by
        rw [← hpay, ← hrest, List.take_append_drop]
      have hplen : lenVal.toNat = payload.length := by
        rw [← hpay, List.length_take, Nat.min_eq_left hle]
      have hvar' : decodeVarint bs = some (lenVal, payload ++ rest) := by
        rw [hvar, hafter]
      rcases decodeVarint_prefix hvar' with ⟨lenBytes, hbs, hlo, hhi⟩
      exact ⟨lenVal, lenBytes, by simp [hafter],
        by simpa [List.append_assoc] using hbs, hplen, hlo, hhi⟩
    · simp [hle] at h'

private theorem skipGroupLoop_suffix
    {step : UInt32 → WireType → List (BitVec 8) → Option (List (BitVec 8))}
    (hstep : ∀ t w s r, step t w s = some r → ∃ c, s = c ++ r)
    (expectedTag : Option UInt32) (fuel : Nat) {bs rest : List (BitVec 8)}
    (h : skipGroupLoop step expectedTag fuel bs = some rest) :
    ∃ c, bs = c ++ rest := by
  induction fuel generalizing bs with
  | zero => simp [skipGroupLoop] at h
  | succ f ih =>
      unfold skipGroupLoop at h
      rcases hk : decodeKey bs with _ | ⟨innerTag, innerWt, rest₁⟩
      · simp [hk] at h
      · have hk_split := decodeKey_consumed_split hk
        have hbs₁ : bs = bs.take (bs.length - rest₁.length) ++ rest₁ := hk_split.1
        simp only [hk] at h
        have hother :
            ∀ wt',
              (match step innerTag wt' rest₁ with
                | none => none
                | some rest₂ => skipGroupLoop step expectedTag f rest₂) = some rest →
              ∃ c, bs = c ++ rest := by
          intro wt' hst
          rcases hs : step innerTag wt' rest₁ with _ | rest₂
          · simp [hs] at hst
          · simp only [hs] at hst
            rcases hstep innerTag wt' rest₁ rest₂ hs with ⟨c₂, hrest₁⟩
            rcases ih hst with ⟨c₃, hrest₂⟩
            refine ⟨bs.take (bs.length - rest₁.length) ++ c₂ ++ c₃, ?_⟩
            rw [hbs₁, hrest₁, hrest₂]
            simp [List.append_assoc]
        cases innerWt with
        | varint => exact hother .varint h
        | sixtyFourBit => exact hother .sixtyFourBit h
        | lengthDelimited => exact hother .lengthDelimited h
        | startGroup => exact hother .startGroup h
        | thirtyTwoBit => exact hother .thirtyTwoBit h
        | endGroup =>
            cases expectedTag with
            | none =>
                simp only [Option.some.injEq] at h
                subst h
                exact ⟨_, hbs₁⟩
            | some outerTag =>
                by_cases heq : (innerTag == outerTag) = true
                · simp only [heq, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  exact ⟨_, hbs₁⟩
                · simp [heq] at h

private theorem skipFieldCore_suffix (expectedTag : Option UInt32) (wt : WireType)
    (depth : Nat) {bs rest : List (BitVec 8)}
    (h : skipFieldCore expectedTag wt depth bs = some rest) :
    ∃ c, bs = c ++ rest := by
  induction depth generalizing expectedTag wt bs rest with
  | zero => simp [skipFieldCore] at h
  | succ d ih =>
      unfold skipFieldCore at h
      cases wt with
      | varint =>
          cases hv : decodeVarint bs with
          | none => simp [hv] at h
          | some p =>
              simp only [hv, Option.some.injEq] at h
              subst h
              rcases decodeVarint_prefix hv with ⟨c, hbs, _, _⟩
              exact ⟨c, hbs⟩
      | sixtyFourBit =>
          by_cases h8 : 8 ≤ bs.length
          · simp only [h8, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact ⟨bs.take 8, (List.take_append_drop 8 bs).symm⟩
          · simp [h8] at h
      | lengthDelimited =>
          cases hl : decodeLenDelim bs with
          | none => simp [hl] at h
          | some p =>
              simp only [hl, Option.some.injEq] at h
              subst h
              rcases decodeLenDelim_consumed_split hl with ⟨_, lenBytes, _, hbs, _, _, _⟩
              exact ⟨lenBytes ++ p.1, by simpa [List.append_assoc] using hbs⟩
      | startGroup =>
          exact skipGroupLoop_suffix (fun t w _s _r hs => ih (some t) w hs) expectedTag bs.length h
      | endGroup =>
          simp at h
      | thirtyTwoBit =>
          by_cases h4 : 4 ≤ bs.length
          · simp only [h4, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact ⟨bs.take 4, (List.take_append_drop 4 bs).symm⟩
          · simp [h4] at h

/-- Deterministic consumed-prefix decomposition for `skipField wt depth bs = some rest`. -/
theorem skipField_consumed_split {wt : WireType} {depth : Nat} {bs rest : List (BitVec 8)}
    (h : skipField wt depth bs = some rest) :
    let n := bs.length - rest.length
    bs = bs.take n ++ rest ∧ (bs.take n).length = n ∧ 1 ≤ n := by
  have hlt : rest.length < bs.length := skipField_length_lt h
  rcases skipFieldCore_suffix none wt depth h with ⟨c, rfl⟩
  dsimp only
  have htake := take_sub_length_of_append c rest
  have hn : (c ++ rest).length - rest.length = c.length := by simp
  rw [htake, hn]
  exact ⟨rfl, rfl, by simp at hlt; omega⟩

/-- Deterministic consumed-prefix decomposition for `skipFieldWithTag wt tag depth bs = some rest`. -/
theorem skipFieldWithTag_consumed_split {wt : WireType} {tag : UInt32} {depth : Nat}
    {bs rest : List (BitVec 8)}
    (h : skipFieldWithTag wt tag depth bs = some rest) :
    let n := bs.length - rest.length
    bs = bs.take n ++ rest ∧ (bs.take n).length = n ∧ 1 ≤ n := by
  have hlt : rest.length < bs.length := skipFieldWithTag_length_lt h
  rcases skipFieldCore_suffix (some tag) wt depth h with ⟨c, rfl⟩
  dsimp only
  have htake := take_sub_length_of_append c rest
  have hn : (c ++ rest).length - rest.length = c.length := by simp
  rw [htake, hn]
  exact ⟨rfl, rfl, by simp at hlt; omega⟩

/-! ## 1. Read-Slice Cursor (`SliceCursorOwnG`), Window (`SliceWindowOwnG`), & Memory Cursor Cells -/

/-- Architecture-neutral remaining byte-slice cursor `[curPtr, endPtr)` holding fractional or
    persistent ownership `dq` of `rem` within `L.vaLimit`. -/
@[expose, reducible] def SliceCursorOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) : Prop_ :=
  L.sepConj (L.pure (curPtr.toNat + rem.length = endPtr.toNat ∧ endPtr.toNat ≤ L.vaLimit))
    (L.ptsTo curPtr dq rem)

theorem sliceCursorOwnG_discarded_pers {Prop_ : Type} [L : IpmLogic Prop_]
    (curPtr endPtr : BitVec 64) (rem : List (BitVec 8)) :
    L.Persistent (SliceCursorOwnG (Prop_ := Prop_) curPtr endPtr .discarded rem) :=
  L.persistent_of_pers_eq _ (by
    unfold SliceCursorOwnG
    rw [L.pers_sepConj, L.pers_pure, L.pers_eq_self _ (L.ptsTo_discarded_pers curPtr rem)])

instance instIsPersistentSliceCursorOwnGDiscarded {Prop_ : Type} [L : IpmLogic Prop_]
    (curPtr endPtr : BitVec 64) (rem : List (BitVec 8)) :
    IsPersistent (L := L) (SliceCursorOwnG (Prop_ := Prop_) curPtr endPtr .discarded rem) :=
  ⟨sliceCursorOwnG_discarded_pers curPtr endPtr rem⟩

/-- Architecture-neutral full-buffer prefix+remaining window `[basePtr, curPtr) ++ [curPtr, endPtr)`
    keeping `L.ptsTo basePtr dq (consumed ++ rem)` intact as a single byte slice. -/
@[expose, reducible] def SliceWindowOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) : Prop_ :=
  L.sepConj
    (L.pure (basePtr.toNat + consumed.length = curPtr.toNat ∧
      curPtr.toNat + rem.length = endPtr.toNat ∧
      endPtr.toNat ≤ L.vaLimit))
    (L.ptsTo basePtr dq (consumed ++ rem))

theorem sliceWindowOwnG_discarded_pers {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr curPtr endPtr : BitVec 64) (consumed rem : List (BitVec 8)) :
    L.Persistent (SliceWindowOwnG (Prop_ := Prop_) basePtr curPtr endPtr .discarded consumed rem) :=
  L.persistent_of_pers_eq _ (by
    unfold SliceWindowOwnG
    rw [L.pers_sepConj, L.pers_pure, L.pers_eq_self _ (L.ptsTo_discarded_pers basePtr (consumed ++ rem))])

instance instIsPersistentSliceWindowOwnGDiscarded {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr curPtr endPtr : BitVec 64) (consumed rem : List (BitVec 8)) :
    IsPersistent (L := L) (SliceWindowOwnG (Prop_ := Prop_) basePtr curPtr endPtr .discarded consumed rem) :=
  ⟨sliceWindowOwnG_discarded_pers basePtr curPtr endPtr consumed rem⟩

/-- Memory layout of a 16-byte mutable byte-slice cursor cell in memory:
    - `.ptrLen`: Rust `&mut &[u8]` fat reference `(curPtr, rem.length)` (`16` bytes LE), as
      mutated by `prost::encoding::decode_varint(buf: &mut &[u8])`.
    - `.ptrEnd`: Iterator-style `[curPtr, endPtr)` pair `(curPtr, endPtr)` (`16` bytes LE). -/
inductive CursorCellLayout where
  | ptrLen
  | ptrEnd
  deriving DecidableEq, Repr, Inhabited

/-- Memory-backed Rust `&mut &[u8]` fat-pointer cell `(curPtr, rem.length)` at `cellAddr` paired
    with `SliceCursorOwnG curPtr endPtr dq rem`. -/
@[expose, reducible] def RustSliceRefCellOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) : Prop_ :=
  L.sepConj
    (L.ptsTo cellAddr .full (AsmCore.leBytes64 curPtr ++ AsmCore.leBytes64 (BitVec.ofNat 64 rem.length)))
    (SliceCursorOwnG curPtr endPtr dq rem)

/-- Memory-backed `[curPtr, endPtr)` pointer-pair cell at `cellAddr` paired with
    `SliceCursorOwnG curPtr endPtr dq rem`. -/
@[expose, reducible] def PtrEndCellOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) : Prop_ :=
  L.sepConj
    (L.ptsTo cellAddr .full (AsmCore.leBytes64 curPtr ++ AsmCore.leBytes64 endPtr))
    (SliceCursorOwnG curPtr endPtr dq rem)

/-- Default `&mut &[u8]` (`[ptr, len]`) cursor cell ownership (`RustSliceRefCellOwnG`). -/
@[expose, reducible] def CursorCellOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) : Prop_ :=
  RustSliceRefCellOwnG cellAddr curPtr endPtr dq rem

/-- Layout-parameterized 16-byte cursor cell ownership (`.ptrLen` vs. `.ptrEnd`). -/
@[expose, reducible] def CursorCellByLayoutG {Prop_ : Type} [L : IpmLogic Prop_]
    (layout : CursorCellLayout) (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) : Prop_ :=
  match layout with
  | .ptrLen => RustSliceRefCellOwnG cellAddr curPtr endPtr dq rem
  | .ptrEnd => PtrEndCellOwnG cellAddr curPtr endPtr dq rem

/-- Pure pointer-equality characterization of cursor exhaustion (`curPtr = endPtr ↔ rem = []`). -/
theorem cursor_ptr_eq_end_iff {curPtr endPtr : BitVec 64} {rem : List (BitVec 8)}
    (hinv : curPtr.toNat + rem.length = endPtr.toNat) :
    curPtr = endPtr ↔ rem = [] := by
  constructor
  · intro heq
    subst heq
    cases rem with
    | nil => rfl
    | cons _ _ => simp at hinv
  · intro hnil
    subst hnil
    simp only [List.length_nil, Nat.add_zero] at hinv
    exact BitVec.eq_of_toNat_eq hinv

/-- Extract `curPtr = endPtr ↔ rem = []` from `SliceCursorOwnG`. -/
theorem SliceCursorOwnG.empty_iff {Prop_ : Type} [L : IpmLogic Prop_]
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) :
    L.Entails (SliceCursorOwnG curPtr endPtr dq rem)
      (L.sepConj (L.pure (curPtr = endPtr ↔ rem = [])) (SliceCursorOwnG curPtr endPtr dq rem)) := by
  unfold SliceCursorOwnG
  apply L.pure_sepConj_elim_left
  rintro ⟨hinv, hva⟩
  exact L.pure_sepConj_intro_left (cursor_ptr_eq_end_iff hinv)
    (L.pure_sepConj_intro_left ⟨hinv, hva⟩ (L.entails_refl _))

@[simp]
theorem SliceCursorOwnG.nil_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (curPtr endPtr : BitVec 64) (dq : Dfrac) :
    SliceCursorOwnG (Prop_ := Prop_) curPtr endPtr dq [] =
      L.pure (curPtr = endPtr ∧ endPtr.toNat ≤ L.vaLimit) := by
  unfold SliceCursorOwnG
  rw [L.ptsTo_nil, IpmLogic.sepConj_emp]
  apply L.entails_antisymm
  · exact L.pure_elim fun ⟨hinv, hva⟩ =>
      L.pure_intro ⟨BitVec.eq_of_toNat_eq (by simpa using hinv), hva⟩
  · exact L.pure_elim fun ⟨heq, hva⟩ => by
      subst heq
      exact L.pure_intro ⟨by simp, hva⟩

/-- Propositional equality splitting `SliceCursorOwnG` across `pref ++ rest`. -/
theorem SliceCursorOwnG.advance_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (pref rest : List (BitVec 8)) :
    SliceCursorOwnG (Prop_ := Prop_) curPtr endPtr dq (pref ++ rest) =
      L.sepConj (L.pure (curPtr.toNat + pref.length ≤ endPtr.toNat))
        (L.sepConj (L.ptsTo curPtr dq pref)
          (SliceCursorOwnG (curPtr + BitVec.ofNat 64 pref.length) endPtr dq rest)) := by
  unfold SliceCursorOwnG
  have hva_bound : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
  apply L.entails_antisymm
  · apply L.pure_sepConj_elim_left
    rintro ⟨hinv, hva⟩
    simp only [List.length_append] at hinv
    have hle_end : curPtr.toNat + pref.length ≤ endPtr.toNat := by omega
    have hsplit_len : pref.length + rest.length ≤ 2 ^ 64 := by omega
    have hmid_toNat :
        (curPtr + BitVec.ofNat 64 pref.length).toNat = curPtr.toNat + pref.length :=
      bv64_toNat_add_of_le_va hva_bound (by omega)
    rw [L.ptsTo_append hsplit_len]
    refine L.pure_sepConj_intro_left hle_end ?_
    exact IpmLogic.sepConj_mono_right (L.ptsTo curPtr dq pref)
      (L.pure_sepConj_intro_left ⟨by omega, hva⟩ (L.entails_refl _))
  · apply L.pure_sepConj_elim_left
    intro hle_end
    rw [IpmLogic.sepConj_left_comm (L.ptsTo curPtr dq pref)]
    apply L.pure_sepConj_elim_left
    rintro ⟨hinv_rest, hva⟩
    have hmid_toNat :
        (curPtr + BitVec.ofNat 64 pref.length).toNat = curPtr.toNat + pref.length :=
      bv64_toNat_add_of_le_va hva_bound (by omega)
    have hsplit_len : pref.length + rest.length ≤ 2 ^ 64 := by omega
    rw [← L.ptsTo_append hsplit_len]
    exact L.pure_sepConj_intro_left ⟨by simp [List.length_append]; omega, hva⟩ (L.entails_refl _)

/-- Advance `SliceCursorOwnG` across `rem = pref ++ rest`. -/
theorem SliceCursorOwnG.advance {Prop_ : Type} [L : IpmLogic Prop_]
    {curPtr endPtr : BitVec 64} {dq : Dfrac} {rem pref rest : List (BitVec 8)}
    (hrem : rem = pref ++ rest) :
    L.Entails (SliceCursorOwnG curPtr endPtr dq rem)
      (L.sepConj (L.pure (curPtr.toNat + pref.length ≤ endPtr.toNat))
        (L.sepConj (L.ptsTo curPtr dq pref)
          (SliceCursorOwnG (curPtr + BitVec.ofNat 64 pref.length) endPtr dq rest))) := by
  subst hrem
  exact IpmLogic.entails_of_eq (SliceCursorOwnG.advance_eq curPtr endPtr dq pref rest)

/-- Rejoin a separated prefix `L.ptsTo curPtr dq pref` with `SliceCursorOwnG`. -/
theorem SliceCursorOwnG.rejoin {Prop_ : Type} [L : IpmLogic Prop_]
    {curPtr endPtr : BitVec 64} {dq : Dfrac} (pref rest : List (BitVec 8)) :
    L.Entails
      (L.sepConj (L.pure (curPtr.toNat + pref.length ≤ endPtr.toNat))
        (L.sepConj (L.ptsTo curPtr dq pref)
          (SliceCursorOwnG (curPtr + BitVec.ofNat 64 pref.length) endPtr dq rest)))
      (SliceCursorOwnG curPtr endPtr dq (pref ++ rest)) :=
  IpmLogic.entails_of_eq (SliceCursorOwnG.advance_eq curPtr endPtr dq pref rest).symm

/-- Extract the head byte `L.ptsTo curPtr dq [b]` and strict bound `curPtr < endPtr`. -/
theorem SliceCursorOwnG.peek_byte {Prop_ : Type} [L : IpmLogic Prop_]
    {curPtr endPtr : BitVec 64} {dq : Dfrac} {rem : List (BitVec 8)} {b : BitVec 8}
    {rest : List (BitVec 8)} (hrem : rem = b :: rest) :
    L.Entails (SliceCursorOwnG curPtr endPtr dq rem)
      (L.sepConj (L.pure (curPtr < endPtr ∧ curPtr.toNat + 1 ≤ endPtr.toNat))
        (L.sepConj (L.ptsTo curPtr dq [b])
          (SliceCursorOwnG (curPtr + 1#64) endPtr dq rest))) := by
  subst hrem
  have hadv := SliceCursorOwnG.advance (Prop_ := Prop_) (curPtr := curPtr) (endPtr := endPtr)
    (dq := dq) (rem := b :: rest) (pref := [b]) (rest := rest) rfl
  refine L.entails_trans hadv ?_
  apply L.pure_sepConj_elim_left
  intro hle
  simp only [List.length_singleton] at hle
  have hlt : curPtr < endPtr := by
    rw [BitVec.lt_def]
    omega
  exact L.pure_sepConj_intro_left ⟨hlt, hle⟩ (L.entails_refl _)

/-- Put back a peeked head byte `L.ptsTo curPtr dq [b]` into `SliceCursorOwnG`. -/
theorem SliceCursorOwnG.unpeek_byte {Prop_ : Type} [L : IpmLogic Prop_]
    {curPtr endPtr : BitVec 64} {dq : Dfrac} (b : BitVec 8) (rest : List (BitVec 8)) :
    L.Entails
      (L.sepConj (L.pure (curPtr.toNat + 1 ≤ endPtr.toNat))
        (L.sepConj (L.ptsTo curPtr dq [b])
          (SliceCursorOwnG (curPtr + 1#64) endPtr dq rest)))
      (SliceCursorOwnG curPtr endPtr dq (b :: rest)) :=
  SliceCursorOwnG.rejoin [b] rest

/-- Propositional equality between `SliceWindowOwnG basePtr basePtr endPtr dq [] buf` and
    `SliceCursorOwnG basePtr endPtr dq buf`. -/
theorem SliceWindowOwnG.init_eq {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr endPtr : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8)) :
    SliceWindowOwnG (Prop_ := Prop_) basePtr basePtr endPtr dq [] buf =
      SliceCursorOwnG basePtr endPtr dq buf := by
  unfold SliceWindowOwnG SliceCursorOwnG
  simp

/-- Initialize a raw-wire window `SliceWindowOwnG` at the start of `buf` (`consumed = []`). -/
theorem SliceWindowOwnG.init {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr endPtr : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8)) :
    L.Entails (SliceCursorOwnG basePtr endPtr dq buf)
      (SliceWindowOwnG basePtr basePtr endPtr dq [] buf) :=
  IpmLogic.entails_of_eq (SliceWindowOwnG.init_eq basePtr endPtr dq buf).symm

/-- Split `SliceWindowOwnG` into its consumed prefix `L.ptsTo basePtr dq consumed` and active
    `SliceCursorOwnG curPtr endPtr dq rem`. -/
theorem SliceWindowOwnG.split_cursor {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac) (consumed rem : List (BitVec 8)) :
    SliceWindowOwnG (Prop_ := Prop_) basePtr curPtr endPtr dq consumed rem =
      L.sepConj (L.pure (basePtr.toNat + consumed.length = curPtr.toNat))
        (L.sepConj (L.ptsTo basePtr dq consumed)
          (SliceCursorOwnG curPtr endPtr dq rem)) := by
  unfold SliceWindowOwnG SliceCursorOwnG
  have hva_bound : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
  apply L.entails_antisymm
  · apply L.pure_sepConj_elim_left
    rintro ⟨hbase, hcur, hva⟩
    have hsplit : consumed.length + rem.length ≤ 2 ^ 64 := by omega
    have hptr : basePtr + BitVec.ofNat 64 consumed.length = curPtr :=
      bv64_add_ofNat_eq_of_toNat hbase
    rw [L.ptsTo_append hsplit, hptr]
    refine L.pure_sepConj_intro_left hbase ?_
    exact IpmLogic.sepConj_mono_right (L.ptsTo basePtr dq consumed)
      (L.pure_sepConj_intro_left ⟨hcur, hva⟩ (L.entails_refl _))
  · apply L.pure_sepConj_elim_left
    intro hbase
    rw [IpmLogic.sepConj_left_comm (L.ptsTo basePtr dq consumed)]
    apply L.pure_sepConj_elim_left
    rintro ⟨hcur, hva⟩
    have hsplit : consumed.length + rem.length ≤ 2 ^ 64 := by omega
    have hptr : basePtr + BitVec.ofNat 64 consumed.length = curPtr :=
      bv64_add_ofNat_eq_of_toNat hbase
    have hpts_eq :
        L.sepConj (L.ptsTo basePtr dq consumed) (L.ptsTo curPtr dq rem) =
          L.ptsTo basePtr dq (consumed ++ rem) := by
      rw [← hptr, ← L.ptsTo_append hsplit]
    rw [hpts_eq]
    exact L.pure_sepConj_intro_left ⟨hbase, hcur, hva⟩ (L.entails_refl _)

/-- Recombine `L.ptsTo basePtr dq consumed` and `SliceCursorOwnG curPtr endPtr dq rem` back into
    `SliceWindowOwnG basePtr curPtr endPtr dq consumed rem`. -/
theorem SliceWindowOwnG.join_cursor {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac) (consumed rem : List (BitVec 8)) :
    L.Entails
      (L.sepConj (L.pure (basePtr.toNat + consumed.length = curPtr.toNat))
        (L.sepConj (L.ptsTo basePtr dq consumed)
          (SliceCursorOwnG curPtr endPtr dq rem)))
      (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem) :=
  IpmLogic.entails_of_eq (SliceWindowOwnG.split_cursor basePtr curPtr endPtr dq consumed rem).symm

/-- Rejoin `L.ptsTo basePtr dq consumed`, newly consumed `L.ptsTo curPtr dq taken`, and remaining
    `SliceCursorOwnG (curPtr + taken.length) endPtr dq rest` into `SliceWindowOwnG`. -/
theorem SliceWindowOwnG.rejoin_step {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem taken rest : List (BitVec 8)}
    (hbase : basePtr.toNat + consumed.length = curPtr.toNat)
    (hcur : curPtr.toNat + rem.length = endPtr.toNat)
    (hva : endPtr.toNat ≤ L.vaLimit)
    (hrem : rem = taken ++ rest) :
    L.Entails
      (L.sepConj (L.ptsTo basePtr dq consumed)
        (L.sepConj (L.ptsTo curPtr dq taken)
          (SliceCursorOwnG (curPtr + BitVec.ofNat 64 taken.length) endPtr dq rest)))
      (SliceWindowOwnG basePtr (curPtr + BitVec.ofNat 64 taken.length) endPtr dq
        (consumed ++ taken) rest) := by
  subst hrem
  simp only [List.length_append] at hcur
  have hva_bound : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
  have h1 : taken.length + rest.length ≤ 2 ^ 64 := by omega
  have hptr : basePtr + BitVec.ofNat 64 consumed.length = curPtr :=
    bv64_add_ofNat_eq_of_toNat hbase
  have hnext :
      (curPtr + BitVec.ofNat 64 taken.length).toNat = curPtr.toNat + taken.length :=
    bv64_toNat_add_of_le_va hva_bound (by omega)
  unfold SliceCursorOwnG SliceWindowOwnG
  refine L.entails_trans
    (IpmLogic.sepConj_mono_right (L.ptsTo basePtr dq consumed)
      (IpmLogic.sepConj_mono_right (L.ptsTo curPtr dq taken) (IpmLogic.sepConj_elim_right _ _))) ?_
  have hpts_merge :
      L.sepConj (L.ptsTo basePtr dq consumed)
        (L.sepConj (L.ptsTo curPtr dq taken)
          (L.ptsTo (curPtr + BitVec.ofNat 64 taken.length) dq rest)) =
        L.ptsTo basePtr dq ((consumed ++ taken) ++ rest) := by
    rw [← L.ptsTo_append h1, ← hptr, ← L.ptsTo_append (by simp [List.length_append]; omega),
        ← List.append_assoc]
  rw [hpts_merge]
  exact L.pure_sepConj_intro_left ⟨by simp [List.length_append]; omega, by omega, hva⟩
    (L.entails_refl _)

/-- Advance `SliceWindowOwnG` across `rem = taken ++ rest`. -/
theorem SliceWindowOwnG.advance {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem taken rest : List (BitVec 8)} (hrem : rem = taken ++ rest) :
    L.Entails (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem)
      (L.sepConj
        (L.pure ((consumed ++ taken) ++ rest = consumed ++ rem ∧
          curPtr.toNat + taken.length ≤ endPtr.toNat))
        (SliceWindowOwnG basePtr (curPtr + BitVec.ofNat 64 taken.length) endPtr dq
          (consumed ++ taken) rest)) := by
  subst hrem
  unfold SliceWindowOwnG
  apply L.pure_sepConj_elim_left
  rintro ⟨hbase, hcur, hva⟩
  simp only [List.length_append] at hcur
  have hle : curPtr.toNat + taken.length ≤ endPtr.toNat := by omega
  have hnext_toNat :
      (curPtr + BitVec.ofNat 64 taken.length).toNat = curPtr.toNat + taken.length :=
    bv64_toNat_add_of_le_va L.vaLimit_lt (by omega)
  have hassoc : (consumed ++ taken) ++ rest = consumed ++ (taken ++ rest) :=
    List.append_assoc consumed taken rest
  refine L.pure_sepConj_intro_left ⟨hassoc, hle⟩ ?_
  rw [hassoc]
  exact L.pure_sepConj_intro_left ⟨by simp [List.length_append]; omega, by omega, hva⟩
    (L.entails_refl _)

/-- Recover the intact full-buffer `L.ptsTo basePtr dq fullWireBytes` from `SliceWindowOwnG`. -/
theorem SliceWindowOwnG.finish {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem fullWireBytes : List (BitVec 8)}
    (hfull : fullWireBytes = consumed ++ rem) :
    L.Entails (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem)
      (L.sepConj
        (L.pure (basePtr.toNat + consumed.length = curPtr.toNat ∧
          curPtr.toNat + rem.length = endPtr.toNat ∧
          basePtr.toNat + fullWireBytes.length = endPtr.toNat ∧
          endPtr.toNat ≤ L.vaLimit))
        (L.ptsTo basePtr dq fullWireBytes)) := by
  subst hfull
  unfold SliceWindowOwnG
  apply L.pure_sepConj_elim_left
  rintro ⟨hbase, hcur, hva⟩
  exact L.pure_sepConj_intro_left
    ⟨hbase, hcur, by simp [List.length_append]; omega, hva⟩ (L.entails_refl _)

/-- Recover `L.ptsTo basePtr dq fullWireBytes` when `SliceWindowOwnG` reaches `endPtr` (`rem = []`). -/
theorem SliceWindowOwnG.finish_eof {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr endPtr : BitVec 64) (dq : Dfrac) (fullWireBytes : List (BitVec 8)) :
    L.Entails (SliceWindowOwnG basePtr endPtr endPtr dq fullWireBytes [])
      (L.sepConj
        (L.pure (basePtr.toNat + fullWireBytes.length = endPtr.toNat ∧ endPtr.toNat ≤ L.vaLimit))
        (L.ptsTo basePtr dq fullWireBytes)) := by
  unfold SliceWindowOwnG
  rw [List.append_nil]
  apply L.pure_sepConj_elim_left
  rintro ⟨hbase, _, hva⟩
  exact L.pure_sepConj_intro_left ⟨hbase, hva⟩ (L.entails_refl _)

/-! ### Sub-Slice Carving & Rejoining for Length-Delimited Records (`decodeLenDelim`) -/

/-- Carve a bounded sub-cursor `[curPtr, curPtr + fieldLen)` for nested length-delimited record
    decoding alongside the outer tail cursor `[curPtr + fieldLen, endPtr)`. -/
theorem SliceCursorOwnG.carve_subslice {Prop_ : Type} [L : IpmLogic Prop_]
    {curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rem payload outerRest : List (BitVec 8)} {fieldLen : Nat}
    (hrem : rem = payload ++ outerRest) (hlen : payload.length = fieldLen) :
    L.Entails (SliceCursorOwnG curPtr endPtr dq rem)
      (L.sepConj
        (SliceCursorOwnG curPtr (curPtr + BitVec.ofNat 64 fieldLen) dq payload)
        (SliceCursorOwnG (curPtr + BitVec.ofNat 64 fieldLen) endPtr dq outerRest)) := by
  subst hrem; subst hlen
  refine L.entails_trans (SliceCursorOwnG.advance rfl) ?_
  apply L.pure_sepConj_elim_left
  intro hle
  unfold SliceCursorOwnG
  rw [IpmLogic.sepConj_left_comm (L.ptsTo curPtr dq payload)]
  apply L.pure_sepConj_elim_left
  rintro ⟨htail, hva⟩
  have hmid :
      (curPtr + BitVec.ofNat 64 payload.length).toNat = curPtr.toNat + payload.length :=
    bv64_toNat_add_of_le_va L.vaLimit_lt (by omega)
  have hsub_va : (curPtr + BitVec.ofNat 64 payload.length).toNat ≤ L.vaLimit := by omega
  exact L.sepConj_mono
    (L.pure_sepConj_intro_left ⟨hmid.symm, hsub_va⟩ (L.entails_refl _))
    (L.pure_sepConj_intro_left ⟨htail, hva⟩ (L.entails_refl _))

/-- Rejoin a nested sub-cursor `[curPtr, curPtr + payload.length)` with the outer tail cursor
    `[curPtr + payload.length, endPtr)`. -/
theorem SliceCursorOwnG.rejoin_subslice {Prop_ : Type} [L : IpmLogic Prop_]
    {curPtr endPtr : BitVec 64} {dq : Dfrac} (payload outerRest : List (BitVec 8)) :
    L.Entails
      (L.sepConj
        (SliceCursorOwnG curPtr (curPtr + BitVec.ofNat 64 payload.length) dq payload)
        (SliceCursorOwnG (curPtr + BitVec.ofNat 64 payload.length) endPtr dq outerRest))
      (SliceCursorOwnG curPtr endPtr dq (payload ++ outerRest)) := by
  have hdrop_left :
      L.Entails (SliceCursorOwnG curPtr (curPtr + BitVec.ofNat 64 payload.length) dq payload)
        (L.sepConj (L.pure (curPtr.toNat + payload.length = (curPtr + BitVec.ofNat 64 payload.length).toNat))
          (L.ptsTo curPtr dq payload)) := by
    unfold SliceCursorOwnG
    apply L.pure_sepConj_elim_left
    intro h
    exact L.pure_sepConj_intro_left h.1 (L.entails_refl _)
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hdrop_left) ?_
  rw [L.sepConj_assoc]
  apply L.pure_sepConj_elim_left
  intro hmid
  unfold SliceCursorOwnG
  rw [IpmLogic.sepConj_left_comm (L.ptsTo curPtr dq payload)]
  apply L.pure_sepConj_elim_left
  rintro ⟨htail, hva⟩
  have hva_bound : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
  have hsplit : payload.length + outerRest.length ≤ 2 ^ 64 := by omega
  rw [← L.ptsTo_append hsplit]
  exact L.pure_sepConj_intro_left ⟨by simp [List.length_append]; omega, hva⟩ (L.entails_refl _)

/-- Carve a nested `SliceWindowOwnG` over `[curPtr, curPtr + fieldLen)` from an outer
    `SliceWindowOwnG`. -/
theorem SliceWindowOwnG.carve_subslice {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem payload outerRest : List (BitVec 8)} {fieldLen : Nat}
    (hrem : rem = payload ++ outerRest) (hlen : payload.length = fieldLen) :
    L.Entails (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem)
      (L.sepConj (L.pure (basePtr.toNat + consumed.length = curPtr.toNat))
        (L.sepConj (L.ptsTo basePtr dq consumed)
          (L.sepConj (SliceWindowOwnG curPtr curPtr (curPtr + BitVec.ofNat 64 fieldLen) dq [] payload)
            (SliceCursorOwnG (curPtr + BitVec.ofNat 64 fieldLen) endPtr dq outerRest)))) := by
  rw [SliceWindowOwnG.split_cursor]
  apply L.pure_sepConj_elim_left
  intro hbase
  refine L.pure_sepConj_intro_left hbase ?_
  refine IpmLogic.sepConj_mono_right (L.ptsTo basePtr dq consumed) ?_
  rw [SliceWindowOwnG.init_eq]
  exact SliceCursorOwnG.carve_subslice hrem hlen

/-- Rejoin a nested `SliceWindowOwnG` over `[curPtr, curPtr + payload.length)` with
    `L.ptsTo basePtr dq consumed` and outer tail `SliceCursorOwnG`. -/
theorem SliceWindowOwnG.rejoin_subslice {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr curPtr innerCur endPtr : BitVec 64} {dq : Dfrac}
    {consumed innerConsumed innerRem payload outerRest : List (BitVec 8)}
    (hpay : innerConsumed ++ innerRem = payload) :
    L.Entails
      (L.sepConj (L.pure (basePtr.toNat + consumed.length = curPtr.toNat))
        (L.sepConj (L.ptsTo basePtr dq consumed)
          (L.sepConj
            (SliceWindowOwnG curPtr innerCur (curPtr + BitVec.ofNat 64 payload.length)
              dq innerConsumed innerRem)
            (SliceCursorOwnG (curPtr + BitVec.ofNat 64 payload.length) endPtr dq outerRest))))
      (SliceWindowOwnG basePtr (curPtr + BitVec.ofNat 64 payload.length) endPtr dq
        (consumed ++ payload) outerRest) := by
  have hwin_to_cur :
      L.Entails
        (SliceWindowOwnG curPtr innerCur (curPtr + BitVec.ofNat 64 payload.length)
          dq innerConsumed innerRem)
        (SliceCursorOwnG curPtr (curPtr + BitVec.ofNat 64 payload.length) dq payload) := by
    unfold SliceWindowOwnG SliceCursorOwnG
    subst hpay
    apply L.pure_sepConj_elim_left
    rintro ⟨h1, h2, hva⟩
    exact L.pure_sepConj_intro_left ⟨by simp [List.length_append]; omega, hva⟩ (L.entails_refl _)
  apply L.pure_sepConj_elim_left
  intro hbase
  have step1 :
      L.Entails
        (L.sepConj (L.ptsTo basePtr dq consumed)
          (L.sepConj
            (SliceWindowOwnG curPtr innerCur (curPtr + BitVec.ofNat 64 payload.length)
              dq innerConsumed innerRem)
            (SliceCursorOwnG (curPtr + BitVec.ofNat 64 payload.length) endPtr dq outerRest)))
        (L.sepConj (L.ptsTo basePtr dq consumed)
          (SliceCursorOwnG curPtr endPtr dq (payload ++ outerRest))) := by
    refine IpmLogic.sepConj_mono_right (L.ptsTo basePtr dq consumed) ?_
    exact L.entails_trans (IpmLogic.sepConj_mono_left _ hwin_to_cur)
      (SliceCursorOwnG.rejoin_subslice payload outerRest)
  have hjoin :
      L.Entails
        (L.sepConj (L.ptsTo basePtr dq consumed)
          (SliceCursorOwnG curPtr endPtr dq (payload ++ outerRest)))
        (SliceWindowOwnG basePtr curPtr endPtr dq consumed (payload ++ outerRest)) := by
    refine L.entails_trans ?_
      (SliceWindowOwnG.join_cursor basePtr curPtr endPtr dq consumed (payload ++ outerRest))
    exact L.pure_sepConj_intro_left hbase (L.entails_refl _)
  refine L.entails_trans step1 (L.entails_trans hjoin ?_)
  refine L.entails_trans (SliceWindowOwnG.advance rfl) ?_
  exact L.pure_sepConj_elim_left fun _ => L.entails_refl _

/-- Split `RustSliceRefCellOwnG` into paired 8-byte `ptsTo` fields (`curPtr` at `+0`, `rem.length` at `+8`). -/
theorem RustSliceRefCellOwnG.split_u64 {Prop_ : Type} [L : IpmLogic Prop_]
    (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) :
    RustSliceRefCellOwnG (Prop_ := Prop_) cellAddr curPtr endPtr dq rem =
      L.sepConj (L.ptsTo cellAddr .full (AsmCore.leBytes64 curPtr))
        (L.sepConj (L.ptsTo (cellAddr + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rem.length)))
          (SliceCursorOwnG curPtr endPtr dq rem)) := by
  unfold RustSliceRefCellOwnG
  have h16 : (AsmCore.leBytes64 curPtr).length +
      (AsmCore.leBytes64 (BitVec.ofNat 64 rem.length)).length ≤ 2 ^ 64 := by
    simp only [AtomSep.Pure.leBytes64_length]; decide
  rw [L.ptsTo_append h16, AtomSep.Pure.leBytes64_length, L.sepConj_assoc]

/-- Split `PtrEndCellOwnG` into paired 8-byte `ptsTo` fields (`curPtr` at `+0`, `endPtr` at `+8`). -/
theorem PtrEndCellOwnG.split_u64 {Prop_ : Type} [L : IpmLogic Prop_]
    (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) :
    PtrEndCellOwnG (Prop_ := Prop_) cellAddr curPtr endPtr dq rem =
      L.sepConj (L.ptsTo cellAddr .full (AsmCore.leBytes64 curPtr))
        (L.sepConj (L.ptsTo (cellAddr + 8#64) .full (AsmCore.leBytes64 endPtr))
          (SliceCursorOwnG curPtr endPtr dq rem)) := by
  unfold PtrEndCellOwnG
  have h16 : (AsmCore.leBytes64 curPtr).length + (AsmCore.leBytes64 endPtr).length ≤ 2 ^ 64 := by
    simp only [AtomSep.Pure.leBytes64_length]; decide
  rw [L.ptsTo_append h16, AtomSep.Pure.leBytes64_length, L.sepConj_assoc]

/-! ## 2. Write-Buffer Cursor (`BufMutSliceOwnG`) & `Vec<u8>` Output Buffer (`VecBufMutOwnG`) -/

/-- Mutable output byte-buffer cursor over `[basePtr, basePtr + cap)` with `written` bytes
    initialized and `cap - written.length` uninitialized spare capacity. -/
@[expose, reducible] def BufMutSliceOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr : BitVec 64) (written : List (BitVec 8)) (cap : Nat) : Prop_ :=
  L.sepConj (L.pure (written.length ≤ cap ∧ basePtr.toNat + cap ≤ L.vaLimit))
    (L.sepConj (L.ptsTo basePtr .full written)
      (L.ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (cap - written.length)))

/-- Tagged length-delimited field wire encoding: canonical key `encodeKey tag .lengthDelimited`
    followed by `encodeLenDelim payload` (`encodeVarint payload.length ++ payload`). -/
@[expose] def encodeTaggedLenDelim (tag : UInt32) (payload : List (BitVec 8)) :
    List (BitVec 8) :=
  encodeKey tag .lengthDelimited ++ encodeLenDelim payload

/-- Initialize `BufMutSliceOwnG basePtr [] cap` from an uninitialized buffer `L.ptsToUninit basePtr cap`. -/
theorem BufMutSliceOwnG.init {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr : BitVec 64} {cap : Nat} (hva : basePtr.toNat + cap ≤ L.vaLimit) :
    L.Entails (L.ptsToUninit basePtr cap) (BufMutSliceOwnG basePtr [] cap) := by
  unfold BufMutSliceOwnG
  simp only [List.length_nil, Nat.zero_le, true_and, L.ptsTo_nil, L.emp_sepConj,
    BitVec.add_zero, Nat.sub_zero]
  exact L.pure_sepConj_intro_left hva (L.entails_refl _)

/-- Unpack `BufMutSliceOwnG` into `L.ptsTo basePtr .full written`, spare `L.ptsToUninit`, and bounds. -/
theorem BufMutSliceOwnG.finish {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr : BitVec 64) (written : List (BitVec 8)) (cap : Nat) :
    L.Entails (BufMutSliceOwnG basePtr written cap)
      (L.sepConj (L.pure (written.length ≤ cap ∧ basePtr.toNat + cap ≤ L.vaLimit))
        (L.sepConj (L.ptsTo basePtr .full written)
          (L.ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (cap - written.length)))) :=
  L.entails_refl _

/-- Commit a newly written `chunk` at `basePtr + written.length` into `BufMutSliceOwnG`. -/
theorem BufMutSliceOwnG.commit_slice {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr : BitVec 64} {written chunk : List (BitVec 8)} {cap : Nat}
    (hcap : written.length + chunk.length ≤ cap)
    (hva : basePtr.toNat + cap ≤ L.vaLimit) :
    L.Entails
      (L.sepConj (L.ptsTo basePtr .full written)
        (L.sepConj (L.ptsTo (basePtr + BitVec.ofNat 64 written.length) .full chunk)
          (L.ptsToUninit (basePtr + BitVec.ofNat 64 (written.length + chunk.length))
            (cap - (written.length + chunk.length)))))
      (BufMutSliceOwnG basePtr (written ++ chunk) cap) := by
  unfold BufMutSliceOwnG
  have hva_bound : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
  have hsplit : written.length + chunk.length ≤ 2 ^ 64 := by omega
  rw [← L.sepConj_assoc, ← L.ptsTo_append hsplit]
  simp only [List.length_append]
  exact L.pure_sepConj_intro_left ⟨hcap, hva⟩ (L.entails_refl _)

/-- Carve `chunk.length` uninitialized bytes at `basePtr + written.length` with a closing wand
    producing `BufMutSliceOwnG basePtr (written ++ chunk) cap`. -/
theorem BufMutSliceOwnG.put_slice {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (chunk : List (BitVec 8)) (hcap : written.length + chunk.length ≤ cap) :
    L.Entails (BufMutSliceOwnG basePtr written cap)
      (L.sepConj (L.ptsToUninit (basePtr + BitVec.ofNat 64 written.length) chunk.length)
        (L.sepImp (L.ptsTo (basePtr + BitVec.ofNat 64 written.length) .full chunk)
          (L.sepConj
            (L.pure ((written ++ chunk).length = written.length + chunk.length ∧
              cap - (written ++ chunk).length = cap - (written.length + chunk.length)))
            (BufMutSliceOwnG basePtr (written ++ chunk) cap)))) := by
  unfold BufMutSliceOwnG
  apply L.pure_sepConj_elim_left
  rintro ⟨_, hva⟩
  have hva_bound : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
  have hrem_eq : cap - written.length = chunk.length + (cap - (written.length + chunk.length)) := by
    omega
  have hrem_bound : chunk.length + (cap - (written.length + chunk.length)) ≤ 2 ^ 64 := by omega
  rw [hrem_eq, L.ptsToUninit_add hrem_bound, bv64_add_ofNat_add']
  rw [IpmLogic.sepConj_left_comm (L.ptsTo basePtr .full written)]
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepImp_intro
  rw [L.sepConj_assoc,
      L.sepConj_comm
        (L.ptsToUninit (basePtr + BitVec.ofNat 64 (written.length + chunk.length))
          (cap - (written.length + chunk.length)))
        (L.ptsTo (basePtr + BitVec.ofNat 64 written.length) .full chunk)]
  have hlen : (written ++ chunk).length = written.length + chunk.length := List.length_append
  refine L.pure_sepConj_intro_left ⟨hlen, congrArg (cap - ·) hlen⟩ ?_
  exact BufMutSliceOwnG.commit_slice hcap hva

/-- Append a single byte `b` into `BufMutSliceOwnG`. -/
theorem BufMutSliceOwnG.put_byte {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (b : BitVec 8) (hcap : written.length + 1 ≤ cap) :
    L.Entails (BufMutSliceOwnG basePtr written cap)
      (L.sepConj (L.ptsToUninit (basePtr + BitVec.ofNat 64 written.length) 1)
        (L.sepImp (L.ptsTo (basePtr + BitVec.ofNat 64 written.length) .full [b])
          (L.sepConj
            (L.pure ((written ++ [b]).length = written.length + 1 ∧
              cap - (written ++ [b]).length = cap - (written.length + 1)))
            (BufMutSliceOwnG basePtr (written ++ [b]) cap)))) :=
  BufMutSliceOwnG.put_slice [b] hcap

/-- Append a canonical LEB128 varint `encodeVarint v` into `BufMutSliceOwnG`. -/
theorem BufMutSliceOwnG.put_varint {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (v : BitVec 64) (hcap : written.length + (encodeVarint v).length ≤ cap) :
    L.Entails (BufMutSliceOwnG basePtr written cap)
      (L.sepConj (L.ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (encodeVarint v).length)
        (L.sepImp (L.ptsTo (basePtr + BitVec.ofNat 64 written.length) .full (encodeVarint v))
          (L.sepConj
            (L.pure ((written ++ encodeVarint v).length = written.length + (encodeVarint v).length ∧
              cap - (written ++ encodeVarint v).length =
                cap - (written.length + (encodeVarint v).length)))
            (BufMutSliceOwnG basePtr (written ++ encodeVarint v) cap)))) :=
  BufMutSliceOwnG.put_slice (encodeVarint v) hcap

/-- Variant of `BufMutSliceOwnG.put_varint` requiring only worst-case 10-byte spare capacity. -/
theorem BufMutSliceOwnG.put_varint_of_spare10 {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (v : BitVec 64) (hcap10 : written.length + 10 ≤ cap) :
    L.Entails (BufMutSliceOwnG basePtr written cap)
      (L.sepConj (L.ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (encodeVarint v).length)
        (L.sepImp (L.ptsTo (basePtr + BitVec.ofNat 64 written.length) .full (encodeVarint v))
          (L.sepConj
            (L.pure ((written ++ encodeVarint v).length = written.length + (encodeVarint v).length ∧
              cap - (written ++ encodeVarint v).length =
                cap - (written.length + (encodeVarint v).length)))
            (BufMutSliceOwnG basePtr (written ++ encodeVarint v) cap)))) := by
  have h10 := encodeVarint_length_le_10 v
  exact BufMutSliceOwnG.put_varint v (by omega)

/-- Append a Protocol Buffers field key `encodeKey tag wt` into `BufMutSliceOwnG`. -/
theorem BufMutSliceOwnG.put_key {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (tag : UInt32) (wt : WireType) (hcap : written.length + (encodeKey tag wt).length ≤ cap) :
    L.Entails (BufMutSliceOwnG basePtr written cap)
      (L.sepConj (L.ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (encodeKey tag wt).length)
        (L.sepImp (L.ptsTo (basePtr + BitVec.ofNat 64 written.length) .full (encodeKey tag wt))
          (L.sepConj
            (L.pure ((written ++ encodeKey tag wt).length = written.length + (encodeKey tag wt).length ∧
              cap - (written ++ encodeKey tag wt).length =
                cap - (written.length + (encodeKey tag wt).length)))
            (BufMutSliceOwnG basePtr (written ++ encodeKey tag wt) cap)))) :=
  BufMutSliceOwnG.put_slice (encodeKey tag wt) hcap

/-- Append a tagged length-delimited field `encodeTaggedLenDelim tag payload` into `BufMutSliceOwnG`. -/
theorem BufMutSliceOwnG.put_len_delim {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (tag : UInt32) (payload : List (BitVec 8))
    (hcap : written.length + (encodeTaggedLenDelim tag payload).length ≤ cap) :
    L.Entails (BufMutSliceOwnG basePtr written cap)
      (L.sepConj
        (L.ptsToUninit (basePtr + BitVec.ofNat 64 written.length)
          (encodeTaggedLenDelim tag payload).length)
        (L.sepImp
          (L.ptsTo (basePtr + BitVec.ofNat 64 written.length) .full
            (encodeTaggedLenDelim tag payload))
          (L.sepConj
            (L.pure ((written ++ encodeTaggedLenDelim tag payload).length =
                written.length + (encodeTaggedLenDelim tag payload).length ∧
              cap - (written ++ encodeTaggedLenDelim tag payload).length =
                cap - (written.length + (encodeTaggedLenDelim tag payload).length)))
            (BufMutSliceOwnG basePtr (written ++ encodeTaggedLenDelim tag payload) cap)))) :=
  BufMutSliceOwnG.put_slice (encodeTaggedLenDelim tag payload) hcap

/-- Append an untagged length-delimited payload `encodeLenDelim payload` into `BufMutSliceOwnG`. -/
theorem BufMutSliceOwnG.put_raw_len_delim {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (payload : List (BitVec 8))
    (hcap : written.length + (encodeLenDelim payload).length ≤ cap) :
    L.Entails (BufMutSliceOwnG basePtr written cap)
      (L.sepConj
        (L.ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (encodeLenDelim payload).length)
        (L.sepImp (L.ptsTo (basePtr + BitVec.ofNat 64 written.length) .full (encodeLenDelim payload))
          (L.sepConj
            (L.pure ((written ++ encodeLenDelim payload).length =
                written.length + (encodeLenDelim payload).length ∧
              cap - (written ++ encodeLenDelim payload).length =
                cap - (written.length + (encodeLenDelim payload).length)))
            (BufMutSliceOwnG basePtr (written ++ encodeLenDelim payload) cap)))) :=
  BufMutSliceOwnG.put_slice (encodeLenDelim payload) hcap

/-- 24-byte `Vec<u8>` header layout in memory:
    - `.rustCapPtrLen`: `rustc` `alloc::vec::Vec<u8>` (`cap` at `+0`, `ptr` at `+8`, `len` at `+16`).
    - `.cPtrLenCap`: `repr(C)` buffer header (`ptr` at `+0`, `len` at `+8`, `cap` at `+16`). -/
inductive VecHeaderLayout where
  | rustCapPtrLen
  | cPtrLenCap
  deriving DecidableEq, Repr, Inhabited

/-- 24-byte `Vec<u8>` header scalar fields at `vecAddr`. -/
@[expose, reducible] def VecHeaderOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (layout : VecHeaderLayout) (vecAddr dataPtr : BitVec 64) (len cap : Nat) : Prop_ :=
  match layout with
  | .rustCapPtrLen =>
      L.sepConj (L.ptsTo vecAddr .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap)))
        (L.sepConj (L.ptsTo (vecAddr + 8#64) .full (AsmCore.leBytes64 dataPtr))
          (L.ptsTo (vecAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len))))
  | .cPtrLenCap =>
      L.sepConj (L.ptsTo vecAddr .full (AsmCore.leBytes64 dataPtr))
        (L.sepConj (L.ptsTo (vecAddr + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len)))
          (L.ptsTo (vecAddr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cap))))

/-- Pre-reserved `Vec<u8>` output buffer (`VecHeaderOwnG` + `BufMutSliceOwnG`). -/
@[expose, reducible] def VecBufMutOwnG {Prop_ : Type} [L : IpmLogic Prop_]
    (vecAddr dataPtr : BitVec 64) (written : List (BitVec 8))
    (cap : Nat) (layout : VecHeaderLayout := .rustCapPtrLen) : Prop_ :=
  L.sepConj (L.pure (vecAddr.toNat + 24 ≤ L.vaLimit))
    (L.sepConj (VecHeaderOwnG layout vecAddr dataPtr written.length cap)
      (BufMutSliceOwnG dataPtr written cap))

/-! ## 3. `VarintLoopInvG`, `CAbiArch` Codec Contracts, & `ProtoDecodeLoopInvG` -/

/-! ### 3.1 LEB128 Partial-Accumulator Loop Invariant (`VarintLoopPure` / `VarintLoopInvG`) -/

/-- Pure loop invariant relating a partial 7-bit LEB128 accumulator `(acc, shift, i)` across
    `i` consumed bytes (`i ≤ 10`, `shift = 7 * i`, `rem₀ = taken ++ rem`, `taken.length = i`) to
    `AtomSep.Pure.Protobuf.decodeVarint rem₀`. -/
@[expose] def VarintLoopPure (rem₀ taken rem : List (BitVec 8))
    (i shift : Nat) (acc : BitVec 64) : Prop :=
  i ≤ 10 ∧
  shift = 7 * i ∧
  taken.length = i ∧
  rem₀ = taken ++ rem ∧
  (if i < 10 then
     decodeVarint rem₀ = decodeVarintLoop (9 - i) shift acc rem
   else
     decodeVarint rem₀ = none)

/-- Spatial LEB128 decoder loop invariant pairing `VarintLoopPure` with `SliceWindowOwnG`. -/
@[expose, reducible] def VarintLoopInvG {Prop_ : Type} [L : IpmLogic Prop_]
    (basePtr startPtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (prevConsumed rem₀ taken rem : List (BitVec 8))
    (i shift : Nat) (acc : BitVec 64) : Prop_ :=
  L.sepConj
    (L.pure (startPtr.toNat = basePtr.toNat + prevConsumed.length ∧
      curPtr = startPtr + BitVec.ofNat 64 i ∧
      VarintLoopPure rem₀ taken rem i shift acc))
    (SliceWindowOwnG basePtr curPtr endPtr dq (prevConsumed ++ taken) rem)

/-- Initialize `VarintLoopPure` before reading byte `0` (`i = 0`, `shift = 0`, `acc = 0#64`). -/
theorem VarintLoopPure.init (rem₀ : List (BitVec 8)) :
    VarintLoopPure rem₀ [] rem₀ 0 0 0#64 :=
  ⟨by omega, rfl, rfl, rfl, rfl⟩

/-- Unexpected end-of-slice (`rem = []`) at any `i ≤ 10` implies `decodeVarint rem₀ = none`. -/
theorem VarintLoopPure.eof {rem₀ taken : List (BitVec 8)} {i shift : Nat} {acc : BitVec 64}
    (hinv : VarintLoopPure rem₀ taken [] i shift acc) :
    decodeVarint rem₀ = none := by
  rcases hinv with ⟨hi, _, _, _, heq⟩
  by_cases hlt : i < 10
  · simp only [hlt, ↓reduceIte] at heq
    rw [heq]
    cases h9 : 9 - i <;> rfl
  · simp only [hlt, ↓reduceIte] at heq
    exact heq

/-- Terminating byte `b < 0x80#8` at index `i < 9` completes `decodeVarint rem₀`. -/
theorem VarintLoopPure.step_done_lt9 {rem₀ taken rest : List (BitVec 8)} {b : BitVec 8}
    {i shift : Nat} {acc : BitVec 64}
    (hinv : VarintLoopPure rem₀ taken (b :: rest) i shift acc)
    (hi : i < 9) (hb : b < 0x80#8) :
    decodeVarint rem₀ =
      some (acc ||| ((b &&& 0x7f#8).setWidth 64 <<< shift), rest) ∧
    rem₀ = (taken ++ [b]) ++ rest ∧
    (taken ++ [b]).length = i + 1 := by
  rcases hinv with ⟨_, _, hlen, hrem₀, heq⟩
  have hlt10 : i < 10 := by omega
  simp only [hlt10, ↓reduceIte] at heq
  obtain ⟨f, hf⟩ : ∃ f, 9 - i = f + 1 := ⟨8 - i, by omega⟩
  rw [hf] at heq
  simp only [decodeVarintLoop, hb, ↓reduceIte] at heq
  exact ⟨heq, by simpa [List.append_assoc] using hrem₀, by simp [hlen]⟩

/-- Continuation byte `¬ (b < 0x80#8)` at index `i < 9` advances `VarintLoopPure`. -/
theorem VarintLoopPure.step_cont_lt9 {rem₀ taken rest : List (BitVec 8)} {b : BitVec 8}
    {i shift : Nat} {acc : BitVec 64}
    (hinv : VarintLoopPure rem₀ taken (b :: rest) i shift acc)
    (hi : i < 9) (hb : ¬ (b < 0x80#8)) :
    VarintLoopPure rem₀ (taken ++ [b]) rest (i + 1) (shift + 7)
      (acc ||| ((b &&& 0x7f#8).setWidth 64 <<< shift)) := by
  rcases hinv with ⟨_, hsh, hlen, hrem₀, heq⟩
  have hlt10 : i < 10 := by omega
  have hlt10' : i + 1 < 10 := by omega
  simp only [hlt10, ↓reduceIte] at heq
  obtain ⟨f, hf⟩ : ∃ f, 9 - i = f + 1 := ⟨8 - i, by omega⟩
  have hf' : 9 - (i + 1) = f := by omega
  refine ⟨by omega, by omega, by simp [hlen], by simpa [List.append_assoc] using hrem₀, ?_⟩
  simp only [hlt10', ↓reduceIte, hf']
  rw [heq, hf]
  simp [decodeVarintLoop, hb]

/-- Valid 10th byte (`i = 9`, `shift = 63`, `b < 0x02#8`) completes `decodeVarint rem₀`. -/
theorem VarintLoopPure.step_done_9 {rem₀ taken rest : List (BitVec 8)} {b : BitVec 8}
    {shift : Nat} {acc : BitVec 64}
    (hinv : VarintLoopPure rem₀ taken (b :: rest) 9 shift acc)
    (hb : b < 0x02#8) :
    decodeVarint rem₀ =
      some (acc ||| ((b &&& 0x7f#8).setWidth 64 <<< 63), rest) ∧
    acc ||| ((b &&& 0x7f#8).setWidth 64 <<< 63) = acc ||| (b.setWidth 64 <<< 63) ∧
    rem₀ = (taken ++ [b]) ++ rest ∧
    (taken ++ [b]).length = 10 := by
  rcases hinv with ⟨_, hsh, hlen, hrem₀, heq⟩
  subst hsh
  simp only [show (9 : Nat) < 10 by omega, ↓reduceIte, show 9 - 9 = 0 by rfl,
    decodeVarintLoop, hb] at heq
  have hand : b &&& 0x7f#8 = b := by
    have hlt2 : b.toNat < 2 := by simpa [BitVec.lt_def] using hb
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change Nat.land b.toNat 127 = b.toNat
    have hb01 : b.toNat = 0 ∨ b.toNat = 1 := by omega
    rcases hb01 with h0 | h1
    · simp [h0]
    · simp [h1]
  exact ⟨heq, by rw [hand], by simpa [List.append_assoc] using hrem₀, by simp [hlen]⟩

/-- Overflowing 10th byte (`i = 9`, `¬ (b < 0x02#8)`) yields `decodeVarint rem₀ = none`. -/
theorem VarintLoopPure.step_err_9 {rem₀ taken rest : List (BitVec 8)} {b : BitVec 8}
    {shift : Nat} {acc : BitVec 64}
    (hinv : VarintLoopPure rem₀ taken (b :: rest) 9 shift acc)
    (hb : ¬ (b < 0x02#8)) :
    decodeVarint rem₀ = none := by
  rcases hinv with ⟨_, hsh, _, _, heq⟩
  subst hsh
  simp only [show (9 : Nat) < 10 by omega, ↓reduceIte, show 9 - 9 = 0 by rfl,
    decodeVarintLoop, hb] at heq
  exact heq

/-- Uniform 10-iteration continuation step at `i = 9` when `¬ (b < 0x80#8)`. -/
theorem VarintLoopPure.step_cont_9 {rem₀ taken rest : List (BitVec 8)} {b : BitVec 8}
    {shift : Nat} {acc : BitVec 64}
    (hinv : VarintLoopPure rem₀ taken (b :: rest) 9 shift acc)
    (hb : ¬ (b < 0x80#8)) :
    VarintLoopPure rem₀ (taken ++ [b]) rest 10 (shift + 7)
      (acc ||| ((b &&& 0x7f#8).setWidth 64 <<< shift)) := by
  have hnb2 : ¬ (b < 0x02#8) := by
    intro hlt
    apply hb
    rw [BitVec.lt_def] at hlt ⊢
    change b.toNat < 2 at hlt
    change b.toNat < 128
    omega
  have herr := VarintLoopPure.step_err_9 hinv hnb2
  rcases hinv with ⟨_, hsh, hlen, hrem₀, _⟩
  refine ⟨by omega, by omega, by simp [hlen], by simpa [List.append_assoc] using hrem₀, ?_⟩
  simp [herr]

/-- Initialize `VarintLoopInvG` from `SliceWindowOwnG` at `curPtr = startPtr`. -/
theorem VarintLoopInvG.init {Prop_ : Type} [L : IpmLogic Prop_]
    {basePtr startPtr endPtr : BitVec 64} {dq : Dfrac}
    {prevConsumed rem₀ : List (BitVec 8)} :
    L.Entails (SliceWindowOwnG basePtr startPtr endPtr dq prevConsumed rem₀)
      (VarintLoopInvG basePtr startPtr startPtr endPtr dq prevConsumed rem₀ [] rem₀ 0 0 0#64) := by
  unfold VarintLoopInvG SliceWindowOwnG
  apply L.pure_sepConj_elim_left
  rintro ⟨hbase, hcur, hva⟩
  rw [List.append_nil]
  refine L.pure_sepConj_intro_left ⟨hbase.symm, by simp, VarintLoopPure.init rem₀⟩ ?_
  exact L.pure_sepConj_intro_left ⟨hbase, hcur, hva⟩ (L.entails_refl _)

/-! ### 3.2 Architecture-Neutral `prost::encoding` Window Bridge & `CAbiArch` Contracts -/

/-- Return convention for `prost::encoding::decode_key(&mut &[u8])`:
    - `.resultTagWtPacked`: 16-byte `Result<(u32, WireType), DecodeError>` in `(r0, r1)` where
      `r0 = 0#64` (`Ok`), `r1[0..32] = tag`, `r1[32..40] = wt.toCode`; `r0 = 1#64` on `Err`.
    - `.resultRawKeyU64`: `r0 = 0#64` (`Ok`), `r1 = (tag << 3) | wt.toCode`; `r0 = 1#64` on `Err`. -/
inductive KeyReturnAbi where
  | resultTagWtPacked
  | resultRawKeyU64
  deriving DecidableEq, Repr, Inhabited

/-- Architecture-neutral return-value postcondition for a successful `decode_key` return under `abi`. -/
@[expose] def KeyOkVals (abi : KeyReturnAbi) (r0 r1 : BitVec 64)
    (tag : UInt32) (wt : WireType) : Prop :=
  match abi with
  | .resultTagWtPacked =>
      r0 = 0#64 ∧
      r1.extractLsb' 0 32 = tag.toBitVec ∧
      r1.extractLsb' 32 8 = wt.toCode
  | .resultRawKeyU64 =>
      r0 = 0#64 ∧
      r1 = (tag.toBitVec.setWidth 64 <<< 3) ||| wt.toCode.setWidth 64

/-- Architecture-neutral precondition bridge for lifting `decodeVarintSlice` into `decodeVarintWindow`. -/
theorem decodeVarintWindow_pre_entailsG {Prop_ : Type} [L : IpmLogic Prop_]
    (cellAddr basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) :
    L.Entails
      (L.sepConj
        (L.ptsTo cellAddr .full (AsmCore.leBytes64 curPtr ++ AsmCore.leBytes64 (BitVec.ofNat 64 rem.length)))
        (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem))
      (L.sepConj (RustSliceRefCellOwnG cellAddr curPtr endPtr dq rem)
        (L.sepConj
          (L.pure (basePtr.toNat + consumed.length = curPtr.toNat ∧
            curPtr.toNat + rem.length = endPtr.toNat ∧
            endPtr.toNat ≤ L.vaLimit))
          (L.ptsTo basePtr dq consumed))) := by
  have hwin :
      L.Entails (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem)
        (L.sepConj (SliceCursorOwnG curPtr endPtr dq rem)
          (L.sepConj
            (L.pure (basePtr.toNat + consumed.length = curPtr.toNat ∧
              curPtr.toNat + rem.length = endPtr.toNat ∧
              endPtr.toNat ≤ L.vaLimit))
            (L.ptsTo basePtr dq consumed))) := by
    have hextr :
        L.Entails (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem)
          (L.sepConj
            (L.pure (basePtr.toNat + consumed.length = curPtr.toNat ∧
              curPtr.toNat + rem.length = endPtr.toNat ∧
              endPtr.toNat ≤ L.vaLimit))
            (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem)) := by
      unfold SliceWindowOwnG
      apply L.pure_sepConj_elim_left; intro hp
      exact L.pure_sepConj_intro_left hp (L.pure_sepConj_intro_left hp (L.entails_refl _))
    refine L.entails_trans hextr ?_
    rw [SliceWindowOwnG.split_cursor]
    apply L.pure_sepConj_elim_left; intro hp
    apply L.pure_sepConj_elim_left; intro _
    refine L.entails_trans ?_
      (IpmLogic.sepConj_mono_right _ (L.pure_sepConj_intro_left hp (L.entails_refl _)))
    exact IpmLogic.entails_of_eq (L.sepConj_comm _ _)
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ hwin) ?_
  unfold RustSliceRefCellOwnG
  rw [← L.sepConj_assoc]
  exact L.entails_refl _

private theorem sepConj_perm_window_post {Prop_ : Type} [L : IpmLogic Prop_] (A B C D : Prop_) :
    L.sepConj (L.sepConj A (L.sepConj B C)) D = L.sepConj B (L.sepConj D (L.sepConj A C)) := by
  rw [L.sepConj_comm (L.sepConj A (L.sepConj B C)) D,
      IpmLogic.sepConj_left_comm A B C,
      IpmLogic.sepConj_left_comm D B (L.sepConj A C)]

/-- Architecture-neutral postcondition bridge for lifting `decodeVarintSlice` into `decodeVarintWindow`. -/
theorem decodeVarintWindow_post_entailsG {Prop_ : Type} [L : IpmLogic Prop_]
    (cellAddr basePtr curPtr endPtr r0 r1 : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) :
    L.Entails
      (L.sepConj
        ((decodeVarint rem).casesOn
          (L.sepConj (L.pure (r0 = 1#64))
            (L.sepExistsT fun errTaken : List (BitVec 8) => L.sepExistsT fun errRest : List (BitVec 8) =>
              L.sepConj (L.pure (rem = errTaken ++ errRest))
                (L.sepConj (L.ptsTo curPtr dq errTaken)
                  (RustSliceRefCellOwnG cellAddr (curPtr + BitVec.ofNat 64 errTaken.length) endPtr dq errRest))))
          (fun res =>
            let n := rem.length - res.2.length
            L.sepConj (L.pure (r0 = 0#64 ∧ r1 = res.1))
              (L.sepConj (L.ptsTo curPtr dq (rem.take n))
                (RustSliceRefCellOwnG cellAddr (curPtr + BitVec.ofNat 64 n) endPtr dq res.2))))
        (L.sepConj
          (L.pure (basePtr.toNat + consumed.length = curPtr.toNat ∧
            curPtr.toNat + rem.length = endPtr.toNat ∧
            endPtr.toNat ≤ L.vaLimit))
          (L.ptsTo basePtr dq consumed)))
      ((decodeVarint rem).casesOn
        (L.sepConj (L.pure (r0 = 1#64))
          (L.sepExistsT fun errTaken : List (BitVec 8) => L.sepExistsT fun errRest : List (BitVec 8) =>
            L.sepConj (L.pure (rem = errTaken ++ errRest))
              (L.sepConj
                (L.ptsTo cellAddr .full
                  (AsmCore.leBytes64 (curPtr + BitVec.ofNat 64 errTaken.length) ++
                    AsmCore.leBytes64 (BitVec.ofNat 64 errRest.length)))
                (SliceWindowOwnG basePtr (curPtr + BitVec.ofNat 64 errTaken.length) endPtr dq
                  (consumed ++ errTaken) errRest))))
        (fun res =>
          let n := rem.length - res.2.length
          L.sepConj (L.pure (r0 = 0#64 ∧ r1 = res.1))
            (L.sepConj
              (L.ptsTo cellAddr .full
                (AsmCore.leBytes64 (curPtr + BitVec.ofNat 64 n) ++
                  AsmCore.leBytes64 (BitVec.ofNat 64 res.2.length)))
              (SliceWindowOwnG basePtr (curPtr + BitVec.ofNat 64 n) endPtr dq
                (consumed ++ rem.take n) res.2)))) := by
  rcases hdec : decodeVarint rem with _ | ⟨val, rest⟩
  · dsimp only [RustSliceRefCellOwnG]
    rw [L.sepConj_assoc]
    apply L.pure_sepConj_elim_left; intro hx0
    rw [IpmLogic.sepConj_left_comm _ (L.pure _)]
    apply L.pure_sepConj_elim_left; rintro ⟨hbase, hcur, hva⟩
    refine L.pure_sepConj_intro_left hx0 ?_
    rw [L.sepExistsT_sepConj_left]
    apply L.sepExistsT_elim; intro errTaken
    rw [L.sepExistsT_sepConj_left]
    apply L.sepExistsT_elim; intro errRest
    refine L.entails_trans ?_ (L.sepExistsT_intro _ errTaken)
    refine L.entails_trans ?_ (L.sepExistsT_intro _ errRest)
    rw [L.sepConj_assoc]
    apply L.pure_sepConj_elim_left; intro hrem_eq
    refine L.pure_sepConj_intro_left hrem_eq ?_
    rw [sepConj_perm_window_post]
    exact IpmLogic.sepConj_mono_right _ (SliceWindowOwnG.rejoin_step hbase hcur hva hrem_eq)
  · dsimp only [RustSliceRefCellOwnG]
    have hsplit := decodeVarint_consumed_split hdec
    dsimp only at hsplit
    rw [L.sepConj_assoc]
    apply L.pure_sepConj_elim_left; intro hregs
    rw [IpmLogic.sepConj_left_comm _ (L.pure _)]
    apply L.pure_sepConj_elim_left; rintro ⟨hbase, hcur, hva⟩
    refine L.pure_sepConj_intro_left hregs ?_
    rw [sepConj_perm_window_post]
    refine IpmLogic.sepConj_mono_right _ ?_
    have hjoin := SliceWindowOwnG.rejoin_step (Prop_ := Prop_) (dq := dq) hbase hcur hva hsplit.1
    rwa [hsplit.2.1] at hjoin

/-- Architecture-neutral `CAbiArch` contract for `prost::encoding::decode_varint(&mut &[u8])`. -/
@[expose, reducible] def decodeVarintSliceCallSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_pair stackNeed
    (fun cellAddr => @RustSliceRefCellOwnG Prop_ L cellAddr curPtr endPtr dq rem)
    (fun cellAddr r0 r1 =>
      (decodeVarint rem).casesOn
        (L.sepConj (L.pure (r0 = 1#64))
          (L.sepExistsT fun errTaken : List (BitVec 8) => L.sepExistsT fun errRest : List (BitVec 8) =>
            L.sepConj (L.pure (rem = errTaken ++ errRest))
              (L.sepConj (L.ptsTo curPtr dq errTaken)
                (@RustSliceRefCellOwnG Prop_ L cellAddr (curPtr + BitVec.ofNat 64 errTaken.length)
                  endPtr dq errRest))))
        (fun res =>
          let n := rem.length - res.2.length
          L.sepConj (L.pure (r0 = 0#64 ∧ r1 = res.1))
            (L.sepConj (L.ptsTo curPtr dq (rem.take n))
              (@RustSliceRefCellOwnG Prop_ L cellAddr (curPtr + BitVec.ofNat 64 n)
                endPtr dq res.2))))

/-- Window-preserving `CAbiArch` contract for `decode_varint(&mut &[u8])`. -/
@[expose, reducible] def decodeVarintWindowCallSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_pair stackNeed
    (fun cellAddr =>
      L.sepConj
        (L.ptsTo cellAddr .full (AsmCore.leBytes64 curPtr ++ AsmCore.leBytes64 (BitVec.ofNat 64 rem.length)))
        (@SliceWindowOwnG Prop_ L basePtr curPtr endPtr dq consumed rem))
    (fun cellAddr r0 r1 =>
      (decodeVarint rem).casesOn
        (L.sepConj (L.pure (r0 = 1#64))
          (L.sepExistsT fun errTaken : List (BitVec 8) => L.sepExistsT fun errRest : List (BitVec 8) =>
            L.sepConj (L.pure (rem = errTaken ++ errRest))
              (L.sepConj
                (L.ptsTo cellAddr .full
                  (AsmCore.leBytes64 (curPtr + BitVec.ofNat 64 errTaken.length) ++
                    AsmCore.leBytes64 (BitVec.ofNat 64 errRest.length)))
                (@SliceWindowOwnG Prop_ L basePtr (curPtr + BitVec.ofNat 64 errTaken.length) endPtr dq
                  (consumed ++ errTaken) errRest))))
        (fun res =>
          let n := rem.length - res.2.length
          L.sepConj (L.pure (r0 = 0#64 ∧ r1 = res.1))
            (L.sepConj
              (L.ptsTo cellAddr .full
                (AsmCore.leBytes64 (curPtr + BitVec.ofNat 64 n) ++
                  AsmCore.leBytes64 (BitVec.ofNat 64 res.2.length)))
              (@SliceWindowOwnG Prop_ L basePtr (curPtr + BitVec.ofNat 64 n) endPtr dq
                (consumed ++ rem.take n) res.2))))

/-- Lift any `A.FnSpecAt` proof of `decodeVarintSliceCallSpecG` to `decodeVarintWindowCallSpecG`. -/
theorem decodeVarintWindowG_of_slice {Prop_ : Type} (A : CAbiArch Prop_)
    {envCtx : A.EnvCtx} {entry : BitVec 64} {ctx : Prop_}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem : List (BitVec 8)} {stackNeed : Nat}
    (hok : A.logic.Entails ctx
      (A.FnSpecAt envCtx entry (decodeVarintSliceCallSpecG A curPtr endPtr dq rem stackNeed))) :
    A.logic.Entails ctx
      (A.FnSpecAt envCtx entry
        (decodeVarintWindowCallSpecG A basePtr curPtr endPtr dq consumed rem stackNeed)) := by
  letI : IpmLogic Prop_ := A.logic
  let R : Prop_ :=
    A.logic.sepConj
      (A.logic.pure (basePtr.toNat + consumed.length = curPtr.toNat ∧
        curPtr.toNat + rem.length = endPtr.toNat ∧
        endPtr.toNat ≤ A.logic.vaLimit))
      (A.logic.ptsTo basePtr dq consumed)
  have hframed := A.fnSpecAt_frame_ctx
    (decodeVarintSliceCallSpecG A curPtr endPtr dq rem stackNeed) R hok
  exact A.fnSpecAt_cSig_mono_ctx (Nat.le_refl stackNeed)
    (fun args => decodeVarintWindow_pre_entailsG (CallSpec.a64 args 0) basePtr curPtr endPtr dq consumed rem)
    (fun args rets => decodeVarintWindow_post_entailsG (CallSpec.a64 args 0) basePtr curPtr endPtr
      (CallSpec.a64 rets 0) (CallSpec.a64 rets 1) dq consumed rem)
    hframed

/-- Architecture-neutral `CAbiArch` contract for `prost::encoding::decode_key(&mut &[u8])`. -/
@[expose, reducible] def decodeKeyCallSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8))
    (stackNeed : Nat := 0) (abi : KeyReturnAbi := .resultTagWtPacked) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_pair stackNeed
    (fun cellAddr => @RustSliceRefCellOwnG Prop_ L cellAddr curPtr endPtr dq rem)
    (fun cellAddr r0 r1 =>
      (decodeKey rem).casesOn
        (L.sepConj (L.pure (r0 = 1#64))
          (L.sepExistsT fun errTaken : List (BitVec 8) => L.sepExistsT fun errRest : List (BitVec 8) =>
            L.sepConj (L.pure (rem = errTaken ++ errRest))
              (L.sepConj (L.ptsTo curPtr dq errTaken)
                (@RustSliceRefCellOwnG Prop_ L cellAddr (curPtr + BitVec.ofNat 64 errTaken.length)
                  endPtr dq errRest))))
        (fun res =>
          let tag := res.1
          let wt := res.2.1
          let rest := res.2.2
          let n := rem.length - rest.length
          L.sepConj (L.pure (KeyOkVals abi r0 r1 tag wt))
            (L.sepConj (L.ptsTo curPtr dq (rem.take n))
              (@RustSliceRefCellOwnG Prop_ L cellAddr (curPtr + BitVec.ofNat 64 n)
                endPtr dq rest))))

/-- Architecture-neutral `CAbiArch` contract for bounded-depth field skipping (`skipField`). -/
@[expose, reducible] def skipFieldCallSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (wt : WireType) (depth : Nat) (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn3 stackNeed
    (fun a0 a1 a2 =>
      L.sepConj
        (L.pure (depth ≤ recursionLimit ∧ a0.setWidth 8 = wt.toCode ∧ a2 = BitVec.ofNat 64 depth))
        (@RustSliceRefCellOwnG Prop_ L a1 curPtr endPtr dq rem))
    (fun _ a1 _ r0 =>
      (skipField wt depth rem).casesOn
        (L.sepConj (L.pure (r0 ≠ 0#64))
          (L.sepExistsT fun errTaken : List (BitVec 8) => L.sepExistsT fun errRest : List (BitVec 8) =>
            L.sepConj (L.pure (rem = errTaken ++ errRest))
              (L.sepConj (L.ptsTo curPtr dq errTaken)
                (@RustSliceRefCellOwnG Prop_ L a1 (curPtr + BitVec.ofNat 64 errTaken.length)
                  endPtr dq errRest))))
        (fun rest =>
          let n := rem.length - rest.length
          L.sepConj (L.pure (r0 = 0#64))
            (L.sepConj (L.ptsTo curPtr dq (rem.take n))
              (@RustSliceRefCellOwnG Prop_ L a1 (curPtr + BitVec.ofNat 64 n)
                endPtr dq rest))))

/-- Architecture-neutral `CAbiArch` contract for `prost::encoding::skip_field` (`skipFieldWithTag`). -/
@[expose, reducible] def skipFieldWithTagCallSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (wt : WireType) (tag : UInt32) (depth : Nat) (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn4 stackNeed
    (fun a0 a1 a2 a3 =>
      L.sepConj
        (L.pure (depth ≤ recursionLimit ∧ a0.setWidth 8 = wt.toCode ∧
          a1.setWidth 32 = tag.toBitVec ∧ a3.setWidth 32 = BitVec.ofNat 32 depth))
        (@RustSliceRefCellOwnG Prop_ L a2 curPtr endPtr dq rem))
    (fun _ _ a2 _ r0 =>
      (skipFieldWithTag wt tag depth rem).casesOn
        (L.sepConj (L.pure (r0 ≠ 0#64))
          (L.sepExistsT fun errTaken : List (BitVec 8) => L.sepExistsT fun errRest : List (BitVec 8) =>
            L.sepConj (L.pure (rem = errTaken ++ errRest))
              (L.sepConj (L.ptsTo curPtr dq errTaken)
                (@RustSliceRefCellOwnG Prop_ L a2 (curPtr + BitVec.ofNat 64 errTaken.length)
                  endPtr dq errRest))))
        (fun rest =>
          let n := rem.length - rest.length
          L.sepConj (L.pure (r0 = 0#64))
            (L.sepConj (L.ptsTo curPtr dq (rem.take n))
              (@RustSliceRefCellOwnG Prop_ L a2 (curPtr + BitVec.ofNat 64 n)
                endPtr dq rest))))

/-- Architecture-neutral `CAbiArch` contract for encoding a canonical LEB128 varint into
    `BufMutSliceOwnG`. -/
@[expose, reducible] def encodeVarintBufCallSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (basePtr : BitVec 64) (written : List (BitVec 8)) (cap : Nat) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn2 stackNeed
    (fun a0 a1 =>
      L.sepConj
        (L.pure (a1 = basePtr + BitVec.ofNat 64 written.length ∧
          written.length + (encodeVarint a0).length ≤ cap))
        (@BufMutSliceOwnG Prop_ L basePtr written cap))
    (fun a0 _ r0 =>
      L.sepConj
        (L.pure (r0 = basePtr + BitVec.ofNat 64 (written.length + (encodeVarint a0).length)))
        (@BufMutSliceOwnG Prop_ L basePtr (written ++ encodeVarint a0) cap))

/-- Architecture-neutral `CAbiArch` contract for `encode_varint(val: u64, buf: &mut Vec<u8>)`. -/
@[expose, reducible] def encodeVarintVecCallSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (dataPtr : BitVec 64) (written : List (BitVec 8)) (cap : Nat)
    (layout : VecHeaderLayout := .rustCapPtrLen) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn2_void stackNeed
    (fun a0 a1 =>
      L.sepConj
        (L.pure (written.length + (encodeVarint a0).length ≤ cap))
        (@VecBufMutOwnG Prop_ L a1 dataPtr written cap layout))
    (fun a0 a1 =>
      @VecBufMutOwnG Prop_ L a1 dataPtr (written ++ encodeVarint a0) cap layout)

/-! ### 3.3 Multi-Field Message Decoding Loop Invariant (`ProtoDecodeLoopInvG`) -/

/-- Well-formedness condition on a per-field wire handler `stepField`: decoding or skipping a
    field value never increases the remaining byte slice length. -/
@[expose] def FieldStepNonIncreasing {S : Type}
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))) : Prop :=
  ∀ st tag wt bs st' rest, stepField st tag wt bs = some (st', rest) → rest.length ≤ bs.length

/-- Last-wins scalar field handler: decodes a field value via `decVal` and overwrites the field
    in `st` via `setField`. -/
@[expose] def scalarLastWinsStep {S α : Type}
    (decVal : List (BitVec 8) → Option (α × List (BitVec 8)))
    (setField : S → α → S) (st : S) (bs : List (BitVec 8)) :
    Option (S × List (BitVec 8)) :=
  (decVal bs).map fun p => (setField st p.1, p.2)

/-- Repeated-field list-append handler: decodes an element via `decElem` and appends it to the end
    of `getList st` (`getList st ++ [elem]`). -/
@[expose] def repeatedAppendStep {S α : Type}
    (decElem : List (BitVec 8) → Option (α × List (BitVec 8)))
    (getList : S → List α) (setList : S → List α → S)
    (st : S) (bs : List (BitVec 8)) : Option (S × List (BitVec 8)) :=
  (decElem bs).map fun p => (setList st (getList st ++ [p.1]), p.2)

/-- Unknown-field skip handler (`prost::encoding::skip_field` at recursion budget `depth`),
    leaving message state `st` unchanged. -/
@[expose] def unknownSkipStep {S : Type} (depth : Nat) (st : S) (tag : UInt32) (wt : WireType)
    (bs : List (BitVec 8)) : Option (S × List (BitVec 8)) :=
  (skipFieldWithTag wt tag depth bs).map fun rest => (st, rest)

/-- Fuel-bounded multi-field `prost::Message::merge` loop. -/
@[expose] def protoDecodeLoop {S : Type}
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))) :
    Nat → S → List (BitVec 8) → Option S
  | _, st, [] => some st
  | 0, _, _ :: _ => none
  | fuel + 1, st, bs =>
      match decodeKey bs with
      | none => none
      | some (tag, wt, rest₁) =>
          match stepField st tag wt rest₁ with
          | none => none
          | some (st', rest₂) => protoDecodeLoop stepField fuel st' rest₂

/-- Pure multi-field Protocol Buffers message decoder starting from initial state `init`
    over `rawWireBytes`. -/
@[expose] def protoDecodeMessage {S : Type}
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (init : S) (rawWireBytes : List (BitVec 8)) : Option S :=
  protoDecodeLoop stepField rawWireBytes.length init rawWireBytes

@[simp]
theorem protoDecodeMessage_nil {S : Type}
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (st : S) :
    protoDecodeMessage stepField st [] = some st := rfl

theorem protoDecodeLoop_fuel_irrel {S : Type}
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    (f₁ f₂ : Nat) (st : S) (bs : List (BitVec 8))
    (hf₁ : bs.length ≤ f₁) (hf₂ : bs.length ≤ f₂) :
    protoDecodeLoop stepField f₁ st bs = protoDecodeLoop stepField f₂ st bs := by
  induction f₁ generalizing f₂ st bs with
  | zero =>
      cases bs with
      | nil => cases f₂ <;> rfl
      | cons _ _ => simp at hf₁
  | succ n₁ ih =>
      cases bs with
      | nil => cases f₂ <;> rfl
      | cons b tail =>
          cases f₂ with
          | zero => simp at hf₂
          | succ n₂ =>
              simp only [protoDecodeLoop]
              rcases hk : decodeKey (b :: tail) with _ | ⟨tag, wt, rest₁⟩
              · rfl
              · have hk_lt : rest₁.length < (b :: tail).length := decodeKey_length_lt hk
                dsimp only
                rcases hs : stepField st tag wt rest₁ with _ | ⟨st', rest₂⟩
                · rfl
                · have hs_le := hstep st tag wt rest₁ st' rest₂ hs
                  exact ih n₂ st' rest₂ (by omega) (by omega)

/-- Fuel-free one-field unfolding equation for `protoDecodeMessage`. -/
theorem protoDecodeMessage_step_some {S : Type}
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    {st st' : S} {bs rest₁ rest₂ : List (BitVec 8)} {tag : UInt32} {wt : WireType}
    (hk : decodeKey bs = some (tag, wt, rest₁))
    (hs : stepField st tag wt rest₁ = some (st', rest₂)) :
    protoDecodeMessage stepField st bs = protoDecodeMessage stepField st' rest₂ := by
  have hk_lt : rest₁.length < bs.length := decodeKey_length_lt hk
  have hs_le : rest₂.length ≤ rest₁.length := hstep st tag wt rest₁ st' rest₂ hs
  cases bs with
  | nil => simp at hk
  | cons b tail =>
      unfold protoDecodeMessage
      simp only [List.length_cons, protoDecodeLoop, hk, hs]
      exact protoDecodeLoop_fuel_irrel hstep tail.length rest₂.length st' rest₂
        (by simp at hk_lt; omega) (Nat.le_refl _)

theorem protoDecodeMessage_step_key_none {S : Type}
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (st : S) {bs : List (BitVec 8)} (hne : bs ≠ []) (hk : decodeKey bs = none) :
    protoDecodeMessage stepField st bs = none := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tail =>
      unfold protoDecodeMessage
      simp [protoDecodeLoop, hk]

theorem protoDecodeMessage_step_field_none {S : Type}
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (st : S) {bs rest₁ : List (BitVec 8)} {tag : UInt32} {wt : WireType}
    (hk : decodeKey bs = some (tag, wt, rest₁))
    (hs : stepField st tag wt rest₁ = none) :
    protoDecodeMessage stepField st bs = none := by
  cases bs with
  | nil => simp at hk
  | cons b tail =>
      unfold protoDecodeMessage
      simp [protoDecodeLoop, hk, hs]

/-- Architecture-neutral multi-field message decoding loop invariant over any `[IpmLogic Prop_]`. -/
@[expose, reducible] def ProtoDecodeLoopInvG {Prop_ S : Type} [L : IpmLogic Prop_]
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (stateOwn : S → Prop_)
    (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rawWireBytes consumed rem : List (BitVec 8))
    (initState curState : S) : Prop_ :=
  L.sepConj
    (L.pure (rawWireBytes = consumed ++ rem ∧
      protoDecodeMessage stepField initState rawWireBytes =
        protoDecodeMessage stepField curState rem))
    (L.sepConj (stateOwn curState) (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem))

/-- Enter `ProtoDecodeLoopInvG` at the beginning of a wire message. -/
theorem ProtoDecodeLoopInvG.init {Prop_ S : Type} [L : IpmLogic Prop_]
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (stateOwn : S → Prop_) (basePtr endPtr : BitVec 64) (dq : Dfrac)
    (rawWireBytes : List (BitVec 8)) (initState : S) :
    L.Entails (L.sepConj (stateOwn initState) (SliceCursorOwnG basePtr endPtr dq rawWireBytes))
      (ProtoDecodeLoopInvG stepField stateOwn basePtr basePtr endPtr dq
        rawWireBytes [] rawWireBytes initState initState) := by
  unfold ProtoDecodeLoopInvG
  rw [SliceWindowOwnG.init_eq]
  exact L.pure_sepConj_intro_left ⟨rfl, rfl⟩ (L.entails_refl _)

/-- Advance `ProtoDecodeLoopInvG` across one decoded field of arbitrary tag `tag`. -/
theorem ProtoDecodeLoopInvG.step_field {Prop_ S : Type} [L : IpmLogic Prop_]
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    {stateOwn : S → Prop_}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem rest₁ taken rest₂ : List (BitVec 8)}
    {initState curState nextState : S} {tag : UInt32} {wt : WireType}
    (hrem : rem = taken ++ rest₂)
    (hk : decodeKey rem = some (tag, wt, rest₁))
    (hs : stepField curState tag wt rest₁ = some (nextState, rest₂)) :
    L.Entails
      (L.sepConj
        (ProtoDecodeLoopInvG stepField stateOwn basePtr curPtr endPtr dq
          rawWireBytes consumed rem initState curState)
        (L.sepImp (stateOwn curState) (stateOwn nextState)))
      (ProtoDecodeLoopInvG stepField stateOwn basePtr (curPtr + BitVec.ofNat 64 taken.length)
        endPtr dq rawWireBytes (consumed ++ taken) rest₂ initState nextState) := by
  unfold ProtoDecodeLoopInvG
  rw [L.sepConj_assoc]
  apply L.pure_sepConj_elim_left
  rintro ⟨hraw, hloop⟩
  have hnext_loop :
      protoDecodeMessage stepField initState rawWireBytes =
        protoDecodeMessage stepField nextState rest₂ :=
    hloop.trans (protoDecodeMessage_step_some hstep hk hs)
  have hraw' : rawWireBytes = (consumed ++ taken) ++ rest₂ := by
    rw [hraw, hrem, List.append_assoc]
  rw [L.sepConj_comm (L.sepConj (stateOwn curState) _) _,
      ← L.sepConj_assoc]
  have hst :
      L.Entails (L.sepConj (L.sepImp (stateOwn curState) (stateOwn nextState)) (stateOwn curState))
        (stateOwn nextState) :=
    IpmLogic.sepImp_mp (stateOwn curState) (stateOwn nextState)
  have hwin :
      L.Entails (SliceWindowOwnG basePtr curPtr endPtr dq consumed rem)
        (SliceWindowOwnG basePtr (curPtr + BitVec.ofNat 64 taken.length) endPtr dq
          (consumed ++ taken) rest₂) :=
    L.entails_trans (SliceWindowOwnG.advance hrem) (L.pure_sepConj_elim_left fun _ => L.entails_refl _)
  exact L.pure_sepConj_intro_left ⟨hraw', hnext_loop⟩ (L.sepConj_mono hst hwin)

/-- Last-wins scalar field transition for `ProtoDecodeLoopInvG`. -/
theorem ProtoDecodeLoopInvG.step_scalar_last_wins {Prop_ S α : Type} [L : IpmLogic Prop_]
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    {stateOwn : S → Prop_}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem rest₁ taken rest₂ : List (BitVec 8)}
    {initState curState : S} {tag : UInt32} {wt : WireType}
    (setField : S → α → S) (val : α)
    (hrem : rem = taken ++ rest₂)
    (hk : decodeKey rem = some (tag, wt, rest₁))
    (hs : stepField curState tag wt rest₁ = some (setField curState val, rest₂)) :
    L.Entails
      (L.sepConj
        (ProtoDecodeLoopInvG stepField stateOwn basePtr curPtr endPtr dq
          rawWireBytes consumed rem initState curState)
        (L.sepImp (stateOwn curState) (stateOwn (setField curState val))))
      (ProtoDecodeLoopInvG stepField stateOwn basePtr (curPtr + BitVec.ofNat 64 taken.length)
        endPtr dq rawWireBytes (consumed ++ taken) rest₂ initState (setField curState val)) :=
  ProtoDecodeLoopInvG.step_field hstep hrem hk hs

/-- Repeated-field append transition for `ProtoDecodeLoopInvG`. -/
theorem ProtoDecodeLoopInvG.step_repeated_append {Prop_ S α : Type} [L : IpmLogic Prop_]
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    {stateOwn : S → Prop_}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem rest₁ taken rest₂ : List (BitVec 8)}
    {initState curState : S} {tag : UInt32} {wt : WireType}
    (getList : S → List α) (setList : S → List α → S) (elem : α)
    (hrem : rem = taken ++ rest₂)
    (hk : decodeKey rem = some (tag, wt, rest₁))
    (hs : stepField curState tag wt rest₁ =
      some (setList curState (getList curState ++ [elem]), rest₂)) :
    L.Entails
      (L.sepConj
        (ProtoDecodeLoopInvG stepField stateOwn basePtr curPtr endPtr dq
          rawWireBytes consumed rem initState curState)
        (L.sepImp (stateOwn curState) (stateOwn (setList curState (getList curState ++ [elem])))))
      (ProtoDecodeLoopInvG stepField stateOwn basePtr (curPtr + BitVec.ofNat 64 taken.length)
        endPtr dq rawWireBytes (consumed ++ taken) rest₂
        initState (setList curState (getList curState ++ [elem]))) :=
  ProtoDecodeLoopInvG.step_field hstep hrem hk hs

/-- Unknown-field skip transition for `ProtoDecodeLoopInvG`. -/
theorem ProtoDecodeLoopInvG.step_skip_unknown {Prop_ S : Type} [L : IpmLogic Prop_]
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    {stateOwn : S → Prop_}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem rest₁ taken rest₂ : List (BitVec 8)}
    {initState curState : S} {tag : UInt32} {wt : WireType}
    (hrem : rem = taken ++ rest₂)
    (hk : decodeKey rem = some (tag, wt, rest₁))
    (hs : stepField curState tag wt rest₁ = some (curState, rest₂)) :
    L.Entails
      (ProtoDecodeLoopInvG stepField stateOwn basePtr curPtr endPtr dq
        rawWireBytes consumed rem initState curState)
      (ProtoDecodeLoopInvG stepField stateOwn basePtr (curPtr + BitVec.ofNat 64 taken.length)
        endPtr dq rawWireBytes (consumed ++ taken) rest₂ initState curState) := by
  refine L.entails_trans (IpmLogic.entails_of_eq (IpmLogic.sepConj_emp _).symm) ?_
  have hrefl : L.Entails L.emp (L.sepImp (stateOwn curState) (stateOwn curState)) := by
    apply L.sepImp_intro; rw [L.emp_sepConj]; exact L.entails_refl _
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ hrefl)
    (ProtoDecodeLoopInvG.step_field hstep hrem hk hs)

/-- Complete `ProtoDecodeLoopInvG` when `curPtr = endPtr`. -/
theorem ProtoDecodeLoopInvG.finish_ok {Prop_ S : Type} [L : IpmLogic Prop_]
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {stateOwn : S → Prop_}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem : List (BitVec 8)}
    {initState curState : S} (heof : curPtr = endPtr) :
    L.Entails
      (ProtoDecodeLoopInvG stepField stateOwn basePtr curPtr endPtr dq
        rawWireBytes consumed rem initState curState)
      (L.sepConj
        (L.pure (rem = [] ∧
          rawWireBytes = consumed ∧
          protoDecodeMessage stepField initState rawWireBytes = some curState ∧
          basePtr.toNat + rawWireBytes.length = endPtr.toNat ∧
          endPtr.toNat ≤ L.vaLimit))
        (L.sepConj (stateOwn curState) (L.ptsTo basePtr dq rawWireBytes))) := by
  subst heof
  unfold ProtoDecodeLoopInvG SliceWindowOwnG
  apply L.pure_sepConj_elim_left; rintro ⟨hraw, hloop⟩
  rw [IpmLogic.sepConj_left_comm (stateOwn curState)]
  apply L.pure_sepConj_elim_left; rintro ⟨hbase, hcur, hva⟩
  have hnil : rem = [] := (cursor_ptr_eq_end_iff hcur).mp rfl
  subst hnil
  rw [List.append_nil] at hraw ⊢
  subst hraw
  simp only [protoDecodeMessage_nil] at hloop
  exact L.pure_sepConj_intro_left ⟨rfl, rfl, hloop, hbase, hva⟩ (L.entails_refl _)

/-- Exit `ProtoDecodeLoopInvG` on a malformed field key (`rem ≠ []`, `decodeKey rem = none`). -/
theorem ProtoDecodeLoopInvG.finish_err_key {Prop_ S : Type} [L : IpmLogic Prop_]
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {stateOwn : S → Prop_}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem : List (BitVec 8)}
    {initState curState : S} (hne : curPtr ≠ endPtr) (hk : decodeKey rem = none) :
    L.Entails
      (ProtoDecodeLoopInvG stepField stateOwn basePtr curPtr endPtr dq
        rawWireBytes consumed rem initState curState)
      (L.sepConj
        (L.pure (protoDecodeMessage stepField initState rawWireBytes = none ∧
          basePtr.toNat + rawWireBytes.length = endPtr.toNat ∧
          endPtr.toNat ≤ L.vaLimit))
        (L.sepConj (stateOwn curState) (L.ptsTo basePtr dq rawWireBytes))) := by
  unfold ProtoDecodeLoopInvG SliceWindowOwnG
  apply L.pure_sepConj_elim_left; rintro ⟨hraw, hloop⟩
  rw [IpmLogic.sepConj_left_comm (stateOwn curState)]
  apply L.pure_sepConj_elim_left; rintro ⟨hbase, hcur, hva⟩
  have hrem_ne : rem ≠ [] := fun hnil => hne ((cursor_ptr_eq_end_iff hcur).mpr hnil)
  have herr : protoDecodeMessage stepField curState rem = none :=
    protoDecodeMessage_step_key_none stepField curState hrem_ne hk
  rw [← hraw]
  exact L.pure_sepConj_intro_left
    ⟨hloop.trans herr, by simp [hraw, List.length_append]; omega, hva⟩ (L.entails_refl _)

end AtomSep.Codec.Prost
