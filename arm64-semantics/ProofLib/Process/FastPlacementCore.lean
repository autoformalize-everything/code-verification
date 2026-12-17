/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.FastElfRelocCore
public meta import Lean

/-!
# Architecture-Neutral Placement Congruence & `fast_pl` Tactic (`ProofLib.Process.FastPlacementCore`)

- **Layer / Role**: Untrusted, ISA-agnostic static-linking proof infrastructure
  (`ProofLib.Process`, zero ISA-specific imports, 0 TCB).
- **Purpose & Key Exports**:
  1. Self-contained `O(L)` kernel string-byte and comparison lemmas (`FastStrCore`) avoiding
     `O(L²)` `String.ofList → ByteArray.push` kernel reduction on long symbol names.
  2. Architecture-neutral scalar, GOT, `.bss`, and `RelocArch`-generic data-atom congruence
     theorems (`fastPhdrMapsWithLoadsFor_of_addr`, `fastPhdrMapsFileSliceFor_of_addr`,
     `bytesLE8_eq_of_{targetBase,symAddr,atomAddr}`, `atomAddr_eq_of_val`, `targetBase_{sym,atom}_eq`,
     `isUndefWeakTarget_sym_eq`, `gotSlot_eq_of_val`, `veneerAt_eq_of_val`, `relaxTargetEq_of_eq`,
     `fastCheckBssAtomWithLoadsFor_of_addr`, `fastCheckPhdrBssDataAtomFor_of_addr`,
     `DataRelocsSimFor`, `dataAtomRealizesSliceFor_congr`, `fastDataAtomRealizesSliceFor_of_sim`,
     `fastCheckRODataAtomWithLoadsFor_of_sim`, `fastCheckPhdrSliceRODataAtomFor_of_sim`,
     `noDeadSymTarget_sym_of_bytesCore`, `noDeadSymRelocsFor_nil`, `noDeadSymRelocsFor_cons`).
  3. MetaM `O(L)` string proof builders (`mkFastStrBytesEq`, `mkFastStrOfListEq`,
     `evalClosedStringLit?`, `mkFastPlFieldRewrite?`, `mkFastPlFieldEq?`, `rewriteGoalPlFields`,
     `rewriteGoalStrBytes`, `rewriteGoalStrOps`, `unfoldPlFieldsInGoal`) and the `fast_pl` tactic.
-/

set_option autoImplicit false

namespace AtomSep.ObjLink

public section

/-! ## 1. Self-Contained `O(L)` Kernel String-Byte & Comparison Core (`FastStrCore`) -/

namespace FastStrCore

/-- Convert a list of ASCII byte values (`< 128`) into a `List Char`. -/
@[expose] def asciiNatsToChars : List Nat → List Char
  | [] => []
  | n :: ns => Char.ofNat n :: asciiNatsToChars ns

/-- Convert a list of byte values into a `List UInt8`. -/
@[expose] def asciiNatsToUInt8 : List Nat → List UInt8
  | [] => []
  | n :: ns => UInt8.ofNat n :: asciiNatsToUInt8 ns

/-- Computable check that every byte in `ns` is 7-bit ASCII (`< 128`). -/
@[expose] def allAsciiNats : List Nat → Bool
  | [] => true
  | n :: ns => Nat.blt n 128 && allAsciiNats ns

/-- Kernel-fast `List UInt8` boolean equality using `Nat.beq` directly on byte values. -/
@[expose] def u8ListBeq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    bif Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val then u8ListBeq as bs else false
  | _, _ => false

theorem u8ListBeq_eq_beq : ∀ (xs ys : List UInt8), u8ListBeq xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    have hab : Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val = (a == b) := by
      cases hab' : (a == b)
      · have hne : a ≠ b := by
          intro heq; subst heq; simp at hab'
        have hval : a.toBitVec.toFin.val ≠ b.toBitVec.toFin.val := by
          intro h
          apply hne
          cases a with | ofBitVec ab =>
          cases b with | ofBitVec bb =>
          cases ab with | ofFin af =>
          cases bb with | ofFin bf =>
          cases af; cases bf
          simp at h; subst h; rfl
        exact beq_false_of_ne hval
      · have heq : a = b := beq_iff_eq.mp hab'
        subst heq
        exact Nat.beq_refl _
    change (bif Nat.beq a.toBitVec.toFin.val b.toBitVec.toFin.val then u8ListBeq as bs else false) =
      ((a == b) && (as == bs))
    rw [hab]
    cases (a == b)
    · rfl
    · simp only [Bool.cond_true, Bool.true_and, u8ListBeq_eq_beq as bs]

theorem ofList_toByteArray_toList (cs : List Char) :
    (String.ofList cs).toByteArray.data.toList = cs.flatMap String.utf8EncodeChar := by
  change (cs.flatMap String.utf8EncodeChar).toByteArray.data.toList = _
  simp

private theorem utf8EncodeChar_ascii (n : Nat) (hn : n < 128) :
    String.utf8EncodeChar (Char.ofNat n) = [UInt8.ofNat n] := by
  have hv : n.isValidChar := Or.inl (by omega)
  have hval : (Char.ofNat n).toNat = n := by
    simp [Char.ofNat, Char.ofNatAux, hv]
  unfold String.utf8EncodeChar
  simp [hval, show ¬(127 < n) by omega]

theorem ofList_asciiNats_toByteArray_toList (ns : List Nat) (h : allAsciiNats ns = true) :
    (String.ofList (asciiNatsToChars ns)).toByteArray.data.toList = asciiNatsToUInt8 ns := by
  rw [ofList_toByteArray_toList]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [allAsciiNats, Bool.and_eq_true] at h
    have hn : n < 128 := by simpa [Nat.blt_eq] using h.1
    simp only [asciiNatsToChars, List.flatMap_cons, utf8EncodeChar_ascii n hn,
      List.singleton_append, asciiNatsToUInt8, ih h.2]

theorem str_toByteArray_toList_of_asciiNats (s : String) (ns : List Nat)
    (hAscii : allAsciiNats ns = true)
    (hEq : s = String.ofList (asciiNatsToChars ns)) :
    s.toByteArray.data.toList = asciiNatsToUInt8 ns := by
  rw [hEq]
  exact ofList_asciiNats_toByteArray_toList ns hAscii

theorem str_toByteArray_toList_of_chars (s : String) (cs : List Char)
    (hEq : s = String.ofList cs) :
    s.toByteArray.data.toList = cs.flatMap String.utf8EncodeChar := by
  rw [hEq]
  exact ofList_toByteArray_toList cs

theorem str_beq_of_bytes {s₁ s₂ : String} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂) :
    (s₁ == s₂) = u8ListBeq bs₁ bs₂ := by
  rw [u8ListBeq_eq_beq]
  cases h : (bs₁ == bs₂)
  · have hne : s₁ ≠ s₂ := by
      intro heq
      subst heq
      rw [h₁] at h₂
      subst h₂
      simp at h
    exact beq_false_of_ne hne
  · have hbeq : bs₁ = bs₂ := beq_iff_eq.mp h
    have hba : s₁.toByteArray = s₂.toByteArray := by
      cases hb1 : s₁.toByteArray with | mk d1 =>
      cases hb2 : s₂.toByteArray with | mk d2 =>
      cases d1 with | mk l1 =>
      cases d2 with | mk l2 =>
      simp [hb1] at h₁
      simp [hb2] at h₂
      subst h₁; subst h₂; subst hbeq; rfl
    have heq : s₁ = s₂ := by
      cases s₁; cases s₂
      simp only at hba
      subst hba; rfl
    subst heq
    exact beq_self_eq_true s₁

theorem str_ne_of_bytes {s₁ s₂ : String} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂)
    (hne : u8ListBeq bs₁ bs₂ = false) :
    s₁ ≠ s₂ := by
  intro heq
  have hbeq : (s₁ == s₂) = true := beq_iff_eq.mpr heq
  rw [str_beq_of_bytes h₁ h₂, hne] at hbeq
  cases hbeq

theorem str_lt_iff_ofList {s₁ s₂ : String} {cs₁ cs₂ : List Char}
    (h₁ : s₁ = String.ofList cs₁)
    (h₂ : s₂ = String.ofList cs₂) :
    (s₁ < s₂) ↔ (cs₁ < cs₂) := by
  rw [h₁, h₂]
  rw [← String.toList_lt_toList_iff]
  rw [String.toList_ofList, String.toList_ofList]

theorem str_lt_of_ofList {s₁ s₂ : String} {cs₁ cs₂ : List Char}
    (h₁ : s₁ = String.ofList cs₁)
    (h₂ : s₂ = String.ofList cs₂)
    (hlt : decide (cs₁ < cs₂) = true) :
    s₁ < s₂ :=
  (str_lt_iff_ofList h₁ h₂).mpr (of_decide_eq_true hlt)

theorem str_le_of_ofList {s₁ s₂ : String} {cs₁ cs₂ : List Char}
    (h₁ : s₁ = String.ofList cs₁)
    (h₂ : s₂ = String.ofList cs₂)
    (hle : decide (cs₂ < cs₁) = false) :
    s₁ ≤ s₂ := by
  change ¬(s₂ < s₁)
  rw [str_lt_iff_ofList h₂ h₁]
  exact of_decide_eq_false hle

theorem atomId_beq_of_bytes {u₁ u₂ : String} {i₁ i₂ : Nat} {bs₁ bs₂ : List UInt8}
    (h₁ : u₁.toByteArray.data.toList = bs₁)
    (h₂ : u₂.toByteArray.data.toList = bs₂) :
    ((AtomId.mk u₁ i₁) == (AtomId.mk u₂ i₂)) = (u8ListBeq bs₁ bs₂ && Nat.beq i₁ i₂) := by
  change ((u₁ == u₂) && (i₁ == i₂)) = _
  rw [str_beq_of_bytes h₁ h₂]
  rfl

theorem targetRef_beq_sym_of_bytes {s₁ s₂ : String} {w₁ w₂ : Bool} {bs₁ bs₂ : List UInt8}
    (h₁ : s₁.toByteArray.data.toList = bs₁)
    (h₂ : s₂.toByteArray.data.toList = bs₂) :
    ((TargetRef.sym s₁ w₁) == (TargetRef.sym s₂ w₂)) = (u8ListBeq bs₁ bs₂ && (w₁ == w₂)) := by
  change ((s₁ == s₂) && (w₁ == w₂)) = _
  rw [str_beq_of_bytes h₁ h₂]

@[expose] def u8BytesListContains (bs : List UInt8) : List (List UInt8) → Bool
  | [] => false
  | x :: xs => u8ListBeq bs x || u8BytesListContains bs xs

@[expose] def StrBytesListEq : List String → List (List UInt8) → Prop
  | [], [] => True
  | s :: ss, bs :: bss => s.toByteArray.data.toList = bs ∧ StrBytesListEq ss bss
  | _, _ => False

theorem list_contains_str_of_bytes {s : String} {bs : List UInt8}
    (hs : s.toByteArray.data.toList = bs) :
    ∀ {ss : List String} {bss : List (List UInt8)},
      StrBytesListEq ss bss →
      ss.contains s = u8BytesListContains bs bss
  | [], [], _ => rfl
  | x :: xs, b :: bss, ⟨hx, hxs⟩ => by
    simp only [List.contains_cons, u8BytesListContains, str_beq_of_bytes hs hx,
      list_contains_str_of_bytes hs hxs]

end FastStrCore

/-! ## 2. Scalar, GOT, & `.bss` Address Congruence Wrappers -/

open FastElfCore (ParsedPtLoad fastPhdrMapsWithLoads)

theorem fastPhdrMapsWithLoadsFor_of_addr {eMachine : Nat} {hdrBytes : List (BitVec 8)}
    {ePhnum : Nat} {loads : List ParsedPtLoad}
    (hv : ParsedPhdrValidFor eMachine hdrBytes ePhnum loads)
    {fileOff : Nat} {vaddr v : BitVec 64} {len wantFlags forbidFlags : Nat}
    (haddr : vaddr = v)
    (h : fastPhdrMapsWithLoads loads fileOff v len wantFlags forbidFlags = true) :
    phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true := by
  rw [haddr]
  exact fastPhdrMapsWithLoadsFor_sound hv h

theorem fastPhdrMapsFileSliceFor_of_addr {eMachine : Nat} {hdrBytes : List (BitVec 8)}
    {ePhnum fileOff : Nat} {vaddr v : BitVec 64} {len wantFlags forbidFlags : Nat}
    (haddr : vaddr = v)
    (h : fastPhdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff v len wantFlags forbidFlags = true) :
    phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true := by
  rw [haddr]
  exact fastPhdrMapsFileSliceFor_sound h

theorem bytesLE8_eq_of_targetBase {slice : List (BitVec 8)} {pl : LinkPlacement}
    {tgt : TargetRef} {v : BitVec 64}
    (htgt : pl.targetBase tgt = v)
    (hslice : slice = AsmCore.Obj.bytesLE 8 v) :
    slice = AsmCore.Obj.bytesLE 8 (pl.targetBase tgt) := by
  rw [htgt]
  exact hslice

theorem bytesLE8_eq_of_symAddr {slice : List (BitVec 8)} {pl : LinkPlacement}
    {name : String} {weak : Bool} {v : BitVec 64}
    (hsym : pl.symAddr name = v)
    (hslice : slice = AsmCore.Obj.bytesLE 8 v) :
    slice = AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym name weak)) := by
  rw [LinkPlacement.targetBase, hsym]
  exact hslice

theorem bytesLE8_eq_of_atomAddr {slice : List (BitVec 8)} {pl : LinkPlacement}
    {id : AtomId} {secOff : Nat} {v : BitVec 64}
    (hatom : pl.atomAddr id = v)
    (hslice : slice = AsmCore.Obj.bytesLE 8 (v + BitVec.ofNat 64 secOff)) :
    slice = AsmCore.Obj.bytesLE 8 (pl.targetBase (.atom id secOff)) := by
  rw [LinkPlacement.targetBase, hatom]
  exact hslice

/-! ### Zero-Unfolding Bridge Lemmas for Relocation Simulation -/

theorem atomAddr_eq_of_val {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId} {v : BitVec 64}
    (h₁ : pl₁.atomAddr id₁ = v) (h₂ : pl₂.atomAddr id₂ = v) :
    pl₁.atomAddr id₁ = pl₂.atomAddr id₂ :=
  h₁.trans h₂.symm

theorem targetBase_sym_eq {pl₁ pl₂ : LinkPlacement} {name : String} {weak : Bool}
    {t₂ : TargetRef} {v : BitVec 64}
    (h₁ : pl₁.symAddr name = v) (h₂ : pl₂.targetBase t₂ = v) :
    pl₁.targetBase (.sym name weak) = pl₂.targetBase t₂ :=
  h₁.trans h₂.symm

theorem targetBase_atom_eq {pl₁ pl₂ : LinkPlacement} {id₁ : AtomId} {secOff : Nat}
    {t₂ : TargetRef} {v : BitVec 64}
    (h₁ : pl₁.atomAddr id₁ = v)
    (h₂ : pl₂.targetBase t₂ = v + BitVec.ofNat 64 secOff) :
    pl₁.targetBase (.atom id₁ secOff) = pl₂.targetBase t₂ := by
  rw [LinkPlacement.targetBase, h₁, h₂]

theorem isUndefWeakTarget_sym_eq {pl₁ pl₂ : LinkPlacement} {name : String}
    {t₂ : TargetRef} {b : Bool}
    (h₁ : pl₁.undefWeak name = b) (h₂ : pl₂.isUndefWeakTarget t₂ = b) :
    pl₁.isUndefWeakTarget (.sym name true) = pl₂.isUndefWeakTarget t₂ :=
  h₁.trans h₂.symm

theorem gotSlot_eq_of_val {pl₁ pl₂ : LinkPlacement} {t₁ t₂ : TargetRef} {v : BitVec 64}
    (h₁ : pl₁.gotSlot t₁ = v) (h₂ : pl₂.gotSlot t₂ = v) :
    pl₁.gotSlot t₁ = pl₂.gotSlot t₂ :=
  h₁.trans h₂.symm

theorem veneerAt_eq_of_val {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId} {off₁ off₂ : Nat}
    {v : Option (BitVec 64)}
    (h₁ : pl₁.veneerAt id₁ off₁ = v) (h₂ : pl₂.veneerAt id₂ off₂ = v) :
    pl₁.veneerAt id₁ off₁ = pl₂.veneerAt id₂ off₂ :=
  h₁.trans h₂.symm

theorem relaxTargetEq_of_eq {t₁ t₁' t₂ t₂' : TargetRef} {b : Bool}
    (h₁ : (t₁ == t₁') = b) (h₂ : (t₂ == t₂') = b) :
    (t₁ == t₁') = (t₂ == t₂') :=
  h₁.trans h₂.symm

theorem fastCheckBssAtomWithLoadsFor_of_addr {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValidFor arch.eMachine hdrBytes ePhnum loads)
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64}
    (hbase : pl.atomAddr (arch.dataId atom) = base)
    (h : fastCheckBssAtomWithLoadsFor arch loads
          (arch.withDataIdRelocs atom ⟨"", 0⟩ (arch.dataRelocs atom))
          { atomAddr := fun _ => base } = true) :
    checkPhdrBssDataAtomFor arch hdrBytes atom pl = true := by
  have h2 := fastCheckBssAtomWithLoadsFor_sound (arch := arch) hv h
  unfold checkPhdrBssDataAtomFor at h2 ⊢
  dsimp only at h2 ⊢
  rw [arch.dataKind_withDataIdRelocs, arch.dataAlign_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs] at h2
  rw [hbase]
  exact h2

theorem fastCheckPhdrBssDataAtomFor_of_addr {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64}
    (hbase : pl.atomAddr (arch.dataId atom) = base)
    (h : fastCheckPhdrBssDataAtomFor arch hdrBytes
          (arch.withDataIdRelocs atom ⟨"", 0⟩ (arch.dataRelocs atom))
          { atomAddr := fun _ => base } = true) :
    checkPhdrBssDataAtomFor arch hdrBytes atom pl = true := by
  have h2 := fastCheckPhdrBssDataAtomFor_sound h
  unfold checkPhdrBssDataAtomFor at h2 ⊢
  dsimp only at h2 ⊢
  rw [arch.dataKind_withDataIdRelocs, arch.dataAlign_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs] at h2
  rw [hbase]
  exact h2

/-! ## 3. Architecture-Neutral Data-Atom Relocation Simulation & Congruence -/

/-- Pointwise relocation-equivalence between `rs₁` under `pl₁` and `rs₂` under `pl₂` for data
    atoms (offsets, kinds, addends, and resolved target base addresses agree). -/
@[expose] def DataRelocsSimFor {RK : Type} (arch : RelocArch RK) (pl₁ pl₂ : LinkPlacement) :
    List arch.RelocSite → List arch.RelocSite → Prop
  | [], [] => True
  | r₁ :: rs₁, r₂ :: rs₂ =>
    arch.relOffset r₁ = arch.relOffset r₂ ∧
    arch.relKind r₁ = arch.relKind r₂ ∧
    arch.relAddend r₁ = arch.relAddend r₂ ∧
    pl₁.targetBase (arch.relTarget r₁) = pl₂.targetBase (arch.relTarget r₂) ∧
    DataRelocsSimFor arch pl₁ pl₂ rs₁ rs₂
  | _, _ => False

private theorem relocSiteAtFor_dataRelocsSimFor {RK : Type} {arch : RelocArch RK}
    {pl₁ pl₂ : LinkPlacement} (off : Nat) :
    ∀ {rs₁ rs₂ : List arch.RelocSite}, DataRelocsSimFor arch pl₁ pl₂ rs₁ rs₂ →
      match relocSiteAtFor arch rs₁ off, relocSiteAtFor arch rs₂ off with
      | none, none => True
      | some r₁, some r₂ =>
        arch.relOffset r₁ = arch.relOffset r₂ ∧
        arch.relKind r₁ = arch.relKind r₂ ∧
        arch.relAddend r₁ = arch.relAddend r₂ ∧
        pl₁.targetBase (arch.relTarget r₁) = pl₂.targetBase (arch.relTarget r₂)
      | _, _ => False
  | [], [], _ => trivial
  | r₁ :: rs₁, r₂ :: rs₂, ⟨hoff, hkind, hadd, htgt, hrest⟩ => by
    unfold relocSiteAtFor
    simp only [List.find?_cons, hoff]
    cases (arch.relOffset r₂ == off)
    · exact relocSiteAtFor_dataRelocsSimFor off hrest
    · exact ⟨hoff, hkind, hadd, htgt⟩

private theorem dataAtomRealizesBytesFor_congr {RK : Type} (arch : RelocArch RK)
    {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {base : BitVec 64}
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂) :
    ∀ (fuel off : Nat) (ar sr : List (BitVec 8)),
      dataAtomRealizesBytesFor arch atom pl₁ base fuel off ar sr =
        dataAtomRealizesBytesFor arch (arch.withDataIdRelocs atom id₂ rs₂) pl₂ base fuel off ar sr
  | 0, _, _, _ => by
    unfold dataAtomRealizesBytesFor
    rw [arch.dataSize_withDataIdRelocs]
  | fuel + 1, off, ar, sr => by
    unfold dataAtomRealizesBytesFor
    dsimp only
    rw [arch.dataSize_withDataIdRelocs, arch.dataRelocs_withDataIdRelocs]
    split
    · rfl
    · have hsite := relocSiteAtFor_dataRelocsSimFor off hrel
      cases h1 : relocSiteAtFor arch (arch.dataRelocs atom) off with
      | none =>
        cases h2 : relocSiteAtFor arch rs₂ off with
        | none =>
          simp only [dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel fuel (off + 1) ar.tail sr.tail]
        | some _ =>
          rw [h1, h2] at hsite; exact False.elim hsite
      | some r₁ =>
        cases h2 : relocSiteAtFor arch rs₂ off with
        | none =>
          rw [h1, h2] at hsite; exact False.elim hsite
        | some r₂ =>
          rw [h1, h2] at hsite
          rcases hsite with ⟨_, hkind, hadd, htgt⟩
          have hres : pl₁.resolveTarget (arch.relTarget r₁) (arch.relAddend r₁) =
              pl₂.resolveTarget (arch.relTarget r₂) (arch.relAddend r₂) := by
            unfold LinkPlacement.resolveTarget
            rw [htgt, hadd]
          dsimp only
          rw [hres, hkind]
          cases arch.dataRelocClass (arch.relKind r₂) with
          | abs64 =>
            simp only [dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel fuel (off + 8) (ar.drop 8) (sr.drop 8)]
          | abs32 =>
            simp only [dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel fuel (off + 4) (ar.drop 4) (sr.drop 4)]
          | prel32 =>
            simp only [dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel fuel (off + 4) (ar.drop 4) (sr.drop 4)]
          | none => rfl

theorem dataAtomRealizesSliceFor_congr {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr (arch.dataId atom) = pl₂.atomAddr id₂)
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂) :
    dataAtomRealizesSliceFor arch atom pl₁ slice =
      dataAtomRealizesSliceFor arch (arch.withDataIdRelocs atom id₂ rs₂) pl₂ slice := by
  unfold dataAtomRealizesSliceFor
  dsimp only
  rw [arch.dataId_withDataIdRelocs, arch.dataAlign_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs, arch.dataBytes_withDataIdRelocs,
    hbase, dataAtomRealizesBytesFor_congr arch (id₂ := id₂) hrel]

theorem fastDataAtomRealizesSliceFor_of_sim {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr (arch.dataId atom) = pl₂.atomAddr id₂)
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂)
    (h : fastDataAtomRealizesSliceFor arch (arch.withDataIdRelocs atom id₂ rs₂) pl₂ slice = true) :
    dataAtomRealizesSliceFor arch atom pl₁ slice = true := by
  rw [dataAtomRealizesSliceFor_congr hbase hrel]
  exact fastDataAtomRealizesSliceFor_sound h

theorem fastCheckRODataAtomWithLoadsFor_of_sim {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValidFor arch.eMachine hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr (arch.dataId atom) = pl₂.atomAddr id₂)
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂)
    (h : fastCheckRODataAtomWithLoadsFor arch loads fileOff
          (arch.withDataIdRelocs atom id₂ rs₂) pl₂ slice = true) :
    checkPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl₁ slice = true := by
  have h2 := fastCheckRODataAtomWithLoadsFor_sound hv h
  unfold checkPhdrSliceRODataAtomFor at h2 ⊢
  dsimp only at h2 ⊢
  rw [arch.dataKind_withDataIdRelocs, arch.dataId_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs] at h2
  rw [hbase, dataAtomRealizesSliceFor_congr hbase hrel]
  exact h2

theorem fastCheckPhdrSliceRODataAtomFor_of_sim {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : arch.ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List arch.RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr (arch.dataId atom) = pl₂.atomAddr id₂)
    (hrel : DataRelocsSimFor arch pl₁ pl₂ (arch.dataRelocs atom) rs₂)
    (h : fastCheckPhdrSliceRODataAtomFor arch hdrBytes fileOff
          (arch.withDataIdRelocs atom id₂ rs₂) pl₂ slice = true) :
    checkPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl₁ slice = true := by
  have h2 := fastCheckPhdrSliceRODataAtomFor_sound h
  unfold checkPhdrSliceRODataAtomFor at h2 ⊢
  dsimp only at h2 ⊢
  rw [arch.dataKind_withDataIdRelocs, arch.dataId_withDataIdRelocs,
    arch.dataSize_withDataIdRelocs] at h2
  rw [hbase, dataAtomRealizesSliceFor_congr hbase hrel]
  exact h2

/-! ## 4. `noDeadSymTarget` / `noDeadSymRelocsFor` Linear-Time Lemmas -/

theorem noDeadSymTarget_sym_of_bytesCore {dead : List String} {deadBytes : List (List UInt8)}
    {s : String} {bs : List UInt8} {weak : Bool}
    (hdead : FastStrCore.StrBytesListEq dead deadBytes)
    (hs : s.toByteArray.data.toList = bs)
    (hnot : FastStrCore.u8BytesListContains bs deadBytes = false) :
    noDeadSymTarget dead (.sym s weak) = true := by
  unfold noDeadSymTarget
  dsimp only
  rw [FastStrCore.list_contains_str_of_bytes hs hdead, hnot]
  rfl

theorem noDeadSymRelocsFor_nil {RK : Type} (arch : RelocArch RK) (dead : List String) :
    noDeadSymRelocsFor arch dead [] = true := rfl

theorem noDeadSymRelocsFor_cons {RK : Type} {arch : RelocArch RK} {dead : List String}
    {r : arch.RelocSite} {rs : List arch.RelocSite}
    (hr : noDeadSymTarget dead (arch.relTarget r) = true)
    (hrs : noDeadSymRelocsFor arch dead rs = true) :
    noDeadSymRelocsFor arch dead (r :: rs) = true := by
  unfold noDeadSymRelocsFor at hrs ⊢
  simp only [List.all_cons, hr, hrs, Bool.and_self]

/-! ## 5. MetaM `O(L)` String Proof Builders & `fast_pl` Tactic -/

section MetaHelpers
open Lean Meta Elab Tactic

/-- Construct a `List Nat` expression for the UTF-8 bytes of `s`. -/
meta def mkNatListExpr (ns : List Nat) : Expr :=
  ns.foldr
    (fun n acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkRawNatLit n) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))

/-- Construct a `List Char` expression for `s.toList`. -/
meta def mkCharListExpr (cs : List Char) : Expr :=
  cs.foldr
    (fun c acc =>
      let cExpr := mkApp (mkConst ``Char.ofNat) (mkRawNatLit c.val.toNat)
      mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Char) cExpr acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Char))

/-- Build `(bsExpr, proof)` where `proof : sExpr.toByteArray.data.toList = bsExpr` checks in `O(L)`
    kernel time via `FastStrCore.str_toByteArray_toList_of_asciiNats` (ASCII fast path) or
    `FastStrCore.str_toByteArray_toList_of_chars` (general UTF-8). -/
meta def mkFastStrBytesEq (sExpr : Expr) (s : String) : Expr × Expr :=
  let bytes := s.toUTF8.data.toList
  let isAscii := bytes.all (fun b => b.toNat < 128)
  if isAscii then
    let nsExpr := mkNatListExpr (bytes.map (·.toNat))
    let bsExpr := mkApp (mkConst ``FastStrCore.asciiNatsToUInt8) nsExpr
    let boolTrue := mkConst ``Bool.true
    let reflTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) boolTrue
    let reflStr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``String) sExpr
    let prf := mkApp4 (mkConst ``FastStrCore.str_toByteArray_toList_of_asciiNats)
      sExpr nsExpr reflTrue reflStr
    (bsExpr, prf)
  else
    let csExpr := mkCharListExpr s.toList
    let bsExpr := mkApp4 (mkConst ``List.flatMap [Level.zero, Level.zero])
      (mkConst ``Char) (mkConst ``UInt8) (mkConst ``String.utf8EncodeChar) csExpr
    let reflStr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``String) sExpr
    let prf := mkApp3 (mkConst ``FastStrCore.str_toByteArray_toList_of_chars) sExpr csExpr reflStr
    (bsExpr, prf)

/-- Build `(csExpr, proof)` where `proof : sExpr = String.ofList csExpr` checks in `O(L)` kernel
    time via `Eq.refl`. -/
meta def mkFastStrOfListEq (sExpr : Expr) (s : String) : Expr × Expr :=
  let csExpr := mkCharListExpr s.toList
  let reflStr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``String) sExpr
  (csExpr, reflStr)

/-- Extract a concrete `String` value from a literal or closed definition without reducing
    `String.toByteArray`. -/
meta def evalClosedStringLit? (e : Expr) : MetaM (Option String) := do
  match e.cleanupAnnotations with
  | .lit (.strVal s) => return some s
  | _ =>
    let e' ← whnf e
    match e'.cleanupAnnotations with
    | .lit (.strVal s) => return some s
    | _ => return none

/-- Extract the `Array` argument of `Array.toList` or `Expr.proj ``Array 0`. -/
meta def extractArrayToListArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Array.toList 2 then some e.appArg!
  else match e with
    | .proj ``Array 0 arr => some arr
    | _ => none

/-- Extract the `ByteArray` argument of `ByteArray.data` or `Expr.proj ``ByteArray 0`. -/
meta def extractByteArrayDataArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``ByteArray.data 1 then some e.appArg!
  else match e with
    | .proj ``ByteArray 0 ba => some ba
    | _ => none

/-- Extract the `String` argument of `String.toByteArray` or `Expr.proj ``String 0`. -/
meta def extractStringToByteArrayArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``String.toByteArray 1 then some e.appArg!
  else match e with
    | .proj ``String 0 s => some s
    | _ => none

/-- Extract the `String` expression `s` from `s.toByteArray.data.toList` (handling both
    constant applications and `Expr.proj` structure projections). -/
meta def matchStrBytesToList? (e : Expr) : MetaM (Option (Expr × String)) := do
  if let some arr := extractArrayToListArg? e then
    if let some ba := extractByteArrayDataArg? arr then
      if let some sExpr := extractStringToByteArrayArg? ba then
        if let some s ← evalClosedStringLit? sExpr then
          return some (sExpr, s)
  return none

/-- Extract the `LinkPlacement` receiver from `pl.<field> ...` (handling both `Expr.proj`
    and `LinkPlacement.<field>` constant applications). -/
meta def extractLinkPlacementReceiver? (e : Expr) : Option Expr :=
  let fn := e.getAppFn
  match fn with
  | .proj ``LinkPlacement _ pl => some pl
  | _ =>
    if fn.isConstOf ``LinkPlacement.symAddr ||
       fn.isConstOf ``LinkPlacement.atomAddr ||
       fn.isConstOf ``LinkPlacement.undefWeak ||
       fn.isConstOf ``LinkPlacement.gotSlot ||
       fn.isConstOf ``LinkPlacement.veneerAt then
      e.getAppArgs[0]?
    else none

/-- Unfold `constName` inside `e` via `Meta.unfold` (works on `private` and scoped constants). -/
meta def unfoldConstInExpr (e : Expr) (constName : Name) : MetaM Expr := do
  let r ← Meta.unfold e constName
  return r.expr

/-- Strip leading `AtomId.unit` / `CodeAtomFor.id` / `ObjDataAtomFor.id` (and alias) projections
    to locate an underlying atom or `AtomId` constant. -/
private meta def peelAtomUnitProj (sRaw : Expr) : Expr := Id.run do
  let mut s := sRaw
  while s.isApp || s.isProj do
    if s.isAppOfArity ``AtomId.unit 1 ||
       s.isAppOfArity ``CodeAtomFor.id 2 ||
       s.isAppOfArity ``ObjDataAtomFor.id 2 ||
       s.isAppOfArity `AtomSep.ObjLink.CodeAtom.id 1 ||
       s.isAppOfArity `AtomSep.ObjLink.ObjDataAtom.id 1 then
      s := s.appArg!
    else match s with
      | .proj ``AtomId 0 inner => s := inner
      | .proj ``CodeAtomFor 0 inner => s := inner
      | .proj ``ObjDataAtomFor 0 inner => s := inner
      | .proj `AtomSep.ObjLink.CodeAtom 0 inner => s := inner
      | .proj `AtomSep.ObjLink.ObjDataAtom 0 inner => s := inner
      | _ => break
  return s

/-- Build an `O(L)` equality proof `e = fnBytes (FastStrCore.asciiNatsToUInt8 ...)` for a concrete
    `LinkPlacement` field application `e` (`pl.symAddr s`, `pl.atomAddr id`, `pl.undefWeak s`,
    `pl.gotSlot t`, `pl.veneerAt id off`) whose unfolded body has shape
    `fnBytes (s.toByteArray.data.toList)`. -/
meta def mkFastPlFieldRewrite? (e : Expr) : MetaM (Option Expr) := do
  let findBytesApp (cur : Expr) : MetaM (Option (Expr × Expr × String)) := do
    if let .app fn arg := cur then
      if let some (sExpr, s) ← matchStrBytesToList? arg then
        return some (fn, sExpr, s)
      let arg' ← withTransparency .reducible (whnf arg)
      if let some (sExpr, s) ← matchStrBytesToList? arg' then
        return some (fn, sExpr, s)
    return none
  let orig ← instantiateMVars e
  let some plE := extractLinkPlacementReceiver? orig | return none
  let .const plName _ := plE.getAppFn | return none
  let mut cur ← unfoldConstInExpr orig plName
  cur ← withTransparency .reducible (whnf cur)
  if cur.isApp && !((← findBytesApp cur).isSome) then
    if let some cName := cur.getAppFn.constName? then
      if cName.componentsRev.head?.any (fun s => s.toString.startsWith "match_") then
        cur ← unfoldConstInExpr cur cName
        cur ← withTransparency .reducible (whnf cur)
  if let .app fn arg := cur then
    if (← findBytesApp cur).isNone then
      if let some sRaw := extractStringToByteArrayArg? arg then
        let s := peelAtomUnitProj sRaw
        if let .const cName _ := s.getAppFn then
          if cName != ``String.ofList && cName != ``String.ofByteArray then
            let arg' ← unfoldConstInExpr arg cName
            cur := mkApp fn arg'
  let some (fnBytes, sExpr, s) ← findBytesApp cur | return none
  let (bsExpr, hBytes) := mkFastStrBytesEq sExpr s
  let prf ← mkCongrArg fnBytes hBytes
  let rhs := mkApp fnBytes bsExpr
  let eqTy ← mkEq orig rhs
  return some (mkApp2 (mkConst ``id [Level.zero]) eqTy prf)

/-- Rewrite concrete `LinkPlacement` field applications in the goal to their string-free
    `fnBytes (FastStrCore.asciiNatsToUInt8 ...)` form without unfolding `pl` inside surrounding
    wrappers. -/
meta def rewriteGoalPlFields (mvarId : MVarId) : MetaM MVarId := do
  let mut cur := mvarId
  for _ in [0:64] do
    let tgt ← instantiateMVars (← cur.getType)
    let found? ← cur.withContext do
      let ref : IO.Ref (Option Expr) ← IO.mkRef none
      let _ ← Meta.forEachExpr tgt fun e => do
        if (← ref.get).isSome then return
        if let some plE := extractLinkPlacementReceiver? e then
          if plE.getAppFn.isConst then
            if let some hEq ← mkFastPlFieldRewrite? e then
              ref.set (some hEq)
      ref.get
    match found? with
    | none => break
    | some hEq =>
      let r ← cur.rewrite tgt hEq
      cur ← cur.replaceTargetEq r.eNew r.eqProof
  return cur

/-- Build an `O(L)` proof of `lhs = rhs` when `lhs` unfolds to `f (s.toByteArray.data.toList)`
    for a concrete string literal `s`. -/
meta def mkFastPlFieldEq? (lhs rhs : Expr) : MetaM (Option Expr) := do
  let some hEq ← mkFastPlFieldRewrite? lhs | return none
  let some (_, _, midRhs) := (← inferType hEq).eq? | return none
  if ← isDefEq midRhs rhs then
    let expected ← mkEq lhs rhs
    return some (mkApp2 (mkConst ``id [Level.zero]) expected hEq)
  return none

/-- Rewrite every occurrence of `s.toByteArray.data.toList` for concrete string literals `s` inside
    the goal using `mkFastStrBytesEq` (`O(L)` kernel time, zero `ByteArray.push` reduction). -/
meta def rewriteGoalStrBytes (mvarId : MVarId) : MetaM MVarId := do
  let mut cur := mvarId
  let mut seen : Std.HashSet String := {}
  for _ in [0:128] do
    let tgt ← instantiateMVars (← cur.getType)
    let found? ← cur.withContext do
      let ref : IO.Ref (Option (Expr × String)) ← IO.mkRef none
      let _ ← Meta.forEachExpr tgt fun e => do
        if (← ref.get).isSome then return
        if let some (sExpr, s) ← matchStrBytesToList? e then
          if !seen.contains s then
            ref.set (some (sExpr, s))
      ref.get
    match found? with
    | none => break
    | some (sExpr, s) =>
      seen := seen.insert s
      let (_bsExpr, hBytes) := mkFastStrBytesEq sExpr s
      let r ← cur.rewrite tgt hBytes
      cur ← cur.replaceTargetEq r.eNew r.eqProof
  return cur

/-- Rewrite concrete `String` `==` / `≠` / `<` / `≤` / `List.contains` subexpressions in the goal
    to their `O(L)` `FastStrCore` equivalents. -/
meta def rewriteGoalStrOps (mvarId : MVarId) : MetaM MVarId := do
  let mut cur := mvarId
  let tgt ← instantiateMVars (← cur.getType)
  if tgt.isAppOfArity ``LT.lt 4 then
    let args := tgt.getAppArgs
    if args[0]!.isConstOf ``String then
      if let (some s1, some s2) := (← evalClosedStringLit? args[2]!, ← evalClosedStringLit? args[3]!) then
        let (cs1, h1) := mkFastStrOfListEq args[2]! s1
        let (cs2, h2) := mkFastStrOfListEq args[3]! s2
        let reflTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
        let prf := mkAppN (mkConst ``FastStrCore.str_lt_of_ofList)
          #[args[2]!, args[3]!, cs1, cs2, h1, h2, reflTrue]
        if ← isDefEq (← inferType prf) tgt then
          cur.assign prf
          return cur
  if tgt.isAppOfArity ``LE.le 4 then
    let args := tgt.getAppArgs
    if args[0]!.isConstOf ``String then
      if let (some s1, some s2) := (← evalClosedStringLit? args[2]!, ← evalClosedStringLit? args[3]!) then
        let (cs1, h1) := mkFastStrOfListEq args[2]! s1
        let (cs2, h2) := mkFastStrOfListEq args[3]! s2
        let reflFalse := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
        let prf := mkAppN (mkConst ``FastStrCore.str_le_of_ofList)
          #[args[2]!, args[3]!, cs1, cs2, h1, h2, reflFalse]
        if ← isDefEq (← inferType prf) tgt then
          cur.assign prf
          return cur
  let nePair? : Option (Expr × Expr × Expr) :=
    match tgt.ne? with
    | some r => some r
    | none =>
      match tgt.not? with
      | some eqExpr => eqExpr.eq?
      | none => none
  if let some (ty, lhs, rhs) := nePair? then
    if ty.isConstOf ``String then
      if let (some s1, some s2) := (← evalClosedStringLit? lhs, ← evalClosedStringLit? rhs) then
        let (bs1, h1) := mkFastStrBytesEq lhs s1
        let (bs2, h2) := mkFastStrBytesEq rhs s2
        let reflFalse := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
        let prf := mkAppN (mkConst ``FastStrCore.str_ne_of_bytes)
          #[lhs, rhs, bs1, bs2, h1, h2, reflFalse]
        if ← isDefEq (← inferType prf) tgt then
          cur.assign prf
          return cur
  for _ in [0:64] do
    let t ← instantiateMVars (← cur.getType)
    let found? ← cur.withContext do
      let ref : IO.Ref (Option (Expr × Expr)) ← IO.mkRef none
      let _ ← Meta.forEachExpr t fun e => do
        if (← ref.get).isSome then return
        if e.isAppOfArity ``BEq.beq 4 then
          let args := e.getAppArgs
          if args[0]!.isConstOf ``String then
            if let (some s1, some s2) := (← evalClosedStringLit? args[2]!, ← evalClosedStringLit? args[3]!) then
              let heq ←
                if s1 == s2 && (← isDefEq args[2]! args[3]!) then
                  mkAppOptM ``beq_self_eq_true #[some (mkConst ``String), none, none, some args[2]!]
                else
                  let (bs1, h1) := mkFastStrBytesEq args[2]! s1
                  let (bs2, h2) := mkFastStrBytesEq args[3]! s2
                  Pure.pure (mkAppN (mkConst ``FastStrCore.str_beq_of_bytes)
                    #[args[2]!, args[3]!, bs1, bs2, h1, h2])
              ref.set (some (e, heq))
          else if args[0]!.isConstOf ``TargetRef then
            let lhsW ← whnf args[2]!
            let rhsW ← whnf args[3]!
            if lhsW.isAppOfArity ``TargetRef.sym 2 && rhsW.isAppOfArity ``TargetRef.sym 2 then
              let s1E := lhsW.appFn!.appArg!
              let w1E := lhsW.appArg!
              let s2E := rhsW.appFn!.appArg!
              let w2E := rhsW.appArg!
              if let (some s1, some s2) := (← evalClosedStringLit? s1E, ← evalClosedStringLit? s2E) then
                let (bs1, h1) := mkFastStrBytesEq s1E s1
                let (bs2, h2) := mkFastStrBytesEq s2E s2
                let heq := mkAppN (mkConst ``FastStrCore.targetRef_beq_sym_of_bytes)
                  #[s1E, s2E, w1E, w2E, bs1, bs2, h1, h2]
                ref.set (some (e, heq))
          else if args[0]!.isConstOf ``AtomId then
            let lhsW ← whnf args[2]!
            let rhsW ← whnf args[3]!
            if lhsW.isAppOfArity ``AtomId.mk 2 && rhsW.isAppOfArity ``AtomId.mk 2 then
              let u1E := lhsW.appFn!.appArg!
              let i1E := lhsW.appArg!
              let u2E := rhsW.appFn!.appArg!
              let i2E := rhsW.appArg!
              if let (some u1, some u2) := (← evalClosedStringLit? u1E, ← evalClosedStringLit? u2E) then
                let (bs1, h1) := mkFastStrBytesEq u1E u1
                let (bs2, h2) := mkFastStrBytesEq u2E u2
                let heq := mkAppN (mkConst ``FastStrCore.atomId_beq_of_bytes)
                  #[u1E, u2E, i1E, i2E, bs1, bs2, h1, h2]
                ref.set (some (e, heq))
      ref.get
    match found? with
    | none => break
    | some (_e, heq) =>
      let r ← cur.rewrite t heq
      cur ← cur.replaceTargetEq r.eNew r.eqProof
  return cur

/-- Unfold concrete `LinkPlacement` projections (`pl.symAddr`, `pl.atomAddr`, `pl.undefWeak`,
    `pl.gotSlot`, `pl.veneerAt`, `targetBase`, `resolveTarget`, `isUndefWeakTarget`,
    `maskDeadSyms`, `rebindPlSym`, `rebindPlAtom1`) in the goal via `Meta.unfoldTarget`
    without reducing `String.toByteArray`. -/
meta def unfoldPlFieldsInGoal : TacticM Unit := do
  let _ ← tryTactic do
    evalTactic (← `(tactic|
      dsimp only [
        AtomSep.ObjLink.LinkPlacement.targetBase,
        AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
        AtomSep.ObjLink.maskDeadSyms,
        AtomSep.ObjLink.rebindPlSym,
        AtomSep.ObjLink.rebindPlAtom1,
        AtomSep.ObjLink.noDeadSymTarget,
        AtomSep.ObjLink.noDeadSymRelocsFor
      ]))
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let plHeads ← g.withContext do
    let ref : IO.Ref (Array Name) ← IO.mkRef #[]
    let _ ← Meta.forEachExpr tgt fun e => do
      if let some plE := extractLinkPlacementReceiver? e then
        if let .const plName _ := plE.getAppFn then
          let cur ← ref.get
          if !cur.contains plName then
            ref.set (cur.push plName)
    ref.get
  let mut curGoal := g
  for plName in plHeads do
    curGoal ← try
      Meta.unfoldTarget curGoal plName
    catch _ =>
      Pure.pure curGoal
  replaceMainGoal [curGoal]
  let _ ← tryTactic do
    evalTactic (← `(tactic|
      dsimp only [
        AtomSep.ObjLink.LinkPlacement.symAddr,
        AtomSep.ObjLink.LinkPlacement.atomAddr,
        AtomSep.ObjLink.LinkPlacement.undefWeak,
        AtomSep.ObjLink.LinkPlacement.gotSlot,
        AtomSep.ObjLink.LinkPlacement.veneerAt,
        AtomSep.ObjLink.AtomId.unit,
        AtomSep.ObjLink.AtomId.idx,
        AtomSep.ObjLink.CodeAtomFor.id,
        AtomSep.ObjLink.ObjDataAtomFor.id,
        List.contains_cons,
        List.contains_nil
      ]))
  let gMatch ← getMainGoal
  let tgtMatch ← instantiateMVars (← gMatch.getType)
  let matchHeads ← gMatch.withContext do
    let ref : IO.Ref (Array Name) ← IO.mkRef #[]
    let _ ← Meta.forEachExpr tgtMatch fun e => do
      if let some cName := e.getAppFn.constName? then
        if cName.componentsRev.head?.any (fun s => s.toString.startsWith "match_") then
          let cur ← ref.get
          if !cur.contains cName then
            ref.set (cur.push cName)
    ref.get
  let mut curGoalM := gMatch
  for cName in matchHeads do
    curGoalM ← try
      Meta.unfoldTarget curGoalM cName
    catch _ =>
      Pure.pure curGoalM
  replaceMainGoal [curGoalM]
  if !matchHeads.isEmpty then
    let _ ← tryTactic (evalTactic (← `(tactic| dsimp only [])))
  let g2 ← getMainGoal
  let tgt2 ← instantiateMVars (← g2.getType)
  let atomArgHeads ← g2.withContext do
    let ref : IO.Ref (Array Name) ← IO.mkRef #[]
    let _ ← Meta.forEachExpr tgt2 fun e => do
      if let some sRaw := extractStringToByteArrayArg? e then
        let s := peelAtomUnitProj sRaw
        if let .const cName _ := s.getAppFn then
          if cName != ``String.ofList && cName != ``String.ofByteArray then
            let cur ← ref.get
            if !cur.contains cName then
              ref.set (cur.push cName)
    ref.get
  let mut curGoal2 := g2
  for cName in atomArgHeads do
    curGoal2 ← try
      Meta.unfoldTarget curGoal2 cName
    catch _ =>
      Pure.pure curGoal2
  replaceMainGoal [curGoal2]
  let _ ← tryTactic do
    evalTactic (← `(tactic|
      dsimp only [
        AtomSep.ObjLink.AtomId.unit,
        AtomSep.ObjLink.AtomId.idx,
        AtomSep.ObjLink.CodeAtomFor.id,
        AtomSep.ObjLink.ObjDataAtomFor.id
      ]))
  let _ ← tryTactic do
    evalTactic (← `(tactic| simp only [List.contains_cons, List.contains_nil]))

/-- Discharge concrete `LinkPlacement` equalities, alignment checks, placement structures, and
    `String` `==` / `≠` / `<` / `≤` / `List.contains` goals in `O(L)` kernel time without
    triggering `O(L²)` `String.toByteArray` / `ByteArray.push` reduction. -/
syntax (name := fastPlTac) "fast_pl" : tactic

meta def solveSingleFastPlGoal : TacticM Unit := do
  let _ ← tryTactic do
    evalTactic (← `(tactic|
      dsimp only [
        AtomSep.ObjLink.LinkPlacement.targetBase,
        AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget,
        AtomSep.ObjLink.maskDeadSyms,
        AtomSep.ObjLink.rebindPlSym,
        AtomSep.ObjLink.rebindPlAtom1,
        AtomSep.ObjLink.noDeadSymTarget,
        AtomSep.ObjLink.noDeadSymRelocsFor,
        List.contains_cons,
        List.contains_nil
      ]))
  let _ ← tryTactic do
    evalTactic (← `(tactic| simp only [List.contains_cons, List.contains_nil]))
  let g ← getMainGoal
  let g1 ← rewriteGoalStrOps g
  if ← g1.isAssigned then
    replaceMainGoal []
    return
  let g2 ← rewriteGoalPlFields g1
  replaceMainGoal [g2]
  if ← tryTactic (evalTactic (← `(tactic| rfl))) then
    return
  unfoldPlFieldsInGoal
  let g3 ← getMainGoal
  let g4 ← rewriteGoalStrOps g3
  if ← g4.isAssigned then
    replaceMainGoal []
    return
  let g5 ← rewriteGoalStrBytes g4
  replaceMainGoal [g5]
  if ← tryTactic (evalTactic (← `(tactic| rfl))) then
    return
  evalTactic (← `(tactic| decide +kernel))

meta partial def solveFastPlRec (depth : Nat := 0) : TacticM Unit := do
  if depth > 16 then
    solveSingleFastPlGoal
    return
  let g ← getMainGoal
  let tgt ← g.withContext do whnfR (← g.getType)
  let isStructProp ← g.withContext do
    let fn := tgt.getAppFn
    if let .const cName _ := fn then
      if cName == ``And then return true
      let env ← getEnv
      if let some (.inductInfo ind) := env.find? cName then
        if ind.ctors.length == 1 && (← isProp tgt) && cName != ``Eq && cName != ``Exists then
          return true
    return false
  if isStructProp then
    evalTactic (← `(tactic| constructor))
    let goals ← getGoals
    let mut rem : List MVarId := []
    for sub in goals do
      setGoals [sub]
      solveFastPlRec (depth + 1)
      rem := rem ++ (← getGoals)
    setGoals rem
  else
    solveSingleFastPlGoal

@[tactic fastPlTac]
meta def evalFastPl : Tactic := fun _ => do
  solveFastPlRec 0

end MetaHelpers

end

end AtomSep.ObjLink
