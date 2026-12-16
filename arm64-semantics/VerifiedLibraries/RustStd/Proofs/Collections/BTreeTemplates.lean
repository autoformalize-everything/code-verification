/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeAt

/-!
# Reusable Byte-Matched `alloc::collections::btree` Drop Templates (`Collections.BTreeTemplates`)

Zero-immediate byte-matched AArch64 `CodeAtom` templates for monomorphized
`alloc::collections::btree` drop wrappers emitted identically by `rustc` across key/value types
(modulo `.call26` / `.jump26` callee targets):
1. **`Dropper<V>::drop` (`8` B, 2 insns)**: dereferences `&mut *mut V` and tail-calls
   `drop_in_place<V>` (`btree_dropper_template_atom_ok`, `btree_dropper_template_fn_spec`).
2. **`<BTreeMap<K, V> as Drop>::drop` (`84` B, 21 insns)**: builds the 72-byte stack
   `IntoIter<K, V>` (`RustBTreeIntoIterInitAt`) from `&mut BTreeMap<K, V>` (`RustBTreeAt`) and
   invokes `IntoIter<K, V>::drop` (`btree_map_drop_template_atom_ok`,
   `btree_map_drop_template_fn_spec`, and `DropAtomContract` adapter `btree_map_drop_to_dropContract`).
3. **`drop_glue<btree::set::IntoIter<T>>` (`64` B, 16 insns, non-`Drop` `T`)**: drains a
   `BTreeSet` dying iterator via `IntoIter::dying_next` (`btree_set_into_iter_drop_template_atom_ok`,
   `btree_set_into_iter_drop_template_fn_spec`).
4. **`drop_glue<BTreeSet<T>>` (`96` B, 24 insns, non-`Drop` `T`)**: builds a 72-byte stack
   `IntoIter<T, SetValZST>` from `&mut BTreeSet<T>` and drains it via `IntoIter::dying_next`
   (`btree_set_drop_template_atom_ok`, `btree_set_drop_template_fn_spec`, and `DropAtomContract`
   adapter `btree_set_drop_to_dropContract`).

All templates export both `AbiCallOk` and ProofLib V2 `FnSpecAt` (zero Shallow V4).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
  VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.BTree

/-! ## 1. Little-Endian Word Encoding & Single-Branch26 Atom Transport -/

/-- Convert a list of 32-bit little-endian AArch64 instruction words to raw bytes. -/
@[expose] def btreeWordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

private theorem relaxableAdrpAddAt_eq_none_of_branch26 (atom : CodeAtom) (off : Nat)
    (hbr : ∀ r ∈ atom.relocs, r.kind = .call26 ∨ r.kind = .jump26) :
    relaxableAdrpAddAt atom off = none := by
  unfold relaxableAdrpAddAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
      rcases hbr r1 (List.mem_of_find?_eq_some hr) with hk | hk <;>
        (dsimp only []; rw [hk]; rfl)

private theorem relaxableGotPairAt_eq_none_of_branch26 (atom : CodeAtom) (off : Nat)
    (hbr : ∀ r ∈ atom.relocs, r.kind = .call26 ∨ r.kind = .jump26) :
    relaxableGotPairAt atom off = none := by
  unfold relaxableGotPairAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
      rcases hbr r1 (List.mem_of_find?_eq_some hr) with hk | hk <;>
        (dsimp only []; rw [hk]; rfl)

private theorem relaxableTlsIePairAt_eq_none_of_branch26 (atom : CodeAtom) (off : Nat)
    (hbr : ∀ r ∈ atom.relocs, r.kind = .call26 ∨ r.kind = .jump26) :
    relaxableTlsIePairAt atom off = none := by
  unfold relaxableTlsIePairAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
      rcases hbr r1 (List.mem_of_find?_eq_some hr) with hk | hk <;>
        (dsimp only []; rw [hk]; rfl)

private theorem singleRelocRealizesWord_branch26_congr (id1 id2 : AtomId) (pl pl' : LinkPlacement)
    (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r1 r2 : RelocSite)
    (hbr1 : r1.kind = .call26 ∨ r1.kind = .jump26) (hk : r2.kind = r1.kind)
    (hv1 : pl.veneerAt id1 off = none) (hv2 : pl'.veneerAt id2 off = none)
    (ht : pl.resolveTarget r1.target r1.addend = pl'.resolveTarget r2.target r2.addend)
    (hw : pl.isUndefWeakTarget r1.target = pl'.isUndefWeakTarget r2.target) :
    singleRelocRealizesWord id1 pl pc off w0 wElf r1 =
      singleRelocRealizesWord id2 pl' pc off w0 wElf r2 := by
  unfold singleRelocRealizesWord
  rcases hbr1 with hk1 | hk1 <;> rw [hk, hk1, hv1, hv2, ht, hw]

private theorem relocSiteAt_map_eq (rs : List RelocSite) (f : RelocSite → RelocSite) (off : Nat)
    (hoff : ∀ r ∈ rs, (f r).offset = r.offset) :
    relocSiteAt (rs.map f) off = (relocSiteAt rs off).map f := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      simp only [relocSiteAt, List.map_cons, List.find?]
      rw [hoff r (List.mem_cons_self ..)]
      cases r.offset == off
      · exact ih (fun x hx => hoff x (List.mem_cons_of_mem _ hx))
      · rfl

private theorem codeAtomRealizesWords_branch26_map (a b : CodeAtom) (pl pl' : LinkPlacement)
    (f : RelocSite → RelocSite) (base : BitVec 64)
    (hrel_map : b.relocs = a.relocs.map f)
    (hbr : ∀ r ∈ a.relocs, r.kind = .call26 ∨ r.kind = .jump26)
    (hf : ∀ r ∈ a.relocs,
      (f r).offset = r.offset ∧ (f r).kind = r.kind ∧
      pl.resolveTarget r.target r.addend = pl'.resolveTarget (f r).target (f r).addend ∧
      pl.isUndefWeakTarget r.target = pl'.isUndefWeakTarget (f r).target)
    (hv1 : ∀ off, pl.veneerAt a.id off = none)
    (hv2 : ∀ off, pl'.veneerAt b.id off = none) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a pl base n off atomRest sliceRest =
      codeAtomRealizesWords b pl' base n off atomRest sliceRest := by
  have hbr_b : ∀ r ∈ b.relocs, r.kind = .call26 ∨ r.kind = .jump26 := by
    intro r' hr'
    rw [hrel_map] at hr'
    rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
    rw [(hf r hr).2.1]
    exact hbr r hr
  have hoff_f : ∀ r ∈ a.relocs, (f r).offset = r.offset := fun r hr => (hf r hr).1
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      cases n with
      | zero =>
          intro off atomRest sliceRest
          unfold codeAtomRealizesWords
          rw [hrel_map, relocSiteAt_map_eq a.relocs f off hoff_f]
          cases hr : relocSiteAt a.relocs off with
          | none => rfl
          | some r =>
              have hmem := List.mem_of_find?_eq_some hr
              obtain ⟨_, hk2, ht, hw⟩ := hf r hmem
              exact singleRelocRealizesWord_branch26_congr a.id b.id pl pl' _ off _ _ r (f r)
                (hbr r hmem) hk2 (hv1 off) (hv2 off) ht hw
      | succ k' =>
          intro off atomRest sliceRest
          unfold codeAtomRealizesWords
          rw [relaxableAdrpAddAt_eq_none_of_branch26 a off hbr,
              relaxableAdrpAddAt_eq_none_of_branch26 b off hbr_b,
              relaxableGotPairAt_eq_none_of_branch26 a off hbr,
              relaxableGotPairAt_eq_none_of_branch26 b off hbr_b,
              relaxableTlsIePairAt_eq_none_of_branch26 a off hbr,
              relaxableTlsIePairAt_eq_none_of_branch26 b off hbr_b]
          dsimp only []
          rw [ih (off + 4) (atomRest.drop 4) (sliceRest.drop 4)]
          congr 1
          rw [hrel_map, relocSiteAt_map_eq a.relocs f off hoff_f]
          cases hr : relocSiteAt a.relocs off with
          | none => rfl
          | some r =>
              have hmem := List.mem_of_find?_eq_some hr
              obtain ⟨_, hk2, ht, hw⟩ := hf r hmem
              exact singleRelocRealizesWord_branch26_congr a.id b.id pl pl' _ off _ _ r (f r)
                (hbr r hmem) hk2 (hv1 off) (hv2 off) ht hw

private theorem list_all_map_congr_bt {α β : Type} (xs : List α) (f : α → β)
    (p : α → Bool) (q : β → Bool) (h : ∀ x ∈ xs, p x = q (f x)) :
    xs.all p = (xs.map f).all q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, List.all_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem codeAtomLoaded_branch26_map_eq (a b : CodeAtom) (pl pl' : LinkPlacement)
    (f : RelocSite → RelocSite)
    (halign : a.align = b.align) (hbytes : a.bytes = b.bytes)
    (haddr : pl.atomAddr a.id = pl'.atomAddr b.id)
    (hrel_map : b.relocs = a.relocs.map f)
    (hbr : ∀ r ∈ a.relocs, r.kind = .call26 ∨ r.kind = .jump26)
    (hf : ∀ r ∈ a.relocs,
      (f r).offset = r.offset ∧ (f r).kind = r.kind ∧
      pl.resolveTarget r.target r.addend = pl'.resolveTarget (f r).target (f r).addend ∧
      pl.isUndefWeakTarget r.target = pl'.isUndefWeakTarget (f r).target)
    (hv1 : ∀ off, pl.veneerAt a.id off = none)
    (hv2 : ∀ off, pl'.veneerAt b.id off = none) :
    CodeAtomLoaded a pl = CodeAtomLoaded b pl' := by
  unfold CodeAtomLoaded codeAtomRealizesSlice
  rw [halign, hbytes, haddr]
  have hall :
      a.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ b.bytes.length)) =
      b.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ b.bytes.length)) := by
    rw [hrel_map]
    exact list_all_map_congr_bt a.relocs f _ _ (fun r hr => by rw [(hf r hr).1])
  rw [hall]
  have hwords : ∀ slice,
      codeAtomRealizesWords a pl (pl'.atomAddr b.id) (b.bytes.length / 4) 0 b.bytes slice =
      codeAtomRealizesWords b pl' (pl'.atomAddr b.id) (b.bytes.length / 4) 0 b.bytes slice :=
    fun slice => codeAtomRealizesWords_branch26_map a b pl pl' f (pl'.atomAddr b.id)
      hrel_map hbr hf hv1 hv2 (b.bytes.length / 4) 0 b.bytes slice
  simp only [hwords]

private def btreeTplTargetSym : String := "__ruststd_btree_tpl_callee"

private def btreeTplPlacement (pl : LinkPlacement) (canonId actualId : AtomId)
    (target : TargetRef) : LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm := if nm == btreeTplTargetSym then pl.resolveTarget target 0 else pl.symAddr nm
  undefWeak _ := false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem btree_tpl_code_eq (actualAtom canonAtom : CodeAtom) (pl : LinkPlacement)
    (target : TargetRef) (off : Nat) (kind : RelocKind)
    (hbr : kind = .call26 ∨ kind = .jump26)
    (halign : actualAtom.align = canonAtom.align)
    (hbytes : actualAtom.bytes = canonAtom.bytes)
    (hrel_a : actualAtom.relocs = [ { offset := off, kind := kind, target := target, addend := 0 } ])
    (hrel_c : canonAtom.relocs =
      [ { offset := off, kind := kind, target := .sym btreeTplTargetSym false, addend := 0 } ])
    (hndef : pl.isUndefWeakTarget target = false)
    (hven : ∀ o, pl.veneerAt actualAtom.id o = none) :
    CodeAtomLoaded actualAtom pl =
      CodeAtomLoaded canonAtom (btreeTplPlacement pl canonAtom.id actualAtom.id target) := by
  refine codeAtomLoaded_branch26_map_eq actualAtom canonAtom pl
    (btreeTplPlacement pl canonAtom.id actualAtom.id target)
    (fun r => { r with target := .sym btreeTplTargetSym false })
    halign hbytes ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [btreeTplPlacement]
  · simp [hrel_a, hrel_c]
  · intro r hr; simp [hrel_a] at hr; subst hr; exact hbr
  · intro r hr; simp [hrel_a] at hr; subst hr
    refine ⟨rfl, rfl, ?_, hndef⟩
    simp [btreeTplPlacement, LinkPlacement.resolveTarget]

private theorem reaches_pure_4th_bt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_exists_4th_bt {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ Φ x ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x, Φ x) ∗ rest) post := by
  refine Reaches.mono_pre (P' := (∃ₛ x, Φ x) ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x)

private theorem reaches_bupd_tail4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P1 P2 P3 P4 A B : SepProp} {post : BitVec 64 → SepProp}
    (hupd : A ⊢ |==> B)
    (hcont : Reaches onExit pc (P1 ∗ P2 ∗ P3 ∗ P4 ∗ B) post) :
    Reaches onExit pc (P1 ∗ P2 ∗ P3 ∗ P4 ∗ A) post :=
  Reaches.bupd_in_pre (Pre := P1 ∗ P2 ∗ P3 ∗ P4) (by sep_perm) hupd
    (Reaches.mono_pre (by sep_perm) hcont)

private theorem bupd_sepConj_both {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

private theorem ptsToU64_hdr3_to_uninit24 (p v0 v1 v2 : BitVec 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1 ∗ ptsToU64 (p + 16#64) .full v2) ⊢
      |==> ptsToUninit p 24 := by
  have h0 := AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full p v0
  have h1 := AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full (p + 8#64) v1
  have h2 := AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full (p + 16#64) v2
  refine Entails.trans (bupd_sepConj_both h0 (bupd_sepConj_both h1 h2)) ?_
  refine bupd_mono ?_
  have hm1 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢ ptsToUninit (p + 8#64) 16 :=
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (by bv_omega) rfl
  have hm2 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢ ptsToUninit p 24 :=
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (by bv_omega) rfl
  exact Entails.trans (sepConj_mono_right _ hm1) hm2

private theorem ptsToU64_hdr_empty_to_uninit24 (p v0 v2 : BitVec 64) :
    (ptsToU64 p .full v0 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToU64 (p + 16#64) .full v2) ⊢
      |==> ptsToUninit p 24 := by
  have h0 := AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full p v0
  have h2 := AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full (p + 16#64) v2
  refine Entails.trans (bupd_sepConj_both h0 (bupd_sepConj_both (bupd_intro _) h2)) ?_
  refine bupd_mono ?_
  have hm1 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢ ptsToUninit (p + 8#64) 16 :=
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (by bv_omega) rfl
  have hm2 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢ ptsToUninit p 24 :=
    AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (by bv_omega) rfl
  exact Entails.trans (sepConj_mono_right _ hm1) hm2

/-! ## 2. Template 1: `Dropper<V>::drop` (`8` B, 2 insns) -/

/-- Canonical 2-word `Handle<Dying, KV>::drop_key_val::Dropper<V>::drop` (`8` B):
    `ldr x0, [x0]; b drop_in_place<V>`. -/
@[expose] def btreeDropperTemplateWords : List (BitVec 32) :=
  [ 0xf9400000#32, 0x14000000#32 ]

@[expose] def btreeDropperTemplateBytes : List (BitVec 8) :=
  btreeWordsToBytes btreeDropperTemplateWords

/-- Shape-matching predicate for a carved 8-byte `Dropper<V>::drop` atom. -/
structure BTreeDropperAtomOk (dropTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = btreeDropperTemplateBytes := by decide
  relocs_ok : atom.relocs =
    [ { offset := 0x04, kind := .jump26, target := dropTarget, addend := 0 } ] := by rfl

/-- AAPCS64 `AbiSpec` for `Dropper<V>::drop` (`x0 = slotPtr` holding `valPtr : *mut V`). -/
@[expose] def btreeDropperSpec {V : Type} (valSize : Nat)
    (valRep : BitVec 64 → V → SepProp) (pool : SepProp) (stackNeed : Nat)
    (slotPtr valPtr : BitVec 64) (v : V) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = slotPtr⌝ ∗ ptsToU64 slotPtr .full valPtr ∗ valRep valPtr v ∗ pool
  post := fun _ _ =>
    ptsToU64 slotPtr .full valPtr ∗ ptsToUninit valPtr valSize ∗ pool

private def btreeDropperCanonAtom : CodeAtom where
  id := ⟨"__ruststd_btree_tpl", 0⟩
  debugName := ".text.btree_dropper_template"
  align := 4
  bytes := btreeDropperTemplateBytes
  relocs :=
    [ { offset := 0x04, kind := .jump26, target := .sym btreeTplTargetSym false, addend := 0 } ]

private theorem btree_dropper_canon_ok {V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (valSize : Nat) (valRep : BitVec 64 → V → SepProp) (pool : SepProp) (stackNeed : Nat)
    (slotPtr valPtr : BitVec 64) (v : V)
    (hven : ∀ off, pl.veneerAt btreeDropperCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded btreeDropperCanonAtom pl)
    (hdrop : DropAtomContract valSize valRep onExit ctx (pl.symAddr btreeTplTargetSym) pool stackNeed) :
    AbiCallOk onExit (pl.atomAddr btreeDropperCanonAtom.id) ctx
      (btreeDropperSpec valSize valRep pool stackNeed slotPtr valPtr v) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [btreeDropperSpec]
  apply reaches_pure_4th_bt; intro hx0
  subst hx0
  norm_regs
  sym_steps to 0x04
  let rbCall : MachineRegs := { rb0 with x0 := valPtr }
  let dropAbi : AbiSpec :=
    { stackNeed := stackNeed
      pre := fun rb => ⌜rb.x0 = valPtr⌝ ∗ valRep valPtr v ∗ pool
      post := fun _ _ => ptsToUninit valPtr valSize ∗ pool }
  have hok_framed :
      AbiCallOk onExit
        (pl.callTarget btreeDropperCanonAtom.id 0x04 (.sym btreeTplTargetSym false)) ctx
        (dropAbi.frame (ptsToU64 rb0.x0 .full valPtr)) := by
    have hct :
        pl.callTarget btreeDropperCanonAtom.id 0x04 (.sym btreeTplTargetSym false) =
          pl.symAddr btreeTplTargetSym := by
      simp [LinkPlacement.callTarget, hven]
    rw [hct]
    exact AbiCallOk.frame _ (hdrop.call_ok valPtr v)
  have htail := step_atom_tail_jump26
    (atom := btreeDropperCanonAtom) (pl := pl) (off := 0x04)
    (r := { offset := 0x04, kind := .jump26, target := .sym btreeTplTargetSym false, addend := 0 })
    (rb := rbCall) (cap := stackNeed)
    (spec := dropAbi.frame (ptsToU64 rb0.x0 .full valPtr))
    hcode (by rfl) (by decide) (by decide) (by rfl) (by decide) (by decide)
    hsp (Nat.le_refl _) hok_framed
  refine Reaches.conseq ?_ ?_ htail
  · dsimp only [AbiSpec.frame, dropAbi, rbCall]
    exact Entails.trans (pure_sepConj_intro_left (rfl : valPtr = valPtr) Entails.rfl) (by sep_perm)
  · intro pc'
    dsimp only [AbiSpec.frame, dropAbi, rbCall]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine pure_sepConj_elim_left fun hcs => ?_
    have hcs0 : CalleeSavedPreserved rb0 rb' := CalleeSavedPreserved.trans {} hcs
    exact Entails.trans (pure_sepConj_intro_left hcs0 (by sep_perm))
      (sepExists_intro (fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp stackNeed ∗
        ptsToU64 rb0.x0 .full valPtr ∗ ptsToUninit valPtr valSize ∗ pool) rb')

/-- Verified `AbiCallOk` template for any carved 8-byte `Dropper<V>::drop` atom. -/
theorem btree_dropper_template_atom_ok {V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dropTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeDropperAtomOk dropTarget atom)
    (hndef : pl.isUndefWeakTarget dropTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (valSize : Nat) (valRep : BitVec 64 → V → SepProp) (pool : SepProp) (stackNeed : Nat)
    (hdrop : DropAtomContract valSize valRep onExit ctx
      (pl.resolveTarget dropTarget 0) pool stackNeed)
    (slotPtr valPtr : BitVec 64) (v : V) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeDropperSpec valSize valRep pool stackNeed slotPtr valPtr v) := by
  let pl' := btreeTplPlacement pl btreeDropperCanonAtom.id atom.id dropTarget
  have hcode' : ctx ⊢ CodeAtomLoaded btreeDropperCanonAtom pl' := by
    rw [← btree_tpl_code_eq atom btreeDropperCanonAtom pl dropTarget 0x04 .jump26 (Or.inr rfl)
      hmatch.align_ok hmatch.bytes_ok hmatch.relocs_ok rfl hndef hven]
    exact hcode
  have haddr : pl'.atomAddr btreeDropperCanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', btreeTplPlacement]
  have hsym : pl'.symAddr btreeTplTargetSym = pl.resolveTarget dropTarget 0 := by
    simp [pl', btreeTplPlacement]
  rw [← haddr]
  exact btree_dropper_canon_ok valSize valRep pool stackNeed slotPtr valPtr v
    (fun _ => rfl) hcode' (by rwa [hsym])

/-- ProofLib V2 `FnSpecAt` lift of `btree_dropper_template_atom_ok`. -/
theorem btree_dropper_template_fn_spec {V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dropTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeDropperAtomOk dropTarget atom)
    (hndef : pl.isUndefWeakTarget dropTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (valSize : Nat) (valRep : BitVec 64 → V → SepProp) (pool : SepProp) (stackNeed : Nat)
    (hdrop : DropAtomContract valSize valRep onExit ctx
      (pl.resolveTarget dropTarget 0) pool stackNeed)
    (slotPtr valPtr : BitVec 64) (v : V) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (CallSpec.ofAbiSpec (CallSig.c 1 0 stackNeed)
        (btreeDropperSpec valSize valRep pool stackNeed slotPtr valPtr v)) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (btree_dropper_template_atom_ok hmatch hndef hven hcode valSize valRep pool stackNeed hdrop
      slotPtr valPtr v)
    (fun _ => rfl) (fun _ _ => rfl)

/-! ## 3. Template 2: `<BTreeMap<K, V> as Drop>::drop` (`84` B, 21 insns) -/

/-- Canonical 21-word `<BTreeMap<K, V> as Drop>::drop` (`84` B), zero type-dependent immediates. -/
@[expose] def btreeMapDropTemplateWords : List (BitVec 32) :=
  [ 0xd10183ff#32, 0xa9057bfd#32, 0x910143fd#32, 0xf9400009#32,
    0xb4000109#32, 0xa940a00a#32, 0xa90127ff#32, 0xa90327ff#32,
    0x52800029#32, 0xf90013ea#32, 0xf90023ea#32, 0x14000002#32,
    0xaa1f03e8#32, 0x910023e0#32, 0xf90007e9#32, 0xf90017e9#32,
    0xf90027e8#32, 0x94000000#32, 0xa9457bfd#32, 0x910183ff#32,
    0xd65f03c0#32 ]

@[expose] def btreeMapDropTemplateBytes : List (BitVec 8) :=
  btreeWordsToBytes btreeMapDropTemplateWords

/-- Shape-matching predicate for a carved 84-byte `<BTreeMap<K, V> as Drop>::drop` atom. -/
structure BTreeMapDropAtomOk (intoIterDropTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = btreeMapDropTemplateBytes := by decide
  relocs_ok : atom.relocs =
    [ { offset := 0x44, kind := .call26, target := intoIterDropTarget, addend := 0 } ] := by rfl

/-- AAPCS64 `AbiSpec` for `IntoIter<K, V>::drop` (`x0 = iterPtr`, 72 bytes). -/
@[expose] def btreeIntoIterDropSpec {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (poolBefore poolAfter : SepProp) (stackNeed : Nat)
    (iterPtr : BitVec 64) (root : BTreeRoot K V) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = iterPtr⌝ ∗
    RustBTreeIntoIterInitAt block L ord keyRep valRep iterPtr root ∗
    poolBefore
  post := fun _ _ =>
    ptsToUninit iterPtr 72 ∗ poolAfter

#derive_abi_frames btreeIntoIterDropSpec

/-- AAPCS64 `AbiSpec` for `<BTreeMap<K, V> as Drop>::drop` (`x0 = mapPtr`, 24 bytes):
    frees all owned nodes/entries via `IntoIter::drop` and leaves the 24-byte `BTreeMap` slot
    reclaimed as `ptsToUninit mapPtr 24`. -/
@[expose] def btreeMapDropSpec {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (poolBefore poolAfter : SepProp) (iterDropStackNeed : Nat)
    (mapPtr : BitVec 64) (root : BTreeRoot K V) : AbiSpec where
  stackNeed := iterDropStackNeed + 96
  pre := fun rb =>
    ⌜rb.x0 = mapPtr⌝ ∗
    RustBTreeAt block L ord keyRep valRep mapPtr root ∗
    poolBefore
  post := fun _ _ =>
    ptsToUninit mapPtr 24 ∗ poolAfter

private def btreeMapDropCanonAtom : CodeAtom where
  id := ⟨"__ruststd_btree_tpl", 1⟩
  debugName := ".text.btree_map_drop_template"
  align := 4
  bytes := btreeMapDropTemplateBytes
  relocs :=
    [ { offset := 0x44, kind := .call26, target := .sym btreeTplTargetSym false, addend := 0 } ]

private theorem sp96_iter_ptr_props {sp : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (hbnd : 96 ≤ sp.toNat) :
    (sp - 96#64 + 8#64) ≠ 0#64 ∧
    (sp - 96#64 + 8#64).toNat % 8 = 0 ∧
    (sp - 96#64 + 8#64).toNat + 72 ≤ 2 ^ 64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have h1 : (sp - 96#64 + 8#64).toNat = sp.toNat - 88 := by bv_omega
  refine ⟨?_, ?_, ?_⟩
  · intro heq; have h0 := congrArg BitVec.toNat heq; simp only [h1, BitVec.toNat_ofNat] at h0; omega
  · rw [h1]; omega
  · rw [h1]; omega

private theorem btree_map_drop_canon_ok {K V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (poolBefore poolAfter : SepProp) (iterDropStackNeed : Nat)
    (mapPtr : BitVec 64) (root : BTreeRoot K V)
    (hven : ∀ off, pl.veneerAt btreeMapDropCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded btreeMapDropCanonAtom pl)
    (hiter : ∀ iterPtr,
      AbiCallOk onExit (pl.symAddr btreeTplTargetSym) ctx
        (btreeIntoIterDropSpec block L ord keyRep valRep poolBefore poolAfter
          iterDropStackNeed iterPtr root)) :
    AbiCallOk onExit (pl.atomAddr btreeMapDropCanonAtom.id) ctx
      (btreeMapDropSpec block L ord keyRep valRep poolBefore poolAfter
        iterDropStackNeed mapPtr root) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [btreeMapDropSpec]
  unfold RustBTreeAt
  apply reaches_pure_4th_bt; intro hx0; subst hx0
  refine Reaches.mono_pre (by sep_perm) ?_
  apply reaches_pure_4th_bt; intro ⟨_, _, _, hrootInv⟩
  cases root with
  | empty =>
      dsimp only
      sym_stack_alloc 96
      have ⟨hiterNz, hiterAl, hiterBnd⟩ := sp96_iter_ptr_props hsp (by omega)
      norm_regs
      sym_steps to 0x10
      sym_branch
      sym_steps to 0x44
      have hcall :
          AbiCallOk onExit
            (pl.callTarget btreeMapDropCanonAtom.id 68 (.sym btreeTplTargetSym false)) ctx
            (btreeIntoIterDropSpec block L ord keyRep valRep poolBefore poolAfter
              iterDropStackNeed (rb0.sp - 96#64 + 8#64) .empty) := by
        have hct :
            pl.callTarget btreeMapDropCanonAtom.id 68 (.sym btreeTplTargetSym false) =
              pl.symAddr btreeTplTargetSym := by
          simp [LinkPlacement.callTarget, hven]
        rw [hct]; exact hiter (rb0.sp - 96#64 + 8#64)
      have hfold :
          (ptsTo (rb0.sp - 96#64 + 8#64) .full (leBytes64 0#64) ∗
           ptsToUninit (rb0.sp - 96#64 + 16#64) 24 ∗
           ptsTo (rb0.sp - 96#64 + 32#64 + 8#64) .full (leBytes64 0#64) ∗
           ptsToUninit (rb0.sp - 96#64 + 48#64) 24 ∗
           ptsTo (rb0.sp - 96#64 + 32#64 + 32#64 + 8#64) .full (leBytes64 0#64)) ⊢
          RustBTreeIntoIterInitAt block L ord keyRep valRep (rb0.sp - 96#64 + 8#64) .empty := by
        dsimp only [RustBTreeIntoIterInitAt, RustBTreeLazyHandleInitAt, ptsToU64]
        refine pure_sepConj_intro_left ⟨hiterNz, hiterAl, hiterBnd, hrootInv⟩ ?_
        have ha1 : (rb0.sp - 96#64 + 8#64) + 8#64 = rb0.sp - 96#64 + 16#64 := by bv_omega
        have ha3 : (rb0.sp - 96#64 + 8#64) + 32#64 + 8#64 = rb0.sp - 96#64 + 48#64 := by bv_omega
        have ha2 : (rb0.sp - 96#64 + 8#64) + 32#64 = rb0.sp - 96#64 + 32#64 + 8#64 := by bv_omega
        have ha4 : (rb0.sp - 96#64 + 8#64) + 64#64 = rb0.sp - 96#64 + 32#64 + 32#64 + 8#64 := by bv_omega
        rw [ha1, ha3, ha2, ha4]; sep_perm
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
          ((ptsTo (rb0.sp - 96#64 + 8#64) .full (leBytes64 0#64) ∗
            ptsToUninit (rb0.sp - 96#64 + 16#64) 24 ∗
            ptsTo (rb0.sp - 96#64 + 32#64 + 8#64) .full (leBytes64 0#64) ∗
            ptsToUninit (rb0.sp - 96#64 + 48#64) 24 ∗
            ptsTo (rb0.sp - 96#64 + 32#64 + 32#64 + 8#64) .full (leBytes64 0#64)) ∗ _))
          (sepConj_mono_left _ hfold)) ?_
      sym_call hcall
      sym_steps to 0x50; sym_stack_free
      have hsub : iterDropStackNeed + 96 - 96 + 96 = iterDropStackNeed + 96 := by omega
      rw [hsub]
      refine reaches_bupd_tail4 (ptsToU64_hdr_empty_to_uninit24 rb0.x0 0#64 0#64) ?_
      sym_ret
  | root h t =>
      dsimp only
      apply reaches_exists_4th_bt; intro rootPtr
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
          (RustBTreeNodeAt block L keyRep valRep rootPtr 0#64 none t ∗ _))
          (sepConj_mono_left _ (rustBTreeNodeAt_ptr_ne_zero block L keyRep valRep rootPtr 0#64 none t))) ?_
      refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hrootNz => ?_)
      refine Reaches.mono_pre (by sep_perm) ?_
      sym_stack_alloc 96
      have ⟨hiterNz, hiterAl, hiterBnd⟩ := sp96_iter_ptr_props hsp (by omega)
      norm_regs
      sym_steps to 0x10
      sym_branch hbr
      · exact False.elim (hrootNz (beq_iff_eq.mp hbr))
      · sym_steps to 0x44
        have hcall :
            AbiCallOk onExit
              (pl.callTarget btreeMapDropCanonAtom.id 68 (.sym btreeTplTargetSym false)) ctx
              (btreeIntoIterDropSpec block L ord keyRep valRep poolBefore poolAfter
                iterDropStackNeed (rb0.sp - 96#64 + 8#64) (.root h t)) := by
          have hct :
              pl.callTarget btreeMapDropCanonAtom.id 68 (.sym btreeTplTargetSym false) =
                pl.symAddr btreeTplTargetSym := by
            simp [LinkPlacement.callTarget, hven]
          rw [hct]; exact hiter (rb0.sp - 96#64 + 8#64)
        have h1eq : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
        have hfold :
            (ptsTo (rb0.sp - 96#64 + 8#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
             ptsTo (rb0.sp - 96#64 + 16#64) .full (leBytes64 0#64 ++ leBytes64 rootPtr) ∗
             ptsTo (rb0.sp - 96#64 + 32#64) .full (leBytes64 (BitVec.ofNat 64 h)) ∗
             ptsTo (rb0.sp - 96#64 + 32#64 + 8#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
             ptsTo (rb0.sp - 96#64 + 48#64) .full (leBytes64 0#64 ++ leBytes64 rootPtr) ∗
             ptsTo (rb0.sp - 96#64 + 32#64 + 32#64) .full (leBytes64 (BitVec.ofNat 64 h)) ∗
             ptsTo (rb0.sp - 96#64 + 32#64 + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
             RustBTreeNodeAt block L keyRep valRep rootPtr 0#64 none t) ⊢
            RustBTreeIntoIterInitAt block L ord keyRep valRep (rb0.sp - 96#64 + 8#64) (.root h t) := by
          have hlen16 : (leBytes64 0#64).length + (leBytes64 rootPtr).length ≤ 2 ^ 64 := by
            simp [leBytes64]
          rw [h1eq, ptsTo_append hlen16, ptsTo_append hlen16]
          dsimp only [RustBTreeIntoIterInitAt, RustBTreeLazyHandleInitAt, ptsToU64]
          refine pure_sepConj_intro_left ⟨hiterNz, hiterAl, hiterBnd, hrootInv⟩ ?_
          refine Entails.trans ?_ (sepExists_intro _ rootPtr)
          have hlen8 : (leBytes64 0#64).length = 8 := by decide
          rw [hlen8]
          have ha1 : (rb0.sp - 96#64 + 8#64) + 8#64 = rb0.sp - 96#64 + 16#64 := by bv_omega
          have ha2 : (rb0.sp - 96#64 + 8#64) + 16#64 = rb0.sp - 96#64 + 16#64 + 8#64 := by bv_omega
          have ha3 : (rb0.sp - 96#64 + 8#64) + 24#64 = rb0.sp - 96#64 + 32#64 := by bv_omega
          have ha5 : (rb0.sp - 96#64 + 8#64) + 32#64 + 8#64 = rb0.sp - 96#64 + 48#64 := by bv_omega
          have ha6 : (rb0.sp - 96#64 + 8#64) + 32#64 + 16#64 = rb0.sp - 96#64 + 48#64 + 8#64 := by bv_omega
          have ha7 : (rb0.sp - 96#64 + 8#64) + 32#64 + 24#64 = rb0.sp - 96#64 + 32#64 + 32#64 := by bv_omega
          have ha4 : (rb0.sp - 96#64 + 8#64) + 32#64 = rb0.sp - 96#64 + 32#64 + 8#64 := by bv_omega
          have ha8 : (rb0.sp - 96#64 + 8#64) + 64#64 = rb0.sp - 96#64 + 32#64 + 32#64 + 8#64 := by bv_omega
          rw [ha1, ha2, ha3, ha5, ha6, ha7, ha4, ha8]; sep_perm
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢
            ((ptsTo (rb0.sp - 96#64 + 8#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
              ptsTo (rb0.sp - 96#64 + 16#64) .full (leBytes64 0#64 ++ leBytes64 rootPtr) ∗
              ptsTo (rb0.sp - 96#64 + 32#64) .full (leBytes64 (BitVec.ofNat 64 h)) ∗
              ptsTo (rb0.sp - 96#64 + 32#64 + 8#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
              ptsTo (rb0.sp - 96#64 + 48#64) .full (leBytes64 0#64 ++ leBytes64 rootPtr) ∗
              ptsTo (rb0.sp - 96#64 + 32#64 + 32#64) .full (leBytes64 (BitVec.ofNat 64 h)) ∗
              ptsTo (rb0.sp - 96#64 + 32#64 + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
              RustBTreeNodeAt block L keyRep valRep rootPtr 0#64 none t) ∗ _))
            (sepConj_mono_left _ hfold)) ?_
        sym_call hcall
        sym_steps to 0x50; sym_stack_free
        have hsub : iterDropStackNeed + 96 - 96 + 96 = iterDropStackNeed + 96 := by omega
        rw [hsub]
        refine reaches_bupd_tail4
          (Entails.trans (by sep_perm :
            (ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 h) ∗
             ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 t.size) ∗
             ptsToU64 rb0.x0 .full rootPtr) ⊢
            (ptsToU64 rb0.x0 .full rootPtr ∗
             ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 h) ∗
             ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 t.size)))
            (ptsToU64_hdr3_to_uninit24 rb0.x0 rootPtr (BitVec.ofNat 64 h) (BitVec.ofNat 64 t.size))) ?_
        sym_ret

/-- Verified `AbiCallOk` template for any carved 84-byte `<BTreeMap<K, V> as Drop>::drop` atom. -/
theorem btree_map_drop_template_atom_ok {K V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {intoIterDropTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeMapDropAtomOk intoIterDropTarget atom)
    (hndef : pl.isUndefWeakTarget intoIterDropTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (poolBefore poolAfter : SepProp) (iterDropStackNeed : Nat)
    (mapPtr : BitVec 64) (root : BTreeRoot K V)
    (hiter : ∀ iterPtr,
      AbiCallOk onExit (pl.resolveTarget intoIterDropTarget 0) ctx
        (btreeIntoIterDropSpec block L ord keyRep valRep poolBefore poolAfter
          iterDropStackNeed iterPtr root)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMapDropSpec block L ord keyRep valRep poolBefore poolAfter
        iterDropStackNeed mapPtr root) := by
  let pl' := btreeTplPlacement pl btreeMapDropCanonAtom.id atom.id intoIterDropTarget
  have hcode' : ctx ⊢ CodeAtomLoaded btreeMapDropCanonAtom pl' := by
    rw [← btree_tpl_code_eq atom btreeMapDropCanonAtom pl intoIterDropTarget 0x44 .call26 (Or.inl rfl)
      hmatch.align_ok hmatch.bytes_ok hmatch.relocs_ok rfl hndef hven]
    exact hcode
  have haddr : pl'.atomAddr btreeMapDropCanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', btreeTplPlacement]
  have hsym : pl'.symAddr btreeTplTargetSym = pl.resolveTarget intoIterDropTarget 0 := by
    simp [pl', btreeTplPlacement]
  rw [← haddr]
  exact btree_map_drop_canon_ok block L ord keyRep valRep poolBefore poolAfter
    iterDropStackNeed mapPtr root (fun _ => rfl) hcode' (by simpa [hsym] using hiter)

/-- ProofLib V2 `FnSpecAt` lift of `btree_map_drop_template_atom_ok`. -/
theorem btree_map_drop_template_fn_spec {K V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {intoIterDropTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeMapDropAtomOk intoIterDropTarget atom)
    (hndef : pl.isUndefWeakTarget intoIterDropTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (poolBefore poolAfter : SepProp) (iterDropStackNeed : Nat)
    (mapPtr : BitVec 64) (root : BTreeRoot K V)
    (hiter : ∀ iterPtr,
      AbiCallOk onExit (pl.resolveTarget intoIterDropTarget 0) ctx
        (btreeIntoIterDropSpec block L ord keyRep valRep poolBefore poolAfter
          iterDropStackNeed iterPtr root)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (CallSpec.ofAbiSpec (CallSig.c 1 0 (iterDropStackNeed + 96))
        (btreeMapDropSpec block L ord keyRep valRep poolBefore poolAfter
          iterDropStackNeed mapPtr root)) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (btree_map_drop_template_atom_ok hmatch hndef hven hcode block L ord keyRep valRep
      poolBefore poolAfter iterDropStackNeed mapPtr root hiter)
    (fun _ => rfl) (fun _ _ => rfl)

/-- `DropAtomContract` adapter for `<BTreeMap<K, V> as Drop>::drop`, enabling nested container
    drops such as `Vec<BTreeMap<K, V>>` or `BTreeMap<K1, BTreeMap<K2, V>>` via
    `reaches_iter_drop_elems_of_contract` and `reaches_btree_drop_of_contract`. -/
theorem btree_map_drop_to_dropContract {K V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {intoIterDropTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeMapDropAtomOk intoIterDropTarget atom)
    (hndef : pl.isUndefWeakTarget intoIterDropTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (pool : SepProp) (iterDropStackNeed : Nat)
    (hiter : ∀ iterPtr root,
      AbiCallOk onExit (pl.resolveTarget intoIterDropTarget 0) ctx
        (btreeIntoIterDropSpec block L ord keyRep valRep pool pool iterDropStackNeed iterPtr root)) :
    DropAtomContract 24 (RustBTreeAt block L ord keyRep valRep)
      onExit ctx (pl.atomAddr atom.id) pool (iterDropStackNeed + 96) where
  call_ok mapPtr root :=
    btree_map_drop_template_atom_ok hmatch hndef hven hcode block L ord keyRep valRep
      pool pool iterDropStackNeed mapPtr root (fun iterPtr => hiter iterPtr root)

/-! ## 4. Template 3: Non-`Drop` `drop_glue<btree::set::IntoIter<T>>` (`64` B, 16 insns) -/

/-- Canonical 16-word non-`Drop` `drop_glue<btree::set::IntoIter<T>>` (`64` B). -/
@[expose] def btreeSetIntoIterDropTemplateWords : List (BitVec 32) :=
  [ 0xd10103ff#32, 0xa9027bfd#32, 0xf9001bf3#32, 0x910083fd#32,
    0xaa0003f3#32, 0x910023e8#32, 0x94000000#32, 0xf94007e8#32,
    0xb4000088#32, 0x910023e8#32, 0xaa1303e0#32, 0x17fffffb#32,
    0xa9427bfd#32, 0xf9401bf3#32, 0x910103ff#32, 0xd65f03c0#32 ]

@[expose] def btreeSetIntoIterDropTemplateBytes : List (BitVec 8) :=
  btreeWordsToBytes btreeSetIntoIterDropTemplateWords

/-- Shape-matching predicate for a carved 64-byte non-`Drop` `drop_glue<btree::set::IntoIter<T>>` atom. -/
structure BTreeSetIntoIterDropAtomOk (dyingNextTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by rfl
  bytes_ok : atom.bytes = btreeSetIntoIterDropTemplateBytes := by decide
  relocs_ok : atom.relocs =
    [ { offset := 0x18, kind := .call26, target := dyingNextTarget, addend := 0 } ] := by rfl

/-- AAPCS64 `sret` step contract for `IntoIter::dying_next` (`x0 = iterPtr`, `x8 = outPtr`,
    24-byte `Option<Handle>` slot):
    - On `rem = []`: writes `0#64` to `[outPtr]` and transitions `iterInv []` to `doneInv`.
    - On `rem = _ :: rest`: writes a non-zero pointer to `[outPtr]` and advances `iterInv` to `rest`. -/
@[expose] def btreeDyingNextStepSpec {T : Type}
    (iterInv : List T → SepProp) (doneInv : SepProp) (stackNeed : Nat)
    (iterPtr outPtr : BitVec 64) (rem : List T) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = iterPtr ∧ rb.x8 = outPtr⌝ ∗
    ptsToUninit outPtr 24 ∗
    iterInv rem
  post := fun _ _ =>
    match rem with
    | [] =>
        ptsToU64 outPtr .full 0#64 ∗ ptsToUninit (outPtr + 8#64) 16 ∗ doneInv
    | _ :: rest =>
        (∃ₛ tag : BitVec 64, ⌜tag ≠ 0#64⌝ ∗ ptsToU64 outPtr .full tag) ∗
        ptsToUninit (outPtr + 8#64) 16 ∗ iterInv rest

#derive_abi_frames btreeDyingNextStepSpec

/-- AAPCS64 `AbiSpec` for non-`Drop` `drop_glue<btree::set::IntoIter<T>>`. -/
@[expose] def btreeSetIntoIterDropSpec {T : Type}
    (iterInv : List T → SepProp) (doneInv : SepProp) (dyingNextStackNeed : Nat)
    (iterPtr : BitVec 64) (rem : List T) : AbiSpec where
  stackNeed := dyingNextStackNeed + 64
  pre := fun rb => ⌜rb.x0 = iterPtr⌝ ∗ iterInv rem
  post := fun _ _ => doneInv

private def btreeSetIntoIterDropCanonAtom : CodeAtom where
  id := ⟨"__ruststd_btree_tpl", 2⟩
  debugName := ".text.btree_set_into_iter_drop_template"
  align := 4
  bytes := btreeSetIntoIterDropTemplateBytes
  relocs :=
    [ { offset := 0x18, kind := .call26, target := .sym btreeTplTargetSym false, addend := 0 } ]

private theorem ptsToU64_uninit16_to_uninit24 (p v : BitVec 64) :
    (ptsToU64 p .full v ∗ ptsToUninit (p + 8#64) 16) ⊢ |==> ptsToUninit p 24 := by
  have h0 := AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full p v
  refine Entails.trans (bupd_sepConj_both h0 (bupd_intro _)) ?_
  exact bupd_mono (AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (by bv_omega) rfl)

private theorem reaches_bupd_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B R : SepProp} {post : BitVec 64 → SepProp}
    (hupd : A ⊢ |==> B) (hcont : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc (A ∗ R) post :=
  Reaches.bupd_in_pre (Pre := R) (by sep_perm) hupd (Reaches.mono_pre (by sep_perm) hcont)

private theorem reaches_pure_3rd_bt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B R : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (A ∗ B ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ (⌜P⌝ ∗ R)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun hp =>
    Reaches.mono_pre (by sep_perm) (h hp))

private theorem reaches_pure_4th_nest_bt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C Q R : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (A ∗ B ∗ C ∗ Q ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ Q) ∗ R) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun hp =>
    Reaches.mono_pre (by sep_perm) (h hp))

private theorem entails_step_loop_bt {rb : MachineRegs} {P : MachineRegs → Prop} {A C R1 R2 : SepProp}
    (hp : P rb) (hperm : (A ∗ R1) ⊢ R2) :
    (A ∗ C ∗ regsOwn rb ∗ R1) ⊢ (∃ₛ rb', regsOwn rb' ∗ ⌜P rb'⌝ ∗ R2) :=
  Entails.trans (sepConj_mono_right _ (sepConj_elim_right _ _))
    (Entails.trans (by sep_perm : (A ∗ regsOwn rb ∗ R1) ⊢ (regsOwn rb ∗ (A ∗ R1)))
      (Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left hp hperm))
        (sepExists_intro (fun rb' => regsOwn rb' ∗ ⌜P rb'⌝ ∗ R2) rb)))

private theorem reaches_enter_loop_bt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R1 R2 : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : R1 ⊢ R2) (h : Reaches onExit pc (C ∗ regsOwn rb ∗ R2) post) :
    Reaches onExit pc (C ∗ regsOwn rb ∗ R1) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) h

private theorem reaches_enter_loop_ab_bt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R1 R2 : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : (A ∗ B ∗ R1) ⊢ R2) (h : Reaches onExit pc (C ∗ regsOwn rb ∗ R2) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ regsOwn rb ∗ R1) post :=
  Reaches.mono_pre
    (Entails.trans
      (by sep_perm : (A ∗ B ∗ C ∗ regsOwn rb ∗ R1) ⊢ (C ∗ regsOwn rb ∗ (A ∗ B ∗ R1)))
      (sepConj_mono_right _ (sepConj_mono_right _ hperm)))
    h

private theorem btree_set_into_iter_drop_canon_ok {T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (iterInv : List T → SepProp) (doneInv : SepProp) (dyingNextStackNeed : Nat)
    (iterPtr : BitVec 64) (rem : List T)
    (hven : ∀ off, pl.veneerAt btreeSetIntoIterDropCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded btreeSetIntoIterDropCanonAtom pl)
    (hnext : ∀ (outPtr : BitVec 64) (xs : List T),
      AbiCallOk onExit (pl.symAddr btreeTplTargetSym) ctx
        (btreeDyingNextStepSpec iterInv doneInv dyingNextStackNeed iterPtr outPtr xs)) :
    AbiCallOk onExit (pl.atomAddr btreeSetIntoIterDropCanonAtom.id) ctx
      (btreeSetIntoIterDropSpec iterInv doneInv dyingNextStackNeed iterPtr rem) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [btreeSetIntoIterDropSpec]
  apply reaches_pure_4th_bt; intro hx0; subst hx0
  sym_stack_alloc 64
  norm_regs
  sym_steps to 0x18
  let outPtr : BitVec 64 := rb0.sp - 64#64 + 8#64
  let savedRegs : SepProp :=
    ptsToUninit (rb0.sp - 64#64) 8 ∗
    ptsTo (rb0.sp - 64#64 + 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo (rb0.sp - 64#64 + 48#64) .full (leBytes64 rb0.x19) ∗
    ptsToUninit (rb0.sp - 64#64 + 48#64 + 8#64) 8
  let loopInv : List T → MachineRegs → SepProp := fun xs rb =>
    ⌜rb.x0 = rb0.x0 ∧ rb.x8 = outPtr ∧ rb.x19 = rb0.x0 ∧
      rb.sp = rb0.sp - 64#64 ∧ rb.x29 = rb0.sp - 64#64 + 32#64 ∧
      rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧
      rb.x28 = rb0.x28 ∧
      rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
      rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
      rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
      rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
      rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
      rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
      rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
      rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64⌝ ∗
    StackBelow (rb0.sp - 64#64) dyingNextStackNeed ∗
    ptsToUninit outPtr 24 ∗
    savedRegs ∗
    iterInv xs
  have hcallOk : ∀ xs,
      AbiCallOk onExit
        (pl.callTarget btreeSetIntoIterDropCanonAtom.id 24 (.sym btreeTplTargetSym false)) ctx
        (btreeDyingNextStepSpec iterInv doneInv dyingNextStackNeed rb0.x0 outPtr xs) := by
    intro xs
    have hct :
        pl.callTarget btreeSetIntoIterDropCanonAtom.id 24 (.sym btreeTplTargetSym false) =
          pl.symAddr btreeTplTargetSym := by
      simp [LinkPlacement.callTarget, hven]
    rw [hct]; exact hnext outPtr xs
  have hsp16_sub : (rb0.sp - 64#64).toNat % 16 = 0 := by
    have hlt := rb0.sp.isLt; bv_omega
  have hloop := reaches_iter_for_each onExit
    (pl.atomAddr btreeSetIntoIterDropCanonAtom.id + 24#64) ctx loopInv
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp (dyingNextStackNeed + 64) ∗ doneInv)
    (by
      intro rb
      dsimp only [loopInv, savedRegs]
      apply reaches_pure_3rd_bt; intro hrb
      rcases hrb with ⟨hx0, hx8, hx19, hspEq, hx29, hx20, hx21, hx22, hx23, hx24, hx25, hx26,
        hx27, hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      have hsp16 : rb.sp.toNat % 16 = 0 := by rw [hspEq]; exact hsp16_sub
      have hcall0 := hcallOk []
      refine Reaches.mono_pre (by rw [← hspEq]; sep_perm) ?_
      sym_call hcall0
      rw [hspEq]
      sym_steps to 0x20
      sym_branch
      sym_steps to 0x3c
      refine Reaches.mono_pre (by sep_perm : _ ⊢
        ((ptsToU64 outPtr .full 0#64 ∗ ptsToUninit (outPtr + 8#64) 16) ∗ _)) ?_
      refine reaches_bupd_pull (ptsToU64_uninit16_to_uninit24 outPtr 0#64) ?_
      have hd8 := hcs.d8_eq.trans hv8
      have hd9 := hcs.d9_eq.trans hv9
      have hd10 := hcs.d10_eq.trans hv10
      have hd11 := hcs.d11_eq.trans hv11
      have hd12 := hcs.d12_eq.trans hv12
      have hd13 := hcs.d13_eq.trans hv13
      have hd14 := hcs.d14_eq.trans hv14
      have hd15 := hcs.d15_eq.trans hv15
      sym_stack_free
      sym_ret)
    (by
      intro x rest rb
      dsimp only [loopInv, savedRegs]
      apply reaches_pure_3rd_bt; intro hrb
      rcases hrb with ⟨hx0, hx8, hx19, hspEq, hx29, hx20, hx21, hx22, hx23, hx24, hx25, hx26,
        hx27, hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      have hsp16 : rb.sp.toNat % 16 = 0 := by rw [hspEq]; exact hsp16_sub
      have hcallx := hcallOk (x :: rest)
      refine Reaches.mono_pre (by rw [← hspEq]; sep_perm) ?_
      sym_call hcallx
      apply reaches_exists_4th_bt; intro tag
      apply reaches_pure_4th_nest_bt; intro htagNz
      rw [hspEq]
      sym_steps to 0x20
      sym_branch hbr
      · exact False.elim (htagNz (beq_iff_eq.mp hbr))
      · sym_steps to 0x18
        refine Reaches.mono_pre (by sep_perm : _ ⊢
          ((ptsToU64 outPtr .full tag ∗ ptsToUninit (outPtr + 8#64) 16) ∗ _)) ?_
        refine reaches_bupd_pull (ptsToU64_uninit16_to_uninit24 outPtr tag) ?_
        refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
        refine entails_step_loop_bt ?_ (by sep_perm)
        refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hcs.d8_eq.trans hv8, hcs.d9_eq.trans hv9, hcs.d10_eq.trans hv10,
          hcs.d11_eq.trans hv11, hcs.d12_eq.trans hv12, hcs.d13_eq.trans hv13,
          hcs.d14_eq.trans hv14, hcs.d15_eq.trans hv15⟩
        all_goals (first | assumption | simp_all [CalleeSavedPreserved, CalleeSavedPreservedFor]) )
    rem
  have hsub : dyingNextStackNeed + 64 - 64 = dyingNextStackNeed := by omega
  rw [hsub]
  have hsplit32 :
      ptsToUninit (rb0.sp - 64#64) 32 =
        (ptsToUninit (rb0.sp - 64#64) 8 ∗ ptsToUninit (rb0.sp - 64#64 + 8#64) 24) :=
    ptsToUninit_split (rb0.sp - 64#64) 8 24 (by omega)
  rw [hsplit32]
  refine reaches_enter_loop_bt ?_ (hloop _)
  dsimp only [loopInv, savedRegs, outPtr]
  refine pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by sep_perm)

/-- Verified `AbiCallOk` template for any carved 64-byte non-`Drop`
    `drop_glue<btree::set::IntoIter<T>>` atom. -/
theorem btree_set_into_iter_drop_template_atom_ok {T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dyingNextTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeSetIntoIterDropAtomOk dyingNextTarget atom)
    (hndef : pl.isUndefWeakTarget dyingNextTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (iterInv : List T → SepProp) (doneInv : SepProp) (dyingNextStackNeed : Nat)
    (iterPtr : BitVec 64) (rem : List T)
    (hnext : ∀ (outPtr : BitVec 64) (xs : List T),
      AbiCallOk onExit (pl.resolveTarget dyingNextTarget 0) ctx
        (btreeDyingNextStepSpec iterInv doneInv dyingNextStackNeed iterPtr outPtr xs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeSetIntoIterDropSpec iterInv doneInv dyingNextStackNeed iterPtr rem) := by
  let pl' := btreeTplPlacement pl btreeSetIntoIterDropCanonAtom.id atom.id dyingNextTarget
  have hcode' : ctx ⊢ CodeAtomLoaded btreeSetIntoIterDropCanonAtom pl' := by
    rw [← btree_tpl_code_eq atom btreeSetIntoIterDropCanonAtom pl dyingNextTarget 0x18 .call26
      (Or.inl rfl) hmatch.align_ok hmatch.bytes_ok hmatch.relocs_ok rfl hndef hven]
    exact hcode
  have haddr : pl'.atomAddr btreeSetIntoIterDropCanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', btreeTplPlacement]
  have hsym : pl'.symAddr btreeTplTargetSym = pl.resolveTarget dyingNextTarget 0 := by
    simp [pl', btreeTplPlacement]
  rw [← haddr]
  exact btree_set_into_iter_drop_canon_ok iterInv doneInv dyingNextStackNeed iterPtr rem
    (fun _ => rfl) hcode' (by simpa [hsym] using hnext)

/-- ProofLib V2 `FnSpecAt` lift of `btree_set_into_iter_drop_template_atom_ok`. -/
theorem btree_set_into_iter_drop_template_fn_spec {T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dyingNextTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeSetIntoIterDropAtomOk dyingNextTarget atom)
    (hndef : pl.isUndefWeakTarget dyingNextTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (iterInv : List T → SepProp) (doneInv : SepProp) (dyingNextStackNeed : Nat)
    (iterPtr : BitVec 64) (rem : List T)
    (hnext : ∀ (outPtr : BitVec 64) (xs : List T),
      AbiCallOk onExit (pl.resolveTarget dyingNextTarget 0) ctx
        (btreeDyingNextStepSpec iterInv doneInv dyingNextStackNeed iterPtr outPtr xs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (CallSpec.ofAbiSpec (CallSig.c 1 0 (dyingNextStackNeed + 64))
        (btreeSetIntoIterDropSpec iterInv doneInv dyingNextStackNeed iterPtr rem)) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (btree_set_into_iter_drop_template_atom_ok hmatch hndef hven hcode iterInv doneInv
      dyingNextStackNeed iterPtr rem hnext)
    (fun _ => rfl) (fun _ _ => rfl)

/-! ## 5. Template 4: `drop_glue<BTreeSet<T>>` (`96` B, 24 insns, non-`Drop` `T`) -/

/-- Exact 24 AArch64 instruction words (`96` bytes) emitted by `rustc` for non-`Drop`
    `core::ptr::drop_in_place<alloc::collections::btree::set::BTreeSet<T>>` (zero immediates
    dependent on `T`; single `.call26` reloc at offset `0x48` targeting `IntoIter::dying_next`). -/
@[expose] def btreeSetDropTemplateWords : List (BitVec 32) :=
  [ 0xd101c3ff#32, 0xa9067bfd#32, 0x910183fd#32, 0xf9400009#32,
    0xb4000109#32, 0xa940a00a#32, 0xa900a7ff#32, 0xa902a7ff#32,
    0x52800029#32, 0xf9000fea#32, 0xf9001fea#32, 0x14000002#32,
    0xaa1f03e8#32, 0xf90003e9#32, 0xf90013e9#32, 0xf90023e8#32,
    0xd10063a8#32, 0x910003e0#32, 0x94000000#32, 0xf85e83a8#32,
    0xb5ffff88#32, 0xa9467bfd#32, 0x9101c3ff#32, 0xd65f03c0#32 ]

/-- Byte sequence for `btreeSetDropTemplateWords` (`96` bytes). -/
@[expose] def btreeSetDropTemplateBytes : List (BitVec 8) :=
  btreeWordsToBytes btreeSetDropTemplateWords

/-- Structural matcher for a carved 96-byte non-`Drop` `drop_glue<BTreeSet<T>>` atom
    calling `dyingNextTarget` at offset `0x48`. -/
structure BTreeSetDropAtomOk (dyingNextTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4
  bytes_ok : atom.bytes = btreeSetDropTemplateBytes
  relocs_ok : atom.relocs =
    [ { offset := 0x48, kind := .call26, target := dyingNextTarget, addend := 0 } ]

/-- AAPCS64 `AbiSpec` for non-`Drop` `drop_glue<BTreeSet<T>>` over `RustBTreeSetAt`. -/
@[expose] def btreeSetDropSpec {K : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp)
    (poolBefore poolAfter : SepProp) (dyingNextStackNeed : Nat)
    (setPtr : BitVec 64) (root : BTreeRoot K Unit) : AbiSpec where
  stackNeed := dyingNextStackNeed + 112
  pre := fun rb =>
    ⌜rb.x0 = setPtr⌝ ∗
    RustBTreeSetAt block L ord keyRep setPtr root ∗
    poolBefore
  post := fun _ _ =>
    ptsToUninit setPtr 24 ∗ poolAfter

private def btreeSetDropCanonAtom : CodeAtom where
  id := ⟨"__ruststd_btree_tpl", 3⟩
  debugName := ".text.btree_set_drop_template"
  align := 4
  bytes := btreeSetDropTemplateBytes
  relocs :=
    [ { offset := 0x48, kind := .call26, target := .sym btreeTplTargetSym false, addend := 0 } ]

private theorem stackBelow_bound_bt (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  dsimp only [StackBelow, StackBelowG]
  exact pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

private theorem reaches_stackBelow_bound_bt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sp : BitVec 64} {cap : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : cap ≤ sp.toNat → Reaches onExit pc (StackBelow sp cap ∗ R) post) :
    Reaches onExit pc (StackBelow sp cap ∗ R) post := by
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left R (stackBelow_bound_bt sp cap)) (by sep_perm)) ?_
  exact Reaches.pure_left fun hle => Reaches.mono_pre (by sep_perm) (h hle)

private theorem reaches_exists_5th_bt {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D R : SepProp} {P : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ P x ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (∃ₛ x, P x) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ C ∗ D ∗ (∃ₛ x, P x) ∗ R) ⊢ ((∃ₛ x, P x) ∗ (A ∗ B ∗ C ∗ D ∗ R))) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun x => ?_
  exact Reaches.mono_pre (by sep_perm) (h x)

private theorem sp112_iter_ptr_props {sp : BitVec 64} {rem : Nat}
    (hsp : sp.toNat % 16 = 0) (hbnd : 112 ≤ sp.toNat) (hpos : 0 < rem)
    (hrem : rem ≤ (sp - 112#64).toNat) :
    (sp - 112#64) ≠ 0#64 ∧
    (sp - 112#64).toNat % 8 = 0 ∧
    (sp - 112#64).toNat + 72 ≤ 2 ^ 64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have h1 : (sp - 112#64).toNat = sp.toNat - 112 := by bv_omega
  refine ⟨?_, ?_, ?_⟩
  · intro heq; have h0 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h0; omega
  · rw [h1]; omega
  · rw [h1]; omega

private theorem ptsToU64_3_to_uninit24 (p v0 v1 v2 : BitVec 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1 ∗ ptsToU64 (p + 16#64) .full v2) ⊢
      |==> ptsToUninit p 24 := by
  have h0 := AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full p v0
  have h1 := AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full (p + 8#64) v1
  have h2 := AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full (p + 16#64) v2
  have h12 : (ptsToU64 (p + 8#64) .full v1 ∗ ptsToU64 (p + 16#64) .full v2) ⊢
      |==> ptsToUninit (p + 8#64) 16 := by
    refine Entails.trans (bupd_sepConj_both h1 h2) ?_
    exact bupd_mono (AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (by bv_omega) rfl)
  refine Entails.trans (bupd_sepConj_both h0 h12) ?_
  exact bupd_mono (AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails (by bv_omega) rfl)

private theorem btree_set_drop_canon_ok {K α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp)
    (iterInv : BitVec 64 → List α → SepProp)
    (poolBefore poolAfter : SepProp) (dyingNextStackNeed : Nat)
    (hsn : 0 < dyingNextStackNeed)
    (setPtr : BitVec 64) (root : BTreeRoot K Unit) (rem0 : List α)
    (hven : ∀ off, pl.veneerAt btreeSetDropCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded btreeSetDropCanonAtom pl)
    (hinit : ∀ iterPtr,
      (RustBTreeIntoIterInitAt block L ord keyRep (fun _ _ => emp) iterPtr root ∗ poolBefore) ⊢
        iterInv iterPtr rem0)
    (hnext : ∀ (iterPtr outPtr : BitVec 64) (xs : List α),
      AbiCallOk onExit (pl.symAddr btreeTplTargetSym) ctx
        (btreeDyingNextStepSpec (iterInv iterPtr)
          (ptsToUninit iterPtr 72 ∗ poolAfter) dyingNextStackNeed iterPtr outPtr xs)) :
    AbiCallOk onExit (pl.atomAddr btreeSetDropCanonAtom.id) ctx
      (btreeSetDropSpec block L ord keyRep poolBefore poolAfter
        dyingNextStackNeed setPtr root) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [btreeSetDropSpec]
  unfold RustBTreeSetAt RustBTreeAt
  apply reaches_pure_4th_bt; intro hx0; subst hx0
  refine Reaches.mono_pre (by sep_perm) ?_
  apply reaches_pure_4th_bt; intro ⟨_, _, _, hrootInv⟩
  sym_stack_alloc 112
  have hsub : dyingNextStackNeed + 112 - 112 = dyingNextStackNeed := by omega
  rw [hsub]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ (StackBelow (rb0.sp - 112#64) dyingNextStackNeed ∗ _)) ?_
  apply reaches_stackBelow_bound_bt; intro hremLe
  have ⟨hiterNz, hiterAl, hiterBnd⟩ := sp112_iter_ptr_props hsp (by omega) hsn hremLe
  let iterPtr : BitVec 64 := rb0.sp - 112#64
  let outPtr : BitVec 64 := rb0.sp - 112#64 + 72#64
  let savedFpLr : SepProp :=
    ptsTo (rb0.sp - 112#64 + 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)
  let loopInv : List α → MachineRegs → SepProp := fun xs rb =>
    ⌜rb.sp = iterPtr ∧ rb.x29 = iterPtr + 96#64 ∧
      rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧
      rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧
      rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
      rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
      rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
      rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
      rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
      rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
      rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
      rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
      rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64⌝ ∗
    StackBelow iterPtr dyingNextStackNeed ∗
    ptsToUninit outPtr 24 ∗
    savedFpLr ∗
    ptsToUninit rb0.x0 24 ∗
    iterInv iterPtr xs
  have hcallOk : ∀ xs,
      AbiCallOk onExit
        (pl.callTarget btreeSetDropCanonAtom.id 72 (.sym btreeTplTargetSym false)) ctx
        (btreeDyingNextStepSpec (iterInv iterPtr)
          (ptsToUninit iterPtr 72 ∗ poolAfter) dyingNextStackNeed iterPtr outPtr xs) := by
    intro xs
    have hct :
        pl.callTarget btreeSetDropCanonAtom.id 72 (.sym btreeTplTargetSym false) =
          pl.symAddr btreeTplTargetSym := by
      simp [LinkPlacement.callTarget, hven]
    rw [hct]; exact hnext iterPtr outPtr xs
  have hsp16_sub : iterPtr.toNat % 16 = 0 := by
    have hlt := rb0.sp.isLt; dsimp only [iterPtr]; bv_omega
  have houtAddr : (iterPtr + 96#64) - 24#64 = outPtr := by dsimp only [iterPtr, outPtr]; bv_omega
  have hloop := reaches_iter_for_each onExit
    (pl.atomAddr btreeSetDropCanonAtom.id + 64#64) ctx loopInv
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp (dyingNextStackNeed + 112) ∗ ptsToUninit rb0.x0 24 ∗ poolAfter)
    (by
      intro rb
      dsimp only [loopInv, savedFpLr]
      apply reaches_pure_3rd_bt; intro hrb
      rcases hrb with ⟨hspEq, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26,
        hx27, hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      have hsp16 : rb.sp.toNat % 16 = 0 := by rw [hspEq]; exact hsp16_sub
      have hcall0 := hcallOk []
      sym_steps to 0x48
      rw [hx29, houtAddr, hspEq]
      refine Reaches.mono_pre (by sep_perm) ?_
      sym_call hcall0
      sym_steps to 0x50
      sym_branch
      sym_steps to 0x5c
      refine Reaches.mono_pre (by sep_perm : _ ⊢
        ((ptsToU64 outPtr .full 0#64 ∗ ptsToUninit (outPtr + 8#64) 16) ∗ _)) ?_
      refine reaches_bupd_pull (ptsToU64_uninit16_to_uninit24 outPtr 0#64) ?_
      have hd8 := hcs.d8_eq.trans hv8
      have hd9 := hcs.d9_eq.trans hv9
      have hd10 := hcs.d10_eq.trans hv10
      have hd11 := hcs.d11_eq.trans hv11
      have hd12 := hcs.d12_eq.trans hv12
      have hd13 := hcs.d13_eq.trans hv13
      have hd14 := hcs.d14_eq.trans hv14
      have hd15 := hcs.d15_eq.trans hv15
      dsimp only [iterPtr, outPtr]
      sym_stack_free
      rw [show rb0.sp - 112#64 + 112#64 = rb0.sp by bv_omega]
      sym_ret)
    (by
      intro x rest rb
      dsimp only [loopInv, savedFpLr]
      apply reaches_pure_3rd_bt; intro hrb
      rcases hrb with ⟨hspEq, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26,
        hx27, hx28, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
      have hsp16 : rb.sp.toNat % 16 = 0 := by rw [hspEq]; exact hsp16_sub
      have hcallx := hcallOk (x :: rest)
      sym_steps to 0x48
      rw [hx29, houtAddr, hspEq]
      refine Reaches.mono_pre (by sep_perm) ?_
      sym_call hcallx
      apply reaches_exists_4th_bt; intro tag
      apply reaches_pure_4th_nest_bt; intro htagNz
      sym_steps to 0x50
      sym_branch hbr
      · refine Reaches.mono_pre (by sep_perm : _ ⊢
          ((ptsToU64 outPtr .full tag ∗ ptsToUninit (outPtr + 8#64) 16) ∗ _)) ?_
        refine reaches_bupd_pull (ptsToU64_uninit16_to_uninit24 outPtr tag) ?_
        refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
        refine entails_step_loop_bt ?_ (by sep_perm)
        exact ⟨rfl, rfl, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
          hcs.d8_eq.trans hv8, hcs.d9_eq.trans hv9, hcs.d10_eq.trans hv10,
          hcs.d11_eq.trans hv11, hcs.d12_eq.trans hv12, hcs.d13_eq.trans hv13,
          hcs.d14_eq.trans hv14, hcs.d15_eq.trans hv15⟩
      · exact False.elim (htagNz (by simp_all)) )
    rem0
  cases root with
  | empty =>
      dsimp only
      norm_regs
      sym_steps to 0x10
      sym_branch
      sym_steps to 0x40
      have hfold :
          (ptsTo (rb0.sp - 112#64) .full (leBytes64 0#64) ∗
           ptsToUninit (rb0.sp - 112#64 + 8#64) 24 ∗
           ptsTo (rb0.sp - 112#64 + 32#64) .full (leBytes64 0#64) ∗
           ptsToUninit (rb0.sp - 112#64 + 8#64 + 32#64) 24 ∗
           ptsTo (rb0.sp - 112#64 + 64#64) .full (leBytes64 0#64)) ⊢
          RustBTreeIntoIterInitAt block L ord keyRep (fun _ (_ : Unit) => emp) iterPtr
            (.empty : BTreeRoot K Unit) := by
        dsimp only [RustBTreeIntoIterInitAt, RustBTreeLazyHandleInitAt, ptsToU64, iterPtr]
        refine pure_sepConj_intro_left ⟨hiterNz, hiterAl, hiterBnd, hrootInv⟩ ?_
        have ha1 : (rb0.sp - 112#64) + 32#64 + 8#64 = rb0.sp - 112#64 + 8#64 + 32#64 := by bv_omega
        rw [ha1]; sep_perm
      refine Reaches.mono_pre (by sep_perm : _ ⊢
        ((ptsToU64 rb0.x0 .full 0#64 ∗ ptsToUninit (rb0.x0 + 8#64) 8 ∗
          ptsToU64 (rb0.x0 + 16#64) .full 0#64) ∗ _)) ?_
      refine reaches_bupd_pull (ptsToU64_hdr_empty_to_uninit24 rb0.x0 0#64 0#64) ?_
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
          (((ptsTo (rb0.sp - 112#64) .full (leBytes64 0#64) ∗
             ptsToUninit (rb0.sp - 112#64 + 8#64) 24 ∗
             ptsTo (rb0.sp - 112#64 + 32#64) .full (leBytes64 0#64) ∗
             ptsToUninit (rb0.sp - 112#64 + 8#64 + 32#64) 24 ∗
             ptsTo (rb0.sp - 112#64 + 64#64) .full (leBytes64 0#64)) ∗ poolBefore) ∗ _))
          (sepConj_mono_left _ (Entails.trans (sepConj_mono_left poolBefore hfold) (hinit iterPtr)))) ?_
      refine reaches_enter_loop_ab_bt ?_ (hloop _)
      dsimp only [loopInv, savedFpLr, iterPtr, outPtr]
      refine pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
      rw [show rb0.sp - 112#64 + 8#64 + 32#64 + 32#64 = rb0.sp - 112#64 + 72#64 by bv_omega]
      sep_perm
  | root h t =>
      dsimp only
      apply reaches_exists_5th_bt; intro rootPtr
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
          (RustBTreeNodeAt block L keyRep (fun _ _ => emp) rootPtr 0#64 none t ∗ _))
          (sepConj_mono_left _
            (rustBTreeNodeAt_ptr_ne_zero block L keyRep (fun _ _ => emp) rootPtr 0#64 none t))) ?_
      refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.pure_left fun hrootNz => ?_)
      refine Reaches.mono_pre (by sep_perm) ?_
      norm_regs
      sym_steps to 0x10
      sym_branch hbr
      · exact False.elim (hrootNz (beq_iff_eq.mp hbr))
      · sym_steps to 0x40
        have h1eq : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
        have hfold :
            (ptsTo (rb0.sp - 112#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
             ptsTo (rb0.sp - 112#64 + 8#64) .full (leBytes64 0#64 ++ leBytes64 rootPtr) ∗
             ptsTo (rb0.sp - 112#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 h)) ∗
             ptsTo (rb0.sp - 112#64 + 32#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
             ptsTo (rb0.sp - 112#64 + 40#64) .full (leBytes64 0#64 ++ leBytes64 rootPtr) ∗
             ptsTo (rb0.sp - 112#64 + 56#64) .full (leBytes64 (BitVec.ofNat 64 h)) ∗
             ptsTo (rb0.sp - 112#64 + 64#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
             RustBTreeNodeAt block L keyRep (fun _ _ => emp) rootPtr 0#64 none t) ⊢
            RustBTreeIntoIterInitAt block L ord keyRep (fun _ _ => emp) iterPtr (.root h t) := by
          have hlen16 : (leBytes64 0#64).length + (leBytes64 rootPtr).length ≤ 2 ^ 64 := by
            simp [leBytes64]
          rw [h1eq, ptsTo_append hlen16, ptsTo_append hlen16]
          dsimp only [RustBTreeIntoIterInitAt, RustBTreeLazyHandleInitAt, ptsToU64, iterPtr]
          refine pure_sepConj_intro_left ⟨hiterNz, hiterAl, hiterBnd, hrootInv⟩ ?_
          refine Entails.trans ?_ (sepExists_intro _ rootPtr)
          have hlen8 : (leBytes64 0#64).length = 8 := by decide
          rw [hlen8]
          have ha1 : (rb0.sp - 112#64) + 16#64 = rb0.sp - 112#64 + 8#64 + 8#64 := by bv_omega
          have ha2 : (rb0.sp - 112#64) + 32#64 + 8#64 = rb0.sp - 112#64 + 40#64 := by bv_omega
          have ha3 : (rb0.sp - 112#64) + 32#64 + 16#64 = rb0.sp - 112#64 + 40#64 + 8#64 := by bv_omega
          have ha4 : (rb0.sp - 112#64) + 32#64 + 24#64 = rb0.sp - 112#64 + 56#64 := by bv_omega
          rw [ha1, ha2, ha3, ha4]; sep_perm
        refine Reaches.mono_pre (by sep_perm : _ ⊢
          ((ptsToU64 rb0.x0 .full rootPtr ∗
            ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 h) ∗
            ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 t.size)) ∗ _)) ?_
        refine reaches_bupd_pull (ptsToU64_3_to_uninit24 rb0.x0 rootPtr
          (BitVec.ofNat 64 h) (BitVec.ofNat 64 t.size)) ?_
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢
            (((ptsTo (rb0.sp - 112#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
               ptsTo (rb0.sp - 112#64 + 8#64) .full (leBytes64 0#64 ++ leBytes64 rootPtr) ∗
               ptsTo (rb0.sp - 112#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 h)) ∗
               ptsTo (rb0.sp - 112#64 + 32#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
               ptsTo (rb0.sp - 112#64 + 40#64) .full (leBytes64 0#64 ++ leBytes64 rootPtr) ∗
               ptsTo (rb0.sp - 112#64 + 56#64) .full (leBytes64 (BitVec.ofNat 64 h)) ∗
               ptsTo (rb0.sp - 112#64 + 64#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
               RustBTreeNodeAt block L keyRep (fun _ _ => emp) rootPtr 0#64 none t) ∗ poolBefore) ∗ _))
            (sepConj_mono_left _ (Entails.trans (sepConj_mono_left poolBefore hfold) (hinit iterPtr)))) ?_
        refine reaches_enter_loop_ab_bt ?_ (hloop _)
        dsimp only [loopInv, savedFpLr, iterPtr, outPtr]
        refine pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
        rw [show rb0.sp - 112#64 + 24#64 + 32#64 + 8#64 + 8#64 = rb0.sp - 112#64 + 72#64 by bv_omega]
        sep_perm

/-- Verified `AbiCallOk` template for any carved 96-byte non-`Drop`
    `drop_glue<BTreeSet<T>>` atom. -/
theorem btree_set_drop_template_atom_ok {K α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dyingNextTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeSetDropAtomOk dyingNextTarget atom)
    (hndef : pl.isUndefWeakTarget dyingNextTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp)
    (iterInv : BitVec 64 → List α → SepProp)
    (poolBefore poolAfter : SepProp) (dyingNextStackNeed : Nat)
    (hsn : 0 < dyingNextStackNeed)
    (setPtr : BitVec 64) (root : BTreeRoot K Unit) (rem0 : List α)
    (hinit : ∀ iterPtr,
      (RustBTreeIntoIterInitAt block L ord keyRep (fun _ _ => emp) iterPtr root ∗ poolBefore) ⊢
        iterInv iterPtr rem0)
    (hnext : ∀ (iterPtr outPtr : BitVec 64) (xs : List α),
      AbiCallOk onExit (pl.resolveTarget dyingNextTarget 0) ctx
        (btreeDyingNextStepSpec (iterInv iterPtr)
          (ptsToUninit iterPtr 72 ∗ poolAfter) dyingNextStackNeed iterPtr outPtr xs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeSetDropSpec block L ord keyRep poolBefore poolAfter
        dyingNextStackNeed setPtr root) := by
  let pl' := btreeTplPlacement pl btreeSetDropCanonAtom.id atom.id dyingNextTarget
  have hcode' : ctx ⊢ CodeAtomLoaded btreeSetDropCanonAtom pl' := by
    rw [← btree_tpl_code_eq atom btreeSetDropCanonAtom pl dyingNextTarget 0x48 .call26
      (Or.inl rfl) hmatch.align_ok hmatch.bytes_ok hmatch.relocs_ok rfl hndef hven]
    exact hcode
  have haddr : pl'.atomAddr btreeSetDropCanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', btreeTplPlacement]
  have hsym : pl'.symAddr btreeTplTargetSym = pl.resolveTarget dyingNextTarget 0 := by
    simp [pl', btreeTplPlacement]
  rw [← haddr]
  exact btree_set_drop_canon_ok block L ord keyRep iterInv poolBefore poolAfter
    dyingNextStackNeed hsn setPtr root rem0 (fun _ => rfl) hcode' hinit
    (by simpa [hsym] using hnext)

/-- ProofLib V2 `FnSpecAt` lift of `btree_set_drop_template_atom_ok`. -/
theorem btree_set_drop_template_fn_spec {K α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dyingNextTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeSetDropAtomOk dyingNextTarget atom)
    (hndef : pl.isUndefWeakTarget dyingNextTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp)
    (iterInv : BitVec 64 → List α → SepProp)
    (poolBefore poolAfter : SepProp) (dyingNextStackNeed : Nat)
    (hsn : 0 < dyingNextStackNeed)
    (setPtr : BitVec 64) (root : BTreeRoot K Unit) (rem0 : List α)
    (hinit : ∀ iterPtr,
      (RustBTreeIntoIterInitAt block L ord keyRep (fun _ _ => emp) iterPtr root ∗ poolBefore) ⊢
        iterInv iterPtr rem0)
    (hnext : ∀ (iterPtr outPtr : BitVec 64) (xs : List α),
      AbiCallOk onExit (pl.resolveTarget dyingNextTarget 0) ctx
        (btreeDyingNextStepSpec (iterInv iterPtr)
          (ptsToUninit iterPtr 72 ∗ poolAfter) dyingNextStackNeed iterPtr outPtr xs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (CallSpec.ofAbiSpec (CallSig.c 1 0 (dyingNextStackNeed + 112))
        (btreeSetDropSpec block L ord keyRep poolBefore poolAfter
          dyingNextStackNeed setPtr root)) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (btree_set_drop_template_atom_ok hmatch hndef hven hcode block L ord keyRep iterInv
      poolBefore poolAfter dyingNextStackNeed hsn setPtr root rem0 hinit hnext)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Package `btree_set_drop_template_atom_ok` directly as a reusable `DropAtomContract`
    for nested containers such as `Vec<BTreeSet<K>>` or `BTreeMap<K, BTreeSet<T>>`. -/
theorem btree_set_drop_to_dropContract {K α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dyingNextTarget : TargetRef} {atom : CodeAtom}
    (hmatch : BTreeSetDropAtomOk dyingNextTarget atom)
    (hndef : pl.isUndefWeakTarget dyingNextTarget = false)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (ord : StrictOrder K)
    (keyRep : BitVec 64 → K → SepProp)
    (iterInv : BitVec 64 → List α → SepProp)
    (remOf : BTreeRoot K Unit → List α)
    (pool : SepProp) (dyingNextStackNeed : Nat)
    (hsn : 0 < dyingNextStackNeed)
    (hinit : ∀ iterPtr root,
      (RustBTreeIntoIterInitAt block L ord keyRep (fun _ _ => emp) iterPtr root ∗ pool) ⊢
        iterInv iterPtr (remOf root))
    (hnext : ∀ (iterPtr outPtr : BitVec 64) (xs : List α),
      AbiCallOk onExit (pl.resolveTarget dyingNextTarget 0) ctx
        (btreeDyingNextStepSpec (iterInv iterPtr)
          (ptsToUninit iterPtr 72 ∗ pool) dyingNextStackNeed iterPtr outPtr xs)) :
    DropAtomContract 24 (RustBTreeSetAt block L ord keyRep)
      onExit ctx (pl.atomAddr atom.id) pool (dyingNextStackNeed + 112) where
  call_ok setPtr root :=
    btree_set_drop_template_atom_ok hmatch hndef hven hcode block L ord keyRep iterInv
      pool pool dyingNextStackNeed hsn setPtr root (remOf root) (fun ip => hinit ip root) hnext

end VerifiedLibraries.RustStd.Collections

end
