/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.CustomError
public import VerifiedLibraries.RustStd.Proofs.Io.Error

/-!
# Crate-Emitted `io::Error` Templates & End-to-End `StringError` Drop (`CustomErrorTemplates`)

Canonical byte-matched `CodeAtom` templates (`by decide`) for monomorphized / crate-emitted
`core::io::error` helpers that downstream Rust crates emit locally, plus an end-to-end
composition lemma showing `CustomOwner::drop` frees a `StringError` custom error back to `Heap`:

1. **`80` B crate-emitted by-pointer `drop_glue<Result<(), io::Error>>`**:
   handles both `Ok(())` (`0#64`) and `Err(repr)` for all 4 `IoErrorRepr` variants (including
   tag-1 `Custom` via `CustomOwner::drop`).
2. **`80` B crate-emitted by-pointer `drop_glue<io::Error>`**:
   exact byte match with `libstd`'s `drop_glue<io::Error>`; transfers directly from
   `std_drop_glue_io_error_atom_ok` via `codeAtomLoaded_branch26_map_eq`.
3. **`92` B crate-emitted by-pointer `Error::kind`**:
   handles all 4 `IoErrorRepr` variants (`SimpleMessage`, `Custom`, `Os` via `get_os_functions`
   + `decode_error_kind`, `Simple`), returning `repr.kindByte.zeroExtend 64` in `x0`.
4. **`string_error_custom_owner_drop_ok`**:
   end-to-end composition of `CustomOwner::drop` -> `drop_box_raw<Custom>` -> `Custom::drop` ->
   `drop_box_raw<dyn Error+Send+Sync>` -> `drop_glue<StringError>`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Private Shared Helpers -/

private theorem reaches_pure_4th_io {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_pure_5th_io {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h =>
    Reaches.mono_pre (by sep_perm) (hk h))

private theorem getLsbD_of_ge_io {w : Nat} (x : BitVec w) {i : Nat} (h : w ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (by
    have hlt := x.isLt
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) h
    omega)

private theorem ioErrorRepr_word_tag_tpl (repr : IoErrorRepr) :
    match repr with
    | .simpleMessage msgPtr _ => msgPtr &&& 3#64 = 0#64 → repr.word &&& 3#64 = 0#64
    | .custom customPtr _ =>
        customPtr.toNat % 8 = 0 →
          repr.word &&& 3#64 = 1#64 ∧ repr.word - 1#64 = customPtr ∧ repr.word + 31#64 = customPtr + 32#64
    | .os code => repr.word &&& 3#64 = 2#64 ∧ repr.word >>> 32 = code.zeroExtend 64
    | .simple kind => repr.word &&& 3#64 = 3#64 ∧ repr.word >>> 32 = kind.zeroExtend 64 := by
  cases repr with
  | simpleMessage msgPtr kind => intro h; exact h
  | custom customPtr kind =>
      intro hal
      refine ⟨?_, by simp only [IoErrorRepr.word]; bv_omega, by simp only [IoErrorRepr.word]; bv_omega⟩
      apply BitVec.eq_of_toNat_eq
      simp only [IoErrorRepr.word, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (customPtr.toNat + 1) % 2 ^ 64 = customPtr.toNat + 1 := by
        have hlt := customPtr.isLt; omega
      have h3 : (3 : Nat) % 2 ^ 64 = 3 := by decide
      rw [h1, h3, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
  | os code =>
      constructor
      · apply BitVec.eq_of_getElem_eq; intro i hi
        simp only [IoErrorRepr.word, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
        by_cases h2 : i < 2
        · have hlt : i = 0 ∨ i = 1 := by omega
          rcases hlt with rfl | rfl <;> simp
        · have h3f : (3#64)[i] = false := by
            simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
            exact Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega)
          have h2f : (2#64)[i] = false := by
            simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
            exact Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega)
          simp [h3f, h2f]
      · simp only [IoErrorRepr.word, BitVec.ushiftRight_or_distrib]
        rw [show (2#64 >>> 32 : BitVec 64) = 0#64 by decide, BitVec.or_zero]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h32 : i < 32
        · simp [show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega,
            hi, Nat.add_sub_cancel_left]
        · simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
            show ¬(32 + i < 64) by omega, getLsbD_of_ge_io code (i := i) (by omega)]
  | simple kind =>
      constructor
      · apply BitVec.eq_of_getElem_eq; intro i hi
        simp only [IoErrorRepr.word, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
        by_cases h2 : i < 2
        · have hlt : i = 0 ∨ i = 1 := by omega
          rcases hlt with rfl | rfl <;> simp
        · have h3f : (3#64)[i] = false := by
            simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
            exact Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega)
          simp [h3f]
      · simp only [IoErrorRepr.word, BitVec.ushiftRight_or_distrib]
        rw [show (3#64 >>> 32 : BitVec 64) = 0#64 by decide, BitVec.or_zero]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h8 : i < 8
        · simp [show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega,
            hi, Nat.add_sub_cancel_left]
        · by_cases h32 : i < 32
          · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
              decide_eq_true (by omega : 32 + i < 64), decide_eq_false (by omega : ¬(32 + i < 32)),
              Nat.add_sub_cancel_left, BitVec.getLsbD_setWidth,
              getLsbD_of_ge_io kind (i := i) (by omega)]
            simp
          · simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
              show ¬(32 + i < 64) by omega, getLsbD_of_ge_io kind (i := i) (by omega)]

private def ioTplPlacement (pl : LinkPlacement) (canonId actualId : AtomId)
    (tplSym : String) (tgt : TargetRef) : LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm := if nm == tplSym then pl.resolveTarget tgt 0 else pl.symAddr nm
  undefWeak _ := false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem io_call26_loaded_eq (pl : LinkPlacement) (actualAtom canonAtom : CodeAtom)
    (tplSym : String) (tgt : TargetRef) (off : Nat)
    (halign : actualAtom.align = canonAtom.align) (hbytes : actualAtom.bytes = canonAtom.bytes)
    (hrel_a : actualAtom.relocs =
      [ { offset := off, kind := .call26, target := tgt, addend := 0 } ])
    (hrel_c : canonAtom.relocs =
      [ { offset := off, kind := .call26, target := .sym tplSym false, addend := 0 } ])
    (hndef : pl.isUndefWeakTarget tgt = false)
    (hven : ∀ o, pl.veneerAt actualAtom.id o = none) :
    CodeAtomLoaded actualAtom pl =
      CodeAtomLoaded canonAtom (ioTplPlacement pl canonAtom.id actualAtom.id tplSym tgt) := by
  refine codeAtomLoaded_branch26_map_eq actualAtom canonAtom pl
    (ioTplPlacement pl canonAtom.id actualAtom.id tplSym tgt)
    (fun r => { r with target := .sym tplSym false })
    halign hbytes ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [ioTplPlacement]
  · simp [hrel_a, hrel_c]
  · intro r hr; simp [hrel_a] at hr; subst hr; exact Or.inl rfl
  · intro r hr; simp [hrel_a] at hr; subst hr
    refine ⟨rfl, rfl, ?_, hndef⟩
    simp [ioTplPlacement, LinkPlacement.resolveTarget]

/-! ## 1. `80` B Crate-Emitted By-Ptr `drop_glue<Result<(), io::Error>>` -/

/-- Exact 20-word (`80` B) instruction sequence for crate-emitted by-pointer
    `core::ptr::drop_in_place<Result<(), std::io::Error>>`. -/
@[expose] def crateDropResultIoErrorTemplateWords : List (BitVec 32) :=
  [ 0xf9400008#32, 0xb4000248#32, 0x92400509#32, 0xd100092a#32,
    0xf100095f#32, 0x540001c3#32, 0xb40001a9#32, 0xd10083ff#32,
    0xa9017bfd#32, 0x910043fd#32, 0xd1000508#32, 0x52800069#32,
    0xf90007e8#32, 0x910003e8#32, 0x91002100#32, 0x390003e9#32,
    0x94000000#32, 0xa9417bfd#32, 0x910083ff#32, 0xd65f03c0#32 ]

/-- Exact 80-byte template for crate-emitted by-pointer `drop_glue<Result<(), io::Error>>`. -/
@[expose] def crateDropResultIoErrorTemplateBytes : List (BitVec 8) :=
  crateDropResultIoErrorTemplateWords.flatMap leBytes32

/-- Structural witness that `dropAtom` matches the 80-byte crate-emitted by-pointer
    `drop_glue<Result<(), io::Error>>` template calling `customOwnerDropTarget` at `+0x40`. -/
structure CrateDropResultIoErrorAtomOk (customOwnerDropTarget : TargetRef) (dropAtom : CodeAtom) : Prop where
  align_ok : dropAtom.align = 4 := by rfl
  bytes_ok : dropAtom.bytes = crateDropResultIoErrorTemplateBytes := by decide
  relocs_ok : dropAtom.relocs =
    [ { offset := 0x40, kind := .call26, target := customOwnerDropTarget, addend := 0 } ] := by rfl

/-- Contract for crate-emitted by-pointer `drop_glue<Result<(), io::Error>>(resPtr)`:
    handles `none` (`Ok(())`, `[resPtr] = 0#64`) and `some repr` for all 4 `IoErrorRepr`
    variants (invoking `CustomOwner::drop` on tag-1 `Custom`). -/
@[expose] def crateDropResultIoErrorSpec (resPtr : BitVec 64) (res : Option IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat) : AbiSpec where
  stackNeed := 32 + ownerDropStack
  pre := fun rb =>
    ⌜rb.x0 = resPtr⌝ ∗ RustResultUnitIoErrorAt resPtr res customRes
  post := fun _ _ =>
    match res with
    | none =>
        ⌜resPtr.toNat % 8 = 0 ∧ resPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 resPtr .full 0#64
    | some repr =>
        ⌜resPtr.toNat % 8 = 0 ∧ resPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU64 resPtr .full repr.word ∗
        match repr with
        | .simpleMessage msgPtr kind =>
            ⌜msgPtr ≠ 0#64 ∧ msgPtr &&& 3#64 = 0#64 ∧ msgPtr.toNat + 17 ≤ 2 ^ 64⌝ ∗
            ptsToU8 (msgPtr + 16#64) .discarded kind
        | .custom _ _ => customPost
        | .os _ => emp
        | .simple _ => emp

#derive_abi_frames crateDropResultIoErrorSpec

private def crateDropResOwnerSym : String := "__ruststd_crate_drop_res_owner_drop"
private def crateDropResTplAtomId : AtomId := ⟨"__ruststd_io_err_tpl", 0⟩

private def crateDropResCanonAtom : CodeAtom where
  id := crateDropResTplAtomId
  debugName := ".text.crate_drop_result_io_error_template"
  align := 4
  bytes := crateDropResultIoErrorTemplateBytes
  relocs :=
    [ { offset := 0x40, kind := .call26, target := .sym crateDropResOwnerSym false, addend := 0 } ]

private theorem crate_drop_res_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (resPtr : BitVec 64) (res : Option IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat)
    (hven : ∀ off, pl.veneerAt crateDropResCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded crateDropResCanonAtom pl)
    (hOwnerDrop : ∀ (customPtr : BitVec 64) (kind : BitVec 8),
      res = some (.custom customPtr kind) →
      ∀ (slotPtr : BitVec 64),
        AbiCallOk onExit (pl.symAddr crateDropResOwnerSym) ctx
          { stackNeed := ownerDropStack
            pre := fun rb =>
              ⌜rb.x0 = slotPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
              ptsToU64 slotPtr .full customPtr ∗ customRes customPtr kind
            post := fun _ _ => ptsToU64 slotPtr .full customPtr ∗ customPost }) :
    AbiCallOk onExit (pl.atomAddr crateDropResCanonAtom.id) ctx
      (crateDropResultIoErrorSpec resPtr res customRes customPost ownerDropStack) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [crateDropResultIoErrorSpec]
  refine Reaches.mono_pre (by sep_perm) ?_
  apply reaches_pure_4th_io; intro hx0
  subst hx0
  cases res with
  | none =>
      unfold RustResultUnitIoErrorAt
      refine Reaches.mono_pre (by sep_perm) ?_
      apply reaches_pure_4th_io; intro hResBnd
      norm_regs
      sym_steps to 0x04
      sym_branch
      sym_ret
  | some repr =>
      unfold RustResultUnitIoErrorAt RustIoErrorAt
      refine Reaches.mono_pre (by sep_perm) ?_
      apply reaches_pure_4th_io; intro hResBnd
      cases repr with
      | simpleMessage msgPtr kind =>
          dsimp only
          apply reaches_pure_5th_io; intro hmsg
          have hnz : msgPtr ≠ 0#64 := hmsg.1
          have htag : msgPtr &&& 3#64 = 0#64 := hmsg.2.1
          norm_regs
          sym_steps to 0x04
          sym_branch hbr0
          · exact False.elim (hnz (beq_iff_eq.mp hbr0))
          · sym_steps to 0x14
            sym_branch hbr1
            · simp [IoErrorRepr.word, htag] at hbr1
            · sym_steps to 0x18
              sym_branch hbr2
              · sym_ret; exact ⟨hmsg.1, hmsg.2.1, by omega⟩
              · simp [IoErrorRepr.word, htag] at hbr2
      | os code =>
          dsimp only
          have ⟨htag, _⟩ := ioErrorRepr_word_tag_tpl (.os code)
          have hnz : (IoErrorRepr.os code).word ≠ 0#64 := by intro h; rw [h] at htag; revert htag; decide
          norm_regs
          sym_steps to 0x04
          sym_branch hbr0
          · exact False.elim (hnz (beq_iff_eq.mp hbr0))
          · sym_steps to 0x14
            sym_branch hbr1
            · sym_ret
            · simp [htag] at hbr1
      | simple kind =>
          dsimp only
          have ⟨htag, _⟩ := ioErrorRepr_word_tag_tpl (.simple kind)
          have hnz : (IoErrorRepr.simple kind).word ≠ 0#64 := by intro h; rw [h] at htag; revert htag; decide
          norm_regs
          sym_steps to 0x04
          sym_branch hbr0
          · exact False.elim (hnz (beq_iff_eq.mp hbr0))
          · sym_steps to 0x14
            sym_branch hbr1
            · sym_ret
            · simp [htag] at hbr1
      | custom customPtr kind =>
          dsimp only
          apply reaches_pure_5th_io; intro ⟨hcNz, hcAl8, hcNw⟩
          have ⟨htag, hsub, _⟩ := ioErrorRepr_word_tag_tpl (.custom customPtr kind) hcAl8
          have hnz : (IoErrorRepr.custom customPtr kind).word ≠ 0#64 := by
            intro h; rw [h] at htag; revert htag; decide
          norm_regs
          sym_steps to 0x04
          sym_branch hbr0
          · exact False.elim (hnz (beq_iff_eq.mp hbr0))
          · sym_steps to 0x14
            sym_branch hbr1
            · simp [htag] at hbr1
            · sym_steps to 0x18
              sym_branch hbr2
              · simp [htag] at hbr2
              · sym_stack_alloc 32
                sym_steps to 0x40
                have hcall := hOwnerDrop customPtr kind rfl (rb0.sp - 32#64 + 8#64)
                have hct : pl.callTarget crateDropResCanonAtom.id 0x40 (.sym crateDropResOwnerSym false) =
                    pl.symAddr crateDropResOwnerSym := by
                  simp [LinkPlacement.callTarget, hven]
                rw [← hct] at hcall
                rw [hsub]
                sym_call hcall
                sym_steps to 0x4c
                sym_stack_free
                sym_ret

/-- Transfer `crateDropResultIoErrorSpec` to any crate-emitted 80-byte by-pointer
    `drop_glue<Result<(), io::Error>>` `CodeAtom` matching `CrateDropResultIoErrorAtomOk`. -/
theorem crate_drop_result_io_error_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (customOwnerDropTarget : TargetRef) (dropAtom : CodeAtom)
    (hok : CrateDropResultIoErrorAtomOk customOwnerDropTarget dropAtom)
    (hndef : pl.isUndefWeakTarget customOwnerDropTarget = false)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (resPtr : BitVec 64) (res : Option IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat)
    (hOwnerDrop : ∀ (customPtr : BitVec 64) (kind : BitVec 8),
      res = some (.custom customPtr kind) →
      ∀ (slotPtr : BitVec 64),
        AbiCallOk onExit (pl.resolveTarget customOwnerDropTarget 0) ctx
          { stackNeed := ownerDropStack
            pre := fun rb =>
              ⌜rb.x0 = slotPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
              ptsToU64 slotPtr .full customPtr ∗ customRes customPtr kind
            post := fun _ _ => ptsToU64 slotPtr .full customPtr ∗ customPost }) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (crateDropResultIoErrorSpec resPtr res customRes customPost ownerDropStack) := by
  let pl' := ioTplPlacement pl crateDropResCanonAtom.id dropAtom.id crateDropResOwnerSym customOwnerDropTarget
  have hcode' : ctx ⊢ CodeAtomLoaded crateDropResCanonAtom pl' := by
    rw [← io_call26_loaded_eq pl dropAtom crateDropResCanonAtom crateDropResOwnerSym
      customOwnerDropTarget 0x40 hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef hven]
    exact hcode
  have hres := crate_drop_res_canon_ok (pl := pl') resPtr res customRes customPost ownerDropStack
    (fun _ => rfl) hcode' (fun c k heq s => by simpa [pl', ioTplPlacement] using hOwnerDrop c k heq s)
  simpa [pl', ioTplPlacement] using hres

/-- Symbol-addressed convenience wrapper for `crate_drop_result_io_error_atom_ok`. -/
theorem crate_drop_result_io_error_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (customOwnerDropTarget : TargetRef) (dropAtom : CodeAtom) (sym : String)
    (hok : CrateDropResultIoErrorAtomOk customOwnerDropTarget dropAtom)
    (hsym : pl.symAddr sym = pl.atomAddr dropAtom.id)
    (hndef : pl.isUndefWeakTarget customOwnerDropTarget = false)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (resPtr : BitVec 64) (res : Option IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat)
    (hOwnerDrop : ∀ (customPtr : BitVec 64) (kind : BitVec 8),
      res = some (.custom customPtr kind) →
      ∀ (slotPtr : BitVec 64),
        AbiCallOk onExit (pl.resolveTarget customOwnerDropTarget 0) ctx
          { stackNeed := ownerDropStack
            pre := fun rb =>
              ⌜rb.x0 = slotPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
              ptsToU64 slotPtr .full customPtr ∗ customRes customPtr kind
            post := fun _ _ => ptsToU64 slotPtr .full customPtr ∗ customPost }) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (crateDropResultIoErrorSpec resPtr res customRes customPost ownerDropStack) := by
  rw [hsym]
  exact crate_drop_result_io_error_atom_ok customOwnerDropTarget dropAtom hok hndef hven hcode
    resPtr res customRes customPost ownerDropStack hOwnerDrop

/-! ## 2. `80` B Crate-Emitted By-Ptr `drop_glue<io::Error>` (Zero-Duplication Transfer) -/

/-- Exact 20-word (`80` B) instruction sequence for crate-emitted by-pointer
    `core::ptr::drop_in_place<std::io::Error>` (identical to `libstd`'s `drop_glue<io::Error>`). -/
@[expose] def crateDropIoErrorTemplateWords : List (BitVec 32) :=
  [ 0xf9400008#32, 0x92400509#32, 0xd100092a#32, 0xf100095f#32,
    0xfa402924#32, 0x54000041#32, 0xd65f03c0#32, 0xd10083ff#32,
    0xa9017bfd#32, 0x910043fd#32, 0xd1000508#32, 0x52800069#32,
    0xf90007e8#32, 0x910003e8#32, 0x91002100#32, 0x390003e9#32,
    0x94000000#32, 0xa9417bfd#32, 0x910083ff#32, 0xd65f03c0#32 ]

/-- Exact 80-byte template for crate-emitted by-pointer `drop_glue<io::Error>`. -/
@[expose] def crateDropIoErrorTemplateBytes : List (BitVec 8) :=
  crateDropIoErrorTemplateWords.flatMap leBytes32

/-- Structural witness that `dropAtom` matches the 80-byte crate-emitted by-pointer
    `drop_glue<io::Error>` template calling `customOwnerDropTarget` at `+0x40`. -/
structure CrateDropIoErrorAtomOk (customOwnerDropTarget : TargetRef) (dropAtom : CodeAtom) : Prop where
  align_ok : dropAtom.align = 4 := by rfl
  bytes_ok : dropAtom.bytes = crateDropIoErrorTemplateBytes := by decide
  relocs_ok : dropAtom.relocs =
    [ { offset := 0x40, kind := .call26, target := customOwnerDropTarget, addend := 0 } ] := by rfl

private theorem std_dropGlueIoError_align_eq :
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom.align = 4 := by
  decide

private theorem std_dropGlueIoError_bytes_eq :
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom.bytes =
      crateDropIoErrorTemplateBytes := by
  decide

private theorem std_dropGlueIoError_relocs_eq :
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom.relocs =
      [ { offset := 0x40, kind := .call26, target := .sym ioCustomOwnerDropSym false, addend := 0 } ] := by
  decide

/-- Transfer `stdDropGlueIoErrorSpec` directly from `std_drop_glue_io_error_atom_ok` to any
    crate-emitted 80-byte `drop_glue<io::Error>` `CodeAtom` (zero proof duplication). -/
theorem crate_drop_io_error_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (customOwnerDropTarget : TargetRef) (dropAtom : CodeAtom)
    (hok : CrateDropIoErrorAtomOk customOwnerDropTarget dropAtom)
    (hndef : pl.isUndefWeakTarget customOwnerDropTarget = false)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (errPtr : BitVec 64) (repr : IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat)
    (hOwnerDrop : ∀ (customPtr : BitVec 64) (kind : BitVec 8),
      repr = .custom customPtr kind →
      ∀ (slotPtr : BitVec 64),
        AbiCallOk onExit (pl.resolveTarget customOwnerDropTarget 0) ctx
          { stackNeed := ownerDropStack
            pre := fun rb =>
              ⌜rb.x0 = slotPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
              ptsToU64 slotPtr .full customPtr ∗ customRes customPtr kind
            post := fun _ _ => ptsToU64 slotPtr .full customPtr ∗ customPost }) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (stdDropGlueIoErrorSpec errPtr repr customRes customPost ownerDropStack) := by
  let stdAtom := rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom
  let pl' := ioTplPlacement pl stdAtom.id dropAtom.id ioCustomOwnerDropSym customOwnerDropTarget
  have hcode' : ctx ⊢ CodeAtomLoaded stdAtom pl' := by
    rw [← io_call26_loaded_eq pl dropAtom stdAtom ioCustomOwnerDropSym customOwnerDropTarget 0x40
      (hok.align_ok.trans std_dropGlueIoError_align_eq.symm)
      (hok.bytes_ok.trans std_dropGlueIoError_bytes_eq.symm)
      hok.relocs_ok std_dropGlueIoError_relocs_eq hndef hven]
    exact hcode
  have hres := std_drop_glue_io_error_atom_ok (pl := pl') errPtr repr customRes customPost ownerDropStack
    hcode' rfl rfl (fun c k heq s => by
      have hsym : pl'.symAddr ioCustomOwnerDropSym = pl.resolveTarget customOwnerDropTarget 0 := by
        simp [pl', ioTplPlacement]
      rw [hsym]; exact hOwnerDrop c k heq s)
  have haddr : pl'.atomAddr stdAtom.id = pl.atomAddr dropAtom.id := by
    simp [pl', ioTplPlacement]
  rwa [haddr] at hres

/-- Symbol-addressed convenience wrapper for `crate_drop_io_error_atom_ok`. -/
theorem crate_drop_io_error_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (customOwnerDropTarget : TargetRef) (dropAtom : CodeAtom) (sym : String)
    (hok : CrateDropIoErrorAtomOk customOwnerDropTarget dropAtom)
    (hsym : pl.symAddr sym = pl.atomAddr dropAtom.id)
    (hndef : pl.isUndefWeakTarget customOwnerDropTarget = false)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (errPtr : BitVec 64) (repr : IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat)
    (hOwnerDrop : ∀ (customPtr : BitVec 64) (kind : BitVec 8),
      repr = .custom customPtr kind →
      ∀ (slotPtr : BitVec 64),
        AbiCallOk onExit (pl.resolveTarget customOwnerDropTarget 0) ctx
          { stackNeed := ownerDropStack
            pre := fun rb =>
              ⌜rb.x0 = slotPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
              ptsToU64 slotPtr .full customPtr ∗ customRes customPtr kind
            post := fun _ _ => ptsToU64 slotPtr .full customPtr ∗ customPost }) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (stdDropGlueIoErrorSpec errPtr repr customRes customPost ownerDropStack) := by
  rw [hsym]
  exact crate_drop_io_error_atom_ok customOwnerDropTarget dropAtom hok hndef hven hcode
    errPtr repr customRes customPost ownerDropStack hOwnerDrop

/-! ## 3. `92` B Crate-Emitted By-Ptr `core::io::error::Error::kind` -/

/-- Exact 23-word (`92` B) instruction sequence for crate-emitted
    `core::io::error::Error::kind(&self) -> ErrorKind`. -/
@[expose] def crateErrorKindTemplateWords : List (BitVec 32) :=
  [ 0xf9400008#32, 0x92400509#32, 0xf100053f#32, 0x5400008c#32,
    0xb50001e9#32, 0x39404100#32, 0xd65f03c0#32, 0xf100093f#32,
    0x540001a1#32, 0xa9be7bfd#32, 0xf9000bf3#32, 0x910003fd#32,
    0xd360fd13#32, 0x94000000#32, 0xf9400401#32, 0x2a1303e0#32,
    0xf9400bf3#32, 0xa8c27bfd#32, 0xd61f0020#32, 0x39407d00#32,
    0xd65f03c0#32, 0xd360fd00#32, 0xd65f03c0#32 ]

/-- Exact 92-byte template for crate-emitted `core::io::error::Error::kind`. -/
@[expose] def crateErrorKindTemplateBytes : List (BitVec 8) :=
  crateErrorKindTemplateWords.flatMap leBytes32

/-- Structural witness that `kindAtom` matches the 92-byte `Error::kind` template calling
    `getOsFunctionsTarget` at `+0x34`. -/
structure CrateErrorKindAtomOk (getOsFunctionsTarget : TargetRef) (kindAtom : CodeAtom) : Prop where
  align_ok : kindAtom.align = 4 := by rfl
  bytes_ok : kindAtom.bytes = crateErrorKindTemplateBytes := by decide
  relocs_ok : kindAtom.relocs =
    [ { offset := 0x34, kind := .call26, target := getOsFunctionsTarget, addend := 0 } ] := by rfl

/-- Contract for `core::io::error::Error::kind(&self)`:
    reads all 4 `IoErrorRepr` variants (`SimpleMessage`, `Custom`, `Os` via `get_os_functions`
    + `decode_error_kind`, `Simple`) non-destructively and returns `repr.kindByte.zeroExtend 64`
    in `x0`. -/
@[expose] def crateErrorKindSpec (errPtr : BitVec 64) (repr : IoErrorRepr)
    (dqErr dqKind : Dfrac) (osFnsRes : SepProp) (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = errPtr ∧ errPtr.toNat % 8 = 0 ∧ errPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU64 errPtr dqErr repr.word ∗
    match repr with
    | .simpleMessage msgPtr kind =>
        ⌜msgPtr ≠ 0#64 ∧ msgPtr &&& 3#64 = 0#64 ∧ msgPtr.toNat + 17 ≤ 2 ^ 64⌝ ∗
        ptsToU8 (msgPtr + 16#64) dqKind kind
    | .custom customPtr kind =>
        ⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
        ptsToU8 (customPtr + 32#64) dqKind kind
    | .os _ => osFnsRes
    | .simple _ => emp
  post := fun _ rb' =>
    ⌜rb'.x0 = repr.kindByte.zeroExtend 64⌝ ∗
    ptsToU64 errPtr dqErr repr.word ∗
    match repr with
    | .simpleMessage msgPtr kind => ptsToU8 (msgPtr + 16#64) dqKind kind
    | .custom customPtr kind => ptsToU8 (customPtr + 32#64) dqKind kind
    | .os _ => osFnsRes
    | .simple _ => emp

#derive_abi_frames crateErrorKindSpec

private def crateErrorKindGetOsSym : String := "__ruststd_crate_error_kind_get_os"
private def crateErrorKindTplAtomId : AtomId := ⟨"__ruststd_io_err_tpl", 1⟩

private def crateErrorKindCanonAtom : CodeAtom where
  id := crateErrorKindTplAtomId
  debugName := ".text.crate_error_kind_template"
  align := 4
  bytes := crateErrorKindTemplateBytes
  relocs :=
    [ { offset := 0x34, kind := .call26, target := .sym crateErrorKindGetOsSym false, addend := 0 } ]

private theorem crate_error_kind_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (errPtr : BitVec 64) (repr : IoErrorRepr)
    (dqErr dqKind : Dfrac) (osFnsPtr decodeKindFn : BitVec 64)
    (dqOsTable : Dfrac) (osFnsRest : SepProp) (getOsStack decodeStack : Nat)
    (hven : ∀ off, pl.veneerAt crateErrorKindCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded crateErrorKindCanonAtom pl)
    (hGetOs : (∃ c, repr = .os c) →
      AbiCallOk onExit (pl.symAddr crateErrorKindGetOsSym) ctx
        { stackNeed := getOsStack
          pre := fun _ => osFnsRest
          post := fun _ rb' => ⌜rb'.x0 = osFnsPtr⌝ ∗ osFnsRest })
    (hDecode : (∃ c, repr = .os c) →
      AbiCallOk onExit decodeKindFn ctx
        { stackNeed := decodeStack
          pre := fun _ => emp
          post := fun rb rb' => ⌜rb'.x0 = (Pure.decodeErrorKind (rb.x0.truncate 32)).zeroExtend 64⌝ }) :
    AbiCallOk onExit (pl.atomAddr crateErrorKindCanonAtom.id) ctx
      (crateErrorKindSpec errPtr repr dqErr dqKind
        (ptsToU64 (osFnsPtr + 8#64) dqOsTable decodeKindFn ∗ osFnsRest)
        (Nat.max (32 + getOsStack) decodeStack)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [crateErrorKindSpec]
  refine Reaches.mono_pre (by sep_perm) ?_
  apply reaches_pure_4th_io; intro ⟨hx0, _, _⟩
  subst hx0
  cases repr with
  | simpleMessage msgPtr kind =>
      dsimp only
      apply reaches_pure_5th_io; intro ⟨_, htag, _⟩
      norm_regs
      sym_steps to 0x0c
      sym_branch hbr0
      · simp [IoErrorRepr.word, htag] at hbr0
      · sym_steps to 0x10
        sym_branch hbr1
        · simp [IoErrorRepr.word, htag] at hbr1
        · sym_steps to 0x18
          sym_ret
  | custom customPtr kind =>
      dsimp only
      apply reaches_pure_5th_io; intro ⟨_, hcAl8, _⟩
      have ⟨htag, _, hadd31⟩ := ioErrorRepr_word_tag_tpl (.custom customPtr kind) hcAl8
      norm_regs
      sym_steps to 0x0c
      sym_branch hbr0
      · simp [htag] at hbr0
      · sym_steps to 0x10
        sym_branch hbr1
        · rw [← hadd31]
          sym_steps to 0x50
          sym_ret
        · simp [htag] at hbr1
  | simple kind =>
      dsimp only
      have ⟨htag, hshr⟩ := ioErrorRepr_word_tag_tpl (.simple kind)
      norm_regs
      sym_steps to 0x0c
      sym_branch hbr0
      · sym_steps to 0x20
        sym_branch hbr1
        · sym_steps to 0x58
          rw [hshr]
          sym_ret
        · simp [htag] at hbr1
      · simp [htag] at hbr0
  | os code =>
      dsimp only
      have ⟨htag, hshr⟩ := ioErrorRepr_word_tag_tpl (.os code)
      norm_regs
      sym_steps to 0x0c
      sym_branch hbr0
      · sym_steps to 0x20
        sym_branch hbr1
        · simp [htag] at hbr1
        · sym_stack_alloc 32
          sym_steps to 0x34
          have hgos := hGetOs ⟨code, rfl⟩
          have hct : pl.callTarget crateErrorKindCanonAtom.id 0x34 (.sym crateErrorKindGetOsSym false) =
              pl.symAddr crateErrorKindGetOsSym := by
            simp [LinkPlacement.callTarget, hven]
          rw [← hct] at hgos
          sym_call hgos
          · apply reaches_pure_4th_io; intro hOsRet
            rw [hOsRet]
            sym_steps to 0x48
            sym_stack_free
            sym_step
            have hdec := hDecode ⟨code, rfl⟩
            let Frame : SepProp :=
              ptsToU64 rb0.x0 dqErr (IoErrorRepr.os code).word ∗
              ptsToU64 (osFnsPtr + 8#64) dqOsTable decodeKindFn ∗ osFnsRest
            have hframed := AbiCallOk.frame Frame hdec
            let rbTail : MachineRegs :=
              { rb_ret with
                x0 := BitVec.zeroExtend 64 (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                    BitVec.zeroExtend 64 (BitVec.truncate 32 ((IoErrorRepr.os code).word >>> 32)))),
                x1 := decodeKindFn,
                x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
                x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
                x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, x30 := rb0.x30,
                sp := rb0.sp }
            have hcsTail : CalleeSavedPreservedFor .sysv rb0 rbTail :=
              { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq,
                d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
                d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
            have htrTail : rbTail.x0.truncate 32 = code := by
              change (BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 ((IoErrorRepr.os code).word >>> 32))))).truncate 32 = code
              rw [hshr, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 by decide,
                BitVec.zero_or]
              bv_omega
            have hstep := hframed rbTail (Nat.max (32 + getOsStack) decodeStack) hsp (Nat.le_max_right _ _)
            dsimp only [AbiSpec.frame] at hstep
            refine Reaches.conseq (by dsimp only [Frame, rbTail]; sep_perm) ?_ hstep
            intro pc'
            refine pure_sepConj_elim_left fun hpc' => sepExists_elim fun rb' =>
              pure_sepConj_elim_left fun hcs' => ?_
            refine pure_sepConj_intro_left hpc' (Entails.trans ?_ (sepExists_intro _ rb'))
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜rb'.x0 = (Pure.decodeErrorKind (rbTail.x0.truncate 32)).zeroExtend 64⌝ ∗
              (regsOwn rb' ∗ StackBelow rb0.sp (Nat.max (32 + getOsStack) decodeStack) ∗ Frame))
              (pure_sepConj_elim_left fun hret => ?_)
            have hret' : rb'.x0 = (IoErrorRepr.os code).kindByte.zeroExtend 64 := by
              simpa [htrTail, IoErrorRepr.kindByte] using hret
            have hcsFull : CalleeSavedPreservedFor .sysv rb0 rb' :=
              CalleeSavedPreservedFor.trans hcsTail hcs'
            exact pure_sepConj_intro_left hcsFull
              (Entails.trans (by dsimp only [Frame]; sep_perm)
                (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hret' (by sep_perm)))))
      · simp [htag] at hbr0

/-- Transfer `crateErrorKindSpec` to any crate-emitted 92-byte `Error::kind` `CodeAtom`
    matching `CrateErrorKindAtomOk`. -/
theorem crate_error_kind_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (getOsFunctionsTarget : TargetRef) (kindAtom : CodeAtom)
    (hok : CrateErrorKindAtomOk getOsFunctionsTarget kindAtom)
    (hndef : pl.isUndefWeakTarget getOsFunctionsTarget = false)
    (hven : ∀ off, pl.veneerAt kindAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded kindAtom pl)
    (errPtr : BitVec 64) (repr : IoErrorRepr)
    (dqErr dqKind : Dfrac) (osFnsPtr decodeKindFn : BitVec 64)
    (dqOsTable : Dfrac) (osFnsRest : SepProp) (getOsStack decodeStack : Nat)
    (hGetOs : (∃ c, repr = .os c) →
      AbiCallOk onExit (pl.resolveTarget getOsFunctionsTarget 0) ctx
        { stackNeed := getOsStack
          pre := fun _ => osFnsRest
          post := fun _ rb' => ⌜rb'.x0 = osFnsPtr⌝ ∗ osFnsRest })
    (hDecode : (∃ c, repr = .os c) →
      AbiCallOk onExit decodeKindFn ctx
        { stackNeed := decodeStack
          pre := fun _ => emp
          post := fun rb rb' => ⌜rb'.x0 = (Pure.decodeErrorKind (rb.x0.truncate 32)).zeroExtend 64⌝ }) :
    AbiCallOk onExit (pl.atomAddr kindAtom.id) ctx
      (crateErrorKindSpec errPtr repr dqErr dqKind
        (ptsToU64 (osFnsPtr + 8#64) dqOsTable decodeKindFn ∗ osFnsRest)
        (Nat.max (32 + getOsStack) decodeStack)) := by
  let pl' := ioTplPlacement pl crateErrorKindCanonAtom.id kindAtom.id crateErrorKindGetOsSym getOsFunctionsTarget
  have hcode' : ctx ⊢ CodeAtomLoaded crateErrorKindCanonAtom pl' := by
    rw [← io_call26_loaded_eq pl kindAtom crateErrorKindCanonAtom crateErrorKindGetOsSym
      getOsFunctionsTarget 0x34 hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef hven]
    exact hcode
  have hres := crate_error_kind_canon_ok (pl := pl') errPtr repr dqErr dqKind osFnsPtr decodeKindFn
    dqOsTable osFnsRest getOsStack decodeStack (fun _ => rfl) hcode'
    (fun h => by simpa [pl', ioTplPlacement] using hGetOs h) hDecode
  simpa [pl', ioTplPlacement] using hres

/-- Symbol-addressed convenience wrapper for `crate_error_kind_atom_ok`. -/
theorem crate_error_kind_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (getOsFunctionsTarget : TargetRef) (kindAtom : CodeAtom) (sym : String)
    (hok : CrateErrorKindAtomOk getOsFunctionsTarget kindAtom)
    (hsym : pl.symAddr sym = pl.atomAddr kindAtom.id)
    (hndef : pl.isUndefWeakTarget getOsFunctionsTarget = false)
    (hven : ∀ off, pl.veneerAt kindAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded kindAtom pl)
    (errPtr : BitVec 64) (repr : IoErrorRepr)
    (dqErr dqKind : Dfrac) (osFnsPtr decodeKindFn : BitVec 64)
    (dqOsTable : Dfrac) (osFnsRest : SepProp) (getOsStack decodeStack : Nat)
    (hGetOs : (∃ c, repr = .os c) →
      AbiCallOk onExit (pl.resolveTarget getOsFunctionsTarget 0) ctx
        { stackNeed := getOsStack
          pre := fun _ => osFnsRest
          post := fun _ rb' => ⌜rb'.x0 = osFnsPtr⌝ ∗ osFnsRest })
    (hDecode : (∃ c, repr = .os c) →
      AbiCallOk onExit decodeKindFn ctx
        { stackNeed := decodeStack
          pre := fun _ => emp
          post := fun rb rb' => ⌜rb'.x0 = (Pure.decodeErrorKind (rb.x0.truncate 32)).zeroExtend 64⌝ }) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (crateErrorKindSpec errPtr repr dqErr dqKind
        (ptsToU64 (osFnsPtr + 8#64) dqOsTable decodeKindFn ∗ osFnsRest)
        (Nat.max (32 + getOsStack) decodeStack)) := by
  rw [hsym]
  exact crate_error_kind_atom_ok getOsFunctionsTarget kindAtom hok hndef hven hcode
    errPtr repr dqErr dqKind osFnsPtr decodeKindFn dqOsTable osFnsRest getOsStack decodeStack
    hGetOs hDecode

/-! ## 4. End-to-End `StringError` Custom Drop Composition -/

/-- End-to-end composition of `CustomOwner::drop` on a `StringError` custom error (such as one
    constructed by `error_new_str_atom_ok`): runs
    `CustomOwner::drop -> drop_box_raw<Custom> -> Custom::drop -> drop_box_raw<dyn Error+Send+Sync> -> drop_glue<StringError>`,
    freeing the `String` backing buffer (when `cap > 0`), the 24-byte `StringError` box, and the
    40-byte `Custom` box back into `Heap`. -/
theorem string_error_custom_owner_drop_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (afterDealloc : B → Nat → B) (b : B)
    (ownerPtr customPtr sePtr bufPtr : BitVec 64) (kind : BitVec 8)
    (cap : Nat) (bs : List (BitVec 8)) (deallocStack : Nat)
    (hCapLt : cap < 2 ^ 64)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hCodeOwnerDrop : ctx ⊢ CodeAtomLoaded
      rNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4dropAtom pl)
    (hCodeDropCustom : ctx ⊢ CodeAtomLoaded
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom pl)
    (hCodeCustomDrop : ctx ⊢ CodeAtomLoaded
      rNvXs9_NtNtCs2kXltWtc1W_4core2io5errorNtB5_6CustomNtNtNtB9_3ops4drop4Drop4dropAtom pl)
    (hCodeDropDyn : ctx ⊢ CodeAtomLoaded
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8Atom pl)
    (hCodeDropStr : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom pl)
    (hVtLoaded : ctx ⊢ RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl)
    (hVtAlign : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id).toNat % 8 = 0)
    (hVtNoWrap : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id).toNat + 24 ≤ 2 ^ 64)
    (hDropStrNz : pl.atomAddr
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom.id ≠ 0#64)
    (hSymCustomDrop : pl.symAddr ioCustomDropSym =
      pl.atomAddr rNvXs9_NtNtCs2kXltWtc1W_4core2io5errorNtB5_6CustomNtNtNtB9_3ops4drop4Drop4dropAtom.id)
    (hVenDropCustom1 : pl.veneerAt
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom.id 0x10 = none)
    (hVenDropCustom2 : pl.veneerAt
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom.id 0x28 = none)
    (hVenDropDyn : pl.veneerAt
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8Atom.id 0x44 = none)
    (hVenDropStr : pl.veneerAt
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom.id 0x10 = none)
    (hNotUndefCustomDrop : pl.isUndefWeakTarget (.sym ioCustomDropSym false) = false)
    (hNotUndefDealloc : pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) = false)
    (hDealloc : ∀ (b' : B) (ptr : BitVec 64) (size align : Nat),
      0 < size → Pure.IsPow2Align16 align → align ≤ size →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
        (rustDeallocPoolSpec Heap Block deallocStack afterDealloc b' ptr size align)) :
    let b1 := if cap = 0 then b else afterDealloc b cap
    let b2 := afterDealloc b1 24
    let b3 := afterDealloc b2 40
    let vtPtr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id
    let dropDynFn := pl.atomAddr
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8Atom.id
    let dropCustomFn := pl.atomAddr
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom.id
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4dropAtom.id)
      ctx
      { stackNeed := 32 + Nat.max (48 + deallocStack) deallocStack
        pre := fun rb =>
          ⌜rb.x0 = ownerPtr⌝ ∗
          ptsToU64 ownerPtr .full customPtr ∗
          CustomHeaderAt customPtr sePtr vtPtr dropDynFn dropCustomFn kind ∗
          Block customPtr 40 ∗
          StringErrorAt Block sePtr cap bufPtr bs maxReq ∗
          Heap b
        post := fun _ _ =>
          ptsToU64 ownerPtr .full customPtr ∗ Heap b3 } := by
  intro b1 b2 b3 vtPtr dropDynFn dropCustomFn
  let dropStrFn := pl.atomAddr
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom.id
  have hDropStr : AbiCallOk onExit dropStrFn ctx
      { stackNeed := deallocStack
        pre := fun rb => ⌜rb.x0 = sePtr⌝ ∗ StringErrorAt Block sePtr cap bufPtr bs maxReq ∗ Heap b
        post := fun _ _ => ptsToUninit sePtr 24 ∗ Block sePtr 24 ∗ Heap b1 } := by
    have hraw := drop_glue_string_error_atom_ok Heap Block afterDealloc b sePtr bufPtr cap bs
      deallocStack maxReq hCodeDropStr hVenDropStr hNotUndefDealloc
      (fun hpos => hDealloc b bufPtr cap 1 hpos (by simp [Pure.IsPow2Align16]) (by omega))
    by_cases hcap : cap = 0
    · have hf := AbiCallOk.frame (Heap b) hraw
      refine AbiCallOk.conseq (by dsimp [AbiSpec.frame, dropGlueStringErrorSpec]; omega)
        (fun rb => ?_) (fun _ _ => ?_) hf
      · dsimp only [AbiSpec.frame, dropGlueStringErrorSpec]
        simp only [hcap, ↓reduceIte, sepConj_emp]
        refine pure_sepConj_elim_left fun hx0 => ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hx0, by omega⟩ Entails.rfl)
      · dsimp only [AbiSpec.frame, dropGlueStringErrorSpec]
        simp only [b1, hcap, ↓reduceIte, sepConj_emp]; sep_perm
    · refine AbiCallOk.conseq (by dsimp [dropGlueStringErrorSpec]; omega)
        (fun rb => ?_) (fun _ _ => ?_) hraw
      · dsimp only [dropGlueStringErrorSpec]
        simp only [hcap, ↓reduceIte]
        refine pure_sepConj_elim_left fun hx0 => ?_
        exact pure_sepConj_intro_left ⟨hx0, hCapLt⟩ (by sep_perm)
      · dsimp only [dropGlueStringErrorSpec]
        simp only [b1, hcap, ↓reduceIte]; sep_perm
  have hDropDyn : AbiCallOk onExit dropDynFn ctx
      { stackNeed := 48 + deallocStack
        pre := fun rb =>
          ⌜rb.x0 = sePtr ∧ rb.x1 = vtPtr⌝ ∗
          DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded ∗
          StringErrorAt Block sePtr cap bufPtr bs maxReq ∗ Heap b
        post := fun _ _ =>
          DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded ∗ Heap b2 } := by
    have hraw := drop_box_raw_dyn_error_atom_ok Heap Block afterDealloc b1 sePtr vtPtr dropStrFn
      24 8 .discarded (StringErrorAt Block sePtr cap bufPtr bs maxReq ∗ Heap b)
      (ptsToUninit sePtr 24 ∗ Block sePtr 24 ∗ Heap b1) emp deallocStack deallocStack
      hCodeDropDyn hVenDropDyn hNotUndefDealloc
      (fun h0 => absurd h0 hDropStrNz)
      (fun _ => hDropStr)
      (fun h => by omega)
      (fun _ => by sep_perm)
      (fun hpos hpow hle => hDealloc b1 sePtr 24 8 hpos hpow hle)
    refine AbiCallOk.conseq (by dsimp [dropBoxRawDynErrorSpec]; simp)
      (fun rb => ?_) (fun _ _ => ?_) hraw
    · dsimp only [dropBoxRawDynErrorSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, fun _ => ⟨by simp [Pure.IsPow2Align16], by decide⟩⟩ (by sep_perm)
    · dsimp only [dropBoxRawDynErrorSpec]
      simp only [show (24 : Nat) ≠ 0 by decide, ↓reduceIte, emp_sepConj]; sep_perm
  have hCustomDrop : AbiCallOk onExit (pl.symAddr ioCustomDropSym) ctx
      (customDropSpec customPtr sePtr vtPtr dropDynFn
        (DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded ∗
          StringErrorAt Block sePtr cap bufPtr bs maxReq ∗ Heap b)
        (DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded ∗ Heap b2)
        (48 + deallocStack)) := by
    rw [hSymCustomDrop]
    exact custom_drop_atom_ok hCodeCustomDrop customPtr sePtr vtPtr dropDynFn _ _ _ hDropDyn
  have hDropCustom : AbiCallOk onExit dropCustomFn ctx
      { stackNeed := 32 + Nat.max (48 + deallocStack) deallocStack
        pre := fun rb =>
          ⌜rb.x0 = customPtr⌝ ∗
          ptsToU64 (customPtr + 24#64) .full dropCustomFn ∗
          (⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
           ptsToU64 customPtr .full sePtr ∗
           ptsToU64 (customPtr + 8#64) .full vtPtr ∗
           ptsToU64 (customPtr + 16#64) .full dropDynFn ∗
           ptsToU8 (customPtr + 32#64) .full kind ∗
           ptsToUninit (customPtr + 33#64) 7 ∗
           Block customPtr 40 ∗
           DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded ∗
           StringErrorAt Block sePtr cap bufPtr bs maxReq ∗ Heap b)
        post := fun _ _ => DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded ∗ Heap b3 } := by
    have hraw := drop_box_raw_custom_atom_ok Heap Block afterDealloc b2 customPtr sePtr vtPtr
      dropDynFn dropCustomFn kind
      (DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded ∗
        StringErrorAt Block sePtr cap bufPtr bs maxReq ∗ Heap b)
      (DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded)
      (48 + deallocStack) deallocStack
      hCodeDropCustom hVenDropCustom1 hVenDropCustom2 hNotUndefCustomDrop hNotUndefDealloc
      hCustomDrop (hDealloc b2 customPtr 40 8 (by decide) (by simp [Pure.IsPow2Align16]) (by decide))
    refine AbiCallOk.conseq (by dsimp [dropBoxRawCustomSpec]; omega)
      (fun rb => ?_) (fun _ _ => ?_) hraw
    · dsimp only [dropBoxRawCustomSpec, CustomHeaderAt]; sep_perm
    · dsimp only [dropBoxRawCustomSpec]; sep_perm
  have hOwner := custom_owner_drop_atom_ok hCodeOwnerDrop ownerPtr customPtr dropCustomFn _ _ _ hDropCustom
  refine AbiCallOk.of_exact_stack fun rb0 hsp => ?_
  have hVtCtx : ctx ⊢ DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded :=
    Entails.trans hVtLoaded (string_error_vtable_loaded pl hVtAlign hVtNoWrap)
  have hstep := hOwner rb0 (32 + Nat.max (48 + deallocStack) deallocStack) hsp (Nat.le_refl _)
  refine Reaches.conseq ?_ ?_ hstep
  · dsimp only [customOwnerDropSpec, CustomHeaderAt]
    have hdup : ctx ⊢ ctx ∗ DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded :=
      Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hVtCtx)
    refine Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)
  · intro pc'
    refine pure_sepConj_elim_left fun hpc' => sepExists_elim fun rb' =>
      pure_sepConj_elim_left fun hcs => ?_
    refine pure_sepConj_intro_left hpc' (Entails.trans ?_ (sepExists_intro _ rb'))
    dsimp only [customOwnerDropSpec]
    refine pure_sepConj_intro_left hcs ?_
    refine Entails.trans (by sep_perm :
      regsOwn rb' ∗ StackBelow rb0.sp (32 + (48 + deallocStack).max deallocStack) ∗
        ptsToU64 ownerPtr .full customPtr ∗ DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded ∗ Heap b3 ⊢
      DynErrorVtableAt vtPtr dropStrFn 24 8 .discarded ∗
        (regsOwn rb' ∗ StackBelow rb0.sp (32 + (48 + deallocStack).max deallocStack) ∗
          ptsToU64 ownerPtr .full customPtr ∗ Heap b3)) ?_
    exact sepConj_elim_right _ _

end VerifiedLibraries.RustStd

end