/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec

/-!
# Rust Panic Entry & Formatting Wrappers (`LibsignalBinary.Proofs.Runtime.PanicFmt`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for all 19 Rust panic entry wrappers in
`RustPanicWrapperContracts` up to `std::panicking::panic_with_hook`
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.PanicFmt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches
  ptsTo ptsToUninit CodeAtomLoaded RODataAtomLoaded GotSlotFrozen
)
open AtomSep.ObjLink (LinkPlacement TargetRef)
open VerifiedLibraries.RustStd (divergeSpec)
open LibsignalBinary.Generated.Runtime (
  rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom
  rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom
  rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom
  rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom
  rNvNtCs2kXltWtc1W_4core9panicking5panicAtom
  rNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_checkAtom
  rNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_failAtom
  rNvNtCs2kXltWtc1W_4core6option13unwrap_failedAtom
  rNvNtCs2kXltWtc1W_4core6result13unwrap_failedAtom
  rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom
  rINvNtCs2kXltWtc1W_4core9panicking13assert_failedjjEB4Atom
  rINvNtCs2kXltWtc1W_4core9panicking13assert_failedyyEB4Atom
  rNvNtCs2kXltWtc1W_4core9panicking19assert_failed_innerAtom
  lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_relAtom
  lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_286Atom
  oUTLINED_FUNCTION_0Atom
  rNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failedAtom
  alloc_cli_oUTLINED_FUNCTION_0Atom
  rNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_mul_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_neg_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_shl_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumedAtom
)
open LibsignalBinary.Proofs.Runtime.Defs (
  panicWithHookSym endShortBacktraceSym rustBeginUnwindSym panicFmtSym panicSym
  panicBoundsCheckSym sliceIndexFailSym optionUnwrapFailedSym resultUnwrapFailedSym
  optionExpectFailedSym assertFailedU32Sym assertFailedUsizeSym assertFailedInnerSym
  vecRemoveAssertFailedSym capacityOverflowSym
  panicConstAddSym panicConstMulSym panicConstNegSym panicConstShlSym panicConstSubSym
  panicConstAsyncSym fmtDisplayUsizeSym fmtDisplayArgumentsSym fmtDisplayU32Sym
  assertFailedInnerSpec rustBeginUnwindSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeLoadedCtx RustPanicWrapperContracts
)

/-! ## 1. Pure & Spatial Framing Helpers -/

private theorem stack_slot_toNat {sp : BitVec 64} {frame off : Nat}
    (hsp : frame ≤ sp.toNat) (hoff : off ≤ frame) (hframe : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
  have hlt := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hframe]; omega)]
    simp [Nat.mod_eq_of_lt hframe]
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp.toNat - frame + off < 2 ^ 64)]

private theorem stack_slot_bound {sp : BitVec 64} {frame off sz : Nat}
    (hsp : frame ≤ sp.toNat) (hoff : off + sz ≤ frame) (hframe : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hlt := sp.isLt; rw [stack_slot_toNat hsp (by omega) hframe]; omega

private theorem stack_slot_align8 {sp : BitVec 64} {frame off : Nat}
    (hal : sp.toNat % 16 = 0) (hsp : frame ≤ sp.toNat)
    (hf8 : frame % 8 = 0) (ho8 : off % 8 = 0) (hoff : off ≤ frame)
    (hframe : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [stack_slot_toNat hsp hoff hframe]; omega

private theorem stack_slot_ne_zero {sp : BitVec 64} {frame off : Nat}
    (hsp : frame ≤ sp.toNat) (ho_pos : 0 < off) (hoff : off ≤ frame)
    (hframe : frame < 2 ^ 64 := by decide) :
    sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off ≠ 0#64 := fun hz => by
  have h0 : (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat = 0 := by rw [hz]; rfl
  rw [stack_slot_toNat hsp hoff hframe] at h0; omega

private theorem readSlice_triple64_w0 (a b c : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ leBytes64 c) 0 8) 0 = a := by
  have hs : AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ leBytes64 c) 0 8 = leBytes64 a := by
    rw [List.append_assoc, AtomSep.Pure.readSlice, List.drop_zero,
        List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  rw [hs]; exact AtomSep.word64OfBytesLE_leBytes64 a

private theorem readSlice_triple64_mid16 (a b c : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ leBytes64 c) 8 16 =
      leBytes64 b ++ leBytes64 c := by
  rw [List.append_assoc, AtomSep.Pure.readSlice,
      show ((leBytes64 a) ++ (leBytes64 b ++ leBytes64 c)).drop 8 = leBytes64 b ++ leBytes64 c from by
        simpa using List.drop_left' (l₁ := leBytes64 a) (l₂ := leBytes64 b ++ leBytes64 c) (by simp)]
  exact List.take_of_length_le (by simp)

private theorem readSlice_triple64_mid16_w0 (a b c : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ leBytes64 c) 8 16) 0 = b := by
  rw [readSlice_triple64_mid16]; exact AtomSep.word64OfBytesLE_append_leBytes64_zero b (leBytes64 c)

private theorem readSlice_triple64_mid16_w8 (a b c : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ leBytes64 c) 8 16) 8 = c := by
  rw [readSlice_triple64_mid16]
  exact (AtomSep.word64OfBytesLE_append_leBytes64_eight b (leBytes64 c)).trans
    (AtomSep.word64OfBytesLE_leBytes64 c)

private theorem word64_readSlice16_zero_eq {bs : List (BitVec 8)} (h16 : 16 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0 = word64OfBytesLE bs 0 := by
  have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := AtomSep.Pure.readSlice bs 0 16) (off := 0)
    (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)
  have h2 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have htake : ((AtomSep.Pure.readSlice bs 0 16).drop 0).take 8 = (bs.drop 0).take 8 := by
    simp only [AtomSep.Pure.readSlice, List.drop_zero, List.take_take]; rfl
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
    congrArg (fun x => word64OfBytesLE x 0) (by rw [h1, htake, ← h2] :
      leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0) = leBytes64 (word64OfBytesLE bs 0))

private theorem and_ff_cases_of_trunc8_lt3 {x : BitVec 64} (h : (x.truncate 8).toNat < 3) :
    x &&& 0xff#64 = 0#64 ∨ x &&& 0xff#64 = 1#64 ∨ x &&& 0xff#64 = 2#64 := by
  have heq : (x &&& 0xff#64).toNat = (x.truncate 8).toNat := by
    change (x &&& 255#64).toNat = x.toNat % 256
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  rcases (by omega : (x &&& 0xff#64).toNat = 0 ∨ (x &&& 0xff#64).toNat = 1 ∨
      (x &&& 0xff#64).toNat = 2) with h0 | h1 | h2
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1))
  · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h2))

/-! ## 2. `panic_handler::{closure#0}` -> `_rust_end_short_backtrace` -> `rust_begin_unwind` -/

private def panicHandlerClosureSpec (hookStack : Nat)
    (closurePtr argsPtr locPtr infoPtr : BitVec 64)
    (dqInfo dqArgs : Dfrac) (infoBytes argsBytes : List (BitVec 8)) (P : SepProp) : AbiSpec where
  stackNeed := 64 + hookStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ closurePtr ≠ 0#64 ∧ closurePtr.toNat % 8 = 0 ∧
      closurePtr.toNat + 24 ≤ 2 ^ 64 ∧ infoPtr ≠ 0#64 ∧ infoPtr.toNat % 8 = 0 ∧
      infoPtr.toNat + infoBytes.length ≤ 2 ^ 64 ∧ 18 ≤ infoBytes.length ∧
      argsPtr ≠ 0#64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      argsBytes.length = 16⌝ ∗
    ptsTo closurePtr .full (leBytes64 argsPtr ++ leBytes64 locPtr ++ leBytes64 infoPtr) ∗
    ptsTo infoPtr dqInfo infoBytes ∗ ptsTo argsPtr dqArgs argsBytes ∗ P
  post := fun _ _ => ⌜False⌝

private def endShortBacktraceSpec (hookStack : Nat)
    (closurePtr argsPtr locPtr infoPtr : BitVec 64)
    (dqInfo dqArgs : Dfrac) (infoBytes argsBytes : List (BitVec 8)) (P : SepProp) : AbiSpec where
  stackNeed := 80 + hookStack
  pre := (panicHandlerClosureSpec hookStack closurePtr argsPtr locPtr infoPtr
    dqInfo dqArgs infoBytes argsBytes P).pre
  post := fun _ _ => ⌜False⌝

private theorem panic_handler_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hookStack : Nat) (closurePtr argsPtr locPtr infoPtr : BitVec 64)
    (dqInfo dqArgs : Dfrac) (infoBytes argsBytes : List (BitVec 8)) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit
      (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      (panicHandlerClosureSpec hookStack closurePtr argsPtr locPtr infoPtr
        dqInfo dqArgs infoBytes argsBytes P) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven1 := hpl.ven_panic_handler_hook1; have hven2 := hpl.ven_panic_handler_hook2
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [panicHandlerClosureSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = closurePtr ∧ closurePtr ≠ 0#64 ∧ closurePtr.toNat % 8 = 0 ∧
      closurePtr.toNat + 24 ≤ 2 ^ 64 ∧ infoPtr ≠ 0#64 ∧ infoPtr.toNat % 8 = 0 ∧
      infoPtr.toNat + infoBytes.length ≤ 2 ^ 64 ∧ 18 ≤ infoBytes.length ∧
      argsPtr ≠ 0#64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ argsBytes.length = 16)
    (by sep_frame)
  rintro ⟨hx0, hcl_nz, hcl_al, hcl_24, hi_nz, hi_al, hi_bd, hi_len, ha_nz, ha_al, ha_bd, ha_len⟩
  subst hx0; sym_stack_alloc 64; sym_steps 5; rw [readSlice_triple64_w0]; sym_steps
  sym_branch <;>
    (sym_step; rw [readSlice_triple64_mid16_w0, readSlice_triple64_mid16_w8]; sym_steps; sym_call hhook
     exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim)

private theorem end_short_backtrace_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hookStack : Nat) (closurePtr argsPtr locPtr infoPtr : BitVec 64)
    (dqInfo dqArgs : Dfrac) (infoBytes argsBytes : List (BitVec 8)) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit (pl.symAddr endShortBacktraceSym) ctx
      (endShortBacktraceSpec hookStack closurePtr argsPtr locPtr infoPtr
        dqInfo dqArgs infoBytes argsBytes P) := by
  rw [hpl.sym_end_short_backtrace]
  have hcode : ctx ⊢ CodeAtomLoaded
      rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_end_short_backtrace
  have hcl := panic_handler_closure_atom_ok hookStack closurePtr argsPtr locPtr infoPtr
    dqInfo dqArgs infoBytes argsBytes P hpl hctx hhook
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [endShortBacktraceSpec, panicHandlerClosureSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = closurePtr ∧ closurePtr ≠ 0#64 ∧ closurePtr.toNat % 8 = 0 ∧
      closurePtr.toNat + 24 ≤ 2 ^ 64 ∧ infoPtr ≠ 0#64 ∧ infoPtr.toNat % 8 = 0 ∧
      infoPtr.toNat + infoBytes.length ≤ 2 ^ 64 ∧ 18 ≤ infoBytes.length ∧
      argsPtr ≠ 0#64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ argsBytes.length = 16)
    (by sep_frame)
  rintro ⟨hx0, hcl_nz, hcl_al, hcl_24, hi_nz, hi_al, hi_bd, hi_len, ha_nz, ha_al, ha_bd, ha_len⟩
  sym_stack_alloc 16; sym_steps; sym_call hcl
  exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim

/-- `0-sorry` `RuntimeLoadedCtx` contract for `rust_begin_unwind`. -/
theorem rust_begin_unwind_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hookStack : Nat) (infoPtr argsPtr : BitVec 64)
    (dqInfo dqArgs : Dfrac) (infoBytes argsBytes : List (BitVec 8)) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit (pl.symAddr rustBeginUnwindSym) ctx
      (rustBeginUnwindSpec hookStack infoPtr argsPtr dqInfo dqArgs infoBytes argsBytes P) := by
  rw [hpl.sym_rust_begin_unwind]
  have hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_rust_begin_unwind
  apply AbiCallOk.of_exact_stack; intro rb hsp_al; dsimp only [rustBeginUnwindSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = infoPtr ∧ infoPtr ≠ 0#64 ∧ infoPtr.toNat % 8 = 0 ∧
      infoPtr.toNat + infoBytes.length ≤ 2 ^ 64 ∧ 18 ≤ infoBytes.length ∧
      word64OfBytesLE infoBytes 0 = argsPtr ∧ argsPtr ≠ 0#64 ∧ argsPtr.toNat % 8 = 0 ∧
      argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ argsBytes.length = 16)
    (by sep_frame)
  rintro ⟨rfl, hi_nz, hi_al, hi_bd, hi_len, hargs_w0, ha_nz, ha_al, ha_bd, ha_len⟩
  sym_stack_alloc 48; have hsp_bound : 48 ≤ rb.sp.toNat := by assumption
  sym_steps; rw [word64_readSlice16_zero_eq (by omega), hargs_w0]
  let locPtr := word64OfBytesLE (AtomSep.Pure.readSlice infoBytes 0 16) 8
  have hmerge :
      (ptsTo (rb.sp - 48#64 + 8#64) .full (leBytes64 argsPtr ++ leBytes64 locPtr) ∗
       ptsTo (rb.sp - 48#64 + 24#64) .full (leBytes64 rb.x0)) ⊢
      ptsTo (rb.sp - 48#64 + 8#64) .full (leBytes64 argsPtr ++ leBytes64 locPtr ++ leBytes64 rb.x0) := by
    have hadd : rb.sp - 48#64 + 8#64 + BitVec.ofNat 64 (leBytes64 argsPtr ++ leBytes64 locPtr).length =
        rb.sp - 48#64 + 24#64 := by
      rw [show (leBytes64 argsPtr ++ leBytes64 locPtr).length = 16 by simp]
      exact AtomSep.atomAddr_add_off_add (rb.sp - 48#64) 8 16
    rw [← hadd, ← AtomSep.ptsTo_append (by simp)]; exact Entails.rfl
  sep_rw [hmerge]
  have hcl_nz : rb.sp - 48#64 + 8#64 ≠ 0#64 := stack_slot_ne_zero hsp_bound (by decide) (by decide)
  have hcl_al : (rb.sp - 48#64 + 8#64).toNat % 8 = 0 :=
    stack_slot_align8 hsp_al hsp_bound (by decide) (by decide) (by decide)
  have hcl_24 : (rb.sp - 48#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := stack_slot_bound hsp_bound (by decide)
  have hend := end_short_backtrace_sym_ok hookStack (rb.sp - 48#64 + 8#64) argsPtr locPtr rb.x0
    dqInfo dqArgs infoBytes argsBytes P hpl hctx hhook
  sym_call hend; exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim

/-! ## 3. `core::panicking::panic_fmt` & Direct Diverging Panic Wrappers -/

/-- `0-sorry` `RuntimeLoadedCtx` contract for `core::panicking::panic_fmt`. -/
theorem panic_fmt_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hookStack : Nat) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (divergeSpec (192 + hookStack) P) := by
  rw [hpl.sym_panic_fmt]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_panic_fmt
  apply AbiCallOk.of_exact_stack; intro rb hsp_al; dsimp only [divergeSpec]
  sym_stack_alloc 64
  have hsp_bound : 64 ≤ rb.sp.toNat := by assumption
  sym_steps
  let argsPtr := rb.sp - 64#64 + 8#64; let infoPtr := rb.sp - 64#64 + 24#64
  let argsBytes := leBytes64 rb.x0 ++ leBytes64 rb.x1
  let infoTail := leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)))
  let infoBytes := (leBytes64 argsPtr ++ leBytes64 rb.x2) ++ infoTail
  have hmerge_info : (ptsTo infoPtr .full (leBytes64 argsPtr ++ leBytes64 rb.x2) ∗
      ptsTo (rb.sp - 64#64 + 40#64) .full infoTail) ⊢ ptsTo infoPtr .full infoBytes := by
    have hadd : infoPtr + BitVec.ofNat 64 (leBytes64 argsPtr ++ leBytes64 rb.x2).length =
        rb.sp - 64#64 + 40#64 := by
      dsimp only [infoPtr]; rw [show (leBytes64 argsPtr ++ leBytes64 rb.x2).length = 16 by simp]
      exact AtomSep.atomAddr_add_off_add (rb.sp - 64#64) 24 16
    rw [← hadd, ← AtomSep.ptsTo_append (by simp [infoTail])]; exact Entails.rfl
  sep_rw [hmerge_info]
  have hi_nz : infoPtr ≠ 0#64 := stack_slot_ne_zero hsp_bound (by decide) (by decide)
  have hi_al : infoPtr.toNat % 8 = 0 := stack_slot_align8 hsp_al hsp_bound (by decide) (by decide) (by decide)
  have hi_len : infoBytes.length = 18 := by simp [infoBytes, infoTail]
  have hi_bd : infoPtr.toNat + infoBytes.length ≤ 2 ^ 64 := by rw [hi_len]; exact stack_slot_bound hsp_bound (by decide)
  have ha_nz : argsPtr ≠ 0#64 := stack_slot_ne_zero hsp_bound (by decide) (by decide)
  have ha_al : argsPtr.toNat % 8 = 0 := stack_slot_align8 hsp_al hsp_bound (by decide) (by decide) (by decide)
  have ha_bd : argsPtr.toNat + 16 ≤ 2 ^ 64 := stack_slot_bound hsp_bound (by decide)
  have ha_len : argsBytes.length = 16 := by simp [argsBytes]
  have hw0 : word64OfBytesLE infoBytes 0 = argsPtr := by
    dsimp only [infoBytes]; rw [List.append_assoc]
    exact AtomSep.word64OfBytesLE_append_leBytes64_zero argsPtr (leBytes64 rb.x2 ++ infoTail)
  have hunw := rust_begin_unwind_in_runtime_ctx hookStack infoPtr argsPtr .full .full
    infoBytes argsBytes P hpl hctx hhook
  sym_call hunw; exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim

set_option hygiene false in
local macro "panic_wrapper_thm" name:ident sym:ident symF:ident venF:ident atom:ident
    callee:ident totalStk:num frameStk:num : command => `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] (hookStack : Nat) (P : SepProp)
      (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
      (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx (divergeSpec ($totalStk + hookStack) P) := by
    rw [hpl.$symF]
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
    have hven := hpl.$venF
    have hcal := $callee hookStack P hpl hctx hhook
    apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [divergeSpec]
    sym_stack_alloc $frameStk; sym_steps; sym_call hcal
    exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim)

panic_wrapper_thm panic_in_runtime_ctx panicSym sym_panic ven_panic
  rNvNtCs2kXltWtc1W_4core9panicking5panicAtom panic_fmt_in_runtime_ctx 208 16
panic_wrapper_thm option_unwrap_failed_in_runtime_ctx optionUnwrapFailedSym sym_option_unwrap_failed
  ven_option_unwrap_failed rNvNtCs2kXltWtc1W_4core6option13unwrap_failedAtom panic_in_runtime_ctx 224 16
panic_wrapper_thm capacity_overflow_in_runtime_ctx capacityOverflowSym sym_capacity_overflow
  ven_capacity_overflow rNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflowAtom panic_fmt_in_runtime_ctx 208 16
panic_wrapper_thm panic_const_add_in_runtime_ctx panicConstAddSym sym_panic_const_add ven_panic_const_add
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom panic_fmt_in_runtime_ctx 208 16
panic_wrapper_thm panic_const_mul_in_runtime_ctx panicConstMulSym sym_panic_const_mul ven_panic_const_mul
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_mul_overflowAtom panic_fmt_in_runtime_ctx 208 16
panic_wrapper_thm panic_const_neg_in_runtime_ctx panicConstNegSym sym_panic_const_neg ven_panic_const_neg
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_neg_overflowAtom panic_fmt_in_runtime_ctx 208 16
panic_wrapper_thm panic_const_shl_in_runtime_ctx panicConstShlSym sym_panic_const_shl ven_panic_const_shl
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_shl_overflowAtom panic_fmt_in_runtime_ctx 208 16
panic_wrapper_thm panic_const_sub_in_runtime_ctx panicConstSubSym sym_panic_const_sub ven_panic_const_sub
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom panic_fmt_in_runtime_ctx 208 16
panic_wrapper_thm panic_const_async_in_runtime_ctx panicConstAsyncSym sym_panic_const_async ven_panic_const_async
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumedAtom panic_fmt_in_runtime_ctx 208 16
panic_wrapper_thm option_expect_failed_in_runtime_ctx optionExpectFailedSym sym_option_expect_failed
  ven_option_expect_failed rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom panic_fmt_in_runtime_ctx 240 48
panic_wrapper_thm result_unwrap_failed_in_runtime_ctx resultUnwrapFailedSym sym_result_unwrap_failed
  ven_result_unwrap_failed rNvNtCs2kXltWtc1W_4core6result13unwrap_failedAtom panic_fmt_in_runtime_ctx 272 80

theorem panic_bounds_check_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hookStack : Nat) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit (pl.symAddr panicBoundsCheckSym) ctx (divergeSpec (256 + hookStack) P) := by
  rw [hpl.sym_panic_bounds_check]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_checkAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hgot : ctx ⊢ GotSlotFrozen pl (TargetRef.sym fmtDisplayUsizeSym false) :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_panic_bounds_check
  have hpfmt := panic_fmt_in_runtime_ctx hookStack P hpl hctx hhook
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [divergeSpec]
  sym_stack_alloc 64; sym_steps; sym_call hpfmt
  exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim

theorem slice_index_fail_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hookStack : Nat) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit (pl.symAddr sliceIndexFailSym) ctx (divergeSpec (256 + hookStack) P) := by
  rw [hpl.sym_slice_index_fail]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_failAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hgot : ctx ⊢ GotSlotFrozen pl (TargetRef.sym fmtDisplayUsizeSym false) :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven1 := hpl.ven_slice_index_fail_1; have hven2 := hpl.ven_slice_index_fail_2
  have hven3 := hpl.ven_slice_index_fail_3
  have hpfmt := panic_fmt_in_runtime_ctx hookStack P hpl hctx hhook
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [divergeSpec]
  sym_stack_alloc 64; sym_steps
  sym_branch
  · sym_steps; sym_branch
    · sym_steps; sym_call hpfmt; exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim
    · sym_steps; sym_branch <;>
        (sym_steps; sym_call hpfmt; exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim)
  · sym_steps; sym_call hpfmt; exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim

/-! ## 4. `assert_failed_inner`, `assert_failed<u32/usize>`, and `Vec::remove::assert_failed` -/

private theorem reaches_with_roData_slice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {atom : AtomSep.ObjLink.ObjDataAtom} {pl : LinkPlacement}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (h : ∀ slice, slice.length = atom.size →
      Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded slice ∗ P) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  have hex : (ctx ∗ P) ⊢ (∃ₛ slice, ⌜slice.length = atom.size⌝ ∗
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded slice ∗ P)) := by
    refine Entails.trans (AtomSep.sepConj_mono_left P (Entails.of_eq (AtomSep.pers_dup ctx))) ?_
    rw [AtomSep.sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_mono_right ctx (AtomSep.sepConj_mono_left P hro)) ?_
    unfold RODataAtomLoaded
    rw [AtomSep.sepConj_comm ctx _, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_mono fun slice => ?_
    rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
    exact AtomSep.pure_sepConj_elim_left fun hreal =>
      AtomSep.pure_sepConj_intro_left (AtomSep.ObjLink.dataAtomRealizesSlice_bounds hreal).1 (by sep_cancel)
  exact Reaches.mono_pre hex (Reaches.exists_left fun slice => Reaches.pure_left (h slice))

theorem assert_failed_inner_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hookStack : Nat) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit (pl.symAddr assertFailedInnerSym) ctx
      (assertFailedInnerSpec (336 + hookStack) P) := by
  rw [hpl.sym_assert_failed_inner]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking19assert_failed_innerAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hsw_rel : ctx ⊢ RODataAtomLoaded
      lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_relAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hsw_286 : ctx ⊢ RODataAtomLoaded
      lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_286Atom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hgot : ctx ⊢ GotSlotFrozen pl (TargetRef.sym fmtDisplayArgumentsSym false) :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrel_al := hpl.switch_rel_align; have hrel_bd := hpl.switch_rel_bound
  have h286_al := hpl.switch_286_align; have h286_bd := hpl.switch_286_bound
  have hven := hpl.ven_assert_failed_inner
  have hpfmt := panic_fmt_in_runtime_ctx hookStack P hpl hctx hhook
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [assertFailedInnerSpec]
  apply Reaches.assert_pure (φ := (rb.x0.truncate 8).toNat < 3) (by sep_frame); intro hkind
  refine reaches_with_roData_slice hsw_rel fun sliceRel hsliceRel_raw => ?_
  have hsliceRel : sliceRel.length = 12 := hsliceRel_raw
  have hctx_sub : (ctx ∗ ptsTo (pl.atomAddr
      lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_relAtom.id)
      .discarded sliceRel) ⊢ ctx := AtomSep.sepConj_elim_left _ _
  have hcode' := Entails.trans hctx_sub hcode
  have hpfmt' := AbiCallOk.mono_ctx hctx_sub hpfmt
  sym_stack_alloc 144; sym_steps 4
  rcases and_ff_cases_of_trunc8_lt3 hkind with hk | hk | hk <;>
  · rw [hk]; sym_steps
    sym_branch <;>
      (sym_steps; sym_call hpfmt'; exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim)

private theorem outlined_0_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hookStack : Nat) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_0Atom.id) ctx
      (assertFailedInnerSpec (336 + hookStack) P) := by
  have hcode : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_0Atom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_outlined_0
  have hinner := assert_failed_inner_in_runtime_ctx hookStack P hpl hctx hhook
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [assertFailedInnerSpec]
  sym_steps 6; sym_call hinner

set_option hygiene false in
local macro "assert_failed_thm" name:ident sym:ident symF:ident venF:ident atom:ident : command => `(
  theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] (hookStack : Nat) (P : SepProp)
      (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
      (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
      AbiCallOk onExit (pl.symAddr $sym) ctx (assertFailedInnerSpec (368 + hookStack) P) := by
    rw [hpl.$symF]
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl := Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
    have hven := hpl.$venF
    have hout := outlined_0_atom_ok hookStack P hpl hctx hhook
    apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [assertFailedInnerSpec]
    sym_stack_alloc 32; sym_steps; sym_call hout
    exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim)

assert_failed_thm assert_failed_u32_in_runtime_ctx assertFailedU32Sym sym_assert_failed_u32
  ven_assert_failed_u32 rINvNtCs2kXltWtc1W_4core9panicking13assert_failedjjEB4Atom
assert_failed_thm assert_failed_usize_in_runtime_ctx assertFailedUsizeSym sym_assert_failed_usize
  ven_assert_failed_usize rINvNtCs2kXltWtc1W_4core9panicking13assert_failedyyEB4Atom

private def allocOutlined0Spec (hookStack : Nat) (callerSp : BitVec 64) (P : SepProp) : AbiSpec where
  stackNeed := 192 + hookStack
  pre := fun rb => ⌜rb.sp = callerSp ∧ (callerSp + 16#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit (callerSp + 16#64) 32 ∗ P
  post := fun _ _ => ⌜False⌝

private theorem alloc_outlined_0_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hookStack : Nat) (callerSp : BitVec 64) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit (pl.atomAddr alloc_cli_oUTLINED_FUNCTION_0Atom.id) ctx
      (allocOutlined0Spec hookStack callerSp P) := by
  have hcode : ctx ⊢ CodeAtomLoaded alloc_cli_oUTLINED_FUNCTION_0Atom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_alloc_outlined_0
  have hpfmt := panic_fmt_in_runtime_ctx hookStack P hpl hctx hhook
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [allocOutlined0Spec]
  apply Reaches.assert_pure (φ := rb.sp = callerSp ∧ (callerSp + 16#64).toNat + 32 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hsp_eq, hbd⟩; subst hsp_eq; sym_steps 4; sym_call hpfmt

theorem vec_remove_assert_failed_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hookStack : Nat) (P : SepProp)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P)) :
    AbiCallOk onExit (pl.symAddr vecRemoveAssertFailedSym) ctx (divergeSpec (256 + hookStack) P) := by
  rw [hpl.sym_vec_remove_assert_failed]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failedAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hgot : ctx ⊢ GotSlotFrozen pl (TargetRef.sym fmtDisplayU32Sym false) :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl.ven_vec_remove_assert_failed
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [divergeSpec]
  sym_stack_alloc 64
  have hsp_bound : 64 ≤ rb.sp.toNat := by assumption
  sym_steps
  have hbd32 : (rb.sp - 64#64 + 16#64).toNat + 32 ≤ 2 ^ 64 := stack_slot_bound hsp_bound (by decide)
  have hout := alloc_outlined_0_atom_ok hookStack (rb.sp - 64#64) P hpl hctx hhook
  sym_call hout; exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim

/-! ## 5. Assembled `RustPanicWrapperContracts` Bundle -/

/-- `0-sorry` assembly of all 19 `RustPanicWrapperContracts` in `RuntimeLoadedCtx pl`. -/
theorem rust_panic_wrappers_holds {pl : LinkPlacement} (hpl : RuntimePlacement pl) :
    RustPanicWrapperContracts pl where
  rust_begin_unwind_ok := fun s i a di da ib ab P hc hh =>
    rust_begin_unwind_in_runtime_ctx s i a di da ib ab P hpl hc hh
  panic_fmt_ok := fun s P hc hh => panic_fmt_in_runtime_ctx s P hpl hc hh
  panic_ok := fun s P hc hh => panic_in_runtime_ctx s P hpl hc hh
  panic_bounds_check_ok := fun s P hc hh => panic_bounds_check_in_runtime_ctx s P hpl hc hh
  slice_index_fail_ok := fun s P hc hh => slice_index_fail_in_runtime_ctx s P hpl hc hh
  option_unwrap_failed_ok := fun s P hc hh => option_unwrap_failed_in_runtime_ctx s P hpl hc hh
  result_unwrap_failed_ok := fun s P hc hh => result_unwrap_failed_in_runtime_ctx s P hpl hc hh
  option_expect_failed_ok := fun s P hc hh => option_expect_failed_in_runtime_ctx s P hpl hc hh
  assert_failed_inner_ok := fun s P hc hh => assert_failed_inner_in_runtime_ctx s P hpl hc hh
  assert_failed_u32_ok := fun s P hc hh => assert_failed_u32_in_runtime_ctx s P hpl hc hh
  assert_failed_usize_ok := fun s P hc hh => assert_failed_usize_in_runtime_ctx s P hpl hc hh
  vec_remove_assert_failed_ok := fun s P hc hh => vec_remove_assert_failed_in_runtime_ctx s P hpl hc hh
  capacity_overflow_ok := fun s P hc hh => capacity_overflow_in_runtime_ctx s P hpl hc hh
  panic_const_add_ok := fun s P hc hh => panic_const_add_in_runtime_ctx s P hpl hc hh
  panic_const_mul_ok := fun s P hc hh => panic_const_mul_in_runtime_ctx s P hpl hc hh
  panic_const_neg_ok := fun s P hc hh => panic_const_neg_in_runtime_ctx s P hpl hc hh
  panic_const_shl_ok := fun s P hc hh => panic_const_shl_in_runtime_ctx s P hpl hc hh
  panic_const_sub_ok := fun s P hc hh => panic_const_sub_in_runtime_ctx s P hpl hc hh
  panic_const_async_ok := fun s P hc hh => panic_const_async_in_runtime_ctx s P hpl hc hh

end LibsignalBinary.Proofs.Runtime.PanicFmt
