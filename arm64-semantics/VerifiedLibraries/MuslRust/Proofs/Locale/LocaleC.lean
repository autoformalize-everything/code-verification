/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# C-Locale & Error-String Musl Proofs (`LocaleC`)

Placement-generic AtomSep machine-code proofs for the core musl C-locale, translation,
and `strerror` / `wctomb` functions in `VerifiedLibraries/MuslRust/Generated/MuslRustAtoms.lean`:
- `localeconv` (`3` insns, `0` B stack)
- `__ctype_get_mb_cur_max` (`7` insns, `0` B stack; returns `1` under C locale)
- `__lctrans_impl` (`1` insn, `0` B stack; identity on message pointer)
- `__lctrans` (`1` insn, `0` B stack; tail-jumps `__lctrans_impl`)
- `__lctrans_cur` (`4` insns, `0` B stack; loads `LC_MESSAGES`, tail-jumps `__lctrans_impl`)
- `locale_map_lctrans_impl` (`13` insns, `32` B stack; C-locale `lm = NULL` fast path)
- `__strerror_l` (`13` insns, `0` B stack; table lookup + tail-jump `__lctrans`)
- `strerror` (`3` insns, `0` B stack; loads `pthread_self()->locale`, tail-jumps `__strerror_l`)
- `wctomb` (`9` insns, `16` B stack; `NULL` stateless check + `wcrtomb` wrapper)

-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Musl Locale TLS Layout & Pure Helpers -/

public section

/-- Musl `struct __locale_struct` (6 category `locale_map *` pointers = 48 bytes).
    Under the C/POSIX locale, `cat0 = 0` (`LC_CTYPE`) and `cat5 = 0` (`LC_MESSAGES`). -/
@[expose] def muslLocaleStructPtsTo (locPtr : BitVec 64) (dq : Dfrac)
    (cat0 cat1 cat2 cat3 cat4 cat5 : BitVec 64) : SepProp :=
  ptsTo locPtr dq
    (leBytes64 cat0 ++ leBytes64 cat1 ++ leBytes64 cat2 ++
     leBytes64 cat3 ++ leBytes64 cat4 ++ leBytes64 cat5)

/-- Musl TLS pointer to the current thread's `struct __locale_struct` at `[TPIDR_EL0 - 0x30]`. -/
@[expose] def muslTlsLocalePtsTo (tp locPtr : BitVec 64) (dq : Dfrac)
    (cat0 cat1 cat2 cat3 cat4 cat5 : BitVec 64) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsTo (tp - 0x30#64) dq (leBytes64 locPtr) ∗
  muslLocaleStructPtsTo locPtr dq cat0 cat1 cat2 cat3 cat4 cat5

/-- `AbiSpec` for `localeconv() -> struct lconv *`. -/
@[expose] def localeconvSpec (lconvAddr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post _ rb' := ⌜rb'.x0 = lconvAddr⌝

/-- `AbiSpec` for `__ctype_get_mb_cur_max() -> size_t`.
    Returns `1` when `LC_CTYPE` (`cat0`) is `NULL` (C/POSIX locale), else `4` (UTF-8). -/
@[expose] def ctypeGetMbCurMaxSpec (tp locPtr : BitVec 64) (dq : Dfrac)
    (cat0 cat1 cat2 cat3 cat4 cat5 : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre _ := muslTlsLocalePtsTo tp locPtr dq cat0 cat1 cat2 cat3 cat4 cat5
  post _ rb' :=
    ⌜rb'.x0 = if cat0 == 0#64 then 1#64 else 4#64⌝ ∗
    muslTlsLocalePtsTo tp locPtr dq cat0 cat1 cat2 cat3 cat4 cat5

/-- `AbiSpec` for `__lctrans_impl(msg, lm) -> msg` (identity under C/POSIX locale when `lm = 0`). -/
@[expose] def lctransIdSpec (msg : BitVec 64) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre rb := ⌜rb.x0 = msg ∧ rb.x1 = 0#64⌝
  post _ rb' := ⌜rb'.x0 = msg⌝

/-- `AbiSpec` for `__lctrans_cur(msg) -> msg` when `LC_MESSAGES` (`cat5`) is `NULL` (C locale). -/
@[expose] def lctransCurSpec (msg tp locPtr : BitVec 64) (dq : Dfrac)
    (cat0 cat1 cat2 cat3 cat4 : BitVec 64) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre rb := ⌜rb.x0 = msg⌝ ∗ muslTlsLocalePtsTo tp locPtr dq cat0 cat1 cat2 cat3 cat4 0#64
  post _ rb' := ⌜rb'.x0 = msg⌝ ∗ muslTlsLocalePtsTo tp locPtr dq cat0 cat1 cat2 cat3 cat4 0#64

/-- Error message address returned by musl `__strerror_l(e, C_locale)`. -/
@[expose] def strerrorMsgAddr (pl : LinkPlacement) (e : BitVec 32) : BitVec 64 :=
  if e.toNat ≤ 131 then
    pl.atomAddr errmsgstrAtomId +
      (word16OfBytesLE errmsgidxAtom.bytes (2 * e.toNat)).zeroExtend 64
  else
    pl.atomAddr errmsgstrAtomId

/-- `AbiSpec` for `__strerror_l(e, loc) -> const char *` under C locale (`cat5 = 0`). -/
@[expose] def strerrorLSpec (pl : LinkPlacement) (e : BitVec 32) (locPtr : BitVec 64) (dq : Dfrac)
    (cat0 cat1 cat2 cat3 cat4 : BitVec 64) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜BitVec.truncate 32 rb.x0 = e ∧ rb.x1 = locPtr⌝ ∗
    muslLocaleStructPtsTo locPtr dq cat0 cat1 cat2 cat3 cat4 0#64
  post _ rb' :=
    ⌜rb'.x0 = strerrorMsgAddr pl e⌝ ∗
    muslLocaleStructPtsTo locPtr dq cat0 cat1 cat2 cat3 cat4 0#64

/-- `AbiSpec` for `strerror(e) -> char *` under C locale (`cat5 = 0`). -/
@[expose] def strerrorSpec (pl : LinkPlacement) (e : BitVec 32) (tp locPtr : BitVec 64) (dq : Dfrac)
    (cat0 cat1 cat2 cat3 cat4 : BitVec 64) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜BitVec.truncate 32 rb.x0 = e⌝ ∗
    muslTlsLocalePtsTo tp locPtr dq cat0 cat1 cat2 cat3 cat4 0#64
  post _ rb' :=
    ⌜rb'.x0 = strerrorMsgAddr pl e⌝ ∗
    muslTlsLocalePtsTo tp locPtr dq cat0 cat1 cat2 cat3 cat4 0#64

/-- `AbiSpec` for `wctomb(NULL, wc) -> 0` (stateless encoding query). -/
@[expose] def wctombNullSpec : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = 0#64⌝
  post _ rb' := ⌜rb'.x0 = 0#64⌝

/-- `AbiSpec` for `wctomb(s, wc)` when `s ≠ NULL`, parametric over a `wcrtomb` spec. -/
@[expose] def wctombCallSpec (wcrtombSpec : AbiSpec) (s : BitVec 64) (wc : BitVec 32) : AbiSpec where
  stackNeed := 16 + wcrtombSpec.stackNeed
  pre rb :=
    ⌜rb.x0 = s ∧ s ≠ 0#64 ∧ BitVec.truncate 32 rb.x1 = wc⌝ ∗
    wcrtombSpec.pre { rb with x0 := s, x1 := rb.x1, x2 := 0#64 }
  post rb0 rb' :=
    sepExists fun rbMid =>
      ⌜rb'.x0 = rbMid.x0⌝ ∗
      wcrtombSpec.post { rb0 with x0 := s, x1 := rb0.x1, x2 := 0#64 } rbMid

/-- Existential interface bundle for the 9 C-locale & error-string functions. -/
structure LocaleCIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  lconvAddr : BitVec 64
  localeconv_ok :
    AbiCallOk onExit (pl.symAddr "localeconv") Ctx (localeconvSpec lconvAddr)
  ctype_get_mb_cur_max_ok : ∀ tp locPtr dq c0 c1 c2 c3 c4 c5,
    AbiCallOk onExit (pl.symAddr "__ctype_get_mb_cur_max") Ctx
      (ctypeGetMbCurMaxSpec tp locPtr dq c0 c1 c2 c3 c4 c5)
  lctrans_impl_dummy_ok : ∀ msg,
    AbiCallOk onExit (pl.symAddr "__lctrans_impl_dummy") Ctx (lctransIdSpec msg 0)
  locale_map_lctrans_impl_ok : ∀ msg,
    AbiCallOk onExit (pl.symAddr "__lctrans_impl") Ctx (lctransIdSpec msg 32)
  lctrans_ok : ∀ msg,
    AbiCallOk onExit (pl.symAddr "__lctrans") Ctx (lctransIdSpec msg 32)
  lctrans_cur_ok : ∀ msg tp locPtr dq c0 c1 c2 c3 c4,
    AbiCallOk onExit (pl.symAddr "__lctrans_cur") Ctx
      (lctransCurSpec msg tp locPtr dq c0 c1 c2 c3 c4 32)
  strerror_l_ok : ∀ e locPtr dq c0 c1 c2 c3 c4,
    AbiCallOk onExit (pl.symAddr "__strerror_l") Ctx
      (strerrorLSpec pl e locPtr dq c0 c1 c2 c3 c4 32)
  strerror_ok : ∀ e tp locPtr dq c0 c1 c2 c3 c4,
    AbiCallOk onExit (pl.symAddr "strerror") Ctx
      (strerrorSpec pl e tp locPtr dq c0 c1 c2 c3 c4 32)
  wctomb_null_ok :
    AbiCallOk onExit (pl.symAddr "wctomb") Ctx wctombNullSpec

attribute [instance] LocaleCIface.isPers

/-- Persistent code + rodata context for the 9 C-locale functions. -/
@[expose] def localeCCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded localeconvAtom pl ∗
  CodeAtomLoaded ctype_get_mb_cur_maxAtom pl ∗
  CodeAtomLoaded lctrans_implAtom pl ∗
  CodeAtomLoaded lctransAtom pl ∗
  CodeAtomLoaded lctrans_curAtom pl ∗
  CodeAtomLoaded locale_map_lctrans_implAtom pl ∗
  CodeAtomLoaded strerror_lAtom pl ∗
  CodeAtomLoaded strerrorAtom pl ∗
  CodeAtomLoaded wctombAtom pl ∗
  RODataAtomLoaded errmsgidxAtom pl ∗
  RODataAtomLoaded errmsgstrAtom pl

instance instSepPersistentLocaleCCtx (pl : LinkPlacement) : SepPersistent (localeCCtx pl) := by
  unfold localeCCtx; infer_instance

end

/-! ## 2. Pure Byte Helpers -/

private theorem word64OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (readSlice bs off 8) 0 = word64OfBytesLE bs off := by
  unfold word64OfBytesLE word32OfBytesLE readSlice
  simp [List.getD_eq_getElem?_getD]

private theorem word16OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    word16OfBytesLE (readSlice bs off 2) 0 = word16OfBytesLE bs off := by
  unfold word16OfBytesLE readSlice
  simp [List.getD_eq_getElem?_getD]

private theorem word64_leBytes64_head (v : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (leBytes64 v ++ rest) 0 = v := by
  have h1 : readSlice (leBytes64 v ++ rest) 0 8 = leBytes64 v := by
    unfold readSlice
    rw [List.drop_zero, List.take_append_of_le_length (by simp [leBytes64_length]),
        List.take_of_length_le (by simp [leBytes64_length])]
  rw [← word64OfBytesLE_readSlice, h1]
  exact word64OfBytesLE_leBytes64 v

private theorem word64_locale_cat5 (c0 c1 c2 c3 c4 c5 : BitVec 64) :
    word64OfBytesLE
      (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
       leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5) 40 = c5 := by
  have hlen : (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
               leBytes64 c3 ++ leBytes64 c4).length = 40 := by
    simp [leBytes64_length]
  have h1 : readSlice (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                       leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5) 40 8 = leBytes64 c5 := by
    unfold readSlice
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_iff.mpr (by omega),
        List.nil_append, List.take_of_length_le (by simp [leBytes64_length])]
  rw [← word64OfBytesLE_readSlice, h1]
  exact word64OfBytesLE_leBytes64 c5

private theorem errmsgidx_len : 264 ≤ errmsgidxAtom.bytes.length := by decide +kernel

private theorem sep_add_pure {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (by sep_perm : P ⊢ emp ∗ P) (sepConj_mono (pure_intro hφ) h)

private theorem tail_call_post {pc' : BitVec 64} {rb0 rb1 : MachineRegs}
    (hcs01 : CalleeSavedPreserved rb0 rb1) {F : SepProp} {P : MachineRegs → SepProp} :
    (⌜pc' = rb1.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ P rb') ∗ F ⊢
    ⌜pc' = rb1.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ (P rb' ∗ F) := by
  refine Entails.trans (Q := ⌜pc' = rb1.x30⌝ ∗ ((sepExists fun rb' => ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ P rb') ∗ F))
    (by sep_perm) ?_
  refine sepConj_mono (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine Entails.trans (Q := ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ (P rb' ∗ F)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hcs => ?_
  exact sep_add_pure (CalleeSavedPreserved.trans hcs01 hcs) (by sep_perm)

/-! ## 3. Machine-Code Proofs -/

public theorem localeconv_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr localeconvAtom.id) (CodeAtomLoaded localeconvAtom pl)
      (localeconvSpec (pl.atomAddr posix_lconvAtomId)) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [localeconvSpec]
  sym_steps
  sym_ret

private theorem ctype_get_mb_cur_max_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp locPtr : BitVec 64) (dq : Dfrac) (c0 c1 c2 c3 c4 c5 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr ctype_get_mb_cur_maxAtom.id)
      (CodeAtomLoaded ctype_get_mb_cur_maxAtom pl)
      (ctypeGetMbCurMaxSpec tp locPtr dq c0 c1 c2 c3 c4 c5) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [ctypeGetMbCurMaxSpec, muslTlsLocalePtsTo, muslLocaleStructPtsTo]
  have hlen : (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
               leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5).length = 48 := by
    simp [leBytes64_length]
  have htp : tp + (-48#64) = tp - 0x30#64 := by bv_omega
  have hload_loc : word64OfBytesLE (readSlice (leBytes64 locPtr) 0 8) 0 = locPtr := by
    rw [word64OfBytesLE_readSlice, word64OfBytesLE_leBytes64]
  have hload_c0 : word64OfBytesLE
      (readSlice (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                  leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5) 0 8) 0 = c0 := by
    rw [word64OfBytesLE_readSlice]
    have := word64_leBytes64_head c0 (leBytes64 c1 ++ leBytes64 c2 ++ leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5)
    simp only [List.append_assoc] at this ⊢
    exact this
  sym_steps
  sym_ret

private theorem lctrans_impl_dummy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (msg : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr lctrans_implAtom.id) (CodeAtomLoaded lctrans_implAtom pl)
      (lctransIdSpec msg 0) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [lctransIdSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = msg ∧ rb0.x1 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, _⟩ => ?_)
  sym_steps; sym_ret

private theorem locale_map_lctrans_impl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (msg : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr locale_map_lctrans_implAtom.id)
      (CodeAtomLoaded locale_map_lctrans_implAtom pl)
      (lctransIdSpec msg 32) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [lctransIdSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = msg ∧ rb0.x1 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  sym_stack_alloc 32
  sym_steps
  rw [hx1]
  sym_steps
  sym_stack_free
  sym_ret

private theorem lctrans_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxImpl : SepProp} [SepPersistent ctxImpl] {sn : Nat} (msg : BitVec 64)
    (hVeneer : pl.veneerAt lctransAtom.id 0 = none)
    (hNdef : pl.isUndefWeakTarget (TargetRef.sym "__lctrans_impl" true) = false)
    (hImpl : AbiCallOk onExit (pl.symAddr "__lctrans_impl") ctxImpl (lctransIdSpec msg sn)) :
    AbiCallOk onExit (pl.atomAddr lctransAtom.id)
      (CodeAtomLoaded lctransAtom pl ∗ ctxImpl)
      (lctransIdSpec msg sn) := by
  intro rb0 cap hsp hcap
  dsimp only [lctransIdSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = msg ∧ rb0.x1 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  sym_step
  have hcall := hImpl rb0 cap hsp hcap
  dsimp only [lctransIdSpec] at hcall
  refine Reaches.mono_pre ?_ hcall
  refine Entails.trans (Q := ⌜rb0.x0 = msg ∧ rb0.x1 = 0#64⌝ ∗
      (ctxImpl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap)) ?_ (by sep_perm)
  exact sep_add_pure ⟨hx0, hx1⟩ (by sep_cancel)

private theorem lctrans_cur_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxImpl : SepProp} [SepPersistent ctxImpl] {sn : Nat}
    (msg tp locPtr : BitVec 64) (dq : Dfrac) (c0 c1 c2 c3 c4 : BitVec 64)
    (hVeneer : pl.veneerAt lctrans_curAtom.id 12 = none)
    (hNdef : pl.isUndefWeakTarget (TargetRef.sym "__lctrans_impl" true) = false)
    (hImpl : AbiCallOk onExit (pl.symAddr "__lctrans_impl") ctxImpl (lctransIdSpec msg sn)) :
    AbiCallOk onExit (pl.atomAddr lctrans_curAtom.id)
      (CodeAtomLoaded lctrans_curAtom pl ∗ ctxImpl)
      (lctransCurSpec msg tp locPtr dq c0 c1 c2 c3 c4 sn) := by
  intro rb0 cap hsp hcap
  dsimp only [lctransCurSpec, muslTlsLocalePtsTo, muslLocaleStructPtsTo]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = msg⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hlen : (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
               leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64).length = 48 := by
    simp [leBytes64_length]
  have htp : tp + (-48#64) = tp - 0x30#64 := by bv_omega
  have hload_loc : word64OfBytesLE (readSlice (leBytes64 locPtr) 0 8) 0 = locPtr := by
    rw [word64OfBytesLE_readSlice, word64OfBytesLE_leBytes64]
  have hload_cat5 : word64OfBytesLE
      (readSlice (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                  leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64) 40 8) 0 = 0#64 := by
    rw [word64OfBytesLE_readSlice]
    exact word64_locale_cat5 c0 c1 c2 c3 c4 0#64
  sym_step; sym_step; sym_step; sym_step
  have hcall := hImpl { rb0 with x1 := 0#64 } cap hsp hcap
  dsimp only [lctransIdSpec] at hcall
  have hframe := Reaches.frame
    (tpidrOwn .discarded tp ∗ ptsTo (tp - 0x30#64) dq (leBytes64 locPtr) ∗
     ptsTo locPtr dq (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                      leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64)) hcall
  refine Reaches.conseq ?_ ?_ hframe
  · refine Entails.trans (Q := ⌜rb0.x0 = msg ∧ (0#64 : BitVec 64) = 0#64⌝ ∗
        (ctxImpl ∗ regsOwn { rb0 with x1 := 0#64 } ∗ StackBelow rb0.sp cap ∗
         tpidrOwn .discarded tp ∗ ptsTo (tp - 0x30#64) dq (leBytes64 locPtr) ∗
         ptsTo locPtr dq (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                          leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64))) ?_ (by sep_perm)
    exact sep_add_pure ⟨hx0, rfl⟩ (by sep_cancel)
  · intro pc'
    refine Entails.trans (tail_call_post (rb0 := rb0) (rb1 := { rb0 with x1 := 0#64 }) {}) ?_
    refine sepConj_mono (by sep_perm) (sepExists_elim fun rb' => ?_)
    exact Entails.trans (by sep_perm) (sepExists_intro _ rb')

private theorem strerror_l_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTr : SepProp} [SepPersistent ctxTr] {sn : Nat}
    (e : BitVec 32) (locPtr : BitVec 64) (dq : Dfrac) (c0 c1 c2 c3 c4 : BitVec 64)
    (hVeneer : pl.veneerAt strerror_lAtom.id 36 = none)
    (hTr : AbiCallOk onExit (pl.symAddr "__lctrans") ctxTr (lctransIdSpec (strerrorMsgAddr pl e) sn)) :
    AbiCallOk onExit (pl.atomAddr strerror_lAtom.id)
      (CodeAtomLoaded strerror_lAtom pl ∗ RODataAtomLoaded errmsgidxAtom pl ∗
       RODataAtomLoaded errmsgstrAtom pl ∗ ctxTr)
      (strerrorLSpec pl e locPtr dq c0 c1 c2 c3 c4 sn) := by
  intro rb0 cap hsp hcap
  dsimp only [strerrorLSpec, muslLocaleStructPtsTo]
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb0.x0 = e ∧ rb0.x1 = locPtr⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨he, hloc⟩ => ?_)
  have hlen : (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
               leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64).length = 48 := by
    simp [leBytes64_length]
  have hload_cat5 : word64OfBytesLE
      (readSlice (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                  leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64) 40 8) 0 = 0#64 := by
    rw [word64OfBytesLE_readSlice]
    exact word64_locale_cat5 c0 c1 c2 c3 c4 0#64
  have hidx_len := errmsgidx_len
  have hro : RODataAtomLoaded errmsgidxAtom pl ⊢
      ptsTo (pl.atomAddr errmsgidxAtom.id) .discarded errmsgidxAtom.bytes :=
    roDataAtomLoaded_noRelocs (by decide +kernel) (by decide +kernel)
  refine Reaches.mono_pre
    (entails_add_from_pers (C := RODataAtomLoaded errmsgidxAtom pl) (by sep_perm) hro) ?_
  sym_steps
  sym_branch
  · -- e > 131 (unsigned): branch to +0028, load errmsgstr base, jump to +0020
    have hgt : ¬(e.toNat ≤ 131) := by
      have hlt : BitVec.truncate 32 131#64 < BitVec.truncate 32 rb0.x0 := of_decide_eq_true hbr
      rw [BitVec.lt_def] at hlt
      have h131 : (BitVec.truncate 32 131#64).toNat = 131 := rfl
      rw [h131, he] at hlt; omega
    have haddr : strerrorMsgAddr pl e = pl.atomAddr errmsgstrAtomId := by
      unfold strerrorMsgAddr; simp [hgt]
    sym_step; sym_step; sym_step; sym_step
    let rb1 : MachineRegs := { rb0 with
      x0 := pl.atomAddr errmsgstrAtomId, x1 := 0#64,
      pstate := subPState (BitVec.truncate 32 rb0.x0) (BitVec.truncate 32 131#64) }
    have hcall := hTr rb1 cap hsp hcap
    dsimp only [lctransIdSpec] at hcall
    have hframe := Reaches.frame
      (ptsTo locPtr dq (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                        leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64)) hcall
    refine Reaches.conseq ?_ ?_ hframe
    · simp only [hloc, haddr]
      refine Entails.trans (Q := ⌜rb1.x0 = pl.atomAddr errmsgstrAtomId ∧ rb1.x1 = 0#64⌝ ∗
          (ctxTr ∗ regsOwn rb1 ∗ StackBelow rb0.sp cap ∗
           ptsTo locPtr dq (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                            leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64))) ?_ (by sep_perm)
      exact sep_add_pure ⟨rfl, rfl⟩ (by sep_cancel)
    · intro pc'
      refine Entails.trans (tail_call_post (rb0 := rb0) (rb1 := rb1) {}) ?_
      refine sepConj_mono (by sep_perm) (sepExists_elim fun rb' => ?_)
      exact Entails.trans (by sep_perm) (sepExists_intro _ rb')
  · -- e ≤ 131 (unsigned): look up 16-bit offset in errmsgidx
    have hle : e.toNat ≤ 131 := by
      have hge : ¬(BitVec.truncate 32 131#64 < BitVec.truncate 32 rb0.x0) := of_decide_eq_false hbr
      rw [BitVec.lt_def] at hge
      have h131 : (BitVec.truncate 32 131#64).toNat = 131 := rfl
      rw [h131, he] at hge; omega
    have haddr : strerrorMsgAddr pl e =
        pl.atomAddr errmsgstrAtomId +
          (word16OfBytesLE errmsgidxAtom.bytes (2 * e.toNat)).zeroExtend 64 := by
      unfold strerrorMsgAddr; simp [hle]
    have hidx_off : (BitVec.signExtend 64 (BitVec.truncate 32 rb0.x0) <<< 1).toNat = 2 * e.toNat := by
      rw [he]
      have hmsb : e.msb = false := by
        rw [BitVec.msb_eq_decide]; simp [decide_eq_false_iff_not]; omega
      rw [BitVec.toNat_shiftLeft, BitVec.signExtend_eq_setWidth_of_msb_false hmsb,
          BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      simp; omega
    sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
    let rb1 : MachineRegs := { rb0 with
      x0 := strerrorMsgAddr pl e, x1 := 0#64,
      x2 := pl.atomAddr errmsgstrAtomId, x3 := pl.atomAddr errmsgidxAtomId,
      pstate := subPState (BitVec.truncate 32 rb0.x0) (BitVec.truncate 32 131#64) }
    have hcall := hTr rb1 cap hsp hcap
    dsimp only [lctransIdSpec] at hcall
    have hframe := Reaches.frame
      (ptsTo locPtr dq (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                        leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64)) hcall
    refine Reaches.conseq ?_ ?_ hframe
    · simp only [hloc, hidx_off, word16OfBytesLE_readSlice, ← haddr]
      refine Entails.trans (Q := ⌜rb1.x0 = strerrorMsgAddr pl e ∧ rb1.x1 = 0#64⌝ ∗
          (ctxTr ∗ regsOwn rb1 ∗ StackBelow rb0.sp cap ∗
           ptsTo locPtr dq (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
                            leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 0#64))) ?_ (by sep_perm)
      exact sep_add_pure ⟨rfl, rfl⟩ (by sep_cancel)
    · intro pc'
      refine Entails.trans (tail_call_post (rb0 := rb0) (rb1 := rb1) {}) ?_
      refine sepConj_mono (by sep_perm) (sepExists_elim fun rb' => ?_)
      exact Entails.trans (by sep_perm) (sepExists_intro _ rb')

private theorem strerror_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxL : SepProp} [SepPersistent ctxL] {sn : Nat}
    (e : BitVec 32) (tp locPtr : BitVec 64) (dq : Dfrac) (c0 c1 c2 c3 c4 : BitVec 64)
    (hVeneer : pl.veneerAt strerrorAtom.id 8 = none)
    (hL : AbiCallOk onExit (pl.symAddr "__strerror_l") ctxL
      (strerrorLSpec pl e locPtr dq c0 c1 c2 c3 c4 sn)) :
    AbiCallOk onExit (pl.atomAddr strerrorAtom.id)
      (CodeAtomLoaded strerrorAtom pl ∗ ctxL)
      (strerrorSpec pl e tp locPtr dq c0 c1 c2 c3 c4 sn) := by
  intro rb0 cap hsp hcap
  dsimp only [strerrorSpec, muslTlsLocalePtsTo]
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb0.x0 = e⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun he => ?_)
  have htp : tp + (-48#64) = tp - 0x30#64 := by bv_omega
  have hload_loc : word64OfBytesLE (readSlice (leBytes64 locPtr) 0 8) 0 = locPtr := by
    rw [word64OfBytesLE_readSlice, word64OfBytesLE_leBytes64]
  sym_step; sym_step; sym_step
  have hcall := hL { rb0 with x1 := locPtr } cap hsp hcap
  dsimp only [strerrorLSpec] at hcall
  have hframe := Reaches.frame
    (tpidrOwn .discarded tp ∗ ptsTo (tp - 0x30#64) dq (leBytes64 locPtr)) hcall
  refine Reaches.conseq ?_ ?_ hframe
  · refine Entails.trans (Q := ⌜BitVec.truncate 32 rb0.x0 = e ∧ locPtr = locPtr⌝ ∗
        (ctxL ∗ regsOwn { rb0 with x1 := locPtr } ∗ StackBelow rb0.sp cap ∗
         muslLocaleStructPtsTo locPtr dq c0 c1 c2 c3 c4 0#64 ∗
         tpidrOwn .discarded tp ∗ ptsTo (tp - 0x30#64) dq (leBytes64 locPtr))) ?_ (by sep_perm)
    exact sep_add_pure ⟨he, rfl⟩ (by sep_cancel)
  · intro pc'
    refine Entails.trans (tail_call_post (rb0 := rb0) (rb1 := { rb0 with x1 := locPtr }) {}) ?_
    refine sepConj_mono (by sep_perm) (sepExists_elim fun rb' => ?_)
    exact Entails.trans (by sep_perm) (sepExists_intro _ rb')

private theorem wctomb_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr wctombAtom.id) (CodeAtomLoaded wctombAtom pl)
      wctombNullSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [wctombNullSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  sym_branch
  · sym_steps; sym_ret
  · exfalso; simp [hx0] at hbr

/-! ## 4. Interface Construction -/

public section

/-- Placement & veneer obligations for the 9 C-locale & error-string functions in `MuslRustAtoms`. -/
@[expose] def LocaleCPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "localeconv" = pl.atomAddr localeconvAtom.id ∧
  pl.symAddr "__ctype_get_mb_cur_max" = pl.atomAddr ctype_get_mb_cur_maxAtom.id ∧
  pl.symAddr "__lctrans_impl_dummy" = pl.atomAddr lctrans_implAtom.id ∧
  pl.symAddr "__lctrans_impl" = pl.atomAddr locale_map_lctrans_implAtom.id ∧
  pl.symAddr "__lctrans" = pl.atomAddr lctransAtom.id ∧
  pl.symAddr "__lctrans_cur" = pl.atomAddr lctrans_curAtom.id ∧
  pl.symAddr "__strerror_l" = pl.atomAddr strerror_lAtom.id ∧
  pl.symAddr "strerror" = pl.atomAddr strerrorAtom.id ∧
  pl.symAddr "wctomb" = pl.atomAddr wctombAtom.id ∧
  pl.veneerAt lctransAtom.id 0 = none ∧
  pl.veneerAt lctrans_curAtom.id 12 = none ∧
  pl.veneerAt strerror_lAtom.id 36 = none ∧
  pl.veneerAt strerrorAtom.id 8 = none ∧
  pl.isUndefWeakTarget (TargetRef.sym "__lctrans_impl" true) = false

/-- Construct `LocaleCIface` from placement obligations. -/
def mkLocaleCIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : LocaleCPlacement pl) : LocaleCIface onExit pl where
  Ctx := localeCCtx pl
  lconvAddr := pl.atomAddr posix_lconvAtomId
  localeconv_ok := by
    rw [hpl.1]
    exact AbiCallOk.mono_ctx (by unfold localeCCtx; sep_cancel)
      (localeconv_atom_ok onExit pl)
  ctype_get_mb_cur_max_ok tp locPtr dq c0 c1 c2 c3 c4 c5 := by
    rw [hpl.2.1]
    exact AbiCallOk.mono_ctx (by unfold localeCCtx; sep_cancel)
      (ctype_get_mb_cur_max_atom_ok onExit pl tp locPtr dq c0 c1 c2 c3 c4 c5)
  lctrans_impl_dummy_ok msg := by
    rw [hpl.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold localeCCtx; sep_cancel)
      (lctrans_impl_dummy_atom_ok onExit pl msg)
  locale_map_lctrans_impl_ok msg := by
    rw [hpl.2.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold localeCCtx; sep_cancel)
      (locale_map_lctrans_impl_atom_ok onExit pl msg)
  lctrans_ok msg := by
    rw [hpl.2.2.2.2.1]
    have hImpl : AbiCallOk onExit (pl.symAddr "__lctrans_impl")
        (CodeAtomLoaded locale_map_lctrans_implAtom pl) (lctransIdSpec msg 32) := by
      rw [hpl.2.2.2.1]; exact locale_map_lctrans_impl_atom_ok onExit pl msg
    exact AbiCallOk.mono_ctx (by unfold localeCCtx; sep_cancel)
      (lctrans_atom_ok onExit pl msg hpl.2.2.2.2.2.2.2.2.2.1 hpl.2.2.2.2.2.2.2.2.2.2.2.2.2 hImpl)
  lctrans_cur_ok msg tp locPtr dq c0 c1 c2 c3 c4 := by
    rw [hpl.2.2.2.2.2.1]
    have hImpl : AbiCallOk onExit (pl.symAddr "__lctrans_impl")
        (CodeAtomLoaded locale_map_lctrans_implAtom pl) (lctransIdSpec msg 32) := by
      rw [hpl.2.2.2.1]; exact locale_map_lctrans_impl_atom_ok onExit pl msg
    exact AbiCallOk.mono_ctx (by unfold localeCCtx; sep_cancel)
      (lctrans_cur_atom_ok onExit pl msg tp locPtr dq c0 c1 c2 c3 c4
        hpl.2.2.2.2.2.2.2.2.2.2.1 hpl.2.2.2.2.2.2.2.2.2.2.2.2.2 hImpl)
  strerror_l_ok e locPtr dq c0 c1 c2 c3 c4 := by
    rw [hpl.2.2.2.2.2.2.1]
    have hImpl : AbiCallOk onExit (pl.symAddr "__lctrans_impl")
        (CodeAtomLoaded locale_map_lctrans_implAtom pl)
        (lctransIdSpec (strerrorMsgAddr pl e) 32) := by
      rw [hpl.2.2.2.1]; exact locale_map_lctrans_impl_atom_ok onExit pl _
    have hTr : AbiCallOk onExit (pl.symAddr "__lctrans")
        (CodeAtomLoaded lctransAtom pl ∗ CodeAtomLoaded locale_map_lctrans_implAtom pl)
        (lctransIdSpec (strerrorMsgAddr pl e) 32) := by
      rw [hpl.2.2.2.2.1]
      exact lctrans_atom_ok onExit pl _ hpl.2.2.2.2.2.2.2.2.2.1 hpl.2.2.2.2.2.2.2.2.2.2.2.2.2 hImpl
    exact AbiCallOk.mono_ctx (by unfold localeCCtx; sep_cancel)
      (strerror_l_atom_ok onExit pl e locPtr dq c0 c1 c2 c3 c4
        hpl.2.2.2.2.2.2.2.2.2.2.2.1 hTr)
  strerror_ok e tp locPtr dq c0 c1 c2 c3 c4 := by
    rw [hpl.2.2.2.2.2.2.2.1]
    have hImpl : AbiCallOk onExit (pl.symAddr "__lctrans_impl")
        (CodeAtomLoaded locale_map_lctrans_implAtom pl)
        (lctransIdSpec (strerrorMsgAddr pl e) 32) := by
      rw [hpl.2.2.2.1]; exact locale_map_lctrans_impl_atom_ok onExit pl _
    have hTr : AbiCallOk onExit (pl.symAddr "__lctrans")
        (CodeAtomLoaded lctransAtom pl ∗ CodeAtomLoaded locale_map_lctrans_implAtom pl)
        (lctransIdSpec (strerrorMsgAddr pl e) 32) := by
      rw [hpl.2.2.2.2.1]
      exact lctrans_atom_ok onExit pl _ hpl.2.2.2.2.2.2.2.2.2.1 hpl.2.2.2.2.2.2.2.2.2.2.2.2.2 hImpl
    have hL : AbiCallOk onExit (pl.symAddr "__strerror_l")
        (CodeAtomLoaded strerror_lAtom pl ∗ RODataAtomLoaded errmsgidxAtom pl ∗
         RODataAtomLoaded errmsgstrAtom pl ∗
         (CodeAtomLoaded lctransAtom pl ∗ CodeAtomLoaded locale_map_lctrans_implAtom pl))
        (strerrorLSpec pl e locPtr dq c0 c1 c2 c3 c4 32) := by
      rw [hpl.2.2.2.2.2.2.1]
      exact strerror_l_atom_ok onExit pl e locPtr dq c0 c1 c2 c3 c4
        hpl.2.2.2.2.2.2.2.2.2.2.2.1 hTr
    exact AbiCallOk.mono_ctx (by unfold localeCCtx; sep_cancel)
      (strerror_atom_ok onExit pl e tp locPtr dq c0 c1 c2 c3 c4
        hpl.2.2.2.2.2.2.2.2.2.2.2.2.1 hL)
  wctomb_null_ok := by
    rw [hpl.2.2.2.2.2.2.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold localeCCtx; sep_cancel)
      (wctomb_null_atom_ok onExit pl)

theorem mkLocaleCIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : LocaleCPlacement pl) :
    (mkLocaleCIface onExit pl hpl).Ctx = localeCCtx pl := by rfl

theorem mkLocaleCIface_lconvAddr (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : LocaleCPlacement pl) :
    (mkLocaleCIface onExit pl hpl).lconvAddr = pl.atomAddr posix_lconvAtomId := by rfl

@[fn_spec "localeconv"]
theorem localeconv_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "localeconv" = pl.atomAddr localeconvAtom.id) :
    AbiCallOk onExit (pl.symAddr "localeconv")
      (CodeAtomLoaded localeconvAtom pl)
      (localeconvSpec (pl.atomAddr posix_lconvAtomId)) := by
  rw [hsym]; exact localeconv_atom_ok onExit pl

@[fn_spec "__ctype_get_mb_cur_max"]
theorem ctype_get_mb_cur_max_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp locPtr : BitVec 64) (dq : Dfrac) (c0 c1 c2 c3 c4 c5 : BitVec 64)
    (hsym : pl.symAddr "__ctype_get_mb_cur_max" = pl.atomAddr ctype_get_mb_cur_maxAtom.id) :
    AbiCallOk onExit (pl.symAddr "__ctype_get_mb_cur_max")
      (CodeAtomLoaded ctype_get_mb_cur_maxAtom pl)
      (ctypeGetMbCurMaxSpec tp locPtr dq c0 c1 c2 c3 c4 c5) := by
  rw [hsym]; exact ctype_get_mb_cur_max_atom_ok onExit pl tp locPtr dq c0 c1 c2 c3 c4 c5

@[fn_spec "__lctrans_impl_dummy"]
theorem lctrans_impl_dummy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (msg : BitVec 64)
    (hsym : pl.symAddr "__lctrans_impl_dummy" = pl.atomAddr lctrans_implAtom.id) :
    AbiCallOk onExit (pl.symAddr "__lctrans_impl_dummy")
      (CodeAtomLoaded lctrans_implAtom pl)
      (lctransIdSpec msg 0) := by
  rw [hsym]; exact lctrans_impl_dummy_atom_ok onExit pl msg

@[fn_spec "__lctrans_impl"]
theorem locale_map_lctrans_impl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (msg : BitVec 64)
    (hsym : pl.symAddr "__lctrans_impl" = pl.atomAddr locale_map_lctrans_implAtom.id) :
    AbiCallOk onExit (pl.symAddr "__lctrans_impl")
      (CodeAtomLoaded locale_map_lctrans_implAtom pl)
      (lctransIdSpec msg 32) := by
  rw [hsym]; exact locale_map_lctrans_impl_atom_ok onExit pl msg

@[fn_spec "__lctrans"]
theorem lctrans_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxImpl : SepProp} [SepPersistent ctxImpl] {sn : Nat} (msg : BitVec 64)
    (hsym : pl.symAddr "__lctrans" = pl.atomAddr lctransAtom.id)
    (hVeneer : pl.veneerAt lctransAtom.id 0 = none)
    (hNdef : pl.isUndefWeakTarget (TargetRef.sym "__lctrans_impl" true) = false)
    (hImpl : AbiCallOk onExit (pl.symAddr "__lctrans_impl") ctxImpl (lctransIdSpec msg sn)) :
    AbiCallOk onExit (pl.symAddr "__lctrans")
      (CodeAtomLoaded lctransAtom pl ∗ ctxImpl)
      (lctransIdSpec msg sn) := by
  rw [hsym]; exact lctrans_atom_ok onExit pl msg hVeneer hNdef hImpl

@[fn_spec "__lctrans_cur"]
theorem lctrans_cur_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxImpl : SepProp} [SepPersistent ctxImpl] {sn : Nat}
    (msg tp locPtr : BitVec 64) (dq : Dfrac) (c0 c1 c2 c3 c4 : BitVec 64)
    (hsym : pl.symAddr "__lctrans_cur" = pl.atomAddr lctrans_curAtom.id)
    (hVeneer : pl.veneerAt lctrans_curAtom.id 12 = none)
    (hNdef : pl.isUndefWeakTarget (TargetRef.sym "__lctrans_impl" true) = false)
    (hImpl : AbiCallOk onExit (pl.symAddr "__lctrans_impl") ctxImpl (lctransIdSpec msg sn)) :
    AbiCallOk onExit (pl.symAddr "__lctrans_cur")
      (CodeAtomLoaded lctrans_curAtom pl ∗ ctxImpl)
      (lctransCurSpec msg tp locPtr dq c0 c1 c2 c3 c4 sn) := by
  rw [hsym]; exact lctrans_cur_atom_ok onExit pl msg tp locPtr dq c0 c1 c2 c3 c4 hVeneer hNdef hImpl

@[fn_spec "__strerror_l"]
theorem strerror_l_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr : SepProp} [SepPersistent ctxTr] {sn : Nat}
    (e : BitVec 32) (locPtr : BitVec 64) (dq : Dfrac) (c0 c1 c2 c3 c4 : BitVec 64)
    (hsym : pl.symAddr "__strerror_l" = pl.atomAddr strerror_lAtom.id)
    (hVeneer : pl.veneerAt strerror_lAtom.id 36 = none)
    (hTr : AbiCallOk onExit (pl.symAddr "__lctrans") ctxTr (lctransIdSpec (strerrorMsgAddr pl e) sn)) :
    AbiCallOk onExit (pl.symAddr "__strerror_l")
      (CodeAtomLoaded strerror_lAtom pl ∗ RODataAtomLoaded errmsgidxAtom pl ∗
       RODataAtomLoaded errmsgstrAtom pl ∗ ctxTr)
      (strerrorLSpec pl e locPtr dq c0 c1 c2 c3 c4 sn) := by
  rw [hsym]; exact strerror_l_atom_ok onExit pl e locPtr dq c0 c1 c2 c3 c4 hVeneer hTr

@[fn_spec "strerror"]
theorem strerror_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxL : SepProp} [SepPersistent ctxL] {sn : Nat}
    (e : BitVec 32) (tp locPtr : BitVec 64) (dq : Dfrac) (c0 c1 c2 c3 c4 : BitVec 64)
    (hsym : pl.symAddr "strerror" = pl.atomAddr strerrorAtom.id)
    (hVeneer : pl.veneerAt strerrorAtom.id 8 = none)
    (hL : AbiCallOk onExit (pl.symAddr "__strerror_l") ctxL
      (strerrorLSpec pl e locPtr dq c0 c1 c2 c3 c4 sn)) :
    AbiCallOk onExit (pl.symAddr "strerror")
      (CodeAtomLoaded strerrorAtom pl ∗ ctxL)
      (strerrorSpec pl e tp locPtr dq c0 c1 c2 c3 c4 sn) := by
  rw [hsym]; exact strerror_atom_ok onExit pl e tp locPtr dq c0 c1 c2 c3 c4 hVeneer hL

@[fn_spec "wctomb"]
theorem wctomb_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "wctomb" = pl.atomAddr wctombAtom.id) :
    AbiCallOk onExit (pl.symAddr "wctomb")
      (CodeAtomLoaded wctombAtom pl)
      wctombNullSpec := by
  rw [hsym]; exact wctomb_null_atom_ok onExit pl

end

end VerifiedLibraries.MuslRust
