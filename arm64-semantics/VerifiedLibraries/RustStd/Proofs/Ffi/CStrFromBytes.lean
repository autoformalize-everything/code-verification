/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Pure.Bytes

/-!
# Rust `CStr::from_bytes_with_nul` & Parametric `CString` Leaves (`VerifiedLibraries.RustStd.Proofs.Ffi.CStrFromBytes`)

Placement-generic `AtomSep` specifications for:
1. `core::ffi::c_str::CStr::from_bytes_with_nul` (short-slice path `len ≤ 15`)
2. `alloc::ffi::c_str::CString::__from_vec_unchecked` (lightweight exact-capacity path `cap = len + 1`)
3. `alloc::ffi::c_str::CString::new::<&[u8]>::spec_new_impl` (lightweight empty-slice path)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Atom Aliases & Private Helpers -/

public abbrev cstrFromBytesWithNulAtom : CodeAtom :=
  rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom

public abbrev cstringFromVecUncheckedAtom : CodeAtom :=
  rNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19_from_vec_uncheckedAtom

public abbrev cstringSpecNewImplAtom : CodeAtom :=
  rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom

private theorem word64_readSlice_pair0_cs (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hr : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have h1 := Pure.leBytes64_word64OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0) (by omega)
  have h2 : ((leBytes64 a ++ leBytes64 b).drop 0).take 8 = leBytes64 a := by simp [leBytes64]
  rw [h2] at h1
  have := congrArg (fun bs => word64OfBytesLE bs 0) h1
  simp only [Pure.word64OfBytesLE_leBytes64] at this
  exact this

private theorem word64_readSlice_pair8_cs (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hr : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have h1 := Pure.leBytes64_word64OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 8) (by omega)
  have h2 : ((leBytes64 a ++ leBytes64 b).drop 8).take 8 = leBytes64 b := by simp [leBytes64]
  rw [h2] at h1
  have := congrArg (fun bs => word64OfBytesLE bs 0) h1
  simp only [Pure.word64OfBytesLE_leBytes64] at this
  exact this

private theorem uninit_of_ptsTo_cs {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

private theorem readSlice_one_getD (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (Pure.readSlice bs i 1).getD 0 0#8 = bs[i] := by
  simp only [Pure.readSlice, List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero,
    List.getD, List.getElem?_cons_zero, Option.getD_some]

/-! ## 1. `CStr::from_bytes_with_nul` (short-slice path `len ≤ 15`) -/

public section

abbrev cstrFromBytesWithNulSym : String :=
  "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul"

abbrev cstringFromVecUncheckedSym : String :=
  "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked"

abbrev cstringSpecNewImplSym : String :=
  "_RNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_impl"

@[expose] def cstrFromBytesWithNulCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded cstrFromBytesWithNulAtom pl

instance instSepPersistentCstrFromBytesWithNulCode (pl : LinkPlacement) :
    SepPersistent (cstrFromBytesWithNulCode pl) := by
  unfold cstrFromBytesWithNulCode; infer_instance

@[expose] def cstrFromBytesWithNulPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr cstrFromBytesWithNulSym = pl.atomAddr cstrFromBytesWithNulAtom.id

/-- First index of `0#8` in `bs`, if any. -/
@[expose] def firstNulIdx : List (BitVec 8) → Option Nat
  | [] => none
  | b :: rest =>
    if b = 0#8 then some 0
    else (firstNulIdx rest).map (· + 1)

private theorem firstNulIdx_lt {bs : List (BitVec 8)} {i : Nat}
    (h : firstNulIdx bs = some i) : i < bs.length := by
  induction bs generalizing i with
  | nil => simp [firstNulIdx] at h
  | cons b rest ih =>
    simp only [firstNulIdx] at h
    split at h
    · simp at h; subst h; simp
    · cases hr : firstNulIdx rest with
      | none => simp [hr] at h
      | some j =>
        simp [hr] at h; subst h
        have := ih hr; simp; omega

private theorem cstr_short_scan_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded cstrFromBytesWithNulAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hlt16 : bs.length ≤ 15)
    (i : Nat) (hi : i < bs.length) (rb : MachineRegs)
    (hx0 : rb.x0 = ptr) (hx1 : rb.x1 = BitVec.ofNat 64 bs.length)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hfound : ∀ (j : Nat) (rb' : MachineRegs),
      firstNulIdx (bs.drop i) = some j →
      rb'.x0 = rb.x0 → rb'.x1 = rb.x1 → rb'.x8 = rb.x8 →
      rb'.x10 = BitVec.ofNat 64 (i + j) → rb'.x30 = rb.x30 →
      CalleeSavedPreservedFor .sysv rb rb' →
      Reaches onExit (pl.atomAddr cstrFromBytesWithNulAtom.id + 0xc8#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo ptr dq bs ∗ R) post)
    (hnone : ∀ (rb' : MachineRegs),
      firstNulIdx (bs.drop i) = none →
      rb'.x0 = rb.x0 → rb'.x1 = rb.x1 → rb'.x8 = rb.x8 → rb'.x30 = rb.x30 →
      CalleeSavedPreservedFor .sysv rb rb' →
      Reaches onExit (pl.atomAddr cstrFromBytesWithNulAtom.id + 0xb8#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo ptr dq bs ∗ R) post) :
    Reaches onExit (pl.atomAddr cstrFromBytesWithNulAtom.id + 0x10#64)
      (ctx ∗ regsOwn { rb with x10 := BitVec.ofNat 64 i } ∗ ptsTo ptr dq bs ∗ R) post := by
  have hrem_dec : ∀ k, bs.length - i = k →
      Reaches onExit (pl.atomAddr cstrFromBytesWithNulAtom.id + 0x10#64)
        (ctx ∗ regsOwn { rb with x10 := BitVec.ofNat 64 i } ∗ ptsTo ptr dq bs ∗ R) post := by
    intro k
    induction k generalizing i rb with
    | zero => intro hk; omega
    | succ k' ih =>
      intro hk
      have hrb_x : { rb with x10 := BitVec.ofNat 64 i } =
          { rb with x0 := ptr, x1 := BitVec.ofNat 64 bs.length, x10 := BitVec.ofNat 64 i } := by
        cases rb; simp_all
      rw [hrb_x]
      have hdrop : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
      sym_step
      simp only [readSlice_one_getD bs i hi]
      by_cases hzero : bs[i] = 0#8
      · have hfn : firstNulIdx (bs.drop i) = some 0 := by rw [hdrop]; simp [firstNulIdx, hzero]
        rw [hzero]
        sym_step
        exact hfound 0 _ hfn hx0.symm hx1.symm rfl (by simp) rfl (by constructor <;> rfl)
      · sym_branch hcbz
        · exfalso
          have h0 : BitVec.zeroExtend 64 bs[i] = 0#64 := beq_iff_eq.mp hcbz
          exact hzero (by
            have := congrArg (BitVec.truncate 8) h0
            simpa using this)
        · sym_steps
          have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hadd1]
          cases k' with
          | zero =>
            have hi1 : i + 1 = bs.length := by omega
            have hfn : firstNulIdx (bs.drop i) = none := by
              rw [hdrop, show bs.drop (i + 1) = [] from by simp [hi1]]
              simp [firstNulIdx, hzero]
            rw [hi1]
            sym_step; sym_step
            exact hnone _ hfn hx0.symm hx1.symm rfl rfl (by constructor <;> rfl)
          | succ k'' =>
            have hi1_lt : i + 1 < bs.length := by omega
            have hne_bv : (BitVec.ofNat 64 bs.length != BitVec.ofNat 64 (i + 1)) = true := by
              simp only [bne_iff_ne, ne_eq]
              intro heq
              have := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at this
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
              omega
            sym_branch hne
            let rbNext : MachineRegs :=
              { rb with
                x0 := ptr, x1 := BitVec.ofNat 64 bs.length,
                x9 := BitVec.zeroExtend 64 bs[i],
                pstate := subPState (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (i + 1)) }
            refine (ih (i + 1) hi1_lt rbNext rfl rfl
              (fun j rb' hf h0 h1 h8 h10 h30 hcs =>
                hfound (j + 1) rb' (by rw [hdrop]; simp [firstNulIdx, hzero, hf])
                  (by simpa [rbNext, hx0] using h0)
                  (by simpa [rbNext, hx1] using h1)
                  (by simpa [rbNext] using h8)
                  (by simpa [Nat.add_assoc, Nat.add_comm 1] using h10)
                  (by simpa [rbNext] using h30)
                  ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq,
                    hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq,
                    hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq,
                    hcs.d14_eq, hcs.d15_eq⟩)
              (fun rb' hn h0 h1 h8 h30 hcs =>
                hnone rb' (by rw [hdrop]; simp [firstNulIdx, hzero, hn])
                  (by simpa [rbNext, hx0] using h0)
                  (by simpa [rbNext, hx1] using h1)
                  (by simpa [rbNext] using h8)
                  (by simpa [rbNext] using h30)
                  ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq,
                    hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq,
                    hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq,
                    hcs.d14_eq, hcs.d15_eq⟩)
              (by omega)).mono_pre (by sep_perm)
  exact hrem_dec (bs.length - i) rfl

/-- Short-slice (`bs.length ≤ 15`) valid C-string spec for `CStr::from_bytes_with_nul`:
    when `bs` has its first and only NUL byte at the last position (`firstNulIdx bs = some (bs.length - 1)`),
    writes `Ok((ptr, bs.length))` (`[sret] = 0, [sret+8] = ptr, [sret+16] = bs.length`). -/
@[expose] def cstrFromBytesWithNulOkSpec (ptr sretPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x8 = sretPtr ∧
      0 < bs.length ∧ bs.length ≤ 15 ∧ firstNulIdx bs = some (bs.length - 1)⌝ ∗
    ptsTo ptr dq bs ∗ ptsToUninit sretPtr 24
  post := fun _ _ =>
    ptsTo ptr dq bs ∗
    ptsToU64 sretPtr .full 0#64 ∗
    ptsTo (sretPtr + 8#64) .full (leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 bs.length))

#derive_abi_frames cstrFromBytesWithNulOkSpec

@[fn_spec "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul"]
theorem cstr_from_bytes_with_nul_ok_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ptr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : cstrFromBytesWithNulPlacementOk pl)
    (hcode : ctx ⊢ cstrFromBytesWithNulCode pl) :
    AbiCallOk onExit (pl.symAddr cstrFromBytesWithNulSym) ctx
      (cstrFromBytesWithNulOkSpec ptr sretPtr dq bs) := by
  unfold cstrFromBytesWithNulCode cstrFromBytesWithNulPlacementOk at *
  rw [hpl]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cstrFromBytesWithNulOkSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = ptr ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧ rb0.x8 = sretPtr ∧
        0 < bs.length ∧ bs.length ≤ 15 ∧ firstNulIdx bs = some (bs.length - 1)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsTo ptr dq bs ∗ ptsToUninit sretPtr 24))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8, hpos, hle15, hnul⟩ => ?_)
  have hnot_hi : ¬ (15#64 < BitVec.ofNat 64 bs.length) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
  have hne0 : BitVec.ofNat 64 bs.length ≠ 0#64 := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have h0 : bs.length = 0 := by simpa using this
    omega
  sym_steps
  rw [hx1]
  sym_branch hhi
  · exfalso; exact hnot_hi (by simpa using hhi)
  · sym_branch hcbz
    · exfalso; exact hne0 (beq_iff_eq.mp hcbz)
    · sym_step
      let rbInit : MachineRegs :=
        { rb0 with
          x1 := BitVec.ofNat 64 bs.length,
          pstate := subPState (BitVec.ofNat 64 bs.length) 15#64 }
      refine (cstr_short_scan_loop hcode ptr dq bs hle15 0 hpos rbInit
        hx0 rfl (StackBelow rb0.sp 0 ∗ ptsToUninit sretPtr 24) _ ?_ ?_).mono_pre (by sep_perm)
      · intro j rb' hfj h0 h1 h8 h10 h30 hcs
        have hj : j = bs.length - 1 := by simp [hnul] at hfj; exact hfj.symm
        have hrb' : rb' = { rb' with
            x0 := ptr, x1 := BitVec.ofNat 64 bs.length,
            x8 := sretPtr, x10 := BitVec.ofNat 64 (bs.length - 1), x30 := rb0.x30 } := by
          cases rb'; simp_all [rbInit]
        rw [hrb']
        sym_steps
        have hadd : BitVec.ofNat 64 (bs.length - 1) + 1#64 = BitVec.ofNat 64 bs.length := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hadd]
        sym_steps
        sym_ret!
      · intro _ hnone; simp [hnul] at hnone

/-! ## 2. `CString::__from_vec_unchecked` (exact-capacity path `cap = len + 1`) -/

@[expose] def cstringFromVecUncheckedCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded cstringFromVecUncheckedAtom pl

instance instSepPersistentCstringFromVecUncheckedCode (pl : LinkPlacement) :
    SepPersistent (cstringFromVecUncheckedCode pl) := by
  unfold cstringFromVecUncheckedCode; infer_instance

@[expose] def cstringFromVecUncheckedPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr cstringFromVecUncheckedSym = pl.atomAddr cstringFromVecUncheckedAtom.id

/-- Exact-capacity path (`cap = len + 1`) of `CString::__from_vec_unchecked(vecPtr)`:
    writes `0#8` at `bufPtr + len` and returns `(bufPtr, len + 1)`. -/
@[expose] def cstringFromVecUncheckedExactSpec (vecPtr bufPtr len : BitVec 64)
    (dqVec : Dfrac) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ len.toNat + 1 < 2 ^ 64⌝ ∗
    ptsToU64 vecPtr dqVec (len + 1#64) ∗
    ptsToU64 (vecPtr + 8#64) dqVec bufPtr ∗
    ptsToU64 (vecPtr + 16#64) dqVec len ∗
    ptsToUninit (bufPtr + len) 1
  post := fun _ rb' =>
    ⌜rb'.x0 = bufPtr ∧ rb'.x1 = len + 1#64⌝ ∗
    ptsToU64 vecPtr dqVec (len + 1#64) ∗
    ptsToU64 (vecPtr + 8#64) dqVec bufPtr ∗
    ptsToU64 (vecPtr + 16#64) dqVec len ∗
    ptsToU8 (bufPtr + len) .full 0#8

#derive_abi_frames cstringFromVecUncheckedExactSpec

theorem cstring_from_vec_unchecked_exact_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (vecPtr bufPtr len : BitVec 64) (dqVec : Dfrac)
    (hpl : cstringFromVecUncheckedPlacementOk pl)
    (hcode : ctx ⊢ cstringFromVecUncheckedCode pl) :
    AbiCallOk onExit (pl.symAddr cstringFromVecUncheckedSym) ctx
      (cstringFromVecUncheckedExactSpec vecPtr bufPtr len dqVec) := by
  unfold cstringFromVecUncheckedCode cstringFromVecUncheckedPlacementOk at *
  rw [hpl]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cstringFromVecUncheckedExactSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = vecPtr ∧ len.toNat + 1 < 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 80 ∗
        ptsToU64 vecPtr dqVec (len + 1#64) ∗
        ptsToU64 (vecPtr + 8#64) dqVec bufPtr ∗
        ptsToU64 (vecPtr + 16#64) dqVec len ∗
        ptsToUninit (bufPtr + len) 1))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hlt⟩ => ?_)
  have hne : len + 1#64 ≠ len := by bv_omega
  rw [← hx0]
  sym_stack_alloc 80
  sym_steps
  sym_branch heq
  · exfalso; exact hne (beq_iff_eq.mp heq)
  · sym_steps
    sym_branch hls
    · sym_steps
      sym_stack_free
      simp only [word64_readSlice_pair0_cs, word64_readSlice_pair8_cs]
      sym_ret!
    · exfalso; simp at hls

/-! ## 3. `CString::new::<&[u8]>::spec_new_impl` (empty-slice path) -/

@[expose] def cstringSpecNewImplCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded cstringSpecNewImplAtom pl

instance instSepPersistentCstringSpecNewImplCode (pl : LinkPlacement) :
    SepPersistent (cstringSpecNewImplCode pl) := by
  unfold cstringSpecNewImplCode; infer_instance

@[expose] def cstringSpecNewImplPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr cstringSpecNewImplSym = pl.atomAddr cstringSpecNewImplAtom.id ∧
  pl.veneerAt cstringSpecNewImplAtom.id 0x2c = none ∧
  pl.veneerAt cstringSpecNewImplAtom.id 0x3c = none ∧
  pl.veneerAt cstringSpecNewImplAtom.id 0xdc = none

/-- Empty-slice (`len = 0`) path of `CString::new::<&[u8]>::spec_new_impl(slicePtr, 0, sretPtr)`:
    allocates 1 byte via `__rust_alloc`, invokes `CString::__from_vec_unchecked` to write the NUL
    terminator, and writes `Ok((outPtr, 1))` (`[sret] = -1, [sret+8] = outPtr, [sret+16] = 1`). -/
@[expose] def cstringSpecNewEmptySpec (innerStack : Nat)
    (slicePtr sretPtr allocPtr : BitVec 64)
    (preAlloc postState : SepProp) : AbiSpec where
  stackNeed := 96 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = slicePtr ∧ rb.x1 = 0#64 ∧ rb.x8 = sretPtr ∧ allocPtr ≠ 0#64⌝ ∗
    ptsToUninit sretPtr 24 ∗ preAlloc
  post := fun _ _ =>
    ptsToU64 sretPtr .full (-1#64) ∗
    ptsTo (sretPtr + 8#64) .full (leBytes64 allocPtr ++ leBytes64 1#64) ∗
    postState

#derive_abi_frames cstringSpecNewEmptySpec

theorem cstring_spec_new_empty_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (slicePtr sretPtr allocPtr : BitVec 64)
    (preAlloc midAlloc postState : SepProp)
    (hpl : cstringSpecNewImplPlacementOk pl)
    (hcode : ctx ⊢ cstringSpecNewImplCode pl)
    (hshim : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
      { stackNeed := innerStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = 1#64 ∧ rb.x1 = 1#64⌝ ∗ preAlloc
        post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ ptsToUninit allocPtr 1 ∗ midAlloc })
    (hfrom : ∀ (vecPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr cstringFromVecUncheckedSym) ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = vecPtr⌝ ∗
            ptsTo vecPtr .full (leBytes64 1#64 ++ leBytes64 allocPtr) ∗
            ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
            ptsToUninit allocPtr 1 ∗ midAlloc
          post := fun _ rb' =>
            ⌜rb'.x0 = allocPtr ∧ rb'.x1 = 1#64⌝ ∗
            ptsTo vecPtr .full (leBytes64 1#64 ++ leBytes64 allocPtr) ∗
            ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ postState }) :
    AbiCallOk onExit (pl.symAddr cstringSpecNewImplSym) ctx
      (cstringSpecNewEmptySpec innerStack slicePtr sretPtr allocPtr preAlloc postState) := by
  obtain ⟨hsym, hven2c, hven3c, hvendc⟩ := hpl
  unfold cstringSpecNewImplCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cstringSpecNewEmptySpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = slicePtr ∧ rb0.x1 = 0#64 ∧ rb0.x8 = sretPtr ∧ allocPtr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (96 + innerStack) ∗
        ptsToUninit sretPtr 24 ∗ preAlloc))
    (by sep_perm) (Reaches.pure_left fun ⟨_, hx1, hx8, hnz⟩ => ?_)
  sym_stack_alloc 96
  have hrb0 : rb0 = { rb0 with x1 := 0#64, x8 := sretPtr } := by cases rb0; simp_all
  rw [hrb0]
  sym_steps
  sym_call (hshim)
  sym_steps
  sym_call (halloc)
  apply Reaches.assert_pure (φ := rb_ret.x0 = allocPtr) (by sep_frame); intro hall
  rw [hall]
  sym_branch hcbz
  · exfalso; exact hnz (beq_iff_eq.mp hcbz)
  · sym_steps
    have hfr := hfrom (rb0.sp - 96#64 + 8#64)
    sym_call (hfr)
    simp only [← pure_sepConj_pure]
    apply Reaches.assert_pure (φ := rb_ret.x0 = allocPtr) (by sep_frame); intro hr0
    apply Reaches.assert_pure (φ := rb_ret.x1 = 1#64) (by sep_frame); intro hr1
    rw [hr0, hr1]
    sym_steps
    -- Re-coalesce stack scratch slots `[sp+8..sp+32)` back to `ptsToUninit (sp - 96) 32`.
    refine uninit_of_ptsTo_cs (addr := rb0.sp - 96#64 + 8#64)
      (bs := leBytes64 1#64 ++ leBytes64 allocPtr) (n := 16)
      (by sep_perm) (by simp [leBytes64]) ?_
    refine uninit_of_ptsTo_cs (addr := rb0.sp - 96#64 + 8#64 + 16#64)
      (bs := leBytes64 0#64) (n := 8)
      (by simp only [ptsToU64]; sep_perm) (by simp [leBytes64]) ?_
    have hm1 : ptsToUninit (rb0.sp - 96#64) 8 ∗ ptsToUninit (rb0.sp - 96#64 + 8#64) 16 =
        ptsToUninit (rb0.sp - 96#64) 24 := (ptsToUninit_split (rb0.sp - 96#64) 8 16 (by omega)).symm
    have hm2 : ptsToUninit (rb0.sp - 96#64) 24 ∗ ptsToUninit (rb0.sp - 96#64 + 8#64 + 16#64) 8 =
        ptsToUninit (rb0.sp - 96#64) 32 := by
      have h24 : rb0.sp - 96#64 + 8#64 + 16#64 = rb0.sp - 96#64 + BitVec.ofNat 64 24 := by bv_omega
      rw [h24]; exact (ptsToUninit_split (rb0.sp - 96#64) 24 8 (by omega)).symm
    refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 96#64) 32 ∗ _)
      (by rw [← hm2, ← hm1]; sep_perm) ?_
    sym_stack_free
    simp only [word64_readSlice_pair0_cs, word64_readSlice_pair8_cs]
    sym_ret!

end

end VerifiedLibraries.RustStd
