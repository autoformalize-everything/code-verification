/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Env.GetenvClosure
import ProofLib.Pure.Bytes

/-!
# `std::sys::env::unix::getenv` (`VerifiedLibraries.RustStd.Proofs.Env.Getenv`)

Placement-generic `AtomSep` specifications and proofs for `std::sys::env::unix::getenv`
(`284 B`, stack-buffer fast path `keyBytes.length ≤ 383`, invoked directly by `std::env::var_os`):
1. `unix_getenv_fast_sym_ok`: raw 24-byte sret contract (`w0 ≠ -2#64`, `qRest`),
2. `unix_getenv_fast_opt_sym_ok`: `OptionOsStringOut`-level contract covering `none`,
   `some (0, 1, 0)`, and `some (cap, ptr, len)`,
3. `unix_getenv_fast_e2e_sym_ok`: end-to-end composition with `unix::getenv::{closure#0}`,
4. `unix_getenv_fast_exist_sym_ok`: existential-allocator end-to-end contract compatible with
   `MallocngIface` / `rdlAllocSpec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Private Helpers -/

private theorem uninit_of_ptsTo_env {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

private theorem readSlice_pair_lo (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice_pair_hi (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_eight, Pure.word64OfBytesLE_leBytes64]

public section

/-! ## 1. `std::sys::env::unix::getenv` (`284 B`, stack-buffer fast path `len ≤ 383`) -/

abbrev unixGetenvSym : String :=
  "_RNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv"

@[expose] def unixGetenvCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenvAtom pl

instance unixGetenvCode_persistent (pl : LinkPlacement) : SepPersistent (unixGetenvCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded rNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenvAtom pl))

@[expose] def unixGetenvPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr unixGetenvSym = pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenvAtom.id ∧
  pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id = pl.symAddr getenvClosureSym ∧
  pl.veneerAt rNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenvAtom.id 0x34 = none ∧
  pl.veneerAt rNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenvAtom.id 0x48 = none ∧
  pl.veneerAt rNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenvAtom.id 0x80 = none

/-- Fast-path contract (`keyLen ≤ 383`) for `unix::getenv(keyPtr, keyLen, sret=outPtr)`:
    copies `keyBytes ++ [0#8]` to stack, validates via `CStr::from_bytes_with_nul`, calls
    `unix::getenv::{closure#0}`, and writes the resulting 24-byte `Option<OsString>` (where
    `firstWord ≠ -2#64`, i.e., `None` or `Some`) into `outPtr`. -/
@[expose] def unixGetenvFastSpec (innerStack : Nat) (keyPtr outPtr : BitVec 64)
    (keyLen : Nat) (w0 : BitVec 64) (qRest : BitVec 128)
    (preState postState : SepProp) : AbiSpec where
  stackNeed := 480 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = keyPtr ∧ rb.x1 = BitVec.ofNat 64 keyLen ∧ rb.x8 = outPtr ∧ w0 ≠ -2#64⌝ ∗
    ptsToUninit outPtr 24 ∗ preState
  post := fun _ _ =>
    ptsToU64 outPtr .full w0 ∗
    ptsTo (outPtr + 8#64) .full (leBytes128 qRest) ∗
    postState

#derive_abi_frames unixGetenvFastSpec

@[fn_spec "_RNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv"]
theorem unix_getenv_fast_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (keyPtr outPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (hlen_le : keyBytes.length ≤ 383)
    (w0 : BitVec 64) (qRest : BitVec 128)
    (preState midCopy postState : SepProp)
    (hpl : unixGetenvPlacementOk pl)
    (hcode : ctx ⊢ unixGetenvCode pl)
    (hmemcpy : ∀ dst : BitVec 64,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 keyBytes.length⌝ ∗
            ptsToUninit dst keyBytes.length ∗ preState
          post := fun _ rb' =>
            ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full keyBytes ∗ midCopy })
    (hcstr : ∀ (bufPtr sretPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 (keyBytes.length + 1) ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy
          post := fun _ _ =>
            ptsToU64 sretPtr .full 0#64 ∗
            ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (keyBytes.length + 1)) ∗
            ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy })
    (hclos : ∀ (localOut bufPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x1 = bufPtr ∧ rb.x8 = localOut⌝ ∗
            ptsToUninit localOut 24 ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy
          post := fun _ _ =>
            ptsToU64 localOut .full w0 ∗
            ptsTo (localOut + 8#64) .full (leBytes128 qRest) ∗
            ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ postState }) :
    AbiCallOk onExit (pl.symAddr unixGetenvSym) ctx
      (unixGetenvFastSpec innerStack keyPtr outPtr keyBytes.length w0 qRest preState postState) := by
  obtain ⟨hsym, hclos_addr, hven34, hven48, hven80⟩ := hpl
  unfold unixGetenvCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [unixGetenvFastSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = keyPtr ∧ rb0.x1 = BitVec.ofNat 64 keyBytes.length ∧ rb0.x8 = outPtr ∧ w0 ≠ -2#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (480 + innerStack) ∗ ptsToUninit outPtr 24 ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8, hne_m2⟩ => ?_)
  sym_stack_alloc 480
  let sp' : BitVec 64 := rb0.sp - 480#64
  sym_steps
  rw [hx1]
  sym_branch
  · exfalso
    simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat] at hbr
    omega
  · sym_steps 3
    have hsp_split : ptsToUninit sp' 432 =
        ptsToUninit sp' 24 ∗
        ptsToUninit (sp' + 24#64) keyBytes.length ∗
        ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 keyBytes.length) 1 ∗
        ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 (keyBytes.length + 1)) (383 - keyBytes.length) ∗
        ptsToUninit (sp' + 408#64) 24 := by
      have h1 := ptsToUninit_split sp' 24 408 (by omega)
      have h2 := ptsToUninit_split (sp' + 24#64) 384 24 (by omega)
      have h3 := ptsToUninit_split (sp' + 24#64) keyBytes.length (384 - keyBytes.length) (by omega)
      have h4 := ptsToUninit_split (sp' + 24#64 + BitVec.ofNat 64 keyBytes.length) 1 (383 - keyBytes.length) (by omega)
      have ha_p1 : sp' + 24#64 + BitVec.ofNat 64 keyBytes.length + 1#64 =
          sp' + 24#64 + BitVec.ofNat 64 (keyBytes.length + 1) := by bv_omega
      have ha_408 : sp' + 24#64 + 384#64 = sp' + 408#64 := by bv_omega
      have hn_384 : keyBytes.length + (384 - keyBytes.length) = 384 := by omega
      have hn_383 : 1 + (383 - keyBytes.length) = 384 - keyBytes.length := by omega
      rw [ha_408] at h2
      rw [hn_384] at h3
      rw [hn_383, ha_p1] at h4
      rw [h1, h2, h3, h4]
      simp only [sepConj_assoc]
    dsimp only [sp'] at hsp_split
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (rb0.sp - 480#64) 432 ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hsp_split) Entails.rfl) (by sep_perm))) ?_
    rw [hx0]
    sym_call (hmemcpy (rb0.sp - 480#64 + 24#64))
    have ha_nul : rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 keyBytes.length =
        rb0.sp - 480#64 + BitVec.ofNat 64 (24 + keyBytes.length) := by bv_omega
    rw [ha_nul]
    sym_steps
    rw [← ha_nul]
    have hjoin_nul :
        ptsTo (rb0.sp - 480#64 + 24#64) .full keyBytes ∗
        ptsToU8 (rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 keyBytes.length) .full 0#8 =
        ptsTo (rb0.sp - 480#64 + 24#64) .full (keyBytes ++ [0#8]) := by
      have h := ptsTo_append (addr := rb0.sp - 480#64 + 24#64) (dq := .full) (bs1 := keyBytes) (bs2 := [0#8]) (by simp; omega)
      simpa [ptsToU8] using h.symm
    have hadd1 : BitVec.ofNat 64 keyBytes.length + 1#64 = BitVec.ofNat 64 (keyBytes.length + 1) := by bv_omega
    have hsret_addr : rb0.sp - 480#64 + 432#64 - 24#64 = rb0.sp - 480#64 + 408#64 := by bv_omega
    rw [hsret_addr, hadd1]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          (ptsTo (rb0.sp - 480#64 + 24#64) .full keyBytes ∗
            ptsToU8 (rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 keyBytes.length) .full 0#8) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hjoin_nul) Entails.rfl) (by sep_perm))) ?_
    sym_call (hcstr (rb0.sp - 480#64 + 24#64) (rb0.sp - 480#64 + 408#64))
    sym_steps
    have hclos_t := hclos (rb0.sp - 480#64) (rb0.sp - 480#64 + 24#64)
    rw [← hclos_addr] at hclos_t
    change AbiCallOk onExit (pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9AtomId) _ _ at hclos_t
    sym_call (hclos_t)
    sym_steps 2
    sym_branch hne_err
    · have hsplit_out : ptsToUninit outPtr 24 =
          ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 :=
        ptsToUninit_split outPtr 8 16 (by omega)
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
      rw [hx8]
      sym_steps
      refine uninit_of_ptsTo_env (addr := rb0.sp - 480#64 + 24#64) (bs := keyBytes ++ [0#8]) (n := keyBytes.length + 1)
        (by sep_perm) (by simp) ?_
      have hm_buf : ptsToUninit (rb0.sp - 480#64 + 24#64) (keyBytes.length + 1) ∗
          ptsToUninit (rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 (keyBytes.length + 1)) (383 - keyBytes.length) =
          ptsToUninit (rb0.sp - 480#64 + 24#64) 384 := by
        have h := ptsToUninit_split (rb0.sp - 480#64 + 24#64) (keyBytes.length + 1) (383 - keyBytes.length) (by omega)
        simpa [show keyBytes.length + 1 + (383 - keyBytes.length) = 384 by omega] using h.symm
      refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 480#64 + 24#64) 384 ∗ _)
        (by rw [← hm_buf]; sep_perm) ?_
      sym_stack_free
      simp only [readSlice_pair_lo, readSlice_pair_hi]
      sym_ret!
    · exfalso; apply hne_m2; bv_solve

/-! ## 2. `OptionOsStringOut`-Level & End-to-End `unix::getenv` -/

/-- Clean `Option<OsString>` contract for `std::sys::env::unix::getenv(keyPtr, keyLen, sret=outPtr)`
    (invoked directly by `std::env::var_os`), expressing the 24-byte sret result directly via
    `OptionOsStringOut outPtr res` for `none`, `some (0, 1, 0)`, and `some (len, ptr, len)`. -/
@[expose] def unixGetenvOptSpec (innerStack : Nat) (keyPtr outPtr : BitVec 64)
    (keyLen : Nat) (res : Option (BitVec 64 × BitVec 64 × BitVec 64))
    (preState postState : SepProp) : AbiSpec where
  stackNeed := 480 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = keyPtr ∧ rb.x1 = BitVec.ofNat 64 keyLen ∧ rb.x8 = outPtr ∧
      (∀ cap ptr len, res = some (cap, ptr, len) → cap ≠ -2#64)⌝ ∗
    ptsToUninit outPtr 24 ∗ preState
  post := fun _ _ =>
    OptionOsStringOut outPtr res ∗ postState

#derive_abi_frames unixGetenvOptSpec

/-- `OptionOsStringOut`-level fast-path contract (`keyBytes.length ≤ 383`) for
    `std::sys::env::unix::getenv`, covering `none`, `some (0, 1, 0)` (empty value), and
    `some (cap, ptr, len)` (non-empty value). -/
theorem unix_getenv_fast_opt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (keyPtr outPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (hlen_le : keyBytes.length ≤ 383)
    (res : Option (BitVec 64 × BitVec 64 × BitVec 64))
    (preState midCopy postState : SepProp)
    (hpl : unixGetenvPlacementOk pl)
    (hcode : ctx ⊢ unixGetenvCode pl)
    (hmemcpy : ∀ dst : BitVec 64,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 keyBytes.length⌝ ∗
            ptsToUninit dst keyBytes.length ∗ preState
          post := fun _ rb' =>
            ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full keyBytes ∗ midCopy })
    (hcstr : ∀ (bufPtr sretPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 (keyBytes.length + 1) ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy
          post := fun _ _ =>
            ptsToU64 sretPtr .full 0#64 ∗
            ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (keyBytes.length + 1)) ∗
            ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy })
    (hclos : ∀ (localOut bufPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x1 = bufPtr ∧ rb.x8 = localOut⌝ ∗
            ptsToUninit localOut 24 ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy
          post := fun _ _ =>
            OptionOsStringOut localOut res ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ postState }) :
    AbiCallOk onExit (pl.symAddr unixGetenvSym) ctx
      (unixGetenvOptSpec innerStack keyPtr outPtr keyBytes.length res preState postState) := by
  cases res with
  | some triple =>
    rcases triple with ⟨cap, ptr, len⟩
    have hpair_eq : ∀ base : BitVec 64,
        ptsToU64 (base + 8#64) .full ptr ∗ ptsToU64 (base + 16#64) .full len =
        ptsTo (base + 8#64) .full (leBytes128 (len ++ ptr)) := by
      intro base
      have ha : base + 8#64 + 8#64 = base + 16#64 := by bv_omega
      have h := ptsTo_append (addr := base + 8#64) (dq := .full)
        (bs1 := leBytes64 ptr) (bs2 := leBytes64 len) (by simp)
      have hl : (leBytes64 ptr).length = 8 := rfl
      rw [hl, ha] at h
      rw [Pure.leBytes128_append_64 len ptr]
      simpa [ptsToU64] using h.symm
    have hclos' : ∀ (localOut bufPtr : BitVec 64),
        AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
          { stackNeed := innerStack
            pre := fun rb =>
              ⌜rb.x1 = bufPtr ∧ rb.x8 = localOut⌝ ∗
              ptsToUninit localOut 24 ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy
            post := fun _ _ =>
              ptsToU64 localOut .full cap ∗
              ptsTo (localOut + 8#64) .full (leBytes128 (len ++ ptr)) ∗
              ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ postState } := by
      intro localOut bufPtr
      have hc := hclos localOut bufPtr
      apply AbiCallOk.of_exact_stack; intro rb0 hsp
      have hcall := AbiCallOk.def_iff.mp hc rb0 innerStack hsp (Nat.le_refl _)
      refine Reaches.mono_post (fun pc' => ?_) hcall
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
      dsimp only [OptionOsStringOut]
      rw [← hpair_eq localOut]; sep_perm
    have hfast := unix_getenv_fast_sym_ok innerStack keyPtr outPtr keyBytes hlen_le cap (len ++ ptr)
      preState midCopy postState hpl hcode hmemcpy hcstr hclos'
    apply AbiCallOk.of_exact_stack; intro rb0 hsp
    dsimp only [unixGetenvOptSpec, OptionOsStringOut]
    refine Reaches.mono_pre
      (P' := ⌜rb0.x0 = keyPtr ∧ rb0.x1 = BitVec.ofNat 64 keyBytes.length ∧ rb0.x8 = outPtr ∧
          (∀ c p l, some (cap, ptr, len) = some (c, p, l) → c ≠ -2#64)⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (480 + innerStack) ∗ ptsToUninit outPtr 24 ∗ preState))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8, hne⟩ => ?_)
    have hcap_ne : cap ≠ -2#64 := hne cap ptr len rfl
    have hcall := AbiCallOk.def_iff.mp hfast rb0 (480 + innerStack) hsp (by dsimp only [unixGetenvFastSpec]; omega)
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (480 + innerStack) ∗
          (emp ∗ ptsToUninit outPtr 24 ∗ preState))
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono (pure_intro ⟨hx0, hx1, hx8, hcap_ne⟩) Entails.rfl)))))
      (Reaches.mono_post (fun pc' => ?_) hcall)
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    dsimp only [unixGetenvFastSpec]
    rw [← hpair_eq outPtr]; sep_perm
  | none =>
    obtain ⟨hsym, hclos_addr, hven34, hven48, hven80⟩ := hpl
    unfold unixGetenvCode at hcode; rw [hsym]
    apply AbiCallOk.of_exact_stack
    intro rb0 hsp
    dsimp only [unixGetenvOptSpec, OptionOsStringOut]
    refine Reaches.mono_pre
      (P' := ⌜rb0.x0 = keyPtr ∧ rb0.x1 = BitVec.ofNat 64 keyBytes.length ∧ rb0.x8 = outPtr ∧
          (∀ (cap ptr len : BitVec 64), none = some (cap, ptr, len) → cap ≠ -2#64)⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (480 + innerStack) ∗ ptsToUninit outPtr 24 ∗ preState))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8, _⟩ => ?_)
    sym_stack_alloc 480
    let sp' : BitVec 64 := rb0.sp - 480#64
    sym_steps
    rw [hx1]
    sym_branch
    · exfalso
      simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat] at hbr
      omega
    · sym_steps 3
      have hsp_split : ptsToUninit sp' 432 =
          ptsToUninit sp' 24 ∗
          ptsToUninit (sp' + 24#64) keyBytes.length ∗
          ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 keyBytes.length) 1 ∗
          ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 (keyBytes.length + 1)) (383 - keyBytes.length) ∗
          ptsToUninit (sp' + 408#64) 24 := by
        have h1 := ptsToUninit_split sp' 24 408 (by omega)
        have h2 := ptsToUninit_split (sp' + 24#64) 384 24 (by omega)
        have h3 := ptsToUninit_split (sp' + 24#64) keyBytes.length (384 - keyBytes.length) (by omega)
        have h4 := ptsToUninit_split (sp' + 24#64 + BitVec.ofNat 64 keyBytes.length) 1 (383 - keyBytes.length) (by omega)
        have ha_p1 : sp' + 24#64 + BitVec.ofNat 64 keyBytes.length + 1#64 =
            sp' + 24#64 + BitVec.ofNat 64 (keyBytes.length + 1) := by bv_omega
        have ha_408 : sp' + 24#64 + 384#64 = sp' + 408#64 := by bv_omega
        have hn_384 : keyBytes.length + (384 - keyBytes.length) = 384 := by omega
        have hn_383 : 1 + (383 - keyBytes.length) = 384 - keyBytes.length := by omega
        rw [ha_408] at h2; rw [hn_384] at h3; rw [hn_383, ha_p1] at h4
        rw [h1, h2, h3, h4]; simp only [sepConj_assoc]
      dsimp only [sp'] at hsp_split
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (rb0.sp - 480#64) 432 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsp_split) Entails.rfl) (by sep_perm))) ?_
      rw [hx0]
      sym_call (hmemcpy (rb0.sp - 480#64 + 24#64))
      have ha_nul : rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 keyBytes.length =
          rb0.sp - 480#64 + BitVec.ofNat 64 (24 + keyBytes.length) := by bv_omega
      rw [ha_nul]
      sym_steps
      rw [← ha_nul]
      have hjoin_nul :
          ptsTo (rb0.sp - 480#64 + 24#64) .full keyBytes ∗
          ptsToU8 (rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 keyBytes.length) .full 0#8 =
          ptsTo (rb0.sp - 480#64 + 24#64) .full (keyBytes ++ [0#8]) := by
        have h := ptsTo_append (addr := rb0.sp - 480#64 + 24#64) (dq := .full) (bs1 := keyBytes) (bs2 := [0#8]) (by simp; omega)
        simpa [ptsToU8] using h.symm
      have hadd1 : BitVec.ofNat 64 keyBytes.length + 1#64 = BitVec.ofNat 64 (keyBytes.length + 1) := by bv_omega
      have hsret_addr : rb0.sp - 480#64 + 432#64 - 24#64 = rb0.sp - 480#64 + 408#64 := by bv_omega
      rw [hsret_addr, hadd1]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsTo (rb0.sp - 480#64 + 24#64) .full keyBytes ∗
              ptsToU8 (rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 keyBytes.length) .full 0#8) ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hjoin_nul) Entails.rfl) (by sep_perm))) ?_
      sym_call (hcstr (rb0.sp - 480#64 + 24#64) (rb0.sp - 480#64 + 408#64))
      sym_steps
      have hclos_t := hclos (rb0.sp - 480#64) (rb0.sp - 480#64 + 24#64)
      rw [← hclos_addr] at hclos_t
      change AbiCallOk onExit (pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9AtomId) _ _ at hclos_t
      sym_call (hclos_t)
      dsimp only [OptionOsStringOut]
      -- Materialize the 16 uninit padding bytes `[sp' + 8 .. sp' + 24)` so `ldur q0, [sp', #8]` can copy them
      refine Reaches.mono_pre
        (by sep_perm : _ ⊢ ptsToUninit (rb0.sp - 480#64 + 8#64) 16 ∗ _)
        (Reaches.materialize_uninit (rb0.sp - 480#64 + 8#64) 16 fun qBs hqLen => ?_)
      have hq_eq : qBs = leBytes128 (word128OfBytesLE qBs 0) := by
        have h := Pure.leBytes128_word128OfBytesLE (xs := qBs) (off := 0) (by omega)
        rw [List.drop_zero, List.take_of_length_le (by omega)] at h
        exact h.symm
      rw [hq_eq]
      sym_steps 2
      sym_branch
      have hsplit_out : ptsToUninit outPtr 24 =
          ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 :=
        ptsToUninit_split outPtr 8 16 (by omega)
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
      rw [hx8]
      sym_steps
      refine uninit_of_ptsTo_env (addr := outPtr + 8#64)
        (bs := leBytes128 (word128OfBytesLE qBs 0)) (n := 16) (by sep_perm) rfl ?_
      refine uninit_of_ptsTo_env (addr := rb0.sp - 480#64 + 24#64)
        (bs := keyBytes ++ [0#8]) (n := keyBytes.length + 1) (by sep_perm) (by simp) ?_
      have hm_buf : ptsToUninit (rb0.sp - 480#64 + 24#64) (keyBytes.length + 1) ∗
          ptsToUninit (rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 (keyBytes.length + 1)) (383 - keyBytes.length) =
          ptsToUninit (rb0.sp - 480#64 + 24#64) 384 := by
        have h := ptsToUninit_split (rb0.sp - 480#64 + 24#64) (keyBytes.length + 1) (383 - keyBytes.length) (by omega)
        simpa [show keyBytes.length + 1 + (383 - keyBytes.length) = 384 by omega] using h.symm
      refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 480#64 + 24#64) 384 ∗ _)
        (by rw [← hm_buf]; sep_perm) ?_
      sym_stack_free
      simp only [readSlice_pair_lo, readSlice_pair_hi]
      sym_ret!

/-- End-to-end theorem for `std::sys::env::unix::getenv` (`std::env::var_os`) on keys of length
    `≤ 383`, composing `unix::getenv` with `unix::getenv::{closure#0}` for all three outcomes:
    `none`, `some (valPtr, [])`, and `some (valPtr, b :: rest)`. -/
theorem unix_getenv_fast_e2e_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (keyPtr outPtr allocPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (hlen_le : keyBytes.length ≤ 383)
    (valOpt : Option (BitVec 64 × List (BitVec 8))) (guardByte : BitVec 8)
    (preState midCopy midEnv midAlloc postState : SepProp)
    (hlen_lt : ∀ vp bs, valOpt = some (vp, bs) → bs.length < 2 ^ 64 - 2)
    (halloc_nz : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length → allocPtr ≠ 0#64)
    (hEmpty : ∀ vp bs, valOpt = some (vp, bs) → bs.length = 0 → midEnv ⊢ postState)
    (hNone : valOpt = none → midEnv ⊢ postState)
    (hpl_env : unixGetenvPlacementOk pl)
    (hpl_clos : getenvClosurePlacementOk pl)
    (hcode_env : ctx ⊢ unixGetenvCode pl)
    (hcode_clos : ctx ⊢ getenvClosureCode pl)
    (hmemcpy : ∀ dst : BitVec 64,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := 48 + innerStack
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 keyBytes.length⌝ ∗
            ptsToUninit dst keyBytes.length ∗ preState
          post := fun _ rb' =>
            ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full keyBytes ∗ midCopy })
    (hcstr : ∀ (bufPtr sretPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul") ctx
        { stackNeed := 48 + innerStack
          pre := fun rb =>
            ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 (keyBytes.length + 1) ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy
          post := fun _ _ =>
            ptsToU64 sretPtr .full 0#64 ∗
            ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (keyBytes.length + 1)) ∗
            ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy })
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1.truncate 32 = 1#32 ∧
            rb.x2 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32 })
    (hgetenv : ∀ bufPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "getenv") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = bufPtr⌝ ∗ (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy)
          post := fun _ rb' =>
            ⌜getenvRetProp valOpt rb'.x0⌝ ∗
            (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv) })
    (hstrlen : ∀ vp bs, valOpt = some (vp, bs) →
      AbiCallOk onExit (pl.symAddr "strlen") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = vp⌝ ∗ midEnv
          post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ midEnv })
    (hshim : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
        { stackNeed := innerStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 bs.length ∧ rb.x1 = 1#64⌝ ∗ midEnv
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ ptsToUninit allocPtr bs.length ∗ midAlloc })
    (hmemcpy_val : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = vp ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
            ptsToUninit allocPtr bs.length ∗ midAlloc
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ postState })
    (hldadd : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = -1#32 ∧ rb.x1 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 1#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32 }) :
    AbiCallOk onExit (pl.symAddr unixGetenvSym) ctx
      (unixGetenvOptSpec (48 + innerStack) keyPtr outPtr keyBytes.length
        (getenvClosureResult valOpt allocPtr)
        (EnvLockState pl 0#32 guardByte ∗ preState)
        (EnvLockState pl 0#32 guardByte ∗ postState)) := by
  have hframe_ok : ∀ {entry : BitVec 64} {spec : AbiSpec} (F : SepProp),
      AbiCallOk onExit entry ctx spec →
      AbiCallOk onExit entry ctx
        { stackNeed := spec.stackNeed
          pre := fun rb => spec.pre rb ∗ F
          post := fun rb0 rb' => spec.post rb0 rb' ∗ F } := by
    intro entry spec F h
    apply AbiCallOk.of_exact_stack; intro rb0 hsp
    dsimp only
    have hcall := Reaches.frame F (AbiCallOk.def_iff.mp h rb0 spec.stackNeed hsp (Nat.le_refl _))
    refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) hcall)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono Entails.rfl ?_)
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_)
    sep_perm
  have hmemcpy' : ∀ dst : BitVec 64,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := 48 + innerStack
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 keyBytes.length⌝ ∗
            ptsToUninit dst keyBytes.length ∗ (EnvLockState pl 0#32 guardByte ∗ preState)
          post := fun _ rb' =>
            ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full keyBytes ∗ (EnvLockState pl 0#32 guardByte ∗ midCopy) } := by
    intro dst
    have h := hframe_ok (EnvLockState pl 0#32 guardByte) (hmemcpy dst)
    apply AbiCallOk.of_exact_stack; intro rb0 hsp
    refine Reaches.mono_pre (by dsimp only; sep_perm)
      (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by dsimp only; sep_perm))
        (AbiCallOk.def_iff.mp h rb0 (48 + innerStack) hsp (Nat.le_refl _)))
  have hcstr' : ∀ (bufPtr sretPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul") ctx
        { stackNeed := 48 + innerStack
          pre := fun rb =>
            ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 (keyBytes.length + 1) ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗
            (EnvLockState pl 0#32 guardByte ∗ midCopy)
          post := fun _ _ =>
            ptsToU64 sretPtr .full 0#64 ∗
            ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (keyBytes.length + 1)) ∗
            ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗
            (EnvLockState pl 0#32 guardByte ∗ midCopy) } := by
    intro bufPtr sretPtr
    have h := hframe_ok (EnvLockState pl 0#32 guardByte) (hcstr bufPtr sretPtr)
    apply AbiCallOk.of_exact_stack; intro rb0 hsp
    refine Reaches.mono_pre (by dsimp only; sep_perm)
      (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by dsimp only; sep_perm))
        (AbiCallOk.def_iff.mp h rb0 (48 + innerStack) hsp (Nat.le_refl _)))
  have hclos : ∀ (localOut bufPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
        { stackNeed := 48 + innerStack
          pre := fun rb =>
            ⌜rb.x1 = bufPtr ∧ rb.x8 = localOut⌝ ∗
            ptsToUninit localOut 24 ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗
            (EnvLockState pl 0#32 guardByte ∗ midCopy)
          post := fun _ _ =>
            OptionOsStringOut localOut (getenvClosureResult valOpt allocPtr) ∗
            ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗
            (EnvLockState pl 0#32 guardByte ∗ postState) } := by
    intro localOut bufPtr
    have hstr_f : ∀ vp bs, valOpt = some (vp, bs) →
        AbiCallOk onExit (pl.symAddr "strlen") ctx
          { stackNeed := innerStack
            pre := fun rb => ⌜rb.x0 = vp⌝ ∗ (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv)
            post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗
              (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv) } := by
      intro vp bs hvo
      have h := hframe_ok (ptsTo bufPtr .full (keyBytes ++ [0#8])) (hstrlen vp bs hvo)
      apply AbiCallOk.of_exact_stack; intro rb0 hsp
      refine Reaches.mono_pre (by dsimp only; sep_perm)
        (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by dsimp only; sep_perm))
          (AbiCallOk.def_iff.mp h rb0 innerStack hsp (Nat.le_refl _)))
    have halloc_f : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
          { stackNeed := innerStack
            pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 bs.length ∧ rb.x1 = 1#64⌝ ∗
              (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv)
            post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ ptsToUninit allocPtr bs.length ∗
              (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midAlloc) } := by
      intro vp bs hvo hpos
      have h := hframe_ok (ptsTo bufPtr .full (keyBytes ++ [0#8])) (halloc vp bs hvo hpos)
      apply AbiCallOk.of_exact_stack; intro rb0 hsp
      refine Reaches.mono_pre (by dsimp only; sep_perm)
        (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by dsimp only; sep_perm))
          (AbiCallOk.def_iff.mp h rb0 innerStack hsp (Nat.le_refl _)))
    have hmc_f : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
        AbiCallOk onExit (pl.symAddr "memcpy") ctx
          { stackNeed := innerStack
            pre := fun rb =>
              ⌜rb.x0 = allocPtr ∧ rb.x1 = vp ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
              ptsToUninit allocPtr bs.length ∗ (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midAlloc)
            post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗
              (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ postState) } := by
      intro vp bs hvo hpos
      have h := hframe_ok (ptsTo bufPtr .full (keyBytes ++ [0#8])) (hmemcpy_val vp bs hvo hpos)
      apply AbiCallOk.of_exact_stack; intro rb0 hsp
      refine Reaches.mono_pre (by dsimp only; sep_perm)
        (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by dsimp only; sep_perm))
          (AbiCallOk.def_iff.mp h rb0 innerStack hsp (Nat.le_refl _)))
    have hcl := unix_getenv_closure_sym_ok innerStack bufPtr localOut allocPtr valOpt guardByte
      (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy)
      (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv)
      (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midAlloc)
      (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ postState)
      (fun vp bs h => by have := hlen_lt vp bs h; omega)
      halloc_nz
      (fun vp bs h h0 => sepConj_mono Entails.rfl (hEmpty vp bs h h0))
      (fun h => sepConj_mono Entails.rfl (hNone h))
      hpl_clos hcode_clos hcas (hgetenv bufPtr) hstr_f hshim halloc_f hmc_f hldadd
    apply AbiCallOk.of_exact_stack; intro rb0 hsp
    refine Reaches.mono_pre (by dsimp only [getenvClosureSpec]; sep_perm)
      (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by
        dsimp only [getenvClosureSpec]; sep_perm))
        (AbiCallOk.def_iff.mp hcl rb0 (48 + innerStack) hsp (by dsimp only [getenvClosureSpec]; omega)))
  exact unix_getenv_fast_opt_sym_ok (48 + innerStack) keyPtr outPtr keyBytes hlen_le
    (getenvClosureResult valOpt allocPtr)
    (EnvLockState pl 0#32 guardByte ∗ preState)
    (EnvLockState pl 0#32 guardByte ∗ midCopy)
    (EnvLockState pl 0#32 guardByte ∗ postState)
    hpl_env hcode_env hmemcpy' hcstr' hclos

/-! ## 3. Existential-Allocator End-to-End `unix::getenv` (for `MallocngIface` / `rdlAllocSpec`) -/

/-- Existential-allocator contract for `std::sys::env::unix::getenv(keyPtr, keyLen, sret=outPtr)`
    on keys of length `≤ 383`, covering `none`, `some (vp, [])`, and `some (vp, b :: rest)`. -/
@[expose] def unixGetenvExistSpec (innerStack : Nat) (pl : LinkPlacement)
    (keyPtr outPtr : BitVec 64) (keyLen : Nat)
    (valOpt : Option (BitVec 64 × List (BitVec 8))) (guardByte : BitVec 8)
    (preState postNone postEmpty : SepProp) (postSome : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 480 + (48 + innerStack)
  pre := fun rb =>
    ⌜rb.x0 = keyPtr ∧ rb.x1 = BitVec.ofNat 64 keyLen ∧ rb.x8 = outPtr⌝ ∗
    ptsToUninit outPtr 24 ∗
    EnvLockState pl 0#32 guardByte ∗
    preState
  post := fun _ _ =>
    EnvLockState pl 0#32 guardByte ∗
    OptionOsStringExistOut outPtr valOpt postNone postEmpty postSome

#derive_abi_frames unixGetenvExistSpec

/-- End-to-end existential-allocator theorem for `std::sys::env::unix::getenv` (`std::env::var_os`)
    on keys of length `≤ 383`, supporting `none`, `some (vp, [])` (empty value), and
    `some (vp, b :: rest)` with `MallocngIface` / `rdlAllocSpec` existential allocation. -/
theorem unix_getenv_fast_exist_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (keyPtr outPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (hlen_le : keyBytes.length ≤ 383)
    (valOpt : Option (BitVec 64 × List (BitVec 8))) (guardByte : BitVec 8)
    (preState midCopy midEnv postNone postEmpty : SepProp)
    (midAlloc postSome : BitVec 64 → SepProp)
    (hlen_lt : ∀ vp bs, valOpt = some (vp, bs) → bs.length < 2 ^ 64 - 2)
    (hEmpty : ∀ vp, valOpt = some (vp, []) → midEnv ⊢ postEmpty)
    (hNone : valOpt = none → midEnv ⊢ postNone)
    (hpl_env : unixGetenvPlacementOk pl)
    (hpl_clos : getenvClosurePlacementOk pl)
    (hcode_env : ctx ⊢ unixGetenvCode pl)
    (hcode_clos : ctx ⊢ getenvClosureCode pl)
    (hmemcpy : ∀ dst : BitVec 64,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := 48 + innerStack
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 keyBytes.length⌝ ∗
            ptsToUninit dst keyBytes.length ∗ preState
          post := fun _ rb' =>
            ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full keyBytes ∗ midCopy })
    (hcstr : ∀ (bufPtr sretPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul") ctx
        { stackNeed := 48 + innerStack
          pre := fun rb =>
            ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 (keyBytes.length + 1) ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy
          post := fun _ _ =>
            ptsToU64 sretPtr .full 0#64 ∗
            ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (keyBytes.length + 1)) ∗
            ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy })
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1.truncate 32 = 1#32 ∧
            rb.x2 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32 })
    (hgetenv : ∀ bufPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "getenv") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = bufPtr⌝ ∗ (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy)
          post := fun _ rb' =>
            ⌜getenvRetProp valOpt rb'.x0⌝ ∗
            (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv) })
    (hstrlen : ∀ vp bs, valOpt = some (vp, bs) →
      AbiCallOk onExit (pl.symAddr "strlen") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = vp⌝ ∗ midEnv
          post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ midEnv })
    (hshim : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
        { stackNeed := innerStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 bs.length ∧ rb.x1 = 1#64⌝ ∗ midEnv
          post := fun _ rb' =>
            ∃ₛ allocPtr : BitVec 64,
              ⌜rb'.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
              ptsToUninit allocPtr bs.length ∗ midAlloc allocPtr })
    (hmemcpy_val : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
      ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + bs.length ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = vp ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
            ptsToUninit allocPtr bs.length ∗ midAlloc allocPtr
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ postSome allocPtr })
    (hldadd : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = -1#32 ∧ rb.x1 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 1#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32 }) :
    AbiCallOk onExit (pl.symAddr unixGetenvSym) ctx
      (unixGetenvExistSpec innerStack pl keyPtr outPtr keyBytes.length valOpt guardByte
        preState postNone postEmpty postSome) := by
  have hframe_ok : ∀ {entry : BitVec 64} {spec : AbiSpec} (F : SepProp),
      AbiCallOk onExit entry ctx spec →
      AbiCallOk onExit entry ctx
        { stackNeed := spec.stackNeed
          pre := fun rb => spec.pre rb ∗ F
          post := fun rb0 rb' => spec.post rb0 rb' ∗ F } := by
    intro entry spec F h
    apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only
    have hcall := Reaches.frame F (AbiCallOk.def_iff.mp h rb0 spec.stackNeed hsp (Nat.le_refl _))
    refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) hcall)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono Entails.rfl ?_)
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_)
    sep_perm
  cases valOpt with
  | none =>
    have h0 := unix_getenv_fast_e2e_sym_ok innerStack keyPtr outPtr 0#64 keyBytes hlen_le
      none guardByte preState midCopy midEnv emp postNone
      (fun _ _ h => nomatch h) (fun _ _ h _ => nomatch h) (fun _ _ h _ => nomatch h) hNone
      hpl_env hpl_clos hcode_env hcode_clos hmemcpy hcstr hcas hgetenv
      (fun _ _ h => nomatch h) (fun _ _ h _ => nomatch h) (fun _ _ h _ => nomatch h)
      (fun _ _ h _ => nomatch h) hldadd
    apply AbiCallOk.of_exact_stack; intro rb0 hsp
    dsimp only [unixGetenvExistSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb0.x0 = keyPtr ∧ rb0.x1 = BitVec.ofNat 64 keyBytes.length ∧ rb0.x8 = outPtr⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8⟩ => ?_)
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono (pure_intro (P := emp)
          (φ := rb0.x0 = keyPtr ∧ rb0.x1 = BitVec.ofNat 64 keyBytes.length ∧ rb0.x8 = outPtr ∧
            ∀ cap ptr len, getenvClosureResult none 0#64 = some (cap, ptr, len) → cap ≠ -2#64)
          ⟨hx0, hx1, hx8, fun _ _ _ h => nomatch h⟩) Entails.rfl)
          (by dsimp only [unixGetenvOptSpec]; sep_perm)))
      (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by
        dsimp only [unixGetenvOptSpec, OptionOsStringExistOut,
          OptionOsStringOut, getenvClosureResult]; sep_perm))
        (AbiCallOk.def_iff.mp h0 rb0 (480 + (48 + innerStack)) hsp (by dsimp only [unixGetenvOptSpec]; omega)))
  | some p =>
    rcases p with ⟨vp, bs⟩
    cases bs with
    | nil =>
      have h0 := unix_getenv_fast_e2e_sym_ok innerStack keyPtr outPtr 0#64 keyBytes hlen_le
        (some (vp, [])) guardByte preState midCopy midEnv emp postEmpty
        hlen_lt (fun _ _ h hpos => by cases h; simp at hpos)
        (fun _ _ h _ => by cases h; exact hEmpty vp rfl) (fun h => nomatch h)
        hpl_env hpl_clos hcode_env hcode_clos hmemcpy hcstr hcas hgetenv hstrlen
        (fun _ _ h hpos => by cases h; simp at hpos)
        (fun _ _ h hpos => by cases h; simp at hpos)
        (fun _ _ h hpos => by cases h; simp at hpos) hldadd
      apply AbiCallOk.of_exact_stack; intro rb0 hsp
      dsimp only [unixGetenvExistSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb0.x0 = keyPtr ∧ rb0.x1 = BitVec.ofNat 64 keyBytes.length ∧ rb0.x8 = outPtr⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8⟩ => ?_)
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (Entails.trans (sepConj_mono (pure_intro (P := emp)
            (φ := rb0.x0 = keyPtr ∧ rb0.x1 = BitVec.ofNat 64 keyBytes.length ∧ rb0.x8 = outPtr ∧
              ∀ cap ptr len, getenvClosureResult (some (vp, [])) 0#64 = some (cap, ptr, len) → cap ≠ -2#64)
            ⟨hx0, hx1, hx8, fun cap ptr len h => by simp [getenvClosureResult] at h; rw [← h.1]; decide⟩)
            Entails.rfl)
            (by dsimp only [unixGetenvOptSpec]; sep_perm)))
        (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by
          dsimp only [unixGetenvOptSpec, OptionOsStringExistOut,
            OptionOsStringOut, getenvClosureResult]; sep_perm))
          (AbiCallOk.def_iff.mp h0 rb0 (480 + (48 + innerStack)) hsp (by dsimp only [unixGetenvOptSpec]; omega)))
    | cons b rest =>
      let valBytes := b :: rest
      have hpos : 0 < valBytes.length := by simp [valBytes]
      have hlt2 : valBytes.length < 2 ^ 64 - 2 := hlen_lt vp valBytes rfl
      obtain ⟨hsym, hclos_addr, hven34, hven48, hven80⟩ := hpl_env
      unfold unixGetenvCode at hcode_env; rw [hsym]
      apply AbiCallOk.of_exact_stack
      intro rb0 hsp
      dsimp only [unixGetenvExistSpec, OptionOsStringExistOut]
      refine Reaches.mono_pre
        (P' := ⌜rb0.x0 = keyPtr ∧ rb0.x1 = BitVec.ofNat 64 keyBytes.length ∧ rb0.x8 = outPtr⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (480 + (48 + innerStack)) ∗
            ptsToUninit outPtr 24 ∗ EnvLockState pl 0#32 guardByte ∗ preState))
        (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8⟩ => ?_)
      sym_stack_alloc 480
      sym_steps
      sym_branch hhi
      · exfalso
        have hlt : 383 < (BitVec.ofNat 64 keyBytes.length).toNat := by
          rw [hx1] at hhi; simpa [BitVec.lt_def] using hhi
        simp only [BitVec.toNat_ofNat] at hlt; omega
      · sym_steps
        let sp' : BitVec 64 := rb0.sp - 480#64
        have hsp_split : ptsToUninit sp' 432 =
            ptsToUninit sp' 24 ∗
            ptsToUninit (sp' + 24#64) keyBytes.length ∗
            ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 keyBytes.length) 1 ∗
            ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 (keyBytes.length + 1)) (383 - keyBytes.length) ∗
            ptsToUninit (sp' + 408#64) 24 := by
          have h1 := ptsToUninit_split sp' 24 408 (by omega)
          have h2 := ptsToUninit_split (sp' + 24#64) 384 24 (by omega)
          have h3 := ptsToUninit_split (sp' + 24#64) keyBytes.length (384 - keyBytes.length) (by omega)
          have h4 := ptsToUninit_split (sp' + 24#64 + BitVec.ofNat 64 keyBytes.length) 1 (383 - keyBytes.length) (by omega)
          have ha_408 : sp' + 24#64 + 384#64 = sp' + 408#64 := by bv_omega
          have ha_p1 : sp' + 24#64 + BitVec.ofNat 64 keyBytes.length + 1#64 =
              sp' + 24#64 + BitVec.ofNat 64 (keyBytes.length + 1) := by bv_omega
          have hn_384 : keyBytes.length + (384 - keyBytes.length) = 384 := by omega
          have hn_383 : 1 + (383 - keyBytes.length) = 384 - keyBytes.length := by omega
          rw [ha_408] at h2; rw [hn_384] at h3; rw [hn_383, ha_p1] at h4
          rw [h1, h2, h3, h4]; simp only [sepConj_assoc]
        dsimp only [sp'] at hsp_split
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (rb0.sp - 480#64) 432 ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hsp_split) Entails.rfl) (by sep_perm))) ?_
        rw [hx0, hx1]
        sym_call (hmemcpy (rb0.sp - 480#64 + 24#64))
        have ha_nul : rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 keyBytes.length =
            rb0.sp - 480#64 + BitVec.ofNat 64 (24 + keyBytes.length) := by bv_omega
        rw [ha_nul]; sym_steps; rw [← ha_nul]
        have hjoin_nul :
            ptsTo (rb0.sp - 480#64 + 24#64) .full keyBytes ∗
            ptsToU8 (rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 keyBytes.length) .full 0#8 =
            ptsTo (rb0.sp - 480#64 + 24#64) .full (keyBytes ++ [0#8]) := by
          have h := ptsTo_append (addr := rb0.sp - 480#64 + 24#64) (dq := .full)
            (bs1 := keyBytes) (bs2 := [0#8]) (by simp; omega)
          simpa [ptsToU8] using h.symm
        have hadd1 : BitVec.ofNat 64 keyBytes.length + 1#64 = BitVec.ofNat 64 (keyBytes.length + 1) := by bv_omega
        have hsret_addr : rb0.sp - 480#64 + 432#64 - 24#64 = rb0.sp - 480#64 + 408#64 := by bv_omega
        rw [hsret_addr, hadd1]
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢
              (ptsTo (rb0.sp - 480#64 + 24#64) .full keyBytes ∗
                ptsToU8 (rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 keyBytes.length) .full 0#8) ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hjoin_nul) Entails.rfl) (by sep_perm))) ?_
        sym_call (hcstr (rb0.sp - 480#64 + 24#64) (rb0.sp - 480#64 + 408#64))
        sym_steps
        let bufPtr : BitVec 64 := rb0.sp - 480#64 + 24#64
        have hstr_f : AbiCallOk onExit (pl.symAddr "strlen") ctx
            { stackNeed := innerStack
              pre := fun rb => ⌜rb.x0 = vp⌝ ∗ (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv)
              post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 valBytes.length⌝ ∗
                (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv) } := by
          have h := hframe_ok (ptsTo bufPtr .full (keyBytes ++ [0#8])) (hstrlen vp valBytes rfl)
          apply AbiCallOk.of_exact_stack; intro rb1 hsp1
          refine Reaches.mono_pre (by dsimp only; sep_perm)
            (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by dsimp only; sep_perm))
              (AbiCallOk.def_iff.mp h rb1 innerStack hsp1 (Nat.le_refl _)))
        have halloc_f : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
            { stackNeed := innerStack
              pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 valBytes.length ∧ rb.x1 = 1#64⌝ ∗
                (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv)
              post := fun _ rb' =>
                ∃ₛ allocPtr : BitVec 64,
                  ⌜rb'.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + valBytes.length ≤ 2 ^ 64⌝ ∗
                  ptsToUninit allocPtr valBytes.length ∗
                  (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midAlloc allocPtr) } := by
          have h := hframe_ok (ptsTo bufPtr .full (keyBytes ++ [0#8])) (halloc vp valBytes rfl hpos)
          apply AbiCallOk.of_exact_stack; intro rb1 hsp1
          refine Reaches.mono_pre (by dsimp only; sep_perm)
            (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_))
              (AbiCallOk.def_iff.mp h rb1 innerStack hsp1 (Nat.le_refl _)))
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
              (∃ₛ allocPtr : BitVec 64,
                ⌜rb'.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + valBytes.length ≤ 2 ^ 64⌝ ∗
                ptsToUninit allocPtr valBytes.length ∗ midAlloc allocPtr) ∗ _) ?_
          refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun allocPtr => ?_)
          refine Entails.trans (by sep_perm : _ ⊢
              ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp innerStack ∗ _)
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (Entails.trans (by sep_perm) (sepExists_intro _ allocPtr)))))
        have hmc_f : ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + valBytes.length ≤ 2 ^ 64 →
            AbiCallOk onExit (pl.symAddr "memcpy") ctx
              { stackNeed := innerStack
                pre := fun rb =>
                  ⌜rb.x0 = allocPtr ∧ rb.x1 = vp ∧ rb.x2 = BitVec.ofNat 64 valBytes.length⌝ ∗
                  ptsToUninit allocPtr valBytes.length ∗ (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midAlloc allocPtr)
                post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗
                  (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ postSome allocPtr) } := by
          intro allocPtr hnz hbd
          have h := hframe_ok (ptsTo bufPtr .full (keyBytes ++ [0#8])) (hmemcpy_val vp valBytes rfl hpos allocPtr hnz hbd)
          apply AbiCallOk.of_exact_stack; intro rb1 hsp1
          refine Reaches.mono_pre (by dsimp only; sep_perm)
            (Reaches.mono_post (fun pc' => sepConj_mono Entails.rfl (sepExists_mono fun _ => by dsimp only; sep_perm))
              (AbiCallOk.def_iff.mp h rb1 innerStack hsp1 (Nat.le_refl _)))
        have hcl := unix_getenv_closure_some_exist_sym_ok innerStack bufPtr (rb0.sp - 480#64) vp
          valBytes guardByte hpos (by omega)
          (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midCopy)
          (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midEnv)
          (fun a => ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ midAlloc a)
          (fun a => ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ postSome a)
          hpl_clos hcode_clos hcas (hgetenv bufPtr) hstr_f (hshim vp valBytes rfl hpos) halloc_f hmc_f hldadd
        rw [← hclos_addr] at hcl
        change AbiCallOk onExit (pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9AtomId) _ _ at hcl
        sym_call (hcl)
        refine Reaches.mono_pre
          (P' := (∃ₛ allocPtr : BitVec 64,
            ⌜allocPtr ≠ 0#64 ∧ allocPtr.toNat + valBytes.length ≤ 2 ^ 64⌝ ∗
            ptsToU64 (rb0.sp - 480#64) .full (BitVec.ofNat 64 valBytes.length) ∗
            ptsToU64 (rb0.sp - 480#64 + 8#64) .full allocPtr ∗
            ptsToU64 (rb0.sp - 480#64 + 16#64) .full (BitVec.ofNat 64 valBytes.length) ∗
            (ptsTo bufPtr .full (keyBytes ++ [0#8]) ∗ postSome allocPtr)) ∗ _)
          (by sep_perm) ?_
        refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun allocPtr => ?_)
        refine Reaches.mono_pre
          (P' := ⌜allocPtr ≠ 0#64 ∧ allocPtr.toNat + valBytes.length ≤ 2 ^ 64⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun ⟨halloc_nz, halloc_bd⟩ => ?_)
        let qRest : BitVec 128 := word128OfBytesLE (leBytes64 allocPtr ++ leBytes64 (BitVec.ofNat 64 valBytes.length)) 0
        have hjoin_q :
            ptsToU64 (rb0.sp - 480#64 + 8#64) .full allocPtr ∗
            ptsToU64 (rb0.sp - 480#64 + 16#64) .full (BitVec.ofNat 64 valBytes.length) =
            ptsTo (rb0.sp - 480#64 + 8#64) .full (leBytes128 qRest) := by
          have h := ptsTo_append (addr := rb0.sp - 480#64 + 8#64) (dq := .full)
            (bs1 := leBytes64 allocPtr) (bs2 := leBytes64 (BitVec.ofNat 64 valBytes.length))
            (by simp [leBytes64])
          have ha16 : rb0.sp - 480#64 + 8#64 + 8#64 = rb0.sp - 480#64 + 16#64 := by bv_omega
          have h8 : (leBytes64 allocPtr).length = 8 := rfl
          have hq : leBytes128 qRest = leBytes64 allocPtr ++ leBytes64 (BitVec.ofNat 64 valBytes.length) := by
            have h1 := Pure.leBytes128_word128OfBytesLE
              (xs := leBytes64 allocPtr ++ leBytes64 (BitVec.ofNat 64 valBytes.length)) (off := 0) (by simp [leBytes64])
            rw [List.drop_zero, List.take_of_length_le (by simp [leBytes64])] at h1
            exact h1
          rw [h8, ha16] at h; rw [hq]; simpa [ptsToU64] using h.symm
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (rb0.sp - 480#64 + 8#64) .full allocPtr ∗
                ptsToU64 (rb0.sp - 480#64 + 16#64) .full (BitVec.ofNat 64 valBytes.length)) ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hjoin_q) Entails.rfl) (by sep_perm))) ?_
        sym_steps 2
        sym_branch hne_err
        · have hsplit_out : ptsToUninit outPtr 24 =
              ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 :=
            ptsToUninit_split outPtr 8 16 (by omega)
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
          rw [hx8]
          sym_steps
          have hsplit_out_q :
              ptsTo (outPtr + 8#64) .full (leBytes128 qRest) =
              ptsToU64 (outPtr + 8#64) .full allocPtr ∗
              ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 valBytes.length) := by
            have hq : leBytes128 qRest = leBytes64 allocPtr ++ leBytes64 (BitVec.ofNat 64 valBytes.length) := by
              have h1 := Pure.leBytes128_word128OfBytesLE
                (xs := leBytes64 allocPtr ++ leBytes64 (BitVec.ofNat 64 valBytes.length)) (off := 0) (by simp [leBytes64])
              rw [List.drop_zero, List.take_of_length_le (by simp [leBytes64])] at h1
              exact h1
            have h := ptsTo_append (addr := outPtr + 8#64) (dq := .full)
              (bs1 := leBytes64 allocPtr) (bs2 := leBytes64 (BitVec.ofNat 64 valBytes.length))
              (by simp [leBytes64])
            have ha16 : outPtr + 8#64 + 8#64 = outPtr + 16#64 := by bv_omega
            have h8 : (leBytes64 allocPtr).length = 8 := rfl
            rw [h8, ha16] at h; rw [hq]; simpa [ptsToU64] using h
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢ ptsTo (outPtr + 8#64) .full (leBytes128 qRest) ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out_q) Entails.rfl) (by sep_perm))) ?_
          refine uninit_of_ptsTo_env (addr := rb0.sp - 480#64 + 24#64)
            (bs := keyBytes ++ [0#8]) (n := keyBytes.length + 1) (by dsimp only [bufPtr]; sep_perm) (by simp) ?_
          have hm_buf : ptsToUninit (rb0.sp - 480#64 + 24#64) (keyBytes.length + 1) ∗
              ptsToUninit (rb0.sp - 480#64 + 24#64 + BitVec.ofNat 64 (keyBytes.length + 1)) (383 - keyBytes.length) =
              ptsToUninit (rb0.sp - 480#64 + 24#64) 384 := by
            have h := ptsToUninit_split (rb0.sp - 480#64 + 24#64) (keyBytes.length + 1) (383 - keyBytes.length) (by omega)
            simpa [show keyBytes.length + 1 + (383 - keyBytes.length) = 384 by omega] using h.symm
          refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 480#64 + 24#64) 384 ∗ _)
            (by rw [← hm_buf]; sep_perm) ?_
          sym_stack_free
          simp only [readSlice_pair_lo, readSlice_pair_hi]
          sym_ret
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ allocPtr)
          dsimp only [ptsToU64, valBytes]; sep_frame
          exact ⟨halloc_nz, by dsimp only [valBytes] at halloc_bd; simp only [List.length_cons] at halloc_bd; omega⟩
        · exfalso
          have hne_m2 : BitVec.ofNat 64 valBytes.length ≠ -2#64 := by
            intro h; have hnat := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : valBytes.length < 2 ^ 64)] at hnat
            have hm2 : (-2#64 : BitVec 64).toNat = 2 ^ 64 - 2 := by decide
            rw [hm2] at hnat; omega
          apply hne_m2; bv_solve

end

end VerifiedLibraries.RustStd
