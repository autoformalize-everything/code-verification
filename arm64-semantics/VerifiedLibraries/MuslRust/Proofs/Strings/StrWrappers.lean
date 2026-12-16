/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# Musl String Wrapper Proofs (`VerifiedLibraries.MuslRust.Proofs.Strings.StrWrappers`)

Placement-generic AtomSep machine-code proofs for the 3 core musl string wrappers
in `MuslRustAtoms`:
- `strrchr` (`13` insns, `32` B stack; calls `strlen`, tail-jumps `__memrchr`)
- `strnlen` (`14` insns, `32` B stack; calls `memchr`)
- `strchr` (`11` insns, `32` B stack; calls `__strchrnul`)

Parametric over the callee `AbiCallOk` contracts (`strlen`, `__memrchr`, `memchr`, `__strchrnul`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure Helpers -/

private theorem readSlice_one_getD' (bs : List (BitVec 8)) (off : Nat) :
    (readSlice bs off 1).getD 0 0#8 = bs.getD off 0#8 := by
  simp [readSlice, List.getD_eq_getElem?_getD]

private theorem bytesFindIdx_lt_and_get {bs : List (BitVec 8)} {c : BitVec 8} {idx : Nat}
    (h : bytesFindIdx bs c = some idx) : idx < bs.length ∧ bs.getD idx 0#8 = c := by
  unfold bytesFindIdx at h
  suffices ∀ (i : Nat) (l : List (BitVec 8)) (idx : Nat),
      bytesFindIdx.go c i l = some idx →
      i ≤ idx ∧ idx < i + l.length ∧ l.getD (idx - i) 0#8 = c by
    have ⟨_, hlt, hget⟩ := this 0 bs idx h
    exact ⟨by omega, by simpa using hget⟩
  intro i l
  induction l generalizing i with
  | nil => intro idx h; simp [bytesFindIdx.go] at h
  | cons b rest ih =>
    intro idx h
    unfold bytesFindIdx.go at h
    cases hb : (b == c)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hle, hlt, hget⟩ := ih (i + 1) idx h
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : idx - i = (idx - (i + 1)) + 1 := by omega
      rw [hsub, List.getD_cons_succ]
      exact hget
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, by simp, ?_⟩
      simp [beq_iff_eq.mp hb]

private theorem sep_add_pure' {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (by sep_perm : P ⊢ emp ∗ P) (sepConj_mono (pure_intro hφ) h)

private theorem tail_call_post' {pc' : BitVec 64} {rb0 rb1 : MachineRegs}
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
  exact sep_add_pure' (CalleeSavedPreserved.trans hcs01 hcs) (by sep_perm)

/-! ## 2. Machine-Code Proofs -/

private theorem strrchr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrlen ctxMemrchr : SepProp} [SepPersistent ctxStrlen] [SepPersistent ctxMemrchr]
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hVeneer1 : pl.veneerAt strrchrAtom.id 20 = none)
    (hVeneer2 : pl.veneerAt strrchrAtom.id 48 = none)
    (hStrlen : AbiCallOk onExit (pl.symAddr "strlen") ctxStrlen (strlenPaddedSpec ptr dq s pad))
    (hMemrchr : AbiCallOk onExit (pl.symAddr "__memrchr") ctxMemrchr (memrchrSpec ptr dq (s ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr strrchrAtom.id)
      (CodeAtomLoaded strrchrAtom pl ∗ ctxStrlen ∗ ctxMemrchr)
      (strrchrSpec ptr dq s pad) := by
  intro rb0 cap hsp hcap
  dsimp only [strrchrSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = ptr ∧ 1 ≤ ptr.toNat⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hptr1⟩ => ?_)
  have hcap32 : 32 ≤ cap := hcap
  sym_stack_alloc 32
  sym_steps
  sym_call hStrlen
  dsimp only [cstrPaddedPtsTo]
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.ofNat 64 s.length⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hlen1 => ?_)
  refine Reaches.mono_pre
    (P' := ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hptr0, h0, hpad, hbound⟩ => ?_)
  sym_steps
  sym_stack_free
  sym_step
  let rb2 : MachineRegs := { rb_ret with
    x0 := rb0.x0,
    x1 := BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
             BitVec.zeroExtend 64 (BitVec.truncate 32
               (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))))),
    x2 := rb_ret.x0 + 1#64,
    x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
    x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
    x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, x30 := rb0.x30,
    sp := rb0.sp }
  have hsp2 : rb2.sp.toNat % 16 = 0 := hsp
  have hcall := hMemrchr rb2 cap hsp2 (Nat.zero_le _)
  dsimp only [memrchrSpec] at hcall
  have hframe := Reaches.frame
    (ptsTo (ptr + BitVec.ofNat 64 (s ++ [0#8]).length) dq pad) hcall
  have hx2_len : rb2.x2.toNat = (s ++ [0#8]).length := by
    show (rb_ret.x0 + 1#64).toNat = (s ++ [0#8]).length
    rw [hlen1, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1, List.length_append, List.length_singleton]; omega
  have htrunc : BitVec.truncate 8 rb2.x1 = BitVec.truncate 8 rb0.x1 := by
    show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32
         (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1)))))) = BitVec.truncate 8 rb0.x1
    apply BitVec.eq_of_getLsbD_eq
    intro k
    simp [BitVec.truncate, BitVec.zeroExtend]
  have hcs02 : CalleeSavedPreserved rb0 rb2 := by
    refine { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq,
             d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
             d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
  have hlen_app : (s ++ [0#8]).length + pad.length ≤ 2 ^ 64 := by simp; omega
  have hsplit : ptsTo ptr dq ((s ++ [0#8]) ++ pad) ⊢
      ptsTo ptr dq (s ++ [0#8]) ∗ ptsTo (ptr + BitVec.ofNat 64 (s ++ [0#8]).length) dq pad := by
    rw [ptsTo_append hlen_app]; exact Entails.rfl
  have hjoin : ptsTo ptr dq (s ++ [0#8]) ∗ ptsTo (ptr + BitVec.ofNat 64 (s ++ [0#8]).length) dq pad ⊢
      ptsTo ptr dq ((s ++ [0#8]) ++ pad) := by
    rw [ptsTo_append hlen_app]; exact Entails.rfl
  refine Reaches.conseq ?_ ?_ hframe
  · refine Entails.trans (Q := (ctxMemrchr ∗ regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        ⌜rb2.x0 = ptr ∧ rb2.x2.toNat = (s ++ [0#8]).length ∧
          ptr.toNat + (s ++ [0#8]).length ≤ 2 ^ 64 ∧ 1 ≤ ptr.toNat⌝ ∗
        ptsTo ptr dq (s ++ [0#8])) ∗
        ptsTo (ptr + BitVec.ofNat 64 (s ++ [0#8]).length) dq pad) ?_ (by sep_perm)
    refine Entails.trans (Q := ⌜rb2.x0 = ptr ∧ rb2.x2.toNat = (s ++ [0#8]).length ∧
          ptr.toNat + (s ++ [0#8]).length ≤ 2 ^ 64 ∧ 1 ≤ ptr.toNat⌝ ∗
        (ctxMemrchr ∗ regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
         ptsTo ptr dq (s ++ [0#8]) ∗ ptsTo (ptr + BitVec.ofNat 64 (s ++ [0#8]).length) dq pad))
      ?_ (by sep_perm)
    refine sep_add_pure' ⟨hx0, hx2_len, by simp; omega, hptr1⟩ ?_
    refine Entails.trans (Q := ctxMemrchr ∗ regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        ptsTo ptr dq ((s ++ [0#8]) ++ pad)) (by sep_cancel) ?_
    exact sepConj_mono (by sep_perm) (sepConj_mono (by sep_perm) (sepConj_mono (by sep_perm) hsplit))
  · intro pc'
    refine Entails.trans (tail_call_post' hcs02) ?_
    refine sepConj_mono (by sep_perm) (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    rw [htrunc]
    have hsp_eq : rb2.sp = rb0.sp := rfl
    rw [hsp_eq]
    cases bytesRFindIdx (s ++ [0#8]) (BitVec.truncate 8 rb0.x1) with
    | none =>
      refine Entails.trans (Q := ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧
            ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
          (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
           ⌜rb'.x0 = 0#64⌝ ∗ ptsTo ptr dq (s ++ [0#8] ++ pad))) ?_ (by sep_perm)
      refine sep_add_pure' ⟨hptr0, h0, hpad, hbound⟩ ?_
      refine Entails.trans (Q := ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = 0#64⌝ ∗
          (ptsTo ptr dq (s ++ [0#8]) ∗ ptsTo (ptr + BitVec.ofNat 64 (s ++ [0#8]).length) dq pad))
        (by sep_perm) ?_
      exact sepConj_mono (by sep_perm) (sepConj_mono (by sep_perm)
        (sepConj_mono (by sep_perm) (sepConj_mono (by sep_perm) hjoin)))
    | some idx =>
      refine Entails.trans (Q := ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧
            ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
          (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
           ⌜rb'.x0 = ptr + BitVec.ofNat 64 idx⌝ ∗ ptsTo ptr dq (s ++ [0#8] ++ pad))) ?_ (by sep_perm)
      refine sep_add_pure' ⟨hptr0, h0, hpad, hbound⟩ ?_
      refine Entails.trans (Q := ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = ptr + BitVec.ofNat 64 idx⌝ ∗
          (ptsTo ptr dq (s ++ [0#8]) ∗ ptsTo (ptr + BitVec.ofNat 64 (s ++ [0#8]).length) dq pad))
        (by sep_perm) ?_
      exact sepConj_mono (by sep_perm) (sepConj_mono (by sep_perm)
        (sepConj_mono (by sep_perm) (sepConj_mono (by sep_perm) hjoin)))

private theorem strnlen_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMemchr : SepProp} [SepPersistent ctxMemchr]
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hVeneer : pl.veneerAt strnlenAtom.id 28 = none)
    (hMemchr : AbiCallOk onExit (pl.symAddr "memchr") ctxMemchr (memchrSpec ptr dq bs)) :
    AbiCallOk onExit (pl.atomAddr strnlenAtom.id)
      (CodeAtomLoaded strnlenAtom pl ∗ ctxMemchr)
      (strnlenSpec ptr dq bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [strnlenSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = ptr ∧ rb0.x1.toNat = bs.length ∧
      ptr.toNat + bs.length ≤ 2 ^ 64 ∧ 1 ≤ ptr.toNat⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hlen, hbound, hptr1⟩ => ?_)
  sym_stack_alloc 32
  sym_steps
  sym_call hMemchr
  have h0 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) = 0#8 := rfl
  rw [h0]
  have hx1 : rb0.x1 = BitVec.ofNat 64 bs.length :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlen)
  cases hfind : bytesFindIdx bs 0#8 with
  | none =>
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hres => ?_)
    sym_steps
    sym_stack_free
    sym_ret
    simp [hres, hx1]
  | some idx =>
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = ptr + BitVec.ofNat 64 idx⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hres => ?_)
    sym_steps
    sym_stack_free
    sym_ret
    have ⟨hlt, _⟩ := bytesFindIdx_lt_and_get hfind
    have hne0 : ptr + BitVec.ofNat 64 idx ≠ 0#64 := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    simp only [hres, hne0, ↓reduceIte]
    bv_omega

private theorem strchr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxChrnul : SepProp} [SepPersistent ctxChrnul]
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hVeneer : pl.veneerAt strchrAtom.id 16 = none)
    (hChrnul : AbiCallOk onExit (pl.symAddr "__strchrnul") ctxChrnul (strchrnulSpec ptr dq s pad)) :
    AbiCallOk onExit (pl.atomAddr strchrAtom.id)
      (CodeAtomLoaded strchrAtom pl ∗ ctxChrnul)
      (strchrSpec ptr dq s pad) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [strchrSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = ptr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  sym_stack_alloc 32
  sym_steps
  sym_call hChrnul
  dsimp only [cstrPaddedPtsTo]
  refine Reaches.mono_pre
    (P' := ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hptr0, h0, hpad, hbound⟩ => ?_)
  have hlen : (s ++ [0#8] ++ pad).length = s.length + 1 + pad.length := by simp; omega
  have htrunc : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1)))) =
      BitVec.truncate 8 rb0.x1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k
    simp [BitVec.truncate, BitVec.zeroExtend]
  cases hfind : bytesFindIdx s (BitVec.truncate 8 rb0.x1) with
  | some idx =>
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = ptr + BitVec.ofNat 64 idx⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hres => ?_)
    have ⟨hlt, hget⟩ := bytesFindIdx_lt_and_get hfind
    have hbi : (BitVec.ofNat 64 idx).toNat = idx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlt_all : (BitVec.ofNat 64 idx).toNat + 1 ≤ (s ++ [0#8] ++ pad).length := by omega
    rw [hres]
    sym_steps!
    sym_stack_free
    sym_ret
    have hread : (readSlice (s ++ 0#8 :: pad) idx 1)[0]?.getD 0#8 =
        BitVec.truncate 8 rb0.x1 := by
      rw [← List.getD_eq_getElem?_getD, readSlice_one_getD', List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD, hget]
    rw [bytesFindIdx_append_nul s _ h0, hfind]
    simp [hread, BitVec.truncate]
  | none =>
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = ptr + BitVec.ofNat 64 s.length⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hres => ?_)
    have hbi : (BitVec.ofNat 64 s.length).toNat = s.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hres]
    sym_steps!
    sym_stack_free
    sym_ret
    have hread : (readSlice (s ++ 0#8 :: pad) s.length 1)[0]?.getD 0#8 = 0#8 := by
      rw [← List.getD_eq_getElem?_getD, readSlice_one_getD', List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [bytesFindIdx_append_nul s _ h0, hfind]
    by_cases hc0 : BitVec.truncate 8 rb0.x1 = 0#8
    · rw [hread]; simp [hc0]
    · simp [hread, hc0]
      intro h; exfalso; apply hc0
      show BitVec.setWidth 8 rb0.x1 = 0#8
      bv_omega

/-! ## 3. Public Interface -/

public section

/-- Persistent code context for `strrchr`, `strnlen`, and `strchr`. -/
@[expose] def strWrappersCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded strrchrAtom pl ∗
  CodeAtomLoaded strnlenAtom pl ∗
  CodeAtomLoaded strchrAtom pl

instance instSepPersistentStrWrappersCodeCtx (pl : LinkPlacement) :
    SepPersistent (strWrappersCodeCtx pl) := by
  unfold strWrappersCodeCtx; infer_instance

/-- Placement & veneer obligations for `strrchr`, `strnlen`, and `strchr` in `MuslRustAtoms`. -/
@[expose] def StrWrappersPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "strrchr" = pl.atomAddr strrchrAtom.id ∧
  pl.symAddr "strnlen" = pl.atomAddr strnlenAtom.id ∧
  pl.symAddr "strchr" = pl.atomAddr strchrAtom.id ∧
  pl.veneerAt strrchrAtom.id 20 = none ∧
  pl.veneerAt strrchrAtom.id 48 = none ∧
  pl.veneerAt strnlenAtom.id 28 = none ∧
  pl.veneerAt strchrAtom.id 16 = none

/-- Existential interface bundle for `strrchr`, `strnlen`, and `strchr`. -/
structure StrWrappersIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  strrchr_ok : ∀ ptr dq s pad,
    AbiCallOk onExit (pl.symAddr "strrchr") Ctx (strrchrSpec ptr dq s pad)
  strnlen_ok : ∀ ptr dq bs,
    AbiCallOk onExit (pl.symAddr "strnlen") Ctx (strnlenSpec ptr dq bs)
  strchr_ok : ∀ ptr dq s pad,
    AbiCallOk onExit (pl.symAddr "strchr") Ctx (strchrSpec ptr dq s pad)

attribute [instance] StrWrappersIface.isPers

/-- Construct `StrWrappersIface` given callee contracts for `strlen`, `__memrchr`, `memchr`, and
    `__strchrnul`. -/
def mkStrWrappersIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hpl : StrWrappersPlacement pl)
    (hStrlen : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemrchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "__memrchr") ctxDeps (memrchrSpec ptr dq bs))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctxDeps (memchrSpec ptr dq bs))
    (hChrnul : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad)) :
    StrWrappersIface onExit pl where
  Ctx := strWrappersCodeCtx pl ∗ ctxDeps
  strrchr_ok ptr dq s pad := by
    rw [hpl.1]
    exact AbiCallOk.mono_ctx (by unfold strWrappersCodeCtx; sep_cancel)
      (strrchr_atom_ok onExit pl ptr dq s pad hpl.2.2.2.1 hpl.2.2.2.2.1
        (hStrlen ptr dq s pad) (hMemrchr ptr dq (s ++ [0#8])))
  strnlen_ok ptr dq bs := by
    rw [hpl.2.1]
    exact AbiCallOk.mono_ctx (by unfold strWrappersCodeCtx; sep_cancel)
      (strnlen_atom_ok onExit pl ptr dq bs hpl.2.2.2.2.2.1 (hMemchr ptr dq bs))
  strchr_ok ptr dq s pad := by
    rw [hpl.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold strWrappersCodeCtx; sep_cancel)
      (strchr_atom_ok onExit pl ptr dq s pad hpl.2.2.2.2.2.2 (hChrnul ptr dq s pad))

theorem mkStrWrappersIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hpl : StrWrappersPlacement pl)
    (hStrlen : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemrchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "__memrchr") ctxDeps (memrchrSpec ptr dq bs))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctxDeps (memchrSpec ptr dq bs))
    (hChrnul : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad)) :
    (mkStrWrappersIface onExit pl hpl hStrlen hMemrchr hMemchr hChrnul).Ctx =
      strWrappersCodeCtx pl ∗ ctxDeps := by rfl

@[fn_spec "strrchr"]
theorem strrchr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strrchr" = pl.atomAddr strrchrAtom.id)
    (hvenStrlen : pl.veneerAt strrchrAtom.id 20 = none)
    (hvenMemrchr : pl.veneerAt strrchrAtom.id 48 = none)
    (hcode : ctx ⊢ CodeAtomLoaded strrchrAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hStrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad))
    (hMemrchr : AbiCallOk onExit (pl.symAddr "__memrchr") ctx (memrchrSpec ptr dq (s ++ [0#8]))) :
    AbiCallOk onExit (pl.symAddr "strrchr") ctx
      (strrchrSpec ptr dq s pad) := by
  rw [hsym]
  have hdup : ctx ⊢ ctx ∗ ctx := pers_dup ctx ▸ Entails.refl ctx
  exact AbiCallOk.mono_ctx
    (Entails.trans hdup (sepConj_mono hcode hdup))
    (strrchr_atom_ok onExit pl ptr dq s pad hvenStrlen hvenMemrchr hStrlen hMemrchr)

@[fn_spec "strnlen"]
theorem strnlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strnlen" = pl.atomAddr strnlenAtom.id)
    (hvenMemchr : pl.veneerAt strnlenAtom.id 28 = none)
    (hcode : ctx ⊢ CodeAtomLoaded strnlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hMemchr : AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr dq bs)) :
    AbiCallOk onExit (pl.symAddr "strnlen") ctx
      (strnlenSpec ptr dq bs) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx
    (Entails.trans (pers_dup ctx ▸ Entails.refl _) (sepConj_mono hcode (Entails.refl ctx)))
    (strnlen_atom_ok onExit pl ptr dq bs hvenMemchr hMemchr)

@[fn_spec "strchr"]
theorem strchr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strchr" = pl.atomAddr strchrAtom.id)
    (hvenChrnul : pl.veneerAt strchrAtom.id 16 = none)
    (hcode : ctx ⊢ CodeAtomLoaded strchrAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hChrnul : AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulSpec ptr dq s pad)) :
    AbiCallOk onExit (pl.symAddr "strchr") ctx
      (strchrSpec ptr dq s pad) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx
    (Entails.trans (pers_dup ctx ▸ Entails.refl _) (sepConj_mono hcode (Entails.refl ctx)))
    (strchr_atom_ok onExit pl ptr dq s pad hvenChrnul hChrnul)

end

end VerifiedLibraries.MuslRust
