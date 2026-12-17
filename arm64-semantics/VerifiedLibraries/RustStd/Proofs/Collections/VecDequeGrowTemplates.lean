/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.VecDequePure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecGrowOne
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
public import VerifiedLibraries.MuslRust.Proofs.Contracts

/-!
# Parametric `VecDeque<T>::grow` Templates & Container Predicates

1. **Spatial Ownership Predicates**: flat-byte (`RustVecDequeBufOwn`, `RustVecDequeAtPtr`,
   `RustVecDequeAt`) and higher-order (`RustHOVecDequeBufOwn`, `RustHOVecDequeAtPtr`,
   `RustHOVecDequeAt`) separation-logic predicates for the 32-byte AArch64 `VecDeque<T>` layout
   `(cap @ +0, ptr @ +8, head @ +16, len @ +24)`, plus flat-byte equivalence lemmas;
2. **Parametric Shifted-Register `ADD`**: `addXShiftedLslWord`, `decode_addXShiftedLslWord`, and
   `step_addXShiftedLsl_in_ctx`;
3. **Unified Pool-Polymorphic Contracts**: `vecDequeGrowPoolSpec` and `vecDequeGrowHOPoolSpec`,
   handling all `0 ≤ len ≤ oldCap` (empty, contiguous, wrapped short-tail, and wrapped short-head);
4. **Power-of-Two `VecDeque<T>::grow` (`136` B, 34 insns)**: `VecDequeGrowPow2Params`,
   `VecDequeGrowPow2AtomOk`, `vec_deque_grow_pow2_template_atom_ok`, and
   `vec_deque_grow_pow2_template_ho_flat_atom_ok`;
5. **Shift-Add `VecDeque<T>::grow` (`152` B, 38 insns)**: `VecDequeGrowShiftAddParams`,
   `VecDequeGrowShiftAddAtomOk`, `vec_deque_grow_shiftadd_template_atom_ok`, and
   `vec_deque_grow_shiftadd_template_ho_flat_atom_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. `VecDeque<T>` Container Predicates (Flat-Byte & Higher-Order) -/

/-- Flat-byte heap-buffer ownership for a `VecDeque<T>` ring buffer of element size `elemSize`,
    capacity `cap`, head index `head`, logical length `len`, base pointer `ptr`, and logical
    element bytes `eltsBs` (`eltsBs.length = elemSize * len`). -/
@[expose] def RustVecDequeBufOwn (block : BitVec 64 → Nat → SepProp)
    (elemSize cap head len : Nat) (ptr : BitVec 64) (eltsBs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  if cap = 0 then
    ⌜len = 0 ∧ head = 0 ∧ eltsBs = [] ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝
  else
    ⌜Pure.VecDequeRingInv cap head len ∧ eltsBs.length = elemSize * len ∧
      elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
    block ptr (elemSize * cap) ∗
    if head + len ≤ cap then
      ptsToUninit ptr (elemSize * head) ∗
      ptsTo (ptr + BitVec.ofNat 64 (elemSize * head)) .full eltsBs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * (head + len))) (elemSize * (cap - (head + len)))
    else
      let n1 := Pure.vecDequeFrontLen cap head
      let n2 := Pure.vecDequeBackLen cap head len
      ptsTo ptr .full (eltsBs.drop (elemSize * n1)) ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (cap - len)) ∗
      ptsTo (ptr + BitVec.ofNat 64 (elemSize * head)) .full (eltsBs.take (elemSize * n1))

@[simp] theorem RustVecDequeBufOwn.zero_eq (block : BitVec 64 → Nat → SepProp)
    (elemSize head len : Nat) (ptr : BitVec 64) (eltsBs : List (BitVec 8)) (maxReq : Nat) :
    RustVecDequeBufOwn block elemSize 0 head len ptr eltsBs maxReq =
      ⌜len = 0 ∧ head = 0 ∧ eltsBs = [] ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝ := by
  simp [RustVecDequeBufOwn]

theorem RustVecDequeBufOwn.pos_contiguous_eq {block : BitVec 64 → Nat → SepProp}
    {elemSize cap head len : Nat} (hpos : 0 < cap) (hcontig : head + len ≤ cap)
    (ptr : BitVec 64) (eltsBs : List (BitVec 8)) {maxReq : Nat} :
    RustVecDequeBufOwn block elemSize cap head len ptr eltsBs maxReq =
      (⌜Pure.VecDequeRingInv cap head len ∧ eltsBs.length = elemSize * len ∧
        elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
       block ptr (elemSize * cap) ∗
       ptsToUninit ptr (elemSize * head) ∗
       ptsTo (ptr + BitVec.ofNat 64 (elemSize * head)) .full eltsBs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * (head + len)))
         (elemSize * (cap - (head + len)))) := by
  simp [RustVecDequeBufOwn, Nat.ne_of_gt hpos, hcontig]

theorem RustVecDequeBufOwn.pos_wrapped_eq {block : BitVec 64 → Nat → SepProp}
    {elemSize cap head len : Nat} (hpos : 0 < cap) (hwrap : cap < head + len)
    (ptr : BitVec 64) (eltsBs : List (BitVec 8)) {maxReq : Nat} :
    RustVecDequeBufOwn block elemSize cap head len ptr eltsBs maxReq =
      (⌜Pure.VecDequeRingInv cap head len ∧ eltsBs.length = elemSize * len ∧
        elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
       block ptr (elemSize * cap) ∗
       ptsTo ptr .full (eltsBs.drop (elemSize * Pure.vecDequeFrontLen cap head)) ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * Pure.vecDequeBackLen cap head len))
         (elemSize * (cap - len)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (elemSize * head)) .full
         (eltsBs.take (elemSize * Pure.vecDequeFrontLen cap head))) := by
  simp [RustVecDequeBufOwn, Nat.ne_of_gt hpos, Nat.not_le.mpr hwrap]

/-- In-memory 32-byte `VecDeque<T>` struct `[cap : u64, ptr : u64, head : u64, len : u64]` at
    `dqPtr` with exposed `(cap, ptr, head)`. -/
@[expose] def RustVecDequeAtPtr (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (dqPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (head len : Nat)
    (eltsBs : List (BitVec 8)) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜dqPtr ≠ 0#64 ∧ dqPtr.toNat % 8 = 0 ∧ dqPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 dqPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (dqPtr + 8#64) .full ptr ∗
  ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
  ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
  RustVecDequeBufOwn block elemSize cap head len ptr eltsBs maxReq

/-- Existential-`(cap, ptr, head)` 32-byte `VecDeque<T>` at `dqPtr`. -/
@[expose] def RustVecDequeAt (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (dqPtr : BitVec 64) (len : Nat) (eltsBs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ∃ₛ (cap : Nat) (ptr : BitVec 64) (head : Nat),
    RustVecDequeAtPtr block elemSize dqPtr cap ptr head len eltsBs maxReq

/-- Higher-order heap-buffer ownership for a `VecDeque<T>` ring buffer storing logical elements
    `xs : List T` with element size `elemSize` and per-element representation `elemRep`. -/
@[expose] def RustHOVecDequeBufOwn {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (cap head : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  if cap = 0 then
    ⌜xs = [] ∧ head = 0 ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝
  else
    ⌜Pure.VecDequeRingInv cap head xs.length ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize * cap < 2 ^ 63⌝ ∗
    block ptr (elemSize * cap) ∗
    if head + xs.length ≤ cap then
      ptsToUninit ptr (elemSize * head) ∗
      RustElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 (elemSize * head)) xs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * (head + xs.length)))
        (elemSize * (cap - (head + xs.length)))
    else
      let n1 := Pure.vecDequeFrontLen cap head
      let n2 := Pure.vecDequeBackLen cap head xs.length
      RustElemsAt elemSize elemRep ptr (xs.drop n1) ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (cap - xs.length)) ∗
      RustElemsAt elemSize elemRep (ptr + BitVec.ofNat 64 (elemSize * head)) (xs.take n1)

/-- Higher-order in-memory 32-byte `VecDeque<T>` at `dqPtr` with exposed `(cap, ptr, head)`. -/
@[expose] def RustHOVecDequeAtPtr {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (dqPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (head : Nat) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜dqPtr ≠ 0#64 ∧ dqPtr.toNat % 8 = 0 ∧ dqPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 dqPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (dqPtr + 8#64) .full ptr ∗
  ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
  ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 xs.length) ∗
  RustHOVecDequeBufOwn block elemSize elemRep cap head ptr xs maxReq

/-- Existential-`(cap, ptr, head)` higher-order 32-byte `VecDeque<T>` at `dqPtr`. -/
@[expose] def RustHOVecDequeAt {T : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (dqPtr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ∃ₛ (cap : Nat) (ptr : BitVec 64) (head : Nat),
    RustHOVecDequeAtPtr block elemSize elemRep dqPtr cap ptr head xs maxReq

private theorem list_flatMap_len_eq {T : Type} {elemSize : Nat}
    {encode : T → List (BitVec 8)} (henc : ∀ x, (encode x).length = elemSize) (xs : List T) :
    (xs.flatMap encode).length = elemSize * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, henc x, ih]
    rw [Nat.mul_succ, Nat.add_comm]

private theorem list_flatMap_take_mul {T : Type} {elemSize : Nat}
    {encode : T → List (BitVec 8)} (henc : ∀ x, (encode x).length = elemSize)
    (xs : List T) (n : Nat) :
    (xs.flatMap encode).take (elemSize * n) = (xs.take n).flatMap encode := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [List.flatMap_cons, List.take_succ_cons]
      have hmul : elemSize * (k + 1) = (encode x).length + elemSize * k := by
        rw [henc x, Nat.mul_succ, Nat.add_comm]
      rw [hmul, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, ih k]

private theorem list_flatMap_drop_mul {T : Type} {elemSize : Nat}
    {encode : T → List (BitVec 8)} (henc : ∀ x, (encode x).length = elemSize)
    (xs : List T) (n : Nat) :
    (xs.flatMap encode).drop (elemSize * n) = (xs.drop n).flatMap encode := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [List.flatMap_cons, List.drop_succ_cons]
      have hmul : elemSize * (k + 1) = (encode x).length + elemSize * k := by
        rw [henc x, Nat.mul_succ, Nat.add_comm]
      rw [hmul, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
        List.nil_append, Nat.add_sub_cancel_left, ih k]

/-- Bi-entailment equating higher-order flat-encoded `RustHOVecDequeBufOwn` with byte-level
    `RustVecDequeBufOwn`. -/
theorem rustHOVecDequeBufOwn_flatBytes_iff {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {encode : T → List (BitVec 8)}
    (henc : ∀ x, (encode x).length = elemSize)
    (cap head : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    (RustHOVecDequeBufOwn block elemSize (fun p x => ptsTo p .full (encode x)) cap head ptr xs maxReq ⊢
      RustVecDequeBufOwn block elemSize cap head xs.length ptr (xs.flatMap encode) maxReq) ∧
    (RustVecDequeBufOwn block elemSize cap head xs.length ptr (xs.flatMap encode) maxReq ⊢
      RustHOVecDequeBufOwn block elemSize (fun p x => ptsTo p .full (encode x)) cap head ptr xs maxReq) := by
  have hflen := list_flatMap_len_eq henc xs
  by_cases hcap : cap = 0
  · subst hcap
    simp only [RustHOVecDequeBufOwn, RustVecDequeBufOwn, ↓reduceIte]
    constructor
    · refine pure_elim ?_
      rintro ⟨rfl, hh, hne, hlt⟩
      exact pure_intro ⟨rfl, hh, rfl, hne, hlt⟩
    · refine pure_elim ?_
      rintro ⟨hlen0, hh, _, hne, hlt⟩
      exact pure_intro ⟨List.eq_nil_of_length_eq_zero hlen0, hh, hne, hlt⟩
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap
    by_cases hcontig : head + xs.length ≤ cap
    · simp only [RustHOVecDequeBufOwn, RustVecDequeBufOwn, hcap, ↓reduceIte, hcontig]
      constructor
      · refine pure_sepConj_elim_left fun ⟨hinv, hreq, hne, hal, hbnd⟩ => ?_
        have h264 : elemSize * xs.length ≤ 2 ^ 64 := by
          have := Nat.mul_le_mul_left elemSize hinv.1; omega
        rw [RustElemsAt_flatBytes_eq_ptsTo henc _ xs h264]
        exact pure_sepConj_intro_left ⟨hinv, hflen, hreq, hne, hal, hbnd⟩ Entails.rfl
      · refine pure_sepConj_elim_left fun ⟨hinv, _, hreq, hne, hal, hbnd⟩ => ?_
        have h264 : elemSize * xs.length ≤ 2 ^ 64 := by
          have := Nat.mul_le_mul_left elemSize hinv.1; omega
        rw [RustElemsAt_flatBytes_eq_ptsTo henc _ xs h264]
        exact pure_sepConj_intro_left ⟨hinv, hreq, hne, hal, hbnd⟩ Entails.rfl
    · simp only [RustHOVecDequeBufOwn, RustVecDequeBufOwn, hcap, ↓reduceIte, hcontig]
      have htake := list_flatMap_take_mul henc xs (Pure.vecDequeFrontLen cap head)
      have hdrop := list_flatMap_drop_mul henc xs (Pure.vecDequeFrontLen cap head)
      constructor
      · refine pure_sepConj_elim_left fun ⟨hinv, hreq, hne, hal, hbnd⟩ => ?_
        have h264_take : elemSize * (xs.take (Pure.vecDequeFrontLen cap head)).length ≤ 2 ^ 64 := by
          have h1 : (xs.take (Pure.vecDequeFrontLen cap head)).length ≤ cap := by
            simp only [List.length_take]; have := hinv.1; omega
          have := Nat.mul_le_mul_left elemSize h1; omega
        have h264_drop : elemSize * (xs.drop (Pure.vecDequeFrontLen cap head)).length ≤ 2 ^ 64 := by
          have h1 : (xs.drop (Pure.vecDequeFrontLen cap head)).length ≤ cap := by
            simp only [List.length_drop]; have := hinv.1; omega
          have := Nat.mul_le_mul_left elemSize h1; omega
        rw [RustElemsAt_flatBytes_eq_ptsTo henc _ _ h264_drop,
            RustElemsAt_flatBytes_eq_ptsTo henc _ _ h264_take, htake, hdrop]
        exact pure_sepConj_intro_left ⟨hinv, hflen, hreq, hne, hal, hbnd⟩ Entails.rfl
      · refine pure_sepConj_elim_left fun ⟨hinv, _, hreq, hne, hal, hbnd⟩ => ?_
        have h264_take : elemSize * (xs.take (Pure.vecDequeFrontLen cap head)).length ≤ 2 ^ 64 := by
          have h1 : (xs.take (Pure.vecDequeFrontLen cap head)).length ≤ cap := by
            simp only [List.length_take]; have := hinv.1; omega
          have := Nat.mul_le_mul_left elemSize h1; omega
        have h264_drop : elemSize * (xs.drop (Pure.vecDequeFrontLen cap head)).length ≤ 2 ^ 64 := by
          have h1 : (xs.drop (Pure.vecDequeFrontLen cap head)).length ≤ cap := by
            simp only [List.length_drop]; have := hinv.1; omega
          have := Nat.mul_le_mul_left elemSize h1; omega
        rw [RustElemsAt_flatBytes_eq_ptsTo henc _ _ h264_drop,
            RustElemsAt_flatBytes_eq_ptsTo henc _ _ h264_take, htake, hdrop]
        exact pure_sepConj_intro_left ⟨hinv, hreq, hne, hal, hbnd⟩ Entails.rfl

/-- Bi-entailment equating higher-order flat-encoded `RustHOVecDequeAtPtr` with byte-level
    `RustVecDequeAtPtr`. -/
theorem rustHOVecDequeAtPtr_flatBytes_iff {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {encode : T → List (BitVec 8)}
    (henc : ∀ x, (encode x).length = elemSize)
    (dqPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (head : Nat) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    (RustHOVecDequeAtPtr block elemSize (fun p x => ptsTo p .full (encode x)) dqPtr cap ptr head xs maxReq ⊢
      RustVecDequeAtPtr block elemSize dqPtr cap ptr head xs.length (xs.flatMap encode) maxReq) ∧
    (RustVecDequeAtPtr block elemSize dqPtr cap ptr head xs.length (xs.flatMap encode) maxReq ⊢
      RustHOVecDequeAtPtr block elemSize (fun p x => ptsTo p .full (encode x)) dqPtr cap ptr head xs maxReq) := by
  obtain ⟨h1, h2⟩ := rustHOVecDequeBufOwn_flatBytes_iff (block := block) henc cap head ptr xs maxReq
  unfold RustHOVecDequeAtPtr RustVecDequeAtPtr
  exact ⟨sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ h1)))),
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ h2))))⟩

/-! ## 2. Parametric Shifted-Register `ADD Xd, Xn, Xm, LSL #shift` -/

/-- Encode `ADD Xd, Xn, Xm, LSL #shift` (`sf = 1, op = 0, S = 0, shift = 00`, `shift < 64`). -/
@[expose] def addXShiftedLslWord (rd rn rm : BitVec 5) (shift : Nat) : BitVec 32 :=
  0x8b000000#32 |||
    (rm.zeroExtend 32 <<< 16) |||
    (BitVec.ofNat 32 shift <<< 10) |||
    (rn.zeroExtend 32 <<< 5) |||
    rd.zeroExtend 32

private theorem and_submask_vd {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hM : M' &&& M = M') (hV : V &&& M' = V') :
    u &&& M' = V' := by
  calc u &&& M' = u &&& (M' &&& M) := by rw [hM]
    _ = (u &&& M) &&& M' := by rw [BitVec.and_comm M' M, BitVec.and_assoc]
    _ = V &&& M' := by rw [hu]
    _ = V' := hV

private theorem beq_false_of_and_ne_vd {u M V M' target : BitVec 32}
    (hu : u &&& M = V) (hsub : M' &&& M = M) (hne : target &&& M ≠ V) :
    ((u &&& M') == target) = false := by
  refine beq_false_of_ne fun heq => hne ?_
  rw [← heq, BitVec.and_assoc, hsub, hu]

private theorem beq_false_of_hdr_ne_vd {u M V target : BitVec 32}
    (hu : u &&& M = V) (hne : target &&& M ≠ V) : (u == target) = false :=
  beq_false_of_ne fun heq => hne (heq ▸ hu)

private theorem getLsbD_of_mask_vd {u M V : BitVec 32} {i : Nat}
    (hu : u &&& M = V) (hm : M.getLsbD i = true) :
    u.getLsbD i = V.getLsbD i := by
  have h := congrArg (fun x => x.getLsbD i) hu
  simp only [BitVec.getLsbD_and, hm, Bool.and_true] at h
  exact h

private theorem extractLsb'_of_mask_vd {u M V : BitVec 32} {lo len : Nat}
    (hu : u &&& M = V) (hm : M.extractLsb' lo len = BitVec.allOnes len) :
    u.extractLsb' lo len = V.extractLsb' lo len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmi : M.getLsbD (lo + i) = true := by
    have h := congrArg (fun x => x.getLsbD i) hm
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hi, decide_true,
      Bool.true_and] at h
    exact h
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_of_mask_vd hu hmi

private theorem getLsbD_ofNat32_false_ge_vd {n k i : Nat} (hn : n < 2 ^ k) (hi : k ≤ i) :
    (BitVec.ofNat 32 n).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    rfl
  · simp [h32]

private theorem getLsbD_ofNat32_eq_vd {n k i : Nat} (hi : i < k) (hk : k ≤ 32) :
    (BitVec.ofNat 32 n).getLsbD i = (BitVec.ofNat k n).getLsbD i := by
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp [hi, show i < 32 by omega]

private theorem getLsbD_setWidth32_bv5_false_ge_vd (r : BitVec 5) {i : Nat} (hi : 5 ≤ i) :
    (r.zeroExtend 32).getLsbD i = false := by
  change (BitVec.setWidth 32 r).getLsbD i = false
  rw [BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    unfold BitVec.getLsbD
    rw [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) hi))]
    rfl
  · simp [h32]

private theorem getLsbD_setWidth32_bv5_lt_vd (r : BitVec 5) {i : Nat} (hi : i < 5) :
    (r.zeroExtend 32).getLsbD i = r.getLsbD i := by
  change (BitVec.setWidth 32 r).getLsbD i = r.getLsbD i
  rw [BitVec.getLsbD_setWidth]
  simp [show i < 32 by omega]

private theorem addXShiftedLslWord_and_hdr (rd rn rm : BitVec 5) (shift : Nat) (hshift : shift < 64) :
    addXShiftedLslWord rd rn rm shift &&& 0xffe00000#32 = 0x8b000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold addXShiftedLslWord
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases h21 : i < 21
  · have hm := (show ∀ j < 21, (0xffe00000#32).getLsbD j = false by decide) i h21
    have hv := (show ∀ j < 21, (0x8b000000#32).getLsbD j = false by decide) i h21
    simp [hm, hv]
  · have hrm := getLsbD_setWidth32_bv5_false_ge_vd rm (i := i - 16) (by omega)
    have hsh := getLsbD_ofNat32_false_ge_vd (n := shift) (k := 6) (i := i - 10) (by omega) (by omega)
    have hrn := getLsbD_setWidth32_bv5_false_ge_vd rn (i := i - 5) (by omega)
    have hrd := getLsbD_setWidth32_bv5_false_ge_vd rd (i := i) (by omega)
    have hm := (show ∀ j < 32, 21 ≤ j → (0xffe00000#32).getLsbD j = true by decide) i hi (by omega)
    simp [show ¬ i < 16 by omega, show ¬ i < 10 by omega, show ¬ i < 5 by omega,
      hrm, hsh, hrn, hrd, hm]

/-- Kernel-checked `Arm64.decode` theorem for `addXShiftedLslWord rd rn rm shift` (`shift < 64`). -/
theorem decode_addXShiftedLslWord (rd rn rm : BitVec 5) (shift : Nat) (hshift : shift < 64) :
    Arm64.decode (addXShiftedLslWord rd rn rm shift) =
      some (.addSubShift .W64 .ADD (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm)
        .LSL shift) := by
  have hu := addXShiftedLslWord_and_hdr rd rn rm shift hshift
  have h1 := beq_false_of_hdr_ne_vd hu (target := 0xd503201f#32) (by decide)
  have h2a := beq_false_of_and_ne_vd hu (M' := 0xffe0001f#32) (target := 0xd4000001#32) rfl (by decide)
  have h2b := beq_false_of_and_ne_vd hu (M' := 0xffe0001f#32) (target := 0xd4200000#32) rfl (by decide)
  have h2c := beq_false_of_and_ne_vd hu (M' := 0xfffff01f#32) (target := 0xd503201f#32) rfl (by decide)
  have h2d := beq_false_of_and_ne_vd hu (M' := 0xffff0000#32) (target := 0x00000000#32) rfl (by decide)
  have h2e := beq_false_of_and_ne_vd hu (M' := 0xffffffe0#32) (target := 0xd50b7420#32) rfl (by decide)
  have h3 : (addXShiftedLslWord rd rn rm shift &&& 0x1f000000#32 == 0x10000000#32) = false := by
    rw [and_submask_vd hu (M' := 0x1f000000#32) (V' := 0x0b000000#32) rfl rfl]; rfl
  have h4 : (addXShiftedLslWord rd rn rm shift &&& 0x1f800000#32 == 0x11000000#32) = false := by
    rw [and_submask_vd hu (M' := 0x1f800000#32) (V' := 0x0b000000#32) rfl rfl]; rfl
  have h5 : (addXShiftedLslWord rd rn rm shift &&& 0x1f800000#32 == 0x12000000#32) = false := by
    rw [and_submask_vd hu (M' := 0x1f800000#32) (V' := 0x0b000000#32) rfl rfl]; rfl
  have h6 : (addXShiftedLslWord rd rn rm shift &&& 0x1f800000#32 == 0x12800000#32) = false := by
    rw [and_submask_vd hu (M' := 0x1f800000#32) (V' := 0x0b000000#32) rfl rfl]; rfl
  have h7 : (addXShiftedLslWord rd rn rm shift &&& 0x1f800000#32 == 0x13000000#32) = false := by
    rw [and_submask_vd hu (M' := 0x1f800000#32) (V' := 0x0b000000#32) rfl rfl]; rfl
  have h8 : (addXShiftedLslWord rd rn rm shift &&& 0x7f800000#32 == 0x13800000#32) = false := by
    rw [and_submask_vd hu (M' := 0x7f800000#32) (V' := 0x0b000000#32) rfl rfl]; rfl
  have h9 : (addXShiftedLslWord rd rn rm shift &&& 0x7c000000#32 == 0x14000000#32) = false := by
    rw [and_submask_vd hu (M' := 0x7c000000#32) (V' := 0x08000000#32) rfl rfl]; rfl
  have h10 : (addXShiftedLslWord rd rn rm shift &&& 0x7e000000#32 == 0x34000000#32) = false := by
    rw [and_submask_vd hu (M' := 0x7e000000#32) (V' := 0x0a000000#32) rfl rfl]; rfl
  have h11 : (addXShiftedLslWord rd rn rm shift &&& 0x7e000000#32 == 0x36000000#32) = false := by
    rw [and_submask_vd hu (M' := 0x7e000000#32) (V' := 0x0a000000#32) rfl rfl]; rfl
  have h12 : (addXShiftedLslWord rd rn rm shift &&& 0xff000010#32 == 0x54000000#32) = false := by
    refine beq_false_of_ne fun heq => ?_
    have := congrArg (fun x => x &&& 0xff000000#32) heq
    rw [BitVec.and_assoc] at this
    have hm : (0xff000010#32 &&& 0xff000000#32) = 0xff000000#32 := rfl
    rw [hm, and_submask_vd hu (M' := 0xff000000#32) (V' := 0x8b000000#32) rfl rfl] at this
    exact (by decide : (0x8b000000#32 : BitVec 32) ≠ 0x54000000#32 &&& 0xff000000#32) this
  have h13 : (addXShiftedLslWord rd rn rm shift &&& 0xff9ffc1f#32 == 0xd61f0000#32) = false := by
    refine beq_false_of_ne fun heq => ?_
    have := congrArg (fun x => x &&& 0xff800000#32) heq
    rw [BitVec.and_assoc] at this
    have hm : (0xff9ffc1f#32 &&& 0xff800000#32) = 0xff800000#32 := rfl
    rw [hm, and_submask_vd hu (M' := 0xff800000#32) (V' := 0x8b000000#32) rfl rfl] at this
    exact (by decide : (0x8b000000#32 : BitVec 32) ≠ 0xd61f0000#32 &&& 0xff800000#32) this
  have h14 : (addXShiftedLslWord rd rn rm shift &&& 0x1f000000#32 == 0x0a000000#32) = false := by
    rw [and_submask_vd hu (M' := 0x1f000000#32) (V' := 0x0b000000#32) rfl rfl]; rfl
  have h15 : (addXShiftedLslWord rd rn rm shift &&& 0x1f200000#32 == 0x0b000000#32) = true := by
    rw [and_submask_vd hu (M' := 0x1f200000#32) (V' := 0x0b000000#32) rfl rfl]; rfl
  have hsf : (addXShiftedLslWord rd rn rm shift).getLsbD 31 = true := getLsbD_of_mask_vd hu rfl
  have hb30 : (addXShiftedLslWord rd rn rm shift).getLsbD 30 = false := getLsbD_of_mask_vd hu rfl
  have hb29 : (addXShiftedLslWord rd rn rm shift).getLsbD 29 = false := getLsbD_of_mask_vd hu rfl
  have hshb : (addXShiftedLslWord rd rn rm shift).extractLsb' 22 2 = 0#2 :=
    extractLsb'_of_mask_vd hu rfl
  have hext16 : (addXShiftedLslWord rd rn rm shift).extractLsb' 16 5 = rm := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold addXShiftedLslWord
    have hbase := (show ∀ j < 5, (0x8b000000#32).getLsbD (16 + j) = false by decide) i hi
    have hsh := getLsbD_ofNat32_false_ge_vd (n := shift) (k := 6) (i := 16 + i - 10) (by omega) (by omega)
    have hrn := getLsbD_setWidth32_bv5_false_ge_vd rn (i := 16 + i - 5) (by omega)
    have hrd := getLsbD_setWidth32_bv5_false_ge_vd rd (i := 16 + i) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega, show ¬ (16 + i < 10) by omega,
      show ¬ (16 + i < 5) by omega, hbase, hsh, hrn, hrd, decide_true, decide_false,
      Bool.true_and, Bool.false_or, Bool.or_false, Bool.not_false, Nat.add_sub_cancel_left]
    exact getLsbD_setWidth32_bv5_lt_vd rm hi
  have hext10 : (addXShiftedLslWord rd rn rm shift).extractLsb' 10 6 = BitVec.ofNat 6 shift := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold addXShiftedLslWord
    have hbase := (show ∀ j < 6, (0x8b000000#32).getLsbD (10 + j) = false by decide) i hi
    have hrn := getLsbD_setWidth32_bv5_false_ge_vd rn (i := 10 + i - 5) (by omega)
    have hrd := getLsbD_setWidth32_bv5_false_ge_vd rd (i := 10 + i) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 10 + i < 32 by omega, show 10 + i < 16 by omega, show ¬ (10 + i < 10) by omega,
      show ¬ (10 + i < 5) by omega, hbase, hrn, hrd, decide_true, decide_false,
      Bool.true_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Nat.add_sub_cancel_left]
    exact getLsbD_ofNat32_eq_vd hi (by decide)
  have hext5 : (addXShiftedLslWord rd rn rm shift).extractLsb' 5 5 = rn := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold addXShiftedLslWord
    have hbase := (show ∀ j < 5, (0x8b000000#32).getLsbD (5 + j) = false by decide) i hi
    have hrd := getLsbD_setWidth32_bv5_false_ge_vd rd (i := 5 + i) (by omega)
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show 5 + i < 32 by omega, show 5 + i < 16 by omega, show 5 + i < 10 by omega,
      show ¬ (5 + i < 5) by omega, hbase, hrd, decide_true, decide_false,
      Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_or,
      Bool.or_false, Nat.add_sub_cancel_left]
    exact getLsbD_setWidth32_bv5_lt_vd rn hi
  have hext0 : (addXShiftedLslWord rd rn rm shift).extractLsb' 0 5 = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold addXShiftedLslWord
    have hbase := (show ∀ j < 5, (0x8b000000#32).getLsbD j = false by decide) i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, show i < 32 by omega, show i < 16 by omega, show i < 10 by omega, hbase,
      decide_true, Nat.zero_add, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or]
    exact getLsbD_setWidth32_bv5_lt_vd rd hi
  have h10_toNat : (BitVec.ofNat 6 shift).toNat = shift := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hshift
  unfold Arm64.decode
  simp only [h1, h2a, h2b, h2c, h2d, h2e, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    hsf, hb30, hb29, hshb, hext16, hext10, hext5, hext0, h10_toNat,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Step `ADD Xd, Xn, Xm, LSL #shift` from persistent code context `ctx` for arbitrary
    `shift < 64`. -/
theorem step_addXShiftedLsl_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rd rn rm : BitVec 5} {shift : Nat} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hshift : shift < 64)
    (hcode : ctx ⊢ codeAt pc (leBytes32 (addXShiftedLslWord rd rn rm shift)))
    (halign : pc.toNat % 4 = 0)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64 (Reg.fromZRBits rd)
        (rb.readReg64 (Reg.fromZRBits rn) + (rb.readReg64 (Reg.fromZRBits rm) <<< shift))) ∗ R)
      post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have heval : evalPureInstr? pc
      (.addSubShift .W64 .ADD (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm)
        .LSL shift) rb =
      some (pc + 4#64,
        rb.writeReg64 (Reg.fromZRBits rd)
          (rb.readReg64 (Reg.fromZRBits rn) + (rb.readReg64 (Reg.fromZRBits rm) <<< shift))) := by
    dsimp only [evalPureInstr?, evalAddSubShiftPure, evalAddSubNoCarry, applyOptPState,
      Arm64.shiftVal, Arm64.shift64]
    have hmod : shift % 64 = shift := Nat.mod_eq_of_lt hshift
    rw [hmod]
    rfl
  exact Reaches.step_pure_in_ctx hcode halign (decode_addXShiftedLslWord rd rn rm shift hshift)
    heval hcont

/-! ## 3. Unified `VecDeque<T>::grow` Contracts & Shared Buffer Reshaping -/

/-- Unified pool-polymorphic `VecDeque<T>::grow(&mut self)` contract over `RustVecDequeAtPtr`
    parameterized by `(elemAlign, elemSize, minCap)` and `ops : RawVecPoolOps B onExit pl`.
    Handles all `0 ≤ len ≤ oldCap` (empty, contiguous, wrapped short-tail, and wrapped
    short-head). -/
@[expose] def vecDequeGrowPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (dqPtr oldPtr : BitVec 64)
    (elemAlign elemSize minCap oldCap head len : Nat) (eltsBs : List (BitVec 8)) (b : B)
    (growOneFrameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 32 + (growOneFrameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed)
  pre := fun rb =>
    let newCap := Pure.rawVecGrowOneCap minCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = dqPtr ∧
      0 < minCap ∧
      newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧
      ops.CanGrow b elemAlign elemSize oldCap newCap⌝ ∗
    RustVecDequeAtPtr ops.Block elemSize dqPtr oldCap oldPtr head len eltsBs maxReq ∗
    ops.Heap b
  post := fun _ _ =>
    let newCap := Pure.rawVecGrowOneCap minCap oldCap
    ∃ₛ newPtr : BitVec 64,
      RustVecDequeAtPtr ops.Block elemSize dqPtr newCap newPtr
        (Pure.vecDequeGrowNewHead oldCap newCap head len) len eltsBs maxReq ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap)

#derive_abi_frames vecDequeGrowPoolSpec

/-- Higher-order pool-polymorphic `VecDeque<T>::grow(&mut self)` contract over
    `RustHOVecDequeAtPtr`. -/
@[expose] def vecDequeGrowHOPoolSpec {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (dqPtr oldPtr : BitVec 64)
    (elemAlign elemSize minCap oldCap head : Nat) (elemRep : BitVec 64 → T → SepProp)
    (xs : List T) (b : B)
    (growOneFrameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 32 + (growOneFrameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed)
  pre := fun rb =>
    let newCap := Pure.rawVecGrowOneCap minCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = dqPtr ∧
      0 < minCap ∧
      newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧
      ops.CanGrow b elemAlign elemSize oldCap newCap⌝ ∗
    RustHOVecDequeAtPtr ops.Block elemSize elemRep dqPtr oldCap oldPtr head xs maxReq ∗
    ops.Heap b
  post := fun _ _ =>
    let newCap := Pure.rawVecGrowOneCap minCap oldCap
    ∃ₛ newPtr : BitVec 64,
      RustHOVecDequeAtPtr ops.Block elemSize elemRep dqPtr newCap newPtr
        (Pure.vecDequeGrowNewHead oldCap newCap head xs.length) xs maxReq ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap)

#derive_abi_frames vecDequeGrowHOPoolSpec

private theorem lift_vec_deque_grow_ho_flat {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64}
    (ops : RawVecPoolOps B onExit pl) (dqPtr oldPtr : BitVec 64)
    (elemAlign elemSize minCap oldCap head : Nat)
    (encode : T → List (BitVec 8)) (henc : ∀ x, (encode x).length = elemSize)
    (xs : List T) (b : B) (growOneFrameStack maxReq : Nat)
    (hbase : AbiCallOk onExit entry ctx
      (vecDequeGrowPoolSpec ops dqPtr oldPtr elemAlign elemSize minCap oldCap head xs.length
        (xs.flatMap encode) b growOneFrameStack maxReq)) :
    AbiCallOk onExit entry ctx
      (vecDequeGrowHOPoolSpec ops dqPtr oldPtr elemAlign elemSize minCap oldCap head
        (fun p x => ptsTo p .full (encode x)) xs b growOneFrameStack maxReq) := by
  refine AbiCallOk.conseq
    (spec := vecDequeGrowPoolSpec ops dqPtr oldPtr elemAlign elemSize minCap oldCap head xs.length
      (xs.flatMap encode) b growOneFrameStack maxReq) (Nat.le_refl _) ?_ ?_ hbase
  · intro rb
    dsimp only [vecDequeGrowHOPoolSpec, vecDequeGrowPoolSpec]
    exact sepConj_mono_right _ (sepConj_mono_left _
      (rustHOVecDequeAtPtr_flatBytes_iff (block := ops.Block) henc dqPtr oldCap oldPtr head xs maxReq).1)
  · intro _ _
    dsimp only [vecDequeGrowHOPoolSpec, vecDequeGrowPoolSpec]
    refine sepExists_elim fun newPtr => ?_
    exact Entails.trans
      (sepConj_mono_left _
        (rustHOVecDequeAtPtr_flatBytes_iff (block := ops.Block) henc dqPtr
          (Pure.rawVecGrowOneCap minCap oldCap) newPtr
          (Pure.vecDequeGrowNewHead oldCap (Pure.rawVecGrowOneCap minCap oldCap) head xs.length)
          xs maxReq).2)
      (sepExists_intro (fun newPtr =>
        RustHOVecDequeAtPtr ops.Block elemSize (fun p x => ptsTo p .full (encode x)) dqPtr
          (Pure.rawVecGrowOneCap minCap oldCap) newPtr
          (Pure.vecDequeGrowNewHead oldCap (Pure.rawVecGrowOneCap minCap oldCap) head xs.length)
          xs maxReq ∗
        ops.Heap (ops.afterGrow b elemSize oldCap (Pure.rawVecGrowOneCap minCap oldCap))) newPtr)

/-! ### Shared Buffer-Reshaping & Control-Flow Helpers -/

private theorem memmoveUninitSpec_frameX16_vd (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (VerifiedLibraries.MuslRust.memmoveUninitSpec dq srcBs).FrameX16 :=
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX16 dq srcBs

private theorem memmoveUninitSpec_frameX30_vd (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (VerifiedLibraries.MuslRust.memmoveUninitSpec dq srcBs).FrameX30 :=
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX30 dq srcBs

attribute [local simp]
  rawVecGrowOnePoolSpec_frameX16 rawVecGrowOnePoolSpec_frameX30
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX16
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX30
  memmoveUninitSpec_frameX16_vd memmoveUninitSpec_frameX30_vd

private theorem reaches_pure_4th_vd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest))
    (Reaches.pure_left hk)

private theorem reaches_pure_4th_nested_vd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ E) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ E) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E))
    (Reaches.pure_left hk)

private theorem reaches_with_word_ent_vd {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {w : BitVec 32}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hw : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 w))
    (hcont : pc.toNat % 4 = 0 → (ctx ⊢ codeAt pc (leBytes32 w)) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hpc_al : ctx ⊢ ⌜pc.toNat % 4 = 0⌝ := Entails.trans hw (sepConj_elim_left _ _)
  have hcode_w : ctx ⊢ codeAt pc (leBytes32 w) := Entails.trans hw (sepConj_elim_right _ _)
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : (ctx ∗ regsOwn rb ∗ R) ⊢ ctx ∗ (regsOwn rb ∗ R))
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq (extract_pers_eq hpc_al)))
        (by sep_perm :
          (⌜pc.toNat % 4 = 0⌝ ∗ ctx) ∗ (regsOwn rb ∗ R) ⊢
          ⌜pc.toNat % 4 = 0⌝ ∗ (ctx ∗ regsOwn rb ∗ R))))
    (Reaches.pure_left fun hal => hcont hal hcode_w)

private theorem ptr_add_mul_add_vd (ptr : BitVec 64) (elemSize a b : Nat) :
    ptr + BitVec.ofNat 64 (elemSize * a) + BitVec.ofNat 64 (elemSize * b) =
      ptr + BitVec.ofNat 64 (elemSize * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

private theorem fold_raw_vec_entails_vd (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (dqPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (maxReq : Nat)
    (hdq : dqPtr ≠ 0#64 ∧ dqPtr.toNat % 8 = 0 ∧ dqPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 dqPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dqPtr + 8#64) .full ptr ∗
      RustVecBufOwn block elemSize cap ptr bs maxReq) ⊢
    RustRawVecAt block elemSize dqPtr cap ptr bs maxReq := by
  unfold RustRawVecAt
  exact pure_sepConj_intro_left ⟨hdq.1, hdq.2.1, by omega⟩ Entails.rfl

private theorem rustVecBufOwn_of_zero_vd (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (ptr : BitVec 64) (maxReq : Nat)
    (hne : ptr ≠ 0#64) (hlt : ptr.toNat < 2 ^ 63) :
    emp ⊢ RustVecBufOwn block elemSize 0 ptr [] maxReq := by
  rw [RustVecBufOwn.zero_eq]
  exact pure_sepConj_intro_left
    ⟨Nat.le_refl 0, Nat.zero_le _, hne, hlt, fun h => absurd h (Nat.lt_irrefl 0)⟩
    (pure_intro rfl)

private theorem rustVecBufOwn_zero_to_vecDequeBufOwn {block : BitVec 64 → Nat → SepProp}
    {elemSize newCap : Nat} {newPtr : BitVec 64} {maxReq : Nat} (hpos : 0 < newCap) :
    RustVecBufOwn block elemSize newCap newPtr [] maxReq ⊢
      RustVecDequeBufOwn block elemSize newCap 0 0 newPtr [] maxReq := by
  rw [RustVecBufOwn.pos_eq hpos, RustVecDequeBufOwn.pos_contiguous_eq hpos (by omega)]
  refine pure_sepConj_elim_left fun ⟨_, hreq, hne, _, hfacts⟩ => ?_
  obtain ⟨hal, hva, _⟩ := hfacts hpos
  have hva_lt : USER_VA_LIMIT < 2 ^ 63 := by decide
  have hp : Pure.VecDequeRingInv newCap 0 0 ∧ ([] : List (BitVec 8)).length = elemSize * 0 ∧
      elemSize * newCap ≤ maxReq ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + elemSize * newCap < 2 ^ 63 :=
    ⟨⟨Nat.zero_le _, fun h => absurd h (by omega), fun _ => hpos⟩, by simp, hreq, hne, hal,
      by omega⟩
  have hadd0 : newPtr + BitVec.ofNat 64 0 = newPtr := by simp
  refine pure_sepConj_intro_left hp ?_
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, hadd0,
    ptsTo_nil, ptsToUninit_zero]
  exact Entails.of_eq (by sep_perm)

private theorem rustVecBufOwn_of_contig_materialized {block : BitVec 64 → Nat → SepProp}
    {elemSize oldCap head len : Nat} {oldPtr : BitVec 64}
    {padPre eltsBs : List (BitVec 8)} {maxReq : Nat}
    (helem : 0 < elemSize) (hpos : 0 < oldCap) (hcontig : head + len ≤ oldCap)
    (hpad : padPre.length = elemSize * head) (helts : eltsBs.length = elemSize * len)
    (hreq : elemSize * oldCap ≤ maxReq) (hne : oldPtr ≠ 0#64)
    (hal : oldPtr.toNat % 16 = 0) (hbnd : oldPtr.toNat + elemSize * oldCap < 2 ^ 63) :
    (ptsTo oldPtr .full padPre ∗
      ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * head)) .full eltsBs ∗
      ptsToUninit (oldPtr + BitVec.ofNat 64 (elemSize * (head + len)))
        (elemSize * (oldCap - (head + len))) ∗
      block oldPtr (elemSize * oldCap)) ⊢
    RustVecBufOwn block elemSize oldCap oldPtr (padPre ++ eltsBs) maxReq := by
  have hflen : (padPre ++ eltsBs).length = elemSize * (head + len) := by
    rw [List.length_append, hpad, helts, ← Nat.mul_add]
  have hle_bytes : elemSize * (head + len) ≤ elemSize * oldCap :=
    Nat.mul_le_mul_left elemSize hcontig
  have hsum_eq : elemSize * oldCap - (padPre ++ eltsBs).length =
      elemSize * (oldCap - (head + len)) := by
    rw [hflen, ← Nat.mul_sub]
  have h264_app : padPre.length + eltsBs.length ≤ 2 ^ 64 := by
    rw [hpad, helts, ← Nat.mul_add]; omega
  have happ : (ptsTo oldPtr .full padPre ∗
      ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * head)) .full eltsBs) =
      ptsTo oldPtr .full (padPre ++ eltsBs) := by
    rw [← hpad, ← ptsTo_append h264_app]
  rw [RustVecBufOwn.pos_eq hpos, hsum_eq, hflen]
  by_cases hlt : head + len < oldCap
  · have hsp_pos : 0 < elemSize * (oldCap - (head + len)) :=
      Nat.mul_pos helem (Nat.sub_pos_of_lt hlt)
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (oldPtr + BitVec.ofNat 64 (elemSize * (head + len)))
          (elemSize * (oldCap - (head + len))) ∗
        (ptsTo oldPtr .full padPre ∗
          ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * head)) .full eltsBs) ∗
        block oldPtr (elemSize * oldCap)) ?_
    refine (sepConj_mono (assert_pure_left (ptsToUninit_va_bound hsp_pos)) Entails.rfl).trans ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hva_off => ?_
    have hoff : (oldPtr + BitVec.ofNat 64 (elemSize * (head + len))).toNat =
        oldPtr.toNat + elemSize * (head + len) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    have hva : oldPtr.toNat + elemSize * oldCap ≤ USER_VA_LIMIT := by
      rw [hoff] at hva_off
      have htot : elemSize * (head + len) + elemSize * (oldCap - (head + len)) =
          elemSize * oldCap := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hcontig]
      omega
    rw [happ]
    exact pure_sepConj_intro_left
      ⟨hle_bytes, hreq, hne, by omega, fun _ => ⟨hal, hva, by omega⟩⟩ (by sep_perm)
  · have heq : head + len = oldCap := by omega
    have hne_bs : padPre ++ eltsBs ≠ [] :=
      List.ne_nil_of_length_pos (by rw [hflen, heq]; exact Nat.mul_pos helem hpos)
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo oldPtr .full padPre ∗
          ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * head)) .full eltsBs) ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 (elemSize * (head + len)))
          (elemSize * (oldCap - (head + len))) ∗
        block oldPtr (elemSize * oldCap)) ?_
    rw [happ]
    refine (sepConj_mono (assert_pure_left (ptsTo_va_bound hne_bs)) Entails.rfl).trans ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hva_f => ?_
    have hva : oldPtr.toNat + elemSize * oldCap ≤ USER_VA_LIMIT := by
      rw [hflen, heq] at hva_f; exact hva_f
    exact pure_sepConj_intro_left
      ⟨hle_bytes, hreq, hne, by omega, fun _ => ⟨hal, hva, by omega⟩⟩ Entails.rfl

private theorem rustVecBufOwn_contig_to_vecDequeBufOwn_bupd {block : BitVec 64 → Nat → SepProp}
    {elemSize oldCap newCap head len : Nat} {newPtr : BitVec 64}
    {padPre eltsBs : List (BitVec 8)} {maxReq : Nat}
    (hinv : Pure.VecDequeRingInv oldCap head len) (hcontig : head + len ≤ oldCap)
    (hgrow : oldCap < newCap) (hpad : padPre.length = elemSize * head)
    (helts : eltsBs.length = elemSize * len) :
    RustVecBufOwn block elemSize newCap newPtr (padPre ++ eltsBs) maxReq ⊢
      |==> RustVecDequeBufOwn block elemSize newCap head len newPtr eltsBs maxReq := by
  have hpos : 0 < newCap := by omega
  have hcontig' : head + len ≤ newCap := by omega
  have hflen : (padPre ++ eltsBs).length = elemSize * (head + len) := by
    rw [List.length_append, hpad, helts, ← Nat.mul_add]
  have hinv' : Pure.VecDequeRingInv newCap head len := by
    rcases hinv with ⟨hlen, hzero, hhead⟩
    refine ⟨by omega, fun h0 => absurd h0 (by omega), fun _ => ?_⟩
    by_cases ho : oldCap = 0
    · obtain ⟨hh, _⟩ := hzero ho; omega
    · have := hhead (by omega); omega
  rw [RustVecBufOwn.pos_eq hpos, RustVecDequeBufOwn.pos_contiguous_eq hpos hcontig']
  refine pure_sepConj_elim_left fun ⟨_, hreq, hne, _, hfacts⟩ => ?_
  obtain ⟨hal, hva, _⟩ := hfacts hpos
  have hva_lt : USER_VA_LIMIT < 2 ^ 63 := by decide
  have hbnd63 : newPtr.toNat + elemSize * newCap < 2 ^ 63 := by omega
  have h264 : padPre.length + eltsBs.length ≤ 2 ^ 64 := by
    have : elemSize * (head + len) ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize hcontig'
    rw [hpad, helts, ← Nat.mul_add]; omega
  rw [ptsTo_append h264, hpad, hflen, ← Nat.mul_sub]
  have hrecl : ptsTo newPtr .full padPre ⊢ |==> ptsToUninit newPtr (elemSize * head) := by
    rw [← hpad]; exact ptsTo_uninit_of_full newPtr padPre
  have hp : Pure.VecDequeRingInv newCap head len ∧ eltsBs.length = elemSize * len ∧
      elemSize * newCap ≤ maxReq ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + elemSize * newCap < 2 ^ 63 :=
    ⟨hinv', helts, hreq, hne, hal, hbnd63⟩
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo newPtr .full padPre ∗
      (block newPtr (elemSize * newCap) ∗
        ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full eltsBs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * (head + len)))
          (elemSize * (newCap - (head + len))))) ?_
  refine Entails.trans (sepConj_mono_left _ hrecl) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (pure_sepConj_intro_left hp (by sep_perm))

private theorem rustVecBufOwn_of_wrapped_materialized {block : BitVec 64 → Nat → SepProp}
    {elemSize oldCap head len : Nat} {oldPtr : BitVec 64}
    {eltsBs padMid : List (BitVec 8)} {maxReq : Nat}
    (helem : 0 < elemSize) (hinv : Pure.VecDequeRingInv oldCap head len)
    (hwrap : oldCap < head + len) (helts : eltsBs.length = elemSize * len)
    (hpad : padMid.length = elemSize * (oldCap - len))
    (hreq : elemSize * oldCap ≤ maxReq) (hne : oldPtr ≠ 0#64)
    (hal : oldPtr.toNat % 16 = 0) (hbnd : oldPtr.toNat + elemSize * oldCap < 2 ^ 63) :
    let n1 := Pure.vecDequeFrontLen oldCap head
    let n2 := Pure.vecDequeBackLen oldCap head len
    let backBs := eltsBs.drop (elemSize * n1)
    let frontBs := eltsBs.take (elemSize * n1)
    (ptsTo oldPtr .full backBs ∗
      ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * n2)) .full padMid ∗
      ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ∗
      block oldPtr (elemSize * oldCap)) ⊢
    RustVecBufOwn block elemSize oldCap oldPtr (backBs ++ padMid ++ frontBs) maxReq := by
  intro n1 n2 backBs frontBs
  have hpos := (Pure.vecDeque_wrapped_pos_head hinv hwrap).1
  obtain ⟨hflen, hblen⟩ := Pure.bytes_wrapped_slice_lengths hinv hwrap helts
  change frontBs.length = elemSize * n1 at hflen
  change backBs.length = elemSize * n2 at hblen
  have hsum_n2 : n2 + (oldCap - len) = head := by
    have := hinv.1; simp only [n2, Pure.vecDequeBackLen]; omega
  have hsum_tot : head + n1 = oldCap := by
    have := hinv.2.2 hpos; simp only [n1, Pure.vecDequeFrontLen]; omega
  have htot_len : (backBs ++ padMid ++ frontBs).length = elemSize * oldCap := by
    simp only [List.length_append, hblen, hpad, hflen]
    rw [← Nat.mul_add, hsum_n2, ← Nat.mul_add, hsum_tot]
  have h12_len : (backBs ++ padMid).length = elemSize * head := by
    simp only [List.length_append, hblen, hpad]
    rw [← Nat.mul_add, hsum_n2]
  have happ : (ptsTo oldPtr .full backBs ∗
      ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * n2)) .full padMid ∗
      ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs) =
      ptsTo oldPtr .full (backBs ++ padMid ++ frontBs) := by
    have h264_12 : backBs.length + padMid.length ≤ 2 ^ 64 := by
      have : head ≤ oldCap := by omega
      have := Nat.mul_le_mul_left elemSize this
      rw [← List.length_append, h12_len]; omega
    have h264_all : (backBs ++ padMid).length + frontBs.length ≤ 2 ^ 64 := by
      rw [← List.length_append, htot_len]; omega
    rw [ptsTo_append h264_all, ptsTo_append h264_12, hblen, h12_len, sepConj_assoc]
  have hne_all : backBs ++ padMid ++ frontBs ≠ [] :=
    List.ne_nil_of_length_pos (by rw [htot_len]; exact Nat.mul_pos helem hpos)
  rw [RustVecBufOwn.pos_eq hpos, htot_len, Nat.sub_self, ptsToUninit_zero]
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo oldPtr .full backBs ∗
        ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * n2)) .full padMid ∗
        ptsTo (oldPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs) ∗
      block oldPtr (elemSize * oldCap)) ?_
  rw [happ]
  refine (sepConj_mono (assert_pure_left (ptsTo_va_bound hne_all)) Entails.rfl).trans ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hva_f => ?_
  have hva : oldPtr.toNat + elemSize * oldCap ≤ USER_VA_LIMIT := by
    rw [htot_len] at hva_f; exact hva_f
  exact pure_sepConj_intro_left
    ⟨Nat.le_refl _, hreq, hne, by omega, fun _ => ⟨hal, hva, by omega⟩⟩ (by sep_perm)

private theorem rustVecBufOwn_wrapped_split_bupd {block : BitVec 64 → Nat → SepProp}
    {elemSize oldCap newCap head len : Nat} {newPtr : BitVec 64}
    {eltsBs padMid : List (BitVec 8)} {maxReq : Nat}
    (hinv : Pure.VecDequeRingInv oldCap head len) (hwrap : oldCap < head + len)
    (hgrow : oldCap < newCap) (helts : eltsBs.length = elemSize * len)
    (hpad : padMid.length = elemSize * (oldCap - len)) :
    let n1 := Pure.vecDequeFrontLen oldCap head
    let n2 := Pure.vecDequeBackLen oldCap head len
    let backBs := eltsBs.drop (elemSize * n1)
    let frontBs := eltsBs.take (elemSize * n1)
    RustVecBufOwn block elemSize newCap newPtr (backBs ++ padMid ++ frontBs) maxReq ⊢
      |==> (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + elemSize * newCap < 2 ^ 63 ∧
          elemSize * newCap ≤ maxReq⌝ ∗
        block newPtr (elemSize * newCap) ∗
        ptsTo newPtr .full backBs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) (elemSize * (newCap - oldCap))) := by
  intro n1 n2 backBs frontBs
  have hpos_old := (Pure.vecDeque_wrapped_pos_head hinv hwrap).1
  have hpos_new : 0 < newCap := by omega
  obtain ⟨hflen, hblen⟩ := Pure.bytes_wrapped_slice_lengths hinv hwrap helts
  change frontBs.length = elemSize * n1 at hflen
  change backBs.length = elemSize * n2 at hblen
  have hsum_n2 : n2 + (oldCap - len) = head := by
    have := hinv.1; simp only [n2, Pure.vecDequeBackLen]; omega
  have hsum_tot : head + n1 = oldCap := by
    have := hinv.2.2 hpos_old; simp only [n1, Pure.vecDequeFrontLen]; omega
  have h12_len : (backBs ++ padMid).length = elemSize * head := by
    simp only [List.length_append, hblen, hpad]; rw [← Nat.mul_add, hsum_n2]
  have htot_len : (backBs ++ padMid ++ frontBs).length = elemSize * oldCap := by
    simp only [List.length_append, hblen, hpad, hflen]
    rw [← Nat.mul_add, hsum_n2, ← Nat.mul_add, hsum_tot]
  rw [RustVecBufOwn.pos_eq hpos_new]
  refine pure_sepConj_elim_left fun ⟨_, hreq, hne, _, hfacts⟩ => ?_
  obtain ⟨hal, hva, _⟩ := hfacts hpos_new
  have hva_lt : USER_VA_LIMIT < 2 ^ 63 := by decide
  have hbnd63 : newPtr.toNat + elemSize * newCap < 2 ^ 63 := by omega
  have h264_all : (backBs ++ padMid).length + frontBs.length ≤ 2 ^ 64 := by
    have : elemSize * oldCap ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize (by omega)
    rw [← List.length_append, htot_len]; omega
  have h264_12 : backBs.length + padMid.length ≤ 2 ^ 64 := by
    have : elemSize * head ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize (by omega)
    rw [← List.length_append, h12_len]; omega
  rw [ptsTo_append h264_all, ptsTo_append h264_12, hblen, h12_len, htot_len, ← Nat.mul_sub]
  have hrecl : ptsTo (newPtr + BitVec.ofNat 64 (elemSize * n2)) .full padMid ⊢
      |==> ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) := by
    rw [← hpad]; exact ptsTo_uninit_of_full _ padMid
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (newPtr + BitVec.ofNat 64 (elemSize * n2)) .full padMid ∗
      (block newPtr (elemSize * newCap) ∗
        ptsTo newPtr .full backBs ∗
        ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * oldCap))
          (elemSize * (newCap - oldCap)))) ?_
  refine Entails.trans (sepConj_mono_left _ hrecl) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (pure_sepConj_intro_left ⟨hne, hal, hbnd63, hreq⟩ (by sep_perm))

private theorem rustVecDequeBufOwn_of_shortTail_bupd {block : BitVec 64 → Nat → SepProp}
    {elemSize oldCap newCap head len : Nat} {newPtr : BitVec 64}
    {eltsBs : List (BitVec 8)} {maxReq : Nat}
    (hinv : Pure.VecDequeRingInv oldCap head len) (hwrap : oldCap < head + len)
    (hfit : Pure.vecDequeBackLen oldCap head len ≤ newCap - oldCap)
    (helts : eltsBs.length = elemSize * len)
    (hne : newPtr ≠ 0#64) (hal : newPtr.toNat % 16 = 0)
    (hbnd63 : newPtr.toNat + elemSize * newCap < 2 ^ 63) (hreq : elemSize * newCap ≤ maxReq) :
    let n1 := Pure.vecDequeFrontLen oldCap head
    let n2 := Pure.vecDequeBackLen oldCap head len
    let backBs := eltsBs.drop (elemSize * n1)
    let frontBs := eltsBs.take (elemSize * n1)
    (block newPtr (elemSize * newCap) ∗
      ptsTo (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) .full backBs ∗
      ptsTo newPtr .full backBs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) ∗
      ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * (head + len)))
        (elemSize * (newCap - (head + len)))) ⊢
    |==> RustVecDequeBufOwn block elemSize newCap head len newPtr eltsBs maxReq := by
  intro n1 n2 backBs frontBs
  have hpos_old := (Pure.vecDeque_wrapped_pos_head hinv hwrap).1
  have hcontig' := Pure.vecDequeGrow_shortTail_contiguous hinv hwrap hfit
  have hpos_new : 0 < newCap := by omega
  obtain ⟨hflen, hblen⟩ := Pure.bytes_wrapped_slice_lengths hinv hwrap helts
  have hsum_n2 : n2 + (oldCap - len) = head := by
    have := hinv.1; simp only [n2, Pure.vecDequeBackLen]; omega
  have hsum_tot : head + n1 = oldCap := by
    have := hinv.2.2 hpos_old; simp only [n1, Pure.vecDequeFrontLen]; omega
  have hinv' : Pure.VecDequeRingInv newCap head len := by
    have := hinv.2.2 hpos_old
    exact ⟨by omega, fun h0 => absurd h0 (by omega), fun _ => by omega⟩
  have hrecl : ptsTo newPtr .full backBs ⊢ |==> ptsToUninit newPtr (elemSize * n2) := by
    rw [← hblen]; exact ptsTo_uninit_of_full newPtr backBs
  have hmerge_uninit :
      (ptsToUninit newPtr (elemSize * n2) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len))) =
      ptsToUninit newPtr (elemSize * head) := by
    have hsum : elemSize * n2 + elemSize * (oldCap - len) = elemSize * head := by
      rw [← Nat.mul_add, hsum_n2]
    have h264 : elemSize * n2 + elemSize * (oldCap - len) ≤ 2 ^ 64 := by
      have : elemSize * head ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize (by omega)
      omega
    rw [← hsum, ptsToUninit_add h264]
  have hmerge_elts :
      (ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ∗
        ptsTo (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) .full backBs) =
      ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full eltsBs := by
    have h264 : frontBs.length + backBs.length ≤ 2 ^ 64 := by
      rw [← List.length_append, Pure.bytes_take_append_drop_front, helts]
      have : elemSize * len ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize (by omega)
      omega
    have haddr : newPtr + BitVec.ofNat 64 (elemSize * head) + BitVec.ofNat 64 frontBs.length =
        newPtr + BitVec.ofNat 64 (elemSize * oldCap) := by
      rw [hflen, ptr_add_mul_add_vd, hsum_tot]
    rw [← haddr, ← ptsTo_append h264, Pure.bytes_take_append_drop_front]
  rw [RustVecDequeBufOwn.pos_contiguous_eq hpos_new hcontig']
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo newPtr .full backBs ∗
      (block newPtr (elemSize * newCap) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) ∗
        (ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ∗
          ptsTo (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) .full backBs) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * (head + len)))
          (elemSize * (newCap - (head + len))))) ?_
  rw [hmerge_elts]
  refine Entails.trans (sepConj_mono_left _ hrecl) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit newPtr (elemSize * n2) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len))) ∗
      block newPtr (elemSize * newCap) ∗
      ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full eltsBs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * (head + len)))
        (elemSize * (newCap - (head + len)))) ?_
  rw [hmerge_uninit]
  exact pure_sepConj_intro_left ⟨hinv', helts, hreq, hne, hal, hbnd63⟩ (by sep_perm)

private theorem rustVecDequeBufOwn_of_shortHead_bupd {block : BitVec 64 → Nat → SepProp}
    {elemSize oldCap newCap head len : Nat} {newPtr : BitVec 64}
    {eltsBs : List (BitVec 8)} {maxReq : Nat}
    (hinv : Pure.VecDequeRingInv oldCap head len) (hwrap : oldCap < head + len)
    (hdbl : 2 * oldCap ≤ newCap) (helts : eltsBs.length = elemSize * len)
    (hne : newPtr ≠ 0#64) (hal : newPtr.toNat % 16 = 0)
    (hbnd63 : newPtr.toNat + elemSize * newCap < 2 ^ 63) (hreq : elemSize * newCap ≤ maxReq) :
    let n1 := Pure.vecDequeFrontLen oldCap head
    let n2 := Pure.vecDequeBackLen oldCap head len
    let newHead := newCap - n1
    let backBs := eltsBs.drop (elemSize * n1)
    let frontBs := eltsBs.take (elemSize * n1)
    (block newPtr (elemSize * newCap) ∗
      ptsTo newPtr .full backBs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) ∗
      ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) (elemSize * (newHead - oldCap)) ∗
      ptsTo (newPtr + BitVec.ofNat 64 (elemSize * newHead)) .full frontBs) ⊢
    |==> RustVecDequeBufOwn block elemSize newCap newHead len newPtr eltsBs maxReq := by
  intro n1 n2 newHead backBs frontBs
  have hpos_old := (Pure.vecDeque_wrapped_pos_head hinv hwrap).1
  have hgrow : oldCap < newCap := by omega
  have hpos_new : 0 < newCap := by omega
  obtain ⟨_, hold_le_nh, hnh_add⟩ := Pure.vecDeque_grow_doubling_bounds hinv hwrap hdbl
  obtain ⟨hwrap', hfn_eq, hbn_eq⟩ := Pure.vecDequeGrow_shortHead_wrapped hinv hwrap hgrow
  obtain ⟨hflen, _⟩ := Pure.bytes_wrapped_slice_lengths hinv hwrap helts
  have hsum_n2 : n2 + (oldCap - len) = head := by
    have := hinv.1; simp only [n2, Pure.vecDequeBackLen]; omega
  have hsum_tot : head + n1 = oldCap := by
    have := hinv.2.2 hpos_old; simp only [n1, Pure.vecDequeFrontLen]; omega
  have hsum_mid : (oldCap - len) + n1 = oldCap - n2 := by omega
  have hsum_all : (oldCap - n2) + (newHead - oldCap) = newCap - len := by
    have := hinv.1; simp only [newHead, n1, n2, Pure.vecDequeFrontLen, Pure.vecDequeBackLen]; omega
  have hinv' : Pure.VecDequeRingInv newCap newHead len := by
    have := hinv.1; have := hinv.2.2 hpos_old
    exact ⟨by omega, fun h0 => absurd h0 (by omega), fun _ => by simp only [newHead, n1, Pure.vecDequeFrontLen]; omega⟩
  have hrecl : ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ⊢
      |==> ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * head)) (elemSize * n1) := by
    rw [← hflen]; exact ptsTo_uninit_of_full _ frontBs
  have hmerge1 :
      (ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * head)) (elemSize * n1)) =
      ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - n2)) := by
    have haddr : newPtr + BitVec.ofNat 64 (elemSize * n2) +
        BitVec.ofNat 64 (elemSize * (oldCap - len)) =
        newPtr + BitVec.ofNat 64 (elemSize * head) := by
      rw [ptr_add_mul_add_vd, hsum_n2]
    have h264 : elemSize * (oldCap - len) + elemSize * n1 ≤ 2 ^ 64 := by
      have : elemSize * (oldCap - n2) ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize (by omega)
      rw [← Nat.mul_add, hsum_mid]; omega
    rw [← haddr, ← ptsToUninit_add h264, ← Nat.mul_add, hsum_mid]
  have hmerge2 :
      (ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - n2)) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * oldCap))
          (elemSize * (newHead - oldCap))) =
      ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (newCap - len)) := by
    have haddr : newPtr + BitVec.ofNat 64 (elemSize * n2) +
        BitVec.ofNat 64 (elemSize * (oldCap - n2)) =
        newPtr + BitVec.ofNat 64 (elemSize * oldCap) := by
      rw [ptr_add_mul_add_vd, Nat.add_sub_cancel' (by omega)]
    have h264 : elemSize * (oldCap - n2) + elemSize * (newHead - oldCap) ≤ 2 ^ 64 := by
      have : elemSize * (newCap - len) ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize (by omega)
      rw [← Nat.mul_add, hsum_all]; omega
    rw [← haddr, ← ptsToUninit_add h264, ← Nat.mul_add, hsum_all]
  rw [RustVecDequeBufOwn.pos_wrapped_eq hpos_new hwrap', hfn_eq, hbn_eq]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ∗
      (block newPtr (elemSize * newCap) ∗
        ptsTo newPtr .full backBs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) (elemSize * (newHead - oldCap)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 (elemSize * newHead)) .full frontBs)) ?_
  refine Entails.trans (sepConj_mono_left _ hrecl) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * head)) (elemSize * n1)) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) (elemSize * (newHead - oldCap))) ∗
      block newPtr (elemSize * newCap) ∗
      ptsTo newPtr .full backBs ∗
      ptsTo (newPtr + BitVec.ofNat 64 (elemSize * newHead)) .full frontBs) ?_
  rw [hmerge1, hmerge2]
  exact pure_sepConj_intro_left ⟨hinv', helts, hreq, hne, hal, hbnd63⟩ (by sep_perm)

private def vdGrowOneSym : String := "__ruststd_vecdeque_grow_one"
private def vdMemcpySym : String := "__ruststd_vecdeque_memcpy"
private def vdMemmoveSym : String := "__ruststd_vecdeque_memmove"

private def vdTplPlacement (pl : LinkPlacement) (canonId actualId : AtomId)
    (growOneTarget memcpyTarget memmoveTarget : TargetRef) : LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr actualId else pl.atomAddr id
  symAddr nm :=
    if nm == vdGrowOneSym then pl.resolveTarget growOneTarget 0
    else if nm == vdMemcpySym then pl.resolveTarget memcpyTarget 0
    else if nm == vdMemmoveSym then pl.resolveTarget memmoveTarget 0
    else pl.symAddr nm
  undefWeak _ := false
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem vd_branch26_loaded_eq (pl : LinkPlacement) (growAtom canonAtom : CodeAtom)
    (growOneTarget memcpyTarget memmoveTarget : TargetRef)
    (off1 off2 off3 : Nat) (h12 : off1 ≠ off2) (h13 : off1 ≠ off3) (h23 : off2 ≠ off3)
    (halign : growAtom.align = canonAtom.align) (hbytes : growAtom.bytes = canonAtom.bytes)
    (hrel_g : growAtom.relocs =
      [ { offset := off1, kind := .call26, target := growOneTarget, addend := 0 },
        { offset := off2, kind := .jump26, target := memcpyTarget, addend := 0 },
        { offset := off3, kind := .call26, target := memmoveTarget, addend := 0 } ])
    (hrel_c : canonAtom.relocs =
      [ { offset := off1, kind := .call26, target := .sym vdGrowOneSym false, addend := 0 },
        { offset := off2, kind := .jump26, target := .sym vdMemcpySym false, addend := 0 },
        { offset := off3, kind := .call26, target := .sym vdMemmoveSym false, addend := 0 } ])
    (hndef1 : pl.isUndefWeakTarget growOneTarget = false)
    (hndef2 : pl.isUndefWeakTarget memcpyTarget = false)
    (hndef3 : pl.isUndefWeakTarget memmoveTarget = false)
    (hven : ∀ off, pl.veneerAt growAtom.id off = none) :
    CodeAtomLoaded growAtom pl =
      CodeAtomLoaded canonAtom
        (vdTplPlacement pl canonAtom.id growAtom.id growOneTarget memcpyTarget memmoveTarget) := by
  have hb12 : (off2 == off1) = false := beq_false_of_ne h12.symm
  have hb13 : (off3 == off1) = false := beq_false_of_ne h13.symm
  have hb23 : (off3 == off2) = false := beq_false_of_ne h23.symm
  have hmc_ne : (vdMemcpySym == vdGrowOneSym) = false := by decide
  have hmm_ne1 : (vdMemmoveSym == vdGrowOneSym) = false := by decide
  have hmm_ne2 : (vdMemmoveSym == vdMemcpySym) = false := by decide
  let f : RelocSite → RelocSite := fun r =>
    if r.offset == off1 then { r with target := .sym vdGrowOneSym false }
    else if r.offset == off2 then { r with target := .sym vdMemcpySym false }
    else { r with target := .sym vdMemmoveSym false }
  refine codeAtomLoaded_branch26_map_eq growAtom canonAtom pl
    (vdTplPlacement pl canonAtom.id growAtom.id growOneTarget memcpyTarget memmoveTarget) f
    halign hbytes ?_ ?_ ?_ ?_ hven (fun _ => rfl)
  · simp [vdTplPlacement]
  · rw [hrel_g, hrel_c]
    simp only [List.map_cons, List.map_nil, f, beq_self_eq_true, hb12, hb13, hb23,
      ↓reduceIte, Bool.false_eq_true]
  · intro r hr; rw [hrel_g] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro r hr; rw [hrel_g] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [f, beq_self_eq_true, ↓reduceIte]
      · simp only [f, beq_self_eq_true, ↓reduceIte]
      · simp only [f, beq_self_eq_true, ↓reduceIte, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase, vdTplPlacement]
        simp
      · rw [hndef1]; simp only [f, beq_self_eq_true, ↓reduceIte, LinkPlacement.isUndefWeakTarget]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [f, hb12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      · simp only [f, hb12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      · simp only [f, hb12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          LinkPlacement.resolveTarget, LinkPlacement.targetBase, vdTplPlacement, hmc_ne]
        simp
      · rw [hndef2]
        simp only [f, hb12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          LinkPlacement.isUndefWeakTarget]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [f, hb13, hb23, Bool.false_eq_true, ↓reduceIte]
      · simp only [f, hb13, hb23, Bool.false_eq_true, ↓reduceIte]
      · simp only [f, hb13, hb23, Bool.false_eq_true, ↓reduceIte,
          LinkPlacement.resolveTarget, LinkPlacement.targetBase, vdTplPlacement, hmm_ne1, hmm_ne2,
          beq_self_eq_true]
        simp
      · rw [hndef3]
        simp only [f, hb13, hb23, Bool.false_eq_true, ↓reduceIte, LinkPlacement.isUndefWeakTarget]

private theorem pack_vd_ret_post {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (ctx : SepProp) (elemSize oldCap newCap head len : Nat)
    (dqPtr newPtr : BitVec 64) (eltsBs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (hdq : dqPtr ≠ 0#64 ∧ dqPtr.toNat % 8 = 0 ∧ dqPtr.toNat + 32 ≤ 2 ^ 64) :
    (ctx ∗ ptsToU64 dqPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (dqPtr + 8#64) .full newPtr ∗
      ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
      ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
      RustVecDequeBufOwn ops.Block elemSize newCap head len newPtr eltsBs maxReq ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap)) ⊢
    |==> ∃ₛ p : BitVec 64,
      (⌜dqPtr ≠ 0#64 ∧ dqPtr.toNat % 8 = 0 ∧ dqPtr.toNat ≤ 18446744073709551584⌝ ∗
        ptsToU64 dqPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (dqPtr + 8#64) .full p ∗
        ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
        RustVecDequeBufOwn ops.Block elemSize newCap head len p eltsBs maxReq) ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap) := by
  have hdq' : dqPtr ≠ 0#64 ∧ dqPtr.toNat % 8 = 0 ∧ dqPtr.toNat ≤ 18446744073709551584 :=
    ⟨hdq.1, hdq.2.1, by omega⟩
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans (pure_sepConj_intro_left hdq' Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      (⌜dqPtr ≠ 0#64 ∧ dqPtr.toNat % 8 = 0 ∧ dqPtr.toNat ≤ 18446744073709551584⌝ ∗
        ptsToU64 dqPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (dqPtr + 8#64) .full newPtr ∗
        ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
        RustVecDequeBufOwn ops.Block elemSize newCap head len newPtr eltsBs maxReq) ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap)) ?_
  exact Entails.trans
    (sepExists_intro (fun p =>
      (⌜dqPtr ≠ 0#64 ∧ dqPtr.toNat % 8 = 0 ∧ dqPtr.toNat ≤ 18446744073709551584⌝ ∗
        ptsToU64 dqPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (dqPtr + 8#64) .full p ∗
        ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
        RustVecDequeBufOwn ops.Block elemSize newCap head len p eltsBs maxReq) ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap)) newPtr)
    (bupd_intro _)

private theorem vd_tail_memcpy_reaches {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl)
    {atom : CodeAtom} {startOff endOff off : Nat}
    {elemSize oldCap newCap head len capStack maxReq : Nat}
    {dqPtr newPtr : BitVec 64} {eltsBs : List (BitVec 8)} {b : B}
    {rb rbCall : MachineRegs}
    (hctx : ctx ⊢ CodeAtomRangeLoaded atom pl startOff endOff)
    (hstart : startOff ≤ off) (hlt_end : off < endOff)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .jump26, target := .sym vdMemcpySym false, addend := 0 })
    (hw0 : (atom.wordAtRange startOff endOff off) &&& 0xfc000000#32 = 0x14000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hven_mc : pl.veneerAt atom.id off = none)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcs_call : CalleeSavedPreserved rb rbCall)
    (hx30 : rbCall.x30 = rb.x30)
    (hx0 : rbCall.x0 = newPtr + BitVec.ofNat 64 (elemSize * oldCap))
    (hx1 : rbCall.x1 = newPtr)
    (hx2 : rbCall.x2 = BitVec.ofNat 64 (elemSize * Pure.vecDequeBackLen oldCap head len))
    (hinv : Pure.VecDequeRingInv oldCap head len) (hwrap : oldCap < head + len)
    (hfit : Pure.vecDequeBackLen oldCap head len ≤ newCap - oldCap)
    (helts : eltsBs.length = elemSize * len)
    (hdq : dqPtr ≠ 0#64 ∧ dqPtr.toNat % 8 = 0 ∧ dqPtr.toNat + 32 ≤ 2 ^ 64)
    (hnew_nz : newPtr ≠ 0#64) (hnew_al : newPtr.toNat % 16 = 0)
    (hnew_bnd63 : newPtr.toNat + elemSize * newCap < 2 ^ 63) (hnew_req : elemSize * newCap ≤ maxReq)
    (hnh : Pure.vecDequeGrowNewHead oldCap newCap head len = head)
    (hmemcpy : AbiCallOk onExit (pl.symAddr vdMemcpySym) ctx
      (VerifiedLibraries.MuslRust.memcpyUninitSpec .full
        (eltsBs.drop (elemSize * Pure.vecDequeFrontLen oldCap head)))) :
    let n1 := Pure.vecDequeFrontLen oldCap head
    let n2 := Pure.vecDequeBackLen oldCap head len
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rbCall ∗ StackBelow rb.sp capStack ∗
        ptsToU64 dqPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (dqPtr + 8#64) .full newPtr ∗
        ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
        ops.Block newPtr (elemSize * newCap) ∗
        ptsTo newPtr .full (eltsBs.drop (elemSize * n1)) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full (eltsBs.take (elemSize * n1)) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) (elemSize * (newCap - oldCap)) ∗
        ops.Heap (ops.afterGrow b elemSize oldCap newCap))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp capStack ∗
        ∃ₛ p : BitVec 64,
          RustVecDequeAtPtr ops.Block elemSize dqPtr newCap p
            (Pure.vecDequeGrowNewHead oldCap newCap head len) len eltsBs maxReq ∗
          ops.Heap (ops.afterGrow b elemSize oldCap newCap)) := by
  intro n1 n2
  let frontBs := eltsBs.take (elemSize * n1)
  let backBs := eltsBs.drop (elemSize * n1)
  have hwrap_pos := Pure.vecDeque_wrapped_pos_head hinv hwrap
  have hwrap_sum := Pure.vecDeque_wrapped_sum hinv hwrap
  have hcontig_st := Pure.vecDequeGrow_shortTail_contiguous hinv hwrap hfit
  obtain ⟨_, hblen⟩ := Pure.bytes_wrapped_slice_lengths hinv hwrap helts
  change backBs.length = elemSize * n2 at hblen
  have hsp_call : rbCall.sp.toNat % 16 = 0 := by rw [hcs_call.sp_eq]; exact hsp
  have hlen_x2 : rbCall.x2.toNat = elemSize * n2 := by
    have hle1 : n2 ≤ newCap := by simp only [n2, Pure.vecDequeBackLen]; omega
    have hle2 : elemSize * Pure.vecDequeBackLen oldCap head len ≤ elemSize * newCap :=
      Nat.mul_le_mul_left elemSize hle1
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsplit_uninit :
      ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) (elemSize * (newCap - oldCap)) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) (elemSize * n2) ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * (head + len)))
        (elemSize * (newCap - (head + len)))) := by
    have hsum_st : n2 + (newCap - (head + len)) = newCap - oldCap := by
      simp only [n2, Pure.vecDequeBackLen]; omega
    have h264_st : elemSize * n2 + elemSize * (newCap - (head + len)) ≤ 2 ^ 64 := by
      rw [← Nat.mul_add, hsum_st]
      have : elemSize * (newCap - oldCap) ≤ elemSize * newCap :=
        Nat.mul_le_mul_left elemSize (by omega)
      omega
    have haddr_hl :
        newPtr + BitVec.ofNat 64 (elemSize * oldCap) + BitVec.ofNat 64 (elemSize * n2) =
        newPtr + BitVec.ofNat 64 (elemSize * (head + len)) := by
      rw [ptr_add_mul_add_vd]
      have : oldCap + n2 = head + len := by simp only [n2, Pure.vecDequeBackLen]; omega
      rw [this]
    rw [← hsum_st, Nat.mul_add, ptsToUninit_add h264_st, haddr_hl]
  let R_tail : SepProp :=
    ptsToU64 dqPtr .full (BitVec.ofNat 64 newCap) ∗
    ptsToU64 (dqPtr + 8#64) .full newPtr ∗
    ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
    ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
    ops.Block newPtr (elemSize * newCap) ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * n2)) (elemSize * (oldCap - len)) ∗
    ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full frontBs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * (head + len)))
      (elemSize * (newCap - (head + len))) ∗
    ops.Heap (ops.afterGrow b elemSize oldCap newCap)
  have hok_framed :
      AbiCallOk onExit (pl.callTarget atom.id off (.sym vdMemcpySym false)) ctx
        ((VerifiedLibraries.MuslRust.memcpyUninitSpec .full backBs).frame R_tail) := by
    have hct : pl.callTarget atom.id off (.sym vdMemcpySym false) = pl.symAddr vdMemcpySym := by
      simp [LinkPlacement.callTarget, hven_mc]
    rw [hct]
    exact AbiCallOk.frame R_tail hmemcpy
  have htail := step_range_tail_jump26
    (atom := atom) (pl := pl) (startOff := startOff) (endOff := endOff) (off := off)
    (r := { offset := off, kind := .jump26, target := .sym vdMemcpySym false, addend := 0 })
    (rb := rbCall) (cap := capStack)
    (spec := (VerifiedLibraries.MuslRust.memcpyUninitSpec .full backBs).frame R_tail)
    hctx hstart hlt_end hrel rfl rfl rfl hw0 halign_atom hsp_call (Nat.zero_le _) hok_framed
  refine Reaches.bupd_post (Reaches.conseq ?_ ?_ htail)
  · dsimp only [AbiSpec.frame, VerifiedLibraries.MuslRust.memcpyUninitSpec, R_tail]
    have hpre_mc :
        backBs.length = rbCall.x2.toNat ∧
        rbCall.x0.toNat + rbCall.x2.toNat ≤ 2 ^ 64 ∧
        rbCall.x1.toNat + rbCall.x2.toNat ≤ 2 ^ 64 := by
      have hold_le : elemSize * oldCap ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize (by omega)
      have hsum_oc : elemSize * oldCap + elemSize * n2 ≤ elemSize * newCap := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left elemSize (by omega)
      rw [hlen_x2, hblen, hx0, hx1]
      refine ⟨rfl, ?_, by omega⟩
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsplit_uninit, hcs_call.sp_eq, hx0, hx1, hlen_x2]
    have hpre_mc' :
        backBs.length = elemSize * n2 ∧
        (newPtr + BitVec.ofNat 64 (elemSize * oldCap)).toNat + elemSize * n2 ≤ 2 ^ 64 ∧
        newPtr.toNat + elemSize * n2 ≤ 2 ^ 64 := by
      simpa only [hx0, hx1, hlen_x2] using hpre_mc
    exact Entails.trans (pure_sepConj_intro_left hpre_mc' Entails.rfl)
      (by dsimp only [frontBs, backBs, n1, n2]; sep_perm)
  · intro pc'
    dsimp only [AbiSpec.frame, VerifiedLibraries.MuslRust.memcpyUninitSpec, R_tail]
    rw [hx30, hcs_call.sp_eq, hx0, hx1]
    refine Entails.trans (sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) (bupd_frame_l _ _)
    refine pure_sepConj_elim_left fun hcs_mc => ?_
    have hcs0 : CalleeSavedPreserved rb rb' := CalleeSavedPreserved.trans hcs_call hcs_mc
    have hbuf := rustVecDequeBufOwn_of_shortTail_bupd (block := ops.Block)
      hinv hwrap hfit helts hnew_nz hnew_al hnew_bnd63 hnew_req
    refine Entails.trans (by dsimp only [frontBs, backBs, n1, n2]; sep_perm : _ ⊢
        (ops.Block newPtr (elemSize * newCap) ∗
          ptsTo (newPtr + BitVec.ofNat 64 (elemSize * oldCap)) .full
            (eltsBs.drop (elemSize * Pure.vecDequeFrontLen oldCap head)) ∗
          ptsTo newPtr .full (eltsBs.drop (elemSize * Pure.vecDequeFrontLen oldCap head)) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * Pure.vecDequeBackLen oldCap head len))
            (elemSize * (oldCap - len)) ∗
          ptsTo (newPtr + BitVec.ofNat 64 (elemSize * head)) .full
            (eltsBs.take (elemSize * Pure.vecDequeFrontLen oldCap head)) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (elemSize * (head + len)))
            (elemSize * (newCap - (head + len)))) ∗
        (regsOwn rb' ∗ StackBelow rb.sp capStack ∗
          ptsToU64 dqPtr .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (dqPtr + 8#64) .full newPtr ∗
          ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
          ops.Heap (ops.afterGrow b elemSize oldCap newCap))) ?_
    refine Entails.trans (sepConj_mono_left _ hbuf) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    rw [hnh]
    have hpack_dq :
        (ptsToU64 dqPtr .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (dqPtr + 8#64) .full newPtr ∗
          ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
          RustVecDequeBufOwn ops.Block elemSize newCap head len newPtr eltsBs maxReq) ⊢
        RustVecDequeAtPtr ops.Block elemSize dqPtr newCap newPtr head len eltsBs maxReq := by
      unfold RustVecDequeAtPtr
      exact pure_sepConj_intro_left hdq Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 dqPtr .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (dqPtr + 8#64) .full newPtr ∗
          ptsToU64 (dqPtr + 16#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (dqPtr + 24#64) .full (BitVec.ofNat 64 len) ∗
          RustVecDequeBufOwn ops.Block elemSize newCap head len newPtr eltsBs maxReq) ∗
        (regsOwn rb' ∗ StackBelow rb.sp capStack ∗
          ops.Heap (ops.afterGrow b elemSize oldCap newCap))) ?_
    refine Entails.trans (sepConj_mono_left _ hpack_dq) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        regsOwn rb' ∗ StackBelow rb.sp capStack ∗
        (RustVecDequeAtPtr ops.Block elemSize dqPtr newCap newPtr head len eltsBs maxReq ∗
          ops.Heap (ops.afterGrow b elemSize oldCap newCap))) ?_
    refine Entails.trans (pure_sepConj_intro_left hcs0
      (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro (fun p =>
          RustVecDequeAtPtr ops.Block elemSize dqPtr newCap p head len eltsBs maxReq ∗
          ops.Heap (ops.afterGrow b elemSize oldCap newCap)) newPtr)))) ?_
    exact sepExists_intro (fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb.sp capStack ∗
      ∃ₛ p : BitVec 64,
        RustVecDequeAtPtr ops.Block elemSize dqPtr newCap p head len eltsBs maxReq ∗
        ops.Heap (ops.afterGrow b elemSize oldCap newCap)) rb'

/-! ## 4. Template A: Power-of-Two `VecDeque<T>::grow` (`136` B, 34 insns) -/

/-- Element-size parameters for power-of-two `VecDeque<T>::grow` (`elemSize = 2 ^ shift`). -/
structure VecDequeGrowPow2Params where
  shift : Nat
  deriving DecidableEq, Repr

/-- Element size in bytes (`2 ^ p.shift`). -/
@[expose] def VecDequeGrowPow2Params.elemSize (p : VecDequeGrowPow2Params) : Nat :=
  2 ^ p.shift

/-- Validity bounds for `VecDequeGrowPow2Params` (`1 ≤ shift < 63`, so `2 ≤ elemSize < 2 ^ 63`). -/
@[expose] def VecDequeGrowPow2Params.Valid (p : VecDequeGrowPow2Params) : Prop :=
  1 ≤ p.shift ∧ p.shift < 63

/-- Canonical 34-word (`136` B) power-of-two `VecDeque<T>::grow` instruction template. -/
@[expose] def vecDequeGrowPow2TemplateWords (p : VecDequeGrowPow2Params) : List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xf9400014#32,
    0xaa0003f3#32, 0x94000000#32, 0xa9412a68#32, 0xcb0a0289#32,
    0xeb09011f#32, 0x540002c9#32, 0xcb080289#32, 0xf940026b#32,
    0xcb09014a#32, 0xeb0a013f#32, 0x54000149#32, 0xcb14016c#32,
    0xeb0a019f#32, 0x540000e3#32, 0xf9400661#32,
    addXShiftedLslWord 0#5 1#5 20#5 p.shift,
    lslXImmWord 2#5 10#5 p.shift,
    0xa9414ff4#32, 0xa8c27bfd#32, 0x14000000#32, 0xf940066a#32,
    0xcb090174#32,
    lslXImmWord 2#5 9#5 p.shift,
    addXShiftedLslWord 1#5 10#5 8#5 p.shift,
    addXShiftedLslWord 0#5 10#5 20#5 p.shift,
    0x94000000#32, 0xf9000a74#32, 0xa9414ff4#32, 0xa8c27bfd#32,
    0xd65f03c0#32 ]

/-- Byte representation of `vecDequeGrowPow2TemplateWords p`. -/
@[expose] def vecDequeGrowPow2TemplateBytes (p : VecDequeGrowPow2Params) : List (BitVec 8) :=
  wordsToBytes (vecDequeGrowPow2TemplateWords p)

/-- Relocation table for power-of-two `VecDeque<T>::grow` (`+0x14 grow_one`, `+0x5c memcpy`,
    `+0x74 memmove`). -/
@[expose] def vecDequeGrowPow2RelocsOf
    (growOneTarget memcpyTarget memmoveTarget : TargetRef) : List RelocSite :=
  [ { offset := 0x14, kind := .call26, target := growOneTarget, addend := 0 },
    { offset := 0x5c, kind := .jump26, target := memcpyTarget, addend := 0 },
    { offset := 0x74, kind := .call26, target := memmoveTarget, addend := 0 } ]

/-- Shape-matching predicate for a carved 136-byte power-of-two `VecDeque<T>::grow` atom. -/
structure VecDequeGrowPow2AtomOk (p : VecDequeGrowPow2Params)
    (growOneTarget memcpyTarget memmoveTarget : TargetRef) (growAtom : CodeAtom) : Prop where
  align_ok : growAtom.align = 4 := by rfl
  bytes_ok : growAtom.bytes = vecDequeGrowPow2TemplateBytes p := by decide
  relocs_ok : growAtom.relocs =
    vecDequeGrowPow2RelocsOf growOneTarget memcpyTarget memmoveTarget := by rfl

private def vdPow2TplAtomId : AtomId := ⟨"__ruststd_vecdeque_grow_tpl", 0⟩

private def vdPow2CanonRelocs : List RelocSite :=
  vecDequeGrowPow2RelocsOf (.sym vdGrowOneSym false) (.sym vdMemcpySym false)
    (.sym vdMemmoveSym false)

private def vdPow2TplAtom (p : VecDequeGrowPow2Params) : CodeAtom where
  id := vdPow2TplAtomId
  debugName := ".text.unlikely.vec_deque_grow_pow2_template"
  align := 4
  bytes := vecDequeGrowPow2TemplateBytes p
  relocs := vdPow2CanonRelocs

private def vdPow2PreAtom : CodeAtom where
  id := vdPow2TplAtomId
  debugName := ".text.unlikely.vec_deque_grow_pow2_pre"
  align := 4
  bytes := wordsToBytes
    [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xf9400014#32,
      0xaa0003f3#32, 0x94000000#32, 0xa9412a68#32, 0xcb0a0289#32,
      0xeb09011f#32, 0x540002c9#32, 0xcb080289#32, 0xf940026b#32,
      0xcb09014a#32, 0xeb0a013f#32, 0x54000149#32, 0xcb14016c#32,
      0xeb0a019f#32, 0x540000e3#32, 0xf9400661#32 ]
  relocs := [ { offset := 0x14, kind := .call26, target := .sym vdGrowOneSym false, addend := 0 } ]

private def vdPow2MidAtom : CodeAtom where
  id := vdPow2TplAtomId
  debugName := ".text.unlikely.vec_deque_grow_pow2_mid"
  align := 4
  bytes := wordsToBytes
    [ 0xa9414ff4#32, 0xa8c27bfd#32, 0x14000000#32, 0xf940066a#32, 0xcb090174#32 ]
  relocs := [ { offset := 0x5c, kind := .jump26, target := .sym vdMemcpySym false, addend := 0 } ]

private def vdPow2TailAtom : CodeAtom where
  id := vdPow2TplAtomId
  debugName := ".text.unlikely.vec_deque_grow_pow2_tail"
  align := 4
  bytes := wordsToBytes
    [ 0x94000000#32, 0xf9000a74#32, 0xa9414ff4#32, 0xa8c27bfd#32, 0xd65f03c0#32 ]
  relocs := [ { offset := 0x74, kind := .call26, target := .sym vdMemmoveSym false, addend := 0 } ]

private theorem vdPow2Tpl_slice_pre (p : VecDequeGrowPow2Params) (pl : LinkPlacement) :
    CodeAtomLoaded (vdPow2TplAtom p) pl ⊢ CodeAtomRangeLoaded vdPow2PreAtom pl 0x0 0x4c :=
  CodeAtomLoaded.sliceRange_noReloc (parent := vdPow2TplAtom p) (sub := vdPow2PreAtom)
    (startOff := 0x0) (endOff := 0x4c) rfl rfl (by decide) rfl (by
      simp only [vdPow2TplAtom, vdPow2PreAtom, vecDequeGrowPow2TemplateBytes,
        vecDequeGrowPow2TemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_zero, List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil]
      decide)

private theorem vdPow2Tpl_slice_mid (p : VecDequeGrowPow2Params) (pl : LinkPlacement) :
    CodeAtomLoaded (vdPow2TplAtom p) pl ⊢ CodeAtomRangeLoaded vdPow2MidAtom pl 0x54 0x68 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := vdPow2TplAtom p) (sub := vdPow2MidAtom)
    (startOff := 0x54) (endOff := 0x68) rfl rfl (by decide) rfl (by
      simp only [vdPow2TplAtom, vdPow2MidAtom, vecDequeGrowPow2TemplateBytes,
        vecDequeGrowPow2TemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem vdPow2Tpl_slice_tail (p : VecDequeGrowPow2Params) (pl : LinkPlacement) :
    CodeAtomLoaded (vdPow2TplAtom p) pl ⊢ CodeAtomRangeLoaded vdPow2TailAtom pl 0x74 0x88 := by
  refine CodeAtomLoaded.sliceRangeLoaded (parent := vdPow2TplAtom p) (sub := vdPow2TailAtom)
    (startOff := 0x74) (endOff := 0x88) ?_
  have hplen : (vdPow2TplAtom p).bytes.length = 136 := by
    simp [vdPow2TplAtom, vecDequeGrowPow2TemplateBytes, vecDequeGrowPow2TemplateWords,
      wordsToBytes, Arm64.leBytes32]
  have hbytes : ((vdPow2TplAtom p).bytes.drop 0x74).take (0x88 - 0x74) = vdPow2TailAtom.bytes := by
    simp only [vdPow2TplAtom, vdPow2TailAtom, vecDequeGrowPow2TemplateBytes,
      vecDequeGrowPow2TemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have hnr1 : relocSiteAt vdPow2CanonRelocs (0x74 - 4) = none := rfl
  have hnr2 : relocSiteAt vdPow2CanonRelocs (0x88 - 4) = none := rfl
  unfold validSlicedSubAtom validCodeSubrange
  rw [CodeAtom.rangeBytes_of_presliced vdPow2TailAtom (by decide) rfl, hplen, hbytes]
  simp only [vdPow2TplAtom, vdPow2TailAtom, isRelaxableSecondWord, relaxableAdrpAddAt,
    relaxableGotPairAt, relaxableTlsIePairAt, hnr1, hnr2]
  decide

private theorem writeReg64_x0_vd (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 0#5) v = { rb with x0 := v } := rfl
private theorem writeReg64_x1_vd (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 1#5) v = { rb with x1 := v } := rfl
private theorem writeReg64_x2_vd (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 2#5) v = { rb with x2 := v } := rfl
private theorem writeReg64_x8_vd (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 8#5) v = { rb with x8 := v } := rfl
private theorem writeReg64_x11_vd (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 (Reg.fromZRBits 11#5) v = { rb with x11 := v } := rfl
private theorem readReg64_x1_vd (rb : MachineRegs) :
    rb.readReg64 (Reg.fromZRBits 1#5) = rb.x1 := rfl
private theorem readReg64_x8_vd (rb : MachineRegs) :
    rb.readReg64 (Reg.fromZRBits 8#5) = rb.x8 := rfl
private theorem readReg64_x9_vd (rb : MachineRegs) :
    rb.readReg64 (Reg.fromZRBits 9#5) = rb.x9 := rfl
private theorem readReg64_x10_vd (rb : MachineRegs) :
    rb.readReg64 (Reg.fromZRBits 10#5) = rb.x10 := rfl
private theorem readReg64_x11_vd (rb : MachineRegs) :
    rb.readReg64 (Reg.fromZRBits 11#5) = rb.x11 := rfl
private theorem readReg64_x20_vd (rb : MachineRegs) :
    rb.readReg64 (Reg.fromZRBits 20#5) = rb.x20 := rfl

private theorem vd_pow2_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : VecDequeGrowPow2Params) (hp : p.Valid)
    (dqPtr oldPtr : BitVec 64) (elemAlign minCap oldCap head len : Nat)
    (eltsBs : List (BitVec 8)) (b : B) (growOneFrameStack maxReq : Nat)
    (hven : ∀ off, pl.veneerAt (vdPow2TplAtom p).id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded (vdPow2TplAtom p) pl)
    (hgrow_one : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr vdGrowOneSym) ctx
        (rawVecGrowOnePoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap bs b
          growOneFrameStack maxReq))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr vdMemcpySym) ctx
        (VerifiedLibraries.MuslRust.memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr vdMemmoveSym) ctx
        (VerifiedLibraries.MuslRust.memmoveUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.atomAddr (vdPow2TplAtom p).id) ctx
      (vecDequeGrowPoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap head len
        eltsBs b growOneFrameStack maxReq) := by
  obtain ⟨hsh_lo, hsh_hi⟩ := hp
  have hsh_64 : p.shift < 64 := by omega
  have helem_pos : 0 < p.elemSize := by
    unfold VecDequeGrowPow2Params.elemSize; exact Nat.two_pow_pos p.shift
  let newCap := Pure.rawVecGrowOneCap minCap oldCap
  have hcode_pre : ctx ⊢ CodeAtomRangeLoaded vdPow2PreAtom pl 0x0 0x4c :=
    Entails.trans hcode (vdPow2Tpl_slice_pre p pl)
  have hcode_mid : ctx ⊢ CodeAtomRangeLoaded vdPow2MidAtom pl 0x54 0x68 :=
    Entails.trans hcode (vdPow2Tpl_slice_mid p pl)
  have hcode_tail : ctx ⊢ CodeAtomRangeLoaded vdPow2TailAtom pl 0x74 0x88 :=
    Entails.trans hcode (vdPow2Tpl_slice_tail p pl)
  have hlen_ws : (vecDequeGrowPow2TemplateWords p).length = 34 := by
    simp [vecDequeGrowPow2TemplateWords]
  have hw19 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdPow2TplAtom p) (pl := pl)
      (ws := vecDequeGrowPow2TemplateWords p) (i := 19) rfl rfl (by omega) rfl)
  have hw20 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdPow2TplAtom p) (pl := pl)
      (ws := vecDequeGrowPow2TemplateWords p) (i := 20) rfl rfl (by omega) rfl)
  have hw26 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdPow2TplAtom p) (pl := pl)
      (ws := vecDequeGrowPow2TemplateWords p) (i := 26) rfl rfl (by omega) rfl)
  have hw27 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdPow2TplAtom p) (pl := pl)
      (ws := vecDequeGrowPow2TemplateWords p) (i := 27) rfl rfl (by omega) rfl)
  have hw28 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdPow2TplAtom p) (pl := pl)
      (ws := vecDequeGrowPow2TemplateWords p) (i := 28) rfl rfl (by omega) rfl)
  have hven_go : pl.veneerAt vdPow2PreAtom.id 0x14 = none := hven 0x14
  have hven_mc : pl.veneerAt vdPow2MidAtom.id 0x5c = none := hven 0x5c
  have hven_mm : pl.veneerAt vdPow2TailAtom.id 0x74 = none := hven 0x74
  clear hcode
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [vecDequeGrowPoolSpec]
  refine reaches_pure_4th_vd fun ⟨hx0, hmin_pos, hmax, hreq62, hcan⟩ => ?_
  subst hx0
  have hnew_pos : 1 ≤ newCap := Pure.rawVecGrowOneCap_pos hmin_pos oldCap
  have hnew_dbl : 2 * oldCap ≤ newCap := Pure.rawVecGrowOneCap_ge_double minCap oldCap
  have hnew_gt : oldCap < newCap := by omega
  have hreq62' : p.elemSize * newCap ≤ 2 ^ 62 := hreq62
  have hnew_lt64 : newCap < 2 ^ 64 := by
    have : newCap ≤ p.elemSize * newCap := Nat.le_mul_of_pos_left newCap helem_pos
    omega
  have hold_lt64 : oldCap < 2 ^ 64 := by omega
  unfold RustVecDequeAtPtr
  refine reaches_pure_4th_nested_vd fun hdq => ?_
  have hdq_le : rb.x0.toNat ≤ 18446744073709551584 := by omega
  sym_stack_alloc 32
  sym_steps to 0x14
  by_cases hcap0 : oldCap = 0
  · subst hcap0
    rw [RustVecDequeBufOwn.zero_eq]
    refine Reaches.mono_pre
      (P' := ⌜len = 0 ∧ head = 0 ∧ eltsBs = [] ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63⌝ ∗ _)
      (by sep_perm)
      (Reaches.pure_left fun ⟨hlen0, hhead0, helts0, hptr_nz, hptr_lt⟩ => ?_)
    subst hlen0 hhead0 helts0
    have hpre_go : rb.x0 = rb.x0 ∧ p.elemSize * newCap ≤ maxReq ∧ p.elemSize * newCap ≤ 2 ^ 62 ∧
        ops.CanGrow b elemAlign p.elemSize 0 newCap := ⟨rfl, hmax, hreq62, hcan⟩
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 rb.x0 .full (BitVec.ofNat 64 0) ∗
            ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗ emp) ∗ _)
        (sepConj_mono_left _
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
              (rustVecBufOwn_of_zero_vd ops.Block p.elemSize oldPtr maxReq hptr_nz hptr_lt)))
            (fold_raw_vec_entails_vd ops.Block p.elemSize rb.x0 0 oldPtr [] maxReq hdq)))) ?_
    sym_call (hgrow_one []); sym_open_inv as ⟨newPtr⟩
    unfold RustRawVecAt
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun _ => ?_)
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          RustVecBufOwn ops.Block p.elemSize newCap newPtr [] maxReq ∗ _)
        (sepConj_mono_left _ (rustVecBufOwn_zero_to_vecDequeBufOwn (by omega)))) ?_
    have hnh0 : Pure.vecDequeGrowNewHead 0 (Pure.rawVecGrowOneCap minCap 0) 0 0 = 0 := by
      simp [Pure.vecDequeGrowNewHead]
    sym_steps to 0x24
    sym_branch
    sym_steps; sym_stack_free; sym_ret
    rw [hnh0]
    exact Entails.trans (by dsimp only [newCap]; sep_perm)
      (pack_vd_ret_post ops ctx p.elemSize 0 (Pure.rawVecGrowOneCap minCap 0) 0 0 rb.x0 newPtr [] b maxReq hdq)
  · have hpos : 0 < oldCap := Nat.pos_of_ne_zero hcap0
    by_cases hcontig : head + len ≤ oldCap
    · rw [RustVecDequeBufOwn.pos_contiguous_eq hpos hcontig]
      refine Reaches.mono_pre
        (P' := ⌜Pure.VecDequeRingInv oldCap head len ∧ eltsBs.length = p.elemSize * len ∧
          p.elemSize * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat % 16 = 0 ∧
          oldPtr.toNat + p.elemSize * oldCap < 2 ^ 63⌝ ∗ _)
        (by sep_perm)
        (Reaches.pure_left fun ⟨hinv, helts, hreq_old, hptr_nz, hptr_al, hptr_bnd⟩ => ?_)
      refine Reaches.mono_pre (P' := ptsToUninit oldPtr (p.elemSize * head) ∗ _) (by sep_perm)
        (Reaches.materialize_uninit oldPtr (p.elemSize * head) fun padPre hpad => ?_)
      have hpre_go : rb.x0 = rb.x0 ∧ p.elemSize * newCap ≤ maxReq ∧ p.elemSize * newCap ≤ 2 ^ 62 ∧
          ops.CanGrow b elemAlign p.elemSize oldCap newCap := ⟨rfl, hmax, hreq62, hcan⟩
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
              ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
              (ptsTo oldPtr .full padPre ∗
                ptsTo (oldPtr + BitVec.ofNat 64 (p.elemSize * head)) .full eltsBs ∗
                ptsToUninit (oldPtr + BitVec.ofNat 64 (p.elemSize * (head + len)))
                  (p.elemSize * (oldCap - (head + len))) ∗
                ops.Block oldPtr (p.elemSize * oldCap))) ∗ _)
          (sepConj_mono_left _
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                (rustVecBufOwn_of_contig_materialized helem_pos hpos hcontig hpad helts hreq_old
                  hptr_nz hptr_al hptr_bnd)))
              (fold_raw_vec_entails_vd ops.Block p.elemSize rb.x0 oldCap oldPtr
                (padPre ++ eltsBs) maxReq hdq)))) ?_
      sym_call (hgrow_one (padPre ++ eltsBs)); sym_open_inv as ⟨newPtr⟩
      unfold RustRawVecAt
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun _ => ?_)
      refine Reaches.bupd_in_pre_left
        (A := RustVecBufOwn ops.Block p.elemSize newCap newPtr (padPre ++ eltsBs) maxReq)
        (by sep_perm)
        (rustVecBufOwn_contig_to_vecDequeBufOwn_bupd hinv hcontig hnew_gt hpad helts) ?_
      have hsub_len : BitVec.ofNat 64 oldCap - BitVec.ofNat 64 len = BitVec.ofNat 64 (oldCap - len) :=
        Pure.bv64_sub_ofNat_of_le hinv.1 hold_lt64
      have hle_bv : BitVec.ofNat 64 head ≤ BitVec.ofNat 64 (oldCap - len) :=
        (Pure.bv64_ule_sub_iff_add_le hinv.1 hold_lt64 (by have := hinv.2.2 hpos; omega)).mpr hcontig
      have hnh_c : Pure.vecDequeGrowNewHead oldCap (Pure.rawVecGrowOneCap minCap oldCap) head len = head := by
        simp [Pure.vecDequeGrowNewHead, hcontig]
      sym_steps to 0x24
      sym_branch hbr
      · sym_steps; sym_stack_free; sym_ret
        rw [hnh_c]
        exact Entails.trans (by dsimp only [newCap]; sep_perm)
          (pack_vd_ret_post ops ctx p.elemSize oldCap (Pure.rawVecGrowOneCap minCap oldCap) head len
            rb.x0 newPtr eltsBs b maxReq hdq)
      · rw [hsub_len] at hbr
        exact False.elim (of_decide_eq_false hbr hle_bv)
    · have hwrap : oldCap < head + len := Nat.lt_of_not_le hcontig
      rw [RustVecDequeBufOwn.pos_wrapped_eq hpos hwrap]
      refine Reaches.mono_pre
        (P' := ⌜Pure.VecDequeRingInv oldCap head len ∧ eltsBs.length = p.elemSize * len ∧
          p.elemSize * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat % 16 = 0 ∧
          oldPtr.toNat + p.elemSize * oldCap < 2 ^ 63⌝ ∗ _)
        (by sep_perm)
        (Reaches.pure_left fun ⟨hinv, helts, hreq_old, hptr_nz, hptr_al, hptr_bnd⟩ => ?_)
      let n1 := Pure.vecDequeFrontLen oldCap head
      let n2 := Pure.vecDequeBackLen oldCap head len
      let frontBs := eltsBs.take (p.elemSize * n1)
      let backBs := eltsBs.drop (p.elemSize * n1)
      have hwrap_pos := Pure.vecDeque_wrapped_pos_head hinv hwrap
      have hwrap_sum := Pure.vecDeque_wrapped_sum hinv hwrap
      obtain ⟨hfit_n2, hold_le_nh, hnh_add⟩ := Pure.vecDeque_grow_doubling_bounds hinv hwrap hnew_dbl
      obtain ⟨hflen, hblen⟩ := Pure.bytes_wrapped_slice_lengths hinv hwrap helts
      change frontBs.length = p.elemSize * n1 at hflen
      change backBs.length = p.elemSize * n2 at hblen
      refine Reaches.mono_pre
        (P' := ptsToUninit (oldPtr + BitVec.ofNat 64 (p.elemSize * n2))
          (p.elemSize * (oldCap - len)) ∗ _)
        (by sep_perm)
        (Reaches.materialize_uninit (oldPtr + BitVec.ofNat 64 (p.elemSize * n2))
          (p.elemSize * (oldCap - len)) fun padMid hpad => ?_)
      have hpre_go : rb.x0 = rb.x0 ∧ p.elemSize * newCap ≤ maxReq ∧ p.elemSize * newCap ≤ 2 ^ 62 ∧
          ops.CanGrow b elemAlign p.elemSize oldCap newCap := ⟨rfl, hmax, hreq62, hcan⟩
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
              ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
              (ptsTo oldPtr .full backBs ∗
                ptsTo (oldPtr + BitVec.ofNat 64 (p.elemSize * n2)) .full padMid ∗
                ptsTo (oldPtr + BitVec.ofNat 64 (p.elemSize * head)) .full frontBs ∗
                ops.Block oldPtr (p.elemSize * oldCap))) ∗ _)
          (sepConj_mono_left _
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                (rustVecBufOwn_of_wrapped_materialized helem_pos hinv hwrap helts hpad hreq_old
                  hptr_nz hptr_al hptr_bnd)))
              (fold_raw_vec_entails_vd ops.Block p.elemSize rb.x0 oldCap oldPtr
                (backBs ++ padMid ++ frontBs) maxReq hdq)))) ?_
      sym_call (hgrow_one (backBs ++ padMid ++ frontBs)); sym_open_inv as ⟨newPtr⟩
      unfold RustRawVecAt
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun _ => ?_)
      refine Reaches.bupd_in_pre_left
        (A := RustVecBufOwn ops.Block p.elemSize newCap newPtr (backBs ++ padMid ++ frontBs) maxReq)
        (by sep_perm)
        (rustVecBufOwn_wrapped_split_bupd hinv hwrap hnew_gt helts hpad) ?_
      refine Reaches.mono_pre
        (P' := ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + p.elemSize * newCap < 2 ^ 63 ∧ p.elemSize * newCap ≤ maxReq⌝ ∗ _)
        (by sep_perm)
        (Reaches.pure_left fun ⟨hnew_nz, hnew_al, hnew_bnd63, hnew_req⟩ => ?_)
      have hsub_len : BitVec.ofNat 64 oldCap - BitVec.ofNat 64 len = BitVec.ofNat 64 (oldCap - len) :=
        Pure.bv64_sub_ofNat_of_le hinv.1 hold_lt64
      have hnle_bv : ¬ (BitVec.ofNat 64 head ≤ BitVec.ofNat 64 (oldCap - len)) := fun h =>
        hcontig ((Pure.bv64_ule_sub_iff_add_le hinv.1 hold_lt64 (by have := hinv.2.2 hpos; omega)).mp h)
      have hsub_n1 : BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head = BitVec.ofNat 64 n1 :=
        Pure.bv64_sub_ofNat_of_le (by have := hinv.2.2 hpos; omega) hold_lt64
      have hsub_n2 : BitVec.ofNat 64 len - BitVec.ofNat 64 n1 = BitVec.ofNat 64 n2 := by
        have hlen_lt64 : len < 2 ^ 64 := by have := hinv.1; omega
        have h1 := Pure.bv64_sub_ofNat_of_le (a := len) (b := n1) (by omega) hlen_lt64
        have h2 : len - n1 = n2 := by omega
        rw [h2] at h1; exact h1
      have hsub_cap : BitVec.ofNat 64 newCap - BitVec.ofNat 64 oldCap = BitVec.ofNat 64 (newCap - oldCap) :=
        Pure.bv64_sub_ofNat_of_le (by omega) hnew_lt64
      sym_steps to 0x24
      sym_branch hbr1
      · rw [hsub_len] at hbr1; exact False.elim (hnle_bv (of_decide_eq_true hbr1))
      · sym_steps to 0x38
        rw [hsub_n1, hsub_n2]
        sym_branch hbr2
        · -- Short-head branch (`n1 ≤ n2`): PC = +0x60
          have hn1_le_n2 : n1 ≤ n2 := by
            have h := of_decide_eq_true hbr2
            simp only [BitVec.le_def, BitVec.toNat_ofNat] at h
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
            exact h
          let newHead := newCap - n1
          have hsub_nh : BitVec.ofNat 64 newCap - BitVec.ofNat 64 n1 = BitVec.ofNat 64 newHead :=
            Pure.bv64_sub_ofNat_of_le (by omega) hnew_lt64
          have hnh_eq : Pure.vecDequeGrowNewHead oldCap (Pure.rawVecGrowOneCap minCap oldCap) head len = newHead := by
            simp only [Pure.vecDequeGrowNewHead, hcontig, ↓reduceIte]
            have : ¬ (Pure.vecDequeFrontLen oldCap head > Pure.vecDequeBackLen oldCap head len ∧
                Pure.vecDequeBackLen oldCap head len ≤ Pure.rawVecGrowOneCap minCap oldCap - oldCap) := fun h => by
              change n1 > n2 ∧ _ at h; omega
            simp [this, newHead, newCap, n1]
          sym_steps to 0x68
          rw [hsub_nh]
          -- 0x68: lsl x2, x9, #p.shift
          refine reaches_with_word_ent_vd hw26 fun hal26 hcw26 => ?_
          refine step_lslXImm_in_ctx hsh_lo hsh_64 hcw26 hal26 ?_
          rw [BitVec.add_assoc, readReg64_x9_vd, writeReg64_x2_vd]
          change Reaches _ (pl.atomAddr vdPow2TplAtomId + 0x6c#64) _ _
          dsimp only []
          -- 0x6c: add x1, x10, x8, lsl #p.shift
          refine reaches_with_word_ent_vd hw27 fun hal27 hcw27 => ?_
          refine step_addXShiftedLsl_in_ctx hsh_64 hcw27 hal27 ?_
          rw [BitVec.add_assoc, readReg64_x10_vd, readReg64_x8_vd, writeReg64_x1_vd]
          change Reaches _ (pl.atomAddr vdPow2TplAtomId + 0x70#64) _ _
          dsimp only []
          -- 0x70: add x0, x10, x20, lsl #p.shift
          refine reaches_with_word_ent_vd hw28 fun hal28 hcw28 => ?_
          refine step_addXShiftedLsl_in_ctx hsh_64 hcw28 hal28 ?_
          rw [BitVec.add_assoc, readReg64_x10_vd, readReg64_x20_vd, writeReg64_x0_vd]
          change Reaches _ (pl.atomAddr vdPow2TplAtomId + 0x74#64) _ _
          dsimp only []
          -- Split trailing uninit at `newHead` for memmove destination
          have hsplit_uninit :
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * oldCap))
                (p.elemSize * (newCap - oldCap)) =
              (ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * oldCap))
                (p.elemSize * (newHead - oldCap)) ∗
               ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * newHead))
                (p.elemSize * n1)) := by
            have hsum_nc : (newHead - oldCap) + n1 = newCap - oldCap := by omega
            have h264_nc : p.elemSize * (newHead - oldCap) + p.elemSize * n1 ≤ 2 ^ 64 := by
              rw [← Nat.mul_add, hsum_nc]
              have : p.elemSize * (newCap - oldCap) ≤ p.elemSize * newCap :=
                Nat.mul_le_mul_left p.elemSize (by omega)
              omega
            have haddr_nh :
                newPtr + BitVec.ofNat 64 (p.elemSize * oldCap) +
                  BitVec.ofNat 64 (p.elemSize * (newHead - oldCap)) =
                newPtr + BitVec.ofNat 64 (p.elemSize * newHead) := by
              rw [ptr_add_mul_add_vd, Nat.add_sub_cancel' hold_le_nh]
            rw [← hsum_nc, Nat.mul_add, ptsToUninit_add h264_nc, haddr_nh]
          have hshift_x2 : BitVec.ofNat 64 n1 <<< p.shift = BitVec.ofNat 64 (p.elemSize * n1) :=
            Pure.bv64_shiftLeft_eq_mul_pow2 n1 p.shift
          have hshift_x1 : newPtr + (BitVec.ofNat 64 head <<< p.shift) =
              newPtr + BitVec.ofNat 64 (p.elemSize * head) :=
            Pure.bv64_add_shiftLeft_eq_offset newPtr head p.shift
          have hshift_x0 : newPtr + (BitVec.ofNat 64 newHead <<< p.shift) =
              newPtr + BitVec.ofNat 64 (p.elemSize * newHead) :=
            Pure.bv64_add_shiftLeft_eq_offset newPtr newHead p.shift
          rw [hshift_x2, hshift_x1, hshift_x0]
          have hlen_x2 : (BitVec.ofNat 64 (p.elemSize * n1)).toNat = p.elemSize * n1 := by
            have : p.elemSize * n1 ≤ p.elemSize * newCap := Nat.mul_le_mul_left p.elemSize (by omega)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hpre_mm :
              frontBs.length = (BitVec.ofNat 64 (p.elemSize * n1)).toNat ∧
              (newPtr + BitVec.ofNat 64 (p.elemSize * newHead)).toNat +
                (BitVec.ofNat 64 (p.elemSize * n1)).toNat ≤ 2 ^ 64 ∧
              (newPtr + BitVec.ofNat 64 (p.elemSize * head)).toNat +
                (BitVec.ofNat 64 (p.elemSize * n1)).toNat ≤ 2 ^ 64 := by
            have hnh_le : p.elemSize * newHead ≤ p.elemSize * newCap :=
              Nat.mul_le_mul_left p.elemSize (by omega)
            have hhd_le : p.elemSize * head ≤ p.elemSize * newCap :=
              Nat.mul_le_mul_left p.elemSize (by have := hinv.2.2 hpos; omega)
            have hn1_le : p.elemSize * n1 ≤ p.elemSize * newCap :=
              Nat.mul_le_mul_left p.elemSize (by omega)
            have hadd_nh : p.elemSize * newHead + p.elemSize * n1 = p.elemSize * newCap := by
              rw [← Nat.mul_add, hnh_add]
            have hadd_hd : p.elemSize * head + p.elemSize * n1 ≤ p.elemSize * newCap := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left p.elemSize (by have := hinv.2.2 hpos; simp only [n1, Pure.vecDequeFrontLen]; omega)
            rw [hlen_x2, hflen]
            refine ⟨rfl, ?_, ?_⟩
            · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              omega
            · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              omega
          refine Reaches.mono_pre (by rw [hsplit_uninit]; sep_perm) ?_
          rw [← hlen_x2] at hsplit_uninit
          have hpre_mm_uninit :
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * newHead)) (p.elemSize * n1) =
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * newHead))
                (BitVec.ofNat 64 (p.elemSize * n1)).toNat := by
            rw [hlen_x2]
          sep_rw [hpre_mm_uninit]
          sym_call (hmemmove frontBs)
          have hsh_bupd := rustVecDequeBufOwn_of_shortHead_bupd (block := ops.Block)
            hinv hwrap hnew_dbl helts hnew_nz hnew_al hnew_bnd63 hnew_req
          dsimp only at hsh_bupd
          refine Reaches.bupd_in_pre_left
            (A := ops.Block newPtr (p.elemSize * newCap) ∗
              ptsTo newPtr .full (eltsBs.drop (p.elemSize * Pure.vecDequeFrontLen oldCap head)) ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * Pure.vecDequeBackLen oldCap head len))
                (p.elemSize * (oldCap - len)) ∗
              ptsTo (newPtr + BitVec.ofNat 64 (p.elemSize * head)) .full
                (eltsBs.take (p.elemSize * Pure.vecDequeFrontLen oldCap head)) ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * oldCap))
                (p.elemSize * (newCap - Pure.vecDequeFrontLen oldCap head - oldCap)) ∗
              ptsTo (newPtr + BitVec.ofNat 64 (p.elemSize * (newCap - Pure.vecDequeFrontLen oldCap head))) .full
                (eltsBs.take (p.elemSize * Pure.vecDequeFrontLen oldCap head)))
            (by dsimp only [frontBs, newHead, n1]; sep_perm) hsh_bupd ?_
          sym_steps; sym_stack_free; sym_ret
          rw [hnh_eq]
          exact Entails.trans (by dsimp only [newCap, newHead, n1]; sep_perm)
            (pack_vd_ret_post ops ctx p.elemSize oldCap (Pure.rawVecGrowOneCap minCap oldCap)
              (Pure.rawVecGrowOneCap minCap oldCap - Pure.vecDequeFrontLen oldCap head) len
              rb.x0 newPtr eltsBs b maxReq hdq)
        · -- Short-tail branch (`n2 < n1`): PC = +0x3c
          have hn2_lt_n1 : n2 < n1 := by
            have h := of_decide_eq_false hbr2
            simp only [BitVec.le_def, BitVec.toNat_ofNat] at h
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
            omega
          have hnle_cap : ¬ (BitVec.ofNat 64 (newCap - oldCap) < BitVec.ofNat 64 n2) := by
            simp only [BitVec.lt_def, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          have hnh_eq : Pure.vecDequeGrowNewHead oldCap (Pure.rawVecGrowOneCap minCap oldCap) head len = head := by
            simp only [Pure.vecDequeGrowNewHead, hcontig, ↓reduceIte]
            have hcond : Pure.vecDequeFrontLen oldCap head > Pure.vecDequeBackLen oldCap head len ∧
                Pure.vecDequeBackLen oldCap head len ≤ Pure.rawVecGrowOneCap minCap oldCap - oldCap :=
              ⟨hn2_lt_n1, hfit_n2⟩
            simp [hcond]
          sym_steps to 0x44
          rw [hsub_cap]
          sym_branch hbr3
          · exact False.elim (hnle_cap (of_decide_eq_true hbr3))
          · sym_steps to 0x4c
            -- 0x4c: add x0, x1, x20, lsl #p.shift
            refine reaches_with_word_ent_vd hw19 fun hal19 hcw19 => ?_
            refine step_addXShiftedLsl_in_ctx hsh_64 hcw19 hal19 ?_
            rw [BitVec.add_assoc, readReg64_x1_vd, readReg64_x20_vd, writeReg64_x0_vd]
            change Reaches _ (pl.atomAddr vdPow2TplAtomId + 0x50#64) _ _
            dsimp only []
            -- 0x50: lsl x2, x10, #p.shift
            refine reaches_with_word_ent_vd hw20 fun hal20 hcw20 => ?_
            refine step_lslXImm_in_ctx hsh_lo hsh_64 hcw20 hal20 ?_
            rw [BitVec.add_assoc, readReg64_x10_vd, writeReg64_x2_vd]
            change Reaches _ (pl.atomAddr vdPow2TplAtomId + 0x54#64) _ _
            dsimp only []
            sym_steps to 0x5c
            sym_stack_free
            have hshift_x0 : newPtr + (BitVec.ofNat 64 oldCap <<< p.shift) =
                newPtr + BitVec.ofNat 64 (p.elemSize * oldCap) :=
              Pure.bv64_add_shiftLeft_eq_offset newPtr oldCap p.shift
            have hshift_x2 : BitVec.ofNat 64 n2 <<< p.shift = BitVec.ofNat 64 (p.elemSize * n2) :=
              Pure.bv64_shiftLeft_eq_mul_pow2 n2 p.shift
            rw [hshift_x0, hshift_x2]
            let rbCall : MachineRegs :=
              { rb_ret with
                x0 := newPtr + BitVec.ofNat 64 (p.elemSize * oldCap),
                x1 := newPtr,
                x2 := BitVec.ofNat 64 (p.elemSize * n2),
                x8 := BitVec.ofNat 64 head,
                x9 := BitVec.ofNat 64 n1,
                x10 := BitVec.ofNat 64 n2,
                x11 := BitVec.ofNat 64 (Pure.rawVecGrowOneCap minCap oldCap),
                x12 := BitVec.ofNat 64 (newCap - oldCap),
                x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
                x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, x30 := rb.x30,
                sp := rb.sp,
                pstate := subPState (BitVec.ofNat 64 (newCap - oldCap)) (BitVec.ofNat 64 n2) }
            have hcs_call : CalleeSavedPreserved rb rbCall :=
              { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq,
                d15_eq := hcs.d15_eq }
            refine Reaches.mono_pre (by dsimp only [rbCall, newCap]; sep_perm)
              (vd_tail_memcpy_reaches ops (rbCall := rbCall) hcode_mid (by decide) (by decide) rfl
                (by decide) (by decide) hven_mc hsp hcs_call rfl rfl rfl rfl hinv hwrap hfit_n2
                helts hdq hnew_nz hnew_al hnew_bnd63 hnew_req hnh_eq (hmemcpy backBs))

/-- Pool-polymorphic verification of ANY carved 136-byte power-of-two `VecDeque<T>::grow` atom
    for arbitrary valid `p : VecDequeGrowPow2Params` (`elemSize = 2 ^ p.shift`). -/
theorem vec_deque_grow_pow2_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : VecDequeGrowPow2Params) (hp : p.Valid)
    (growOneTarget memcpyTarget memmoveTarget : TargetRef)
    (growAtom : CodeAtom)
    (hok : VecDequeGrowPow2AtomOk p growOneTarget memcpyTarget memmoveTarget growAtom)
    (hndef_go : pl.isUndefWeakTarget growOneTarget = false := by rfl)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_mm : pl.isUndefWeakTarget memmoveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt growAtom.id off = none)
    (dqPtr oldPtr : BitVec 64) (elemAlign minCap oldCap head len : Nat)
    (eltsBs : List (BitVec 8)) (b : B)
    (growOneFrameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded growAtom pl)
    (hgrow_one : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget growOneTarget 0) ctx
        (rawVecGrowOnePoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap bs b
          growOneFrameStack maxReq))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
        (VerifiedLibraries.MuslRust.memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget memmoveTarget 0) ctx
        (VerifiedLibraries.MuslRust.memmoveUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.atomAddr growAtom.id) ctx
      (vecDequeGrowPoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap head len
        eltsBs b growOneFrameStack maxReq) := by
  let pl' := vdTplPlacement pl vdPow2TplAtomId growAtom.id growOneTarget memcpyTarget memmoveTarget
  let ops' : RawVecPoolOps B onExit pl' :=
    { Ctx := ops.Ctx, ctx_persistent := ops.ctx_persistent, Heap := ops.Heap, Block := ops.Block,
      allocStackNeed := ops.allocStackNeed, reallocStackNeed := ops.reallocStackNeed,
      CanAlloc := ops.CanAlloc, afterAlloc := ops.afterAlloc,
      CanRealloc := ops.CanRealloc, afterRealloc := ops.afterRealloc,
      no_alloc_shim_ok := ops.no_alloc_shim_ok, rust_alloc_ok := ops.rust_alloc_ok,
      rust_realloc_ok := ops.rust_realloc_ok }
  have hcode' : ctx ⊢ CodeAtomLoaded (vdPow2TplAtom p) pl' :=
    (vd_branch26_loaded_eq pl growAtom (vdPow2TplAtom p) growOneTarget memcpyTarget memmoveTarget
      0x14 0x5c 0x74 (by decide) (by decide) (by decide)
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_go hndef_mc hndef_mm hven) ▸ hcode
  have hgo' : ∀ bs, AbiCallOk onExit (pl'.symAddr vdGrowOneSym) ctx
      (rawVecGrowOnePoolSpec ops' dqPtr oldPtr elemAlign p.elemSize minCap oldCap bs b
        growOneFrameStack maxReq) := by
    intro bs
    have hsym : pl'.symAddr vdGrowOneSym = pl.resolveTarget growOneTarget 0 := by
      dsimp only [pl', vdTplPlacement]; simp
    rw [hsym]; exact hgrow_one bs
  have hmc' : ∀ srcBs, AbiCallOk onExit (pl'.symAddr vdMemcpySym) ctx
      (VerifiedLibraries.MuslRust.memcpyUninitSpec .full srcBs) := by
    intro srcBs
    have hne : (vdMemcpySym == vdGrowOneSym) = false := by decide
    have hsym : pl'.symAddr vdMemcpySym = pl.resolveTarget memcpyTarget 0 := by
      dsimp only [pl', vdTplPlacement]; rw [hne]; simp
    rw [hsym]; exact hmemcpy srcBs
  have hmm' : ∀ srcBs, AbiCallOk onExit (pl'.symAddr vdMemmoveSym) ctx
      (VerifiedLibraries.MuslRust.memmoveUninitSpec .full srcBs) := by
    intro srcBs
    have hne1 : (vdMemmoveSym == vdGrowOneSym) = false := by decide
    have hne2 : (vdMemmoveSym == vdMemcpySym) = false := by decide
    have hsym : pl'.symAddr vdMemmoveSym = pl.resolveTarget memmoveTarget 0 := by
      dsimp only [pl', vdTplPlacement]; rw [hne1, hne2]; simp
    rw [hsym]; exact hmemmove srcBs
  have haddr : pl'.atomAddr (vdPow2TplAtom p).id = pl.atomAddr growAtom.id := by
    simp [pl', vdTplPlacement, vdPow2TplAtom]
  rw [← haddr]
  exact vd_pow2_canon_ok ops' p hp dqPtr oldPtr elemAlign minCap oldCap head len eltsBs b
    growOneFrameStack maxReq (fun _ => rfl) hcode' hgo' hmc' hmm'

/-- Higher-order flat-byte lifting of `vec_deque_grow_pow2_template_atom_ok` to
    `RustHOVecDequeAtPtr`. -/
theorem vec_deque_grow_pow2_template_ho_flat_atom_ok {B T : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : VecDequeGrowPow2Params) (hp : p.Valid)
    (growOneTarget memcpyTarget memmoveTarget : TargetRef)
    (growAtom : CodeAtom)
    (hok : VecDequeGrowPow2AtomOk p growOneTarget memcpyTarget memmoveTarget growAtom)
    (hndef_go : pl.isUndefWeakTarget growOneTarget = false := by rfl)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_mm : pl.isUndefWeakTarget memmoveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt growAtom.id off = none)
    (encode : T → List (BitVec 8)) (henc : ∀ x, (encode x).length = p.elemSize)
    (dqPtr oldPtr : BitVec 64) (elemAlign minCap oldCap head : Nat)
    (xs : List T) (b : B)
    (growOneFrameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded growAtom pl)
    (hgrow_one : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget growOneTarget 0) ctx
        (rawVecGrowOnePoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap bs b
          growOneFrameStack maxReq))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
        (VerifiedLibraries.MuslRust.memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget memmoveTarget 0) ctx
        (VerifiedLibraries.MuslRust.memmoveUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.atomAddr growAtom.id) ctx
      (vecDequeGrowHOPoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap head
        (fun addr x => ptsTo addr .full (encode x)) xs b growOneFrameStack maxReq) :=
  lift_vec_deque_grow_ho_flat ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap head encode henc
    xs b growOneFrameStack maxReq
    (vec_deque_grow_pow2_template_atom_ok ops p hp growOneTarget memcpyTarget memmoveTarget
      growAtom hok hndef_go hndef_mc hndef_mm hven dqPtr oldPtr elemAlign minCap oldCap head
      xs.length (xs.flatMap encode) b growOneFrameStack maxReq hcode hgrow_one hmemcpy hmemmove)

/-! ## 5. Template B: Shift-Add `VecDeque<T>::grow` (`152` B, 38 insns) -/

/-- Element-size parameters for shift-add `VecDeque<T>::grow`
    (`elemSize = (1 + 2 ^ a) * 2 ^ b`). -/
structure VecDequeGrowShiftAddParams where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- Element size in bytes (`(1 + 2 ^ p.a) * 2 ^ p.b`). -/
@[expose] def VecDequeGrowShiftAddParams.elemSize (p : VecDequeGrowShiftAddParams) : Nat :=
  (1 + 2 ^ p.a) * 2 ^ p.b

/-- Validity bounds for `VecDequeGrowShiftAddParams` (`1 ≤ a < 64`, `1 ≤ b < 64`, and
    `elemSize < 65536` so `elemSize` fits in `MOVZ Wd, #imm16`). -/
@[expose] def VecDequeGrowShiftAddParams.Valid (p : VecDequeGrowShiftAddParams) : Prop :=
  1 ≤ p.a ∧ p.a < 64 ∧ 1 ≤ p.b ∧ p.b < 64 ∧ p.elemSize < 65536

/-- Canonical 38-word (`152` B) shift-add `VecDeque<T>::grow` instruction template. -/
@[expose] def vecDequeGrowShiftAddTemplateWords (p : VecDequeGrowShiftAddParams) :
    List (BitVec 32) :=
  [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xf9400014#32,
    0xaa0003f3#32, 0x94000000#32, 0xa9412a68#32, 0xcb0a0289#32,
    0xeb09011f#32, 0x54000349#32, 0xcb080289#32, 0xcb09014b#32,
    0xf940026a#32, 0xeb0b013f#32, 0x54000189#32, 0xcb14014c#32,
    0xeb0b019f#32, 0x54000123#32,
    movzWWord 8#5 p.elemSize,
    0xf9400661#32, 0x9b080680#32,
    addXShiftedLslWord 8#5 11#5 11#5 p.a,
    lslXImmWord 2#5 8#5 p.b,
    0xa9414ff4#32, 0xa8c27bfd#32, 0x14000000#32,
    movzWWord 11#5 p.elemSize,
    0xcb090154#32, 0xf940066c#32, 0x9b0b3101#32,
    addXShiftedLslWord 8#5 9#5 9#5 p.a,
    0x9b0b3280#32,
    lslXImmWord 2#5 8#5 p.b,
    0x94000000#32, 0xf9000a74#32, 0xa9414ff4#32, 0xa8c27bfd#32,
    0xd65f03c0#32 ]

/-- Byte representation of `vecDequeGrowShiftAddTemplateWords p`. -/
@[expose] def vecDequeGrowShiftAddTemplateBytes (p : VecDequeGrowShiftAddParams) :
    List (BitVec 8) :=
  wordsToBytes (vecDequeGrowShiftAddTemplateWords p)

/-- Relocation table for shift-add `VecDeque<T>::grow` (`+0x14 grow_one`, `+0x64 memcpy`,
    `+0x84 memmove`). -/
@[expose] def vecDequeGrowShiftAddRelocsOf
    (growOneTarget memcpyTarget memmoveTarget : TargetRef) : List RelocSite :=
  [ { offset := 0x14, kind := .call26, target := growOneTarget, addend := 0 },
    { offset := 0x64, kind := .jump26, target := memcpyTarget, addend := 0 },
    { offset := 0x84, kind := .call26, target := memmoveTarget, addend := 0 } ]

/-- Shape-matching predicate for a carved 152-byte shift-add `VecDeque<T>::grow` atom. -/
structure VecDequeGrowShiftAddAtomOk (p : VecDequeGrowShiftAddParams)
    (growOneTarget memcpyTarget memmoveTarget : TargetRef) (growAtom : CodeAtom) : Prop where
  align_ok : growAtom.align = 4 := by rfl
  bytes_ok : growAtom.bytes = vecDequeGrowShiftAddTemplateBytes p := by decide
  relocs_ok : growAtom.relocs =
    vecDequeGrowShiftAddRelocsOf growOneTarget memcpyTarget memmoveTarget := by rfl

private def vdShiftAddTplAtomId : AtomId := ⟨"__ruststd_vecdeque_grow_tpl", 1⟩

private def vdShiftAddCanonRelocs : List RelocSite :=
  vecDequeGrowShiftAddRelocsOf (.sym vdGrowOneSym false) (.sym vdMemcpySym false)
    (.sym vdMemmoveSym false)

private def vdShiftAddTplAtom (p : VecDequeGrowShiftAddParams) : CodeAtom where
  id := vdShiftAddTplAtomId
  debugName := ".text.unlikely.vec_deque_grow_shiftadd_template"
  align := 4
  bytes := vecDequeGrowShiftAddTemplateBytes p
  relocs := vdShiftAddCanonRelocs

private def vdShiftAddPreAtom : CodeAtom where
  id := vdShiftAddTplAtomId
  debugName := ".text.unlikely.vec_deque_grow_shiftadd_pre"
  align := 4
  bytes := wordsToBytes
    [ 0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0xf9400014#32,
      0xaa0003f3#32, 0x94000000#32, 0xa9412a68#32, 0xcb0a0289#32,
      0xeb09011f#32, 0x54000349#32, 0xcb080289#32, 0xcb09014b#32,
      0xf940026a#32, 0xeb0b013f#32, 0x54000189#32, 0xcb14014c#32,
      0xeb0b019f#32, 0x54000123#32 ]
  relocs := [ { offset := 0x14, kind := .call26, target := .sym vdGrowOneSym false, addend := 0 } ]

private def vdShiftAddMid1Atom : CodeAtom where
  id := vdShiftAddTplAtomId
  debugName := ".text.unlikely.vec_deque_grow_shiftadd_mid1"
  align := 4
  bytes := wordsToBytes [ 0xf9400661#32, 0x9b080680#32 ]
  relocs := []

private def vdShiftAddMid2Atom : CodeAtom where
  id := vdShiftAddTplAtomId
  debugName := ".text.unlikely.vec_deque_grow_shiftadd_mid2"
  align := 4
  bytes := wordsToBytes [ 0xa9414ff4#32, 0xa8c27bfd#32, 0x14000000#32 ]
  relocs := [ { offset := 0x64, kind := .jump26, target := .sym vdMemcpySym false, addend := 0 } ]

private def vdShiftAddMid3Atom : CodeAtom where
  id := vdShiftAddTplAtomId
  debugName := ".text.unlikely.vec_deque_grow_shiftadd_mid3"
  align := 4
  bytes := wordsToBytes [ 0xcb090154#32, 0xf940066c#32, 0x9b0b3101#32 ]
  relocs := []

private def vdShiftAddMid4Atom : CodeAtom where
  id := vdShiftAddTplAtomId
  debugName := ".text.unlikely.vec_deque_grow_shiftadd_mid4"
  align := 4
  bytes := wordsToBytes [ 0x9b0b3280#32 ]
  relocs := []

private def vdShiftAddTailAtom : CodeAtom where
  id := vdShiftAddTplAtomId
  debugName := ".text.unlikely.vec_deque_grow_shiftadd_tail"
  align := 4
  bytes := wordsToBytes
    [ 0x94000000#32, 0xf9000a74#32, 0xa9414ff4#32, 0xa8c27bfd#32, 0xd65f03c0#32 ]
  relocs := [ { offset := 0x84, kind := .call26, target := .sym vdMemmoveSym false, addend := 0 } ]

private theorem vdShiftAddTpl_slice_pre (p : VecDequeGrowShiftAddParams) (pl : LinkPlacement) :
    CodeAtomLoaded (vdShiftAddTplAtom p) pl ⊢ CodeAtomRangeLoaded vdShiftAddPreAtom pl 0x0 0x48 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := vdShiftAddTplAtom p) (sub := vdShiftAddPreAtom)
    (startOff := 0x0) (endOff := 0x48) rfl rfl (by decide) rfl (by
      simp only [vdShiftAddTplAtom, vdShiftAddPreAtom, vecDequeGrowShiftAddTemplateBytes,
        vecDequeGrowShiftAddTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_zero, List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil]
      decide)

private theorem vdShiftAddTpl_slice_mid1 (p : VecDequeGrowShiftAddParams) (pl : LinkPlacement) :
    CodeAtomLoaded (vdShiftAddTplAtom p) pl ⊢ CodeAtomRangeLoaded vdShiftAddMid1Atom pl 0x4c 0x54 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := vdShiftAddTplAtom p) (sub := vdShiftAddMid1Atom)
    (startOff := 0x4c) (endOff := 0x54) rfl rfl (by decide) rfl (by
      simp only [vdShiftAddTplAtom, vdShiftAddMid1Atom, vecDequeGrowShiftAddTemplateBytes,
        vecDequeGrowShiftAddTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem vdShiftAddTpl_slice_mid2 (p : VecDequeGrowShiftAddParams) (pl : LinkPlacement) :
    CodeAtomLoaded (vdShiftAddTplAtom p) pl ⊢ CodeAtomRangeLoaded vdShiftAddMid2Atom pl 0x5c 0x68 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := vdShiftAddTplAtom p) (sub := vdShiftAddMid2Atom)
    (startOff := 0x5c) (endOff := 0x68) rfl rfl (by decide) rfl (by
      simp only [vdShiftAddTplAtom, vdShiftAddMid2Atom, vecDequeGrowShiftAddTemplateBytes,
        vecDequeGrowShiftAddTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem vdShiftAddTpl_slice_mid3 (p : VecDequeGrowShiftAddParams) (pl : LinkPlacement) :
    CodeAtomLoaded (vdShiftAddTplAtom p) pl ⊢ CodeAtomRangeLoaded vdShiftAddMid3Atom pl 0x6c 0x78 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := vdShiftAddTplAtom p) (sub := vdShiftAddMid3Atom)
    (startOff := 0x6c) (endOff := 0x78) rfl rfl (by decide) rfl (by
      simp only [vdShiftAddTplAtom, vdShiftAddMid3Atom, vecDequeGrowShiftAddTemplateBytes,
        vecDequeGrowShiftAddTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem vdShiftAddTpl_slice_mid4 (p : VecDequeGrowShiftAddParams) (pl : LinkPlacement) :
    CodeAtomLoaded (vdShiftAddTplAtom p) pl ⊢ CodeAtomRangeLoaded vdShiftAddMid4Atom pl 0x7c 0x80 :=
  CodeAtomLoaded.sliceRange_noReloc (parent := vdShiftAddTplAtom p) (sub := vdShiftAddMid4Atom)
    (startOff := 0x7c) (endOff := 0x80) rfl rfl (by decide) rfl (by
      simp only [vdShiftAddTplAtom, vdShiftAddMid4Atom, vecDequeGrowShiftAddTemplateBytes,
        vecDequeGrowShiftAddTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil]
      decide)

private theorem vdShiftAddTpl_slice_tail (p : VecDequeGrowShiftAddParams) (pl : LinkPlacement) :
    CodeAtomLoaded (vdShiftAddTplAtom p) pl ⊢ CodeAtomRangeLoaded vdShiftAddTailAtom pl 0x84 0x98 := by
  refine CodeAtomLoaded.sliceRangeLoaded (parent := vdShiftAddTplAtom p) (sub := vdShiftAddTailAtom)
    (startOff := 0x84) (endOff := 0x98) ?_
  have hplen : (vdShiftAddTplAtom p).bytes.length = 152 := by
    simp [vdShiftAddTplAtom, vecDequeGrowShiftAddTemplateBytes, vecDequeGrowShiftAddTemplateWords,
      wordsToBytes, Arm64.leBytes32]
  have hbytes : ((vdShiftAddTplAtom p).bytes.drop 0x84).take (0x98 - 0x84) =
      vdShiftAddTailAtom.bytes := by
    simp only [vdShiftAddTplAtom, vdShiftAddTailAtom, vecDequeGrowShiftAddTemplateBytes,
      vecDequeGrowShiftAddTemplateWords, wordsToBytes, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append, Arm64.leBytes32,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have hnr1 : relocSiteAt vdShiftAddCanonRelocs (0x84 - 4) = none := rfl
  have hnr2 : relocSiteAt vdShiftAddCanonRelocs (0x98 - 4) = none := rfl
  unfold validSlicedSubAtom validCodeSubrange
  rw [CodeAtom.rangeBytes_of_presliced vdShiftAddTailAtom (by decide) rfl, hplen, hbytes]
  simp only [vdShiftAddTplAtom, vdShiftAddTailAtom, isRelaxableSecondWord, relaxableAdrpAddAt,
    relaxableGotPairAt, relaxableTlsIePairAt, hnr1, hnr2]
  decide

private theorem vd_shiftadd_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : VecDequeGrowShiftAddParams) (hp : p.Valid)
    (dqPtr oldPtr : BitVec 64) (elemAlign minCap oldCap head len : Nat)
    (eltsBs : List (BitVec 8)) (b : B) (growOneFrameStack maxReq : Nat)
    (hven : ∀ off, pl.veneerAt (vdShiftAddTplAtom p).id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded (vdShiftAddTplAtom p) pl)
    (hgrow_one : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr vdGrowOneSym) ctx
        (rawVecGrowOnePoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap bs b
          growOneFrameStack maxReq))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr vdMemcpySym) ctx
        (VerifiedLibraries.MuslRust.memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr vdMemmoveSym) ctx
        (VerifiedLibraries.MuslRust.memmoveUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.atomAddr (vdShiftAddTplAtom p).id) ctx
      (vecDequeGrowPoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap head len
        eltsBs b growOneFrameStack maxReq) := by
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi, hsz_lt⟩ := hp
  have helem_pos : 0 < p.elemSize := by
    unfold VecDequeGrowShiftAddParams.elemSize
    exact Nat.mul_pos (Nat.add_pos_left Nat.zero_lt_one _) (Nat.two_pow_pos p.b)
  let newCap := Pure.rawVecGrowOneCap minCap oldCap
  have hcode_pre : ctx ⊢ CodeAtomRangeLoaded vdShiftAddPreAtom pl 0x0 0x48 :=
    Entails.trans hcode (vdShiftAddTpl_slice_pre p pl)
  have hcode_mid1 : ctx ⊢ CodeAtomRangeLoaded vdShiftAddMid1Atom pl 0x4c 0x54 :=
    Entails.trans hcode (vdShiftAddTpl_slice_mid1 p pl)
  have hcode_mid2 : ctx ⊢ CodeAtomRangeLoaded vdShiftAddMid2Atom pl 0x5c 0x68 :=
    Entails.trans hcode (vdShiftAddTpl_slice_mid2 p pl)
  have hcode_mid3 : ctx ⊢ CodeAtomRangeLoaded vdShiftAddMid3Atom pl 0x6c 0x78 :=
    Entails.trans hcode (vdShiftAddTpl_slice_mid3 p pl)
  have hcode_mid4 : ctx ⊢ CodeAtomRangeLoaded vdShiftAddMid4Atom pl 0x7c 0x80 :=
    Entails.trans hcode (vdShiftAddTpl_slice_mid4 p pl)
  have hcode_tail : ctx ⊢ CodeAtomRangeLoaded vdShiftAddTailAtom pl 0x84 0x98 :=
    Entails.trans hcode (vdShiftAddTpl_slice_tail p pl)
  have hlen_ws : (vecDequeGrowShiftAddTemplateWords p).length = 38 := by
    simp [vecDequeGrowShiftAddTemplateWords]
  have hw18 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdShiftAddTplAtom p) (pl := pl)
      (ws := vecDequeGrowShiftAddTemplateWords p) (i := 18) rfl rfl (by omega) rfl)
  have hw21 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdShiftAddTplAtom p) (pl := pl)
      (ws := vecDequeGrowShiftAddTemplateWords p) (i := 21) rfl rfl (by omega) rfl)
  have hw22 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdShiftAddTplAtom p) (pl := pl)
      (ws := vecDequeGrowShiftAddTemplateWords p) (i := 22) rfl rfl (by omega) rfl)
  have hw26 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdShiftAddTplAtom p) (pl := pl)
      (ws := vecDequeGrowShiftAddTemplateWords p) (i := 26) rfl rfl (by omega) rfl)
  have hw30 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdShiftAddTplAtom p) (pl := pl)
      (ws := vecDequeGrowShiftAddTemplateWords p) (i := 30) rfl rfl (by omega) rfl)
  have hw32 := Entails.trans hcode
    (codeAtomLoaded_wordAt_wordsToBytes (atom := vdShiftAddTplAtom p) (pl := pl)
      (ws := vecDequeGrowShiftAddTemplateWords p) (i := 32) rfl rfl (by omega) rfl)
  have hven_go : pl.veneerAt vdShiftAddPreAtom.id 0x14 = none := hven 0x14
  have hven_mc : pl.veneerAt vdShiftAddMid2Atom.id 0x64 = none := hven 0x64
  have hven_mm : pl.veneerAt vdShiftAddTailAtom.id 0x84 = none := hven 0x84
  clear hcode
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [vecDequeGrowPoolSpec]
  refine reaches_pure_4th_vd fun ⟨hx0, hmin_pos, hmax, hreq62, hcan⟩ => ?_
  subst hx0
  have hnew_pos : 1 ≤ newCap := Pure.rawVecGrowOneCap_pos hmin_pos oldCap
  have hnew_dbl : 2 * oldCap ≤ newCap := Pure.rawVecGrowOneCap_ge_double minCap oldCap
  have hnew_gt : oldCap < newCap := by omega
  have hreq62' : p.elemSize * newCap ≤ 2 ^ 62 := hreq62
  have hnew_lt64 : newCap < 2 ^ 64 := by
    have : newCap ≤ p.elemSize * newCap := Nat.le_mul_of_pos_left newCap helem_pos
    omega
  have hold_lt64 : oldCap < 2 ^ 64 := by omega
  unfold RustVecDequeAtPtr
  refine reaches_pure_4th_nested_vd fun hdq => ?_
  sym_stack_alloc 32
  sym_steps to 0x14
  by_cases hcap0 : oldCap = 0
  · subst hcap0
    rw [RustVecDequeBufOwn.zero_eq]
    refine Reaches.mono_pre
      (P' := ⌜len = 0 ∧ head = 0 ∧ eltsBs = [] ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63⌝ ∗ _)
      (by sep_perm)
      (Reaches.pure_left fun ⟨hlen0, hhead0, helts0, hptr_nz, hptr_lt⟩ => ?_)
    subst hlen0 hhead0 helts0
    have hpre_go : rb.x0 = rb.x0 ∧ p.elemSize * newCap ≤ maxReq ∧ p.elemSize * newCap ≤ 2 ^ 62 ∧
        ops.CanGrow b elemAlign p.elemSize 0 newCap := ⟨rfl, hmax, hreq62, hcan⟩
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 rb.x0 .full (BitVec.ofNat 64 0) ∗
            ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗ emp) ∗ _)
        (sepConj_mono_left _
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
              (rustVecBufOwn_of_zero_vd ops.Block p.elemSize oldPtr maxReq hptr_nz hptr_lt)))
            (fold_raw_vec_entails_vd ops.Block p.elemSize rb.x0 0 oldPtr [] maxReq hdq)))) ?_
    sym_call (hgrow_one []); sym_open_inv as ⟨newPtr⟩
    unfold RustRawVecAt
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun _ => ?_)
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          RustVecBufOwn ops.Block p.elemSize newCap newPtr [] maxReq ∗ _)
        (sepConj_mono_left _ (rustVecBufOwn_zero_to_vecDequeBufOwn (by omega)))) ?_
    have hnh0 : Pure.vecDequeGrowNewHead 0 (Pure.rawVecGrowOneCap minCap 0) 0 0 = 0 := by
      simp [Pure.vecDequeGrowNewHead]
    sym_steps to 0x24
    sym_branch
    sym_steps; sym_stack_free; sym_ret
    rw [hnh0]
    exact Entails.trans (by dsimp only [newCap]; sep_perm)
      (pack_vd_ret_post ops ctx p.elemSize 0 (Pure.rawVecGrowOneCap minCap 0) 0 0 rb.x0 newPtr []
        b maxReq hdq)
  · have hpos : 0 < oldCap := Nat.pos_of_ne_zero hcap0
    by_cases hcontig : head + len ≤ oldCap
    · rw [RustVecDequeBufOwn.pos_contiguous_eq hpos hcontig]
      refine Reaches.mono_pre
        (P' := ⌜Pure.VecDequeRingInv oldCap head len ∧ eltsBs.length = p.elemSize * len ∧
          p.elemSize * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat % 16 = 0 ∧
          oldPtr.toNat + p.elemSize * oldCap < 2 ^ 63⌝ ∗ _)
        (by sep_perm)
        (Reaches.pure_left fun ⟨hinv, helts, hreq_old, hptr_nz, hptr_al, hptr_bnd⟩ => ?_)
      refine Reaches.mono_pre (P' := ptsToUninit oldPtr (p.elemSize * head) ∗ _) (by sep_perm)
        (Reaches.materialize_uninit oldPtr (p.elemSize * head) fun padPre hpad => ?_)
      have hpre_go : rb.x0 = rb.x0 ∧ p.elemSize * newCap ≤ maxReq ∧ p.elemSize * newCap ≤ 2 ^ 62 ∧
          ops.CanGrow b elemAlign p.elemSize oldCap newCap := ⟨rfl, hmax, hreq62, hcan⟩
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
              ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
              (ptsTo oldPtr .full padPre ∗
                ptsTo (oldPtr + BitVec.ofNat 64 (p.elemSize * head)) .full eltsBs ∗
                ptsToUninit (oldPtr + BitVec.ofNat 64 (p.elemSize * (head + len)))
                  (p.elemSize * (oldCap - (head + len))) ∗
                ops.Block oldPtr (p.elemSize * oldCap))) ∗ _)
          (sepConj_mono_left _
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                (rustVecBufOwn_of_contig_materialized helem_pos hpos hcontig hpad helts hreq_old
                  hptr_nz hptr_al hptr_bnd)))
              (fold_raw_vec_entails_vd ops.Block p.elemSize rb.x0 oldCap oldPtr
                (padPre ++ eltsBs) maxReq hdq)))) ?_
      sym_call (hgrow_one (padPre ++ eltsBs)); sym_open_inv as ⟨newPtr⟩
      unfold RustRawVecAt
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun _ => ?_)
      refine Reaches.bupd_in_pre_left
        (A := RustVecBufOwn ops.Block p.elemSize newCap newPtr (padPre ++ eltsBs) maxReq)
        (by sep_perm)
        (rustVecBufOwn_contig_to_vecDequeBufOwn_bupd hinv hcontig hnew_gt hpad helts) ?_
      have hsub_len : BitVec.ofNat 64 oldCap - BitVec.ofNat 64 len = BitVec.ofNat 64 (oldCap - len) :=
        Pure.bv64_sub_ofNat_of_le hinv.1 hold_lt64
      have hle_bv : BitVec.ofNat 64 head ≤ BitVec.ofNat 64 (oldCap - len) :=
        (Pure.bv64_ule_sub_iff_add_le hinv.1 hold_lt64 (by have := hinv.2.2 hpos; omega)).mpr hcontig
      have hnh_c : Pure.vecDequeGrowNewHead oldCap (Pure.rawVecGrowOneCap minCap oldCap) head len = head := by
        simp [Pure.vecDequeGrowNewHead, hcontig]
      sym_steps to 0x24
      sym_branch hbr
      · sym_steps; sym_stack_free; sym_ret
        rw [hnh_c]
        exact Entails.trans (by dsimp only [newCap]; sep_perm)
          (pack_vd_ret_post ops ctx p.elemSize oldCap (Pure.rawVecGrowOneCap minCap oldCap) head len
            rb.x0 newPtr eltsBs b maxReq hdq)
      · rw [hsub_len] at hbr
        exact False.elim (of_decide_eq_false hbr hle_bv)
    · have hwrap : oldCap < head + len := Nat.lt_of_not_le hcontig
      rw [RustVecDequeBufOwn.pos_wrapped_eq hpos hwrap]
      refine Reaches.mono_pre
        (P' := ⌜Pure.VecDequeRingInv oldCap head len ∧ eltsBs.length = p.elemSize * len ∧
          p.elemSize * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat % 16 = 0 ∧
          oldPtr.toNat + p.elemSize * oldCap < 2 ^ 63⌝ ∗ _)
        (by sep_perm)
        (Reaches.pure_left fun ⟨hinv, helts, hreq_old, hptr_nz, hptr_al, hptr_bnd⟩ => ?_)
      let n1 := Pure.vecDequeFrontLen oldCap head
      let n2 := Pure.vecDequeBackLen oldCap head len
      let frontBs := eltsBs.take (p.elemSize * n1)
      let backBs := eltsBs.drop (p.elemSize * n1)
      have hwrap_pos := Pure.vecDeque_wrapped_pos_head hinv hwrap
      have hwrap_sum := Pure.vecDeque_wrapped_sum hinv hwrap
      obtain ⟨hfit_n2, hold_le_nh, hnh_add⟩ := Pure.vecDeque_grow_doubling_bounds hinv hwrap hnew_dbl
      obtain ⟨hflen, hblen⟩ := Pure.bytes_wrapped_slice_lengths hinv hwrap helts
      change frontBs.length = p.elemSize * n1 at hflen
      change backBs.length = p.elemSize * n2 at hblen
      refine Reaches.mono_pre
        (P' := ptsToUninit (oldPtr + BitVec.ofNat 64 (p.elemSize * n2))
          (p.elemSize * (oldCap - len)) ∗ _)
        (by sep_perm)
        (Reaches.materialize_uninit (oldPtr + BitVec.ofNat 64 (p.elemSize * n2))
          (p.elemSize * (oldCap - len)) fun padMid hpad => ?_)
      have hpre_go : rb.x0 = rb.x0 ∧ p.elemSize * newCap ≤ maxReq ∧ p.elemSize * newCap ≤ 2 ^ 62 ∧
          ops.CanGrow b elemAlign p.elemSize oldCap newCap := ⟨rfl, hmax, hreq62, hcan⟩
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
              ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
              (ptsTo oldPtr .full backBs ∗
                ptsTo (oldPtr + BitVec.ofNat 64 (p.elemSize * n2)) .full padMid ∗
                ptsTo (oldPtr + BitVec.ofNat 64 (p.elemSize * head)) .full frontBs ∗
                ops.Block oldPtr (p.elemSize * oldCap))) ∗ _)
          (sepConj_mono_left _
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                (rustVecBufOwn_of_wrapped_materialized helem_pos hinv hwrap helts hpad hreq_old
                  hptr_nz hptr_al hptr_bnd)))
              (fold_raw_vec_entails_vd ops.Block p.elemSize rb.x0 oldCap oldPtr
                (backBs ++ padMid ++ frontBs) maxReq hdq)))) ?_
      sym_call (hgrow_one (backBs ++ padMid ++ frontBs)); sym_open_inv as ⟨newPtr⟩
      unfold RustRawVecAt
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun _ => ?_)
      refine Reaches.bupd_in_pre_left
        (A := RustVecBufOwn ops.Block p.elemSize newCap newPtr (backBs ++ padMid ++ frontBs) maxReq)
        (by sep_perm)
        (rustVecBufOwn_wrapped_split_bupd hinv hwrap hnew_gt helts hpad) ?_
      refine Reaches.mono_pre
        (P' := ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + p.elemSize * newCap < 2 ^ 63 ∧ p.elemSize * newCap ≤ maxReq⌝ ∗ _)
        (by sep_perm)
        (Reaches.pure_left fun ⟨hnew_nz, hnew_al, hnew_bnd63, hnew_req⟩ => ?_)
      have hsub_len : BitVec.ofNat 64 oldCap - BitVec.ofNat 64 len = BitVec.ofNat 64 (oldCap - len) :=
        Pure.bv64_sub_ofNat_of_le hinv.1 hold_lt64
      have hnle_bv : ¬ (BitVec.ofNat 64 head ≤ BitVec.ofNat 64 (oldCap - len)) := fun h =>
        hcontig ((Pure.bv64_ule_sub_iff_add_le hinv.1 hold_lt64 (by have := hinv.2.2 hpos; omega)).mp h)
      have hsub_n1 : BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head = BitVec.ofNat 64 n1 :=
        Pure.bv64_sub_ofNat_of_le (by have := hinv.2.2 hpos; omega) hold_lt64
      have hsub_n2 : BitVec.ofNat 64 len - BitVec.ofNat 64 n1 = BitVec.ofNat 64 n2 := by
        have hlen_lt64 : len < 2 ^ 64 := by have := hinv.1; omega
        have h1 := Pure.bv64_sub_ofNat_of_le (a := len) (b := n1) (by omega) hlen_lt64
        have h2 : len - n1 = n2 := by omega
        rw [h2] at h1; exact h1
      have hsub_cap : BitVec.ofNat 64 newCap - BitVec.ofNat 64 oldCap = BitVec.ofNat 64 (newCap - oldCap) :=
        Pure.bv64_sub_ofNat_of_le (by omega) hnew_lt64
      sym_steps to 0x24
      sym_branch hbr1
      · rw [hsub_len] at hbr1; exact False.elim (hnle_bv (of_decide_eq_true hbr1))
      · sym_steps to 0x38
        rw [hsub_n1, hsub_n2]
        sym_branch hbr2
        · -- Short-head branch (`n1 ≤ n2`): PC = +0x68
          have hn1_le_n2 : n1 ≤ n2 := by
            have h := of_decide_eq_true hbr2
            simp only [BitVec.le_def, BitVec.toNat_ofNat] at h
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
            exact h
          let newHead := newCap - n1
          have hsub_nh : BitVec.ofNat 64 newCap - BitVec.ofNat 64 n1 = BitVec.ofNat 64 newHead :=
            Pure.bv64_sub_ofNat_of_le (by omega) hnew_lt64
          have hnh_eq : Pure.vecDequeGrowNewHead oldCap (Pure.rawVecGrowOneCap minCap oldCap) head len = newHead := by
            simp only [Pure.vecDequeGrowNewHead, hcontig, ↓reduceIte]
            have : ¬ (Pure.vecDequeFrontLen oldCap head > Pure.vecDequeBackLen oldCap head len ∧
                Pure.vecDequeBackLen oldCap head len ≤ Pure.rawVecGrowOneCap minCap oldCap - oldCap) := fun h => by
              change n1 > n2 ∧ _ at h; omega
            simp [this, newHead, newCap, n1]
          -- 0x68: mov w11, #p.elemSize
          refine reaches_with_word_ent_vd hw26 fun hal26 hcw26 => ?_
          refine step_movzW_in_ctx hsz_lt hcw26 hal26 ?_
          rw [BitVec.add_assoc, writeReg64_x11_vd]
          change Reaches _ (pl.atomAddr vdShiftAddTplAtomId + 0x6c#64) _ _
          dsimp only []
          -- 0x6c..0x77: sub x20, x10, x9; ldr x12, [x19, #8]; madd x1, x8, x11, x12
          sym_steps to 0x78
          rw [hsub_nh]
          -- 0x78: add x8, x9, x9, lsl #p.a
          refine reaches_with_word_ent_vd hw30 fun hal30 hcw30 => ?_
          refine step_addXShiftedLsl_in_ctx ha_hi hcw30 hal30 ?_
          rw [BitVec.add_assoc, readReg64_x9_vd, writeReg64_x8_vd]
          change Reaches _ (pl.atomAddr vdShiftAddTplAtomId + 0x7c#64) _ _
          dsimp only []
          -- 0x7c: madd x0, x20, x11, x12
          sym_steps to 0x80
          -- 0x80: lsl x2, x8, #p.b
          refine reaches_with_word_ent_vd hw32 fun hal32 hcw32 => ?_
          refine step_lslXImm_in_ctx hb_lo hb_hi hcw32 hal32 ?_
          rw [BitVec.add_assoc, readReg64_x8_vd, writeReg64_x2_vd]
          change Reaches _ (pl.atomAddr vdShiftAddTplAtomId + 0x84#64) _ _
          dsimp only []
          have hsplit_uninit :
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * oldCap))
                (p.elemSize * (newCap - oldCap)) =
              (ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * oldCap))
                (p.elemSize * (newHead - oldCap)) ∗
               ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * newHead))
                (p.elemSize * n1)) := by
            have hsum_nc : (newHead - oldCap) + n1 = newCap - oldCap := by omega
            have h264_nc : p.elemSize * (newHead - oldCap) + p.elemSize * n1 ≤ 2 ^ 64 := by
              rw [← Nat.mul_add, hsum_nc]
              have : p.elemSize * (newCap - oldCap) ≤ p.elemSize * newCap :=
                Nat.mul_le_mul_left p.elemSize (by omega)
              omega
            have haddr_nh :
                newPtr + BitVec.ofNat 64 (p.elemSize * oldCap) +
                  BitVec.ofNat 64 (p.elemSize * (newHead - oldCap)) =
                newPtr + BitVec.ofNat 64 (p.elemSize * newHead) := by
              rw [ptr_add_mul_add_vd, Nat.add_sub_cancel' hold_le_nh]
            rw [← hsum_nc, Nat.mul_add, ptsToUninit_add h264_nc, haddr_nh]
          have hshift_x2 : (BitVec.ofNat 64 n1 + (BitVec.ofNat 64 n1 <<< p.a)) <<< p.b =
              BitVec.ofNat 64 (p.elemSize * n1) :=
            Pure.bv64_shiftAdd_shift_eq_mul n1 p.a p.b
          have hmadd_x1 : newPtr + BitVec.ofNat 64 head * BitVec.ofNat 64 p.elemSize =
              newPtr + BitVec.ofNat 64 (p.elemSize * head) := by
            rw [BitVec.add_comm]; exact Pure.bv64_madd_eq_offset newPtr head p.elemSize
          have hmadd_x0 : newPtr + BitVec.ofNat 64 newHead * BitVec.ofNat 64 p.elemSize =
              newPtr + BitVec.ofNat 64 (p.elemSize * newHead) := by
            rw [BitVec.add_comm]; exact Pure.bv64_madd_eq_offset newPtr newHead p.elemSize
          rw [hshift_x2, hmadd_x1, hmadd_x0]
          have hlen_x2 : (BitVec.ofNat 64 (p.elemSize * n1)).toNat = p.elemSize * n1 := by
            have : p.elemSize * n1 ≤ p.elemSize * newCap := Nat.mul_le_mul_left p.elemSize (by omega)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hpre_mm :
              frontBs.length = (BitVec.ofNat 64 (p.elemSize * n1)).toNat ∧
              (newPtr + BitVec.ofNat 64 (p.elemSize * newHead)).toNat +
                (BitVec.ofNat 64 (p.elemSize * n1)).toNat ≤ 2 ^ 64 ∧
              (newPtr + BitVec.ofNat 64 (p.elemSize * head)).toNat +
                (BitVec.ofNat 64 (p.elemSize * n1)).toNat ≤ 2 ^ 64 := by
            have hnh_le : p.elemSize * newHead ≤ p.elemSize * newCap :=
              Nat.mul_le_mul_left p.elemSize (by omega)
            have hhd_le : p.elemSize * head ≤ p.elemSize * newCap :=
              Nat.mul_le_mul_left p.elemSize (by have := hinv.2.2 hpos; omega)
            have hn1_le : p.elemSize * n1 ≤ p.elemSize * newCap :=
              Nat.mul_le_mul_left p.elemSize (by omega)
            have hadd_nh : p.elemSize * newHead + p.elemSize * n1 = p.elemSize * newCap := by
              rw [← Nat.mul_add, hnh_add]
            have hadd_hd : p.elemSize * head + p.elemSize * n1 ≤ p.elemSize * newCap := by
              rw [← Nat.mul_add]
              exact Nat.mul_le_mul_left p.elemSize
                (by have := hinv.2.2 hpos; simp only [n1, Pure.vecDequeFrontLen]; omega)
            rw [hlen_x2, hflen]
            refine ⟨rfl, ?_, ?_⟩
            · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              omega
            · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              omega
          refine Reaches.mono_pre (by rw [hsplit_uninit]; sep_perm) ?_
          have hpre_mm_uninit :
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * newHead)) (p.elemSize * n1) =
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * newHead))
                (BitVec.ofNat 64 (p.elemSize * n1)).toNat := by
            rw [hlen_x2]
          sep_rw [hpre_mm_uninit]
          sym_call (hmemmove frontBs)
          have hsh_bupd := rustVecDequeBufOwn_of_shortHead_bupd (block := ops.Block)
            hinv hwrap hnew_dbl helts hnew_nz hnew_al hnew_bnd63 hnew_req
          dsimp only at hsh_bupd
          refine Reaches.bupd_in_pre_left
            (A := ops.Block newPtr (p.elemSize * newCap) ∗
              ptsTo newPtr .full (eltsBs.drop (p.elemSize * Pure.vecDequeFrontLen oldCap head)) ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * Pure.vecDequeBackLen oldCap head len))
                (p.elemSize * (oldCap - len)) ∗
              ptsTo (newPtr + BitVec.ofNat 64 (p.elemSize * head)) .full
                (eltsBs.take (p.elemSize * Pure.vecDequeFrontLen oldCap head)) ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (p.elemSize * oldCap))
                (p.elemSize * (newCap - Pure.vecDequeFrontLen oldCap head - oldCap)) ∗
              ptsTo (newPtr + BitVec.ofNat 64 (p.elemSize * (newCap - Pure.vecDequeFrontLen oldCap head))) .full
                (eltsBs.take (p.elemSize * Pure.vecDequeFrontLen oldCap head)))
            (by dsimp only [frontBs, newHead, n1]; sep_perm) hsh_bupd ?_
          sym_steps; sym_stack_free; sym_ret
          rw [hnh_eq]
          exact Entails.trans (by dsimp only [newCap, newHead, n1]; sep_perm)
            (pack_vd_ret_post ops ctx p.elemSize oldCap (Pure.rawVecGrowOneCap minCap oldCap)
              (Pure.rawVecGrowOneCap minCap oldCap - Pure.vecDequeFrontLen oldCap head) len
              rb.x0 newPtr eltsBs b maxReq hdq)
        · -- Short-tail branch (`n2 < n1`): PC = +0x3c
          have hn2_lt_n1 : n2 < n1 := by
            have h := of_decide_eq_false hbr2
            simp only [BitVec.le_def, BitVec.toNat_ofNat] at h
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
            omega
          have hnle_cap : ¬ (BitVec.ofNat 64 (newCap - oldCap) < BitVec.ofNat 64 n2) := by
            simp only [BitVec.lt_def, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          have hnh_eq : Pure.vecDequeGrowNewHead oldCap (Pure.rawVecGrowOneCap minCap oldCap) head len = head := by
            simp only [Pure.vecDequeGrowNewHead, hcontig, ↓reduceIte]
            have hcond : Pure.vecDequeFrontLen oldCap head > Pure.vecDequeBackLen oldCap head len ∧
                Pure.vecDequeBackLen oldCap head len ≤ Pure.rawVecGrowOneCap minCap oldCap - oldCap :=
              ⟨hn2_lt_n1, hfit_n2⟩
            simp [hcond]
          sym_steps to 0x44
          rw [hsub_cap]
          sym_branch hbr3
          · exact False.elim (hnle_cap (of_decide_eq_true hbr3))
          · -- 0x48: mov w8, #p.elemSize
            refine reaches_with_word_ent_vd hw18 fun hal18 hcw18 => ?_
            refine step_movzW_in_ctx hsz_lt hcw18 hal18 ?_
            rw [BitVec.add_assoc, writeReg64_x8_vd]
            change Reaches _ (pl.atomAddr vdShiftAddTplAtomId + 0x4c#64) _ _
            dsimp only []
            -- 0x4c..0x53: ldr x1, [x19, #8]; madd x0, x20, x8, x1
            sym_steps to 0x54
            -- 0x54: add x8, x11, x11, lsl #p.a
            refine reaches_with_word_ent_vd hw21 fun hal21 hcw21 => ?_
            refine step_addXShiftedLsl_in_ctx ha_hi hcw21 hal21 ?_
            rw [BitVec.add_assoc, readReg64_x11_vd, writeReg64_x8_vd]
            change Reaches _ (pl.atomAddr vdShiftAddTplAtomId + 0x58#64) _ _
            dsimp only []
            -- 0x58: lsl x2, x8, #p.b
            refine reaches_with_word_ent_vd hw22 fun hal22 hcw22 => ?_
            refine step_lslXImm_in_ctx hb_lo hb_hi hcw22 hal22 ?_
            rw [BitVec.add_assoc, readReg64_x8_vd, writeReg64_x2_vd]
            change Reaches _ (pl.atomAddr vdShiftAddTplAtomId + 0x5c#64) _ _
            dsimp only []
            -- 0x5c..0x63: ldp x20, x19, [sp, #16]; ldp x29, x30, [sp], #32
            sym_steps to 0x64
            sym_stack_free
            have hmadd_x0 : newPtr + BitVec.ofNat 64 oldCap * BitVec.ofNat 64 p.elemSize =
                newPtr + BitVec.ofNat 64 (p.elemSize * oldCap) := by
              rw [BitVec.add_comm]; exact Pure.bv64_madd_eq_offset newPtr oldCap p.elemSize
            have hshift_x2 : (BitVec.ofNat 64 n2 + (BitVec.ofNat 64 n2 <<< p.a)) <<< p.b =
                BitVec.ofNat 64 (p.elemSize * n2) :=
              Pure.bv64_shiftAdd_shift_eq_mul n2 p.a p.b
            rw [hmadd_x0, hshift_x2]
            let rbCall : MachineRegs :=
              { rb_ret with
                x0 := newPtr + BitVec.ofNat 64 (p.elemSize * oldCap),
                x1 := newPtr,
                x2 := BitVec.ofNat 64 (p.elemSize * n2),
                x8 := BitVec.ofNat 64 n2 + (BitVec.ofNat 64 n2 <<< p.a),
                x9 := BitVec.ofNat 64 n1,
                x10 := BitVec.ofNat 64 (Pure.rawVecGrowOneCap minCap oldCap),
                x11 := BitVec.ofNat 64 n2,
                x12 := BitVec.ofNat 64 (newCap - oldCap),
                x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
                x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, x30 := rb.x30,
                sp := rb.sp,
                pstate := subPState (BitVec.ofNat 64 (newCap - oldCap)) (BitVec.ofNat 64 n2) }
            have hcs_call : CalleeSavedPreserved rb rbCall :=
              { d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq,
                d15_eq := hcs.d15_eq }
            refine Reaches.mono_pre (by dsimp only [rbCall, newCap]; sep_perm)
              (vd_tail_memcpy_reaches ops (rbCall := rbCall) hcode_mid2 (by decide) (by decide) rfl
                (by decide) (by decide) hven_mc hsp hcs_call rfl rfl rfl rfl hinv hwrap hfit_n2
                helts hdq hnew_nz hnew_al hnew_bnd63 hnew_req hnh_eq (hmemcpy backBs))

/-- Pool-polymorphic verification of ANY carved 152-byte shift-add `VecDeque<T>::grow` atom
    for arbitrary valid `p : VecDequeGrowShiftAddParams` (`elemSize = (1 + 2 ^ p.a) * 2 ^ p.b`). -/
theorem vec_deque_grow_shiftadd_template_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : VecDequeGrowShiftAddParams) (hp : p.Valid)
    (growOneTarget memcpyTarget memmoveTarget : TargetRef)
    (growAtom : CodeAtom)
    (hok : VecDequeGrowShiftAddAtomOk p growOneTarget memcpyTarget memmoveTarget growAtom)
    (hndef_go : pl.isUndefWeakTarget growOneTarget = false := by rfl)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_mm : pl.isUndefWeakTarget memmoveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt growAtom.id off = none)
    (dqPtr oldPtr : BitVec 64) (elemAlign minCap oldCap head len : Nat)
    (eltsBs : List (BitVec 8)) (b : B)
    (growOneFrameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded growAtom pl)
    (hgrow_one : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget growOneTarget 0) ctx
        (rawVecGrowOnePoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap bs b
          growOneFrameStack maxReq))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
        (VerifiedLibraries.MuslRust.memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget memmoveTarget 0) ctx
        (VerifiedLibraries.MuslRust.memmoveUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.atomAddr growAtom.id) ctx
      (vecDequeGrowPoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap head len
        eltsBs b growOneFrameStack maxReq) := by
  let pl' := vdTplPlacement pl vdShiftAddTplAtomId growAtom.id growOneTarget memcpyTarget memmoveTarget
  let ops' : RawVecPoolOps B onExit pl' :=
    { Ctx := ops.Ctx, ctx_persistent := ops.ctx_persistent, Heap := ops.Heap, Block := ops.Block,
      allocStackNeed := ops.allocStackNeed, reallocStackNeed := ops.reallocStackNeed,
      CanAlloc := ops.CanAlloc, afterAlloc := ops.afterAlloc,
      CanRealloc := ops.CanRealloc, afterRealloc := ops.afterRealloc,
      no_alloc_shim_ok := ops.no_alloc_shim_ok, rust_alloc_ok := ops.rust_alloc_ok,
      rust_realloc_ok := ops.rust_realloc_ok }
  have hcode' : ctx ⊢ CodeAtomLoaded (vdShiftAddTplAtom p) pl' :=
    (vd_branch26_loaded_eq pl growAtom (vdShiftAddTplAtom p) growOneTarget memcpyTarget memmoveTarget
      0x14 0x64 0x84 (by decide) (by decide) (by decide)
      hok.align_ok hok.bytes_ok hok.relocs_ok rfl hndef_go hndef_mc hndef_mm hven) ▸ hcode
  have hgo' : ∀ bs, AbiCallOk onExit (pl'.symAddr vdGrowOneSym) ctx
      (rawVecGrowOnePoolSpec ops' dqPtr oldPtr elemAlign p.elemSize minCap oldCap bs b
        growOneFrameStack maxReq) := by
    intro bs
    have hsym : pl'.symAddr vdGrowOneSym = pl.resolveTarget growOneTarget 0 := by
      dsimp only [pl', vdTplPlacement]; simp
    rw [hsym]; exact hgrow_one bs
  have hmc' : ∀ srcBs, AbiCallOk onExit (pl'.symAddr vdMemcpySym) ctx
      (VerifiedLibraries.MuslRust.memcpyUninitSpec .full srcBs) := by
    intro srcBs
    have hne : (vdMemcpySym == vdGrowOneSym) = false := by decide
    have hsym : pl'.symAddr vdMemcpySym = pl.resolveTarget memcpyTarget 0 := by
      dsimp only [pl', vdTplPlacement]; rw [hne]; simp
    rw [hsym]; exact hmemcpy srcBs
  have hmm' : ∀ srcBs, AbiCallOk onExit (pl'.symAddr vdMemmoveSym) ctx
      (VerifiedLibraries.MuslRust.memmoveUninitSpec .full srcBs) := by
    intro srcBs
    have hne1 : (vdMemmoveSym == vdGrowOneSym) = false := by decide
    have hne2 : (vdMemmoveSym == vdMemcpySym) = false := by decide
    have hsym : pl'.symAddr vdMemmoveSym = pl.resolveTarget memmoveTarget 0 := by
      dsimp only [pl', vdTplPlacement]; rw [hne1, hne2]; simp
    rw [hsym]; exact hmemmove srcBs
  have haddr : pl'.atomAddr (vdShiftAddTplAtom p).id = pl.atomAddr growAtom.id := by
    simp [pl', vdTplPlacement, vdShiftAddTplAtom]
  rw [← haddr]
  exact vd_shiftadd_canon_ok ops' p hp dqPtr oldPtr elemAlign minCap oldCap head len eltsBs b
    growOneFrameStack maxReq (fun _ => rfl) hcode' hgo' hmc' hmm'

/-- Higher-order flat-byte lifting of `vec_deque_grow_shiftadd_template_atom_ok` to
    `RustHOVecDequeAtPtr`. -/
theorem vec_deque_grow_shiftadd_template_ho_flat_atom_ok {B T : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (p : VecDequeGrowShiftAddParams) (hp : p.Valid)
    (growOneTarget memcpyTarget memmoveTarget : TargetRef)
    (growAtom : CodeAtom)
    (hok : VecDequeGrowShiftAddAtomOk p growOneTarget memcpyTarget memmoveTarget growAtom)
    (hndef_go : pl.isUndefWeakTarget growOneTarget = false := by rfl)
    (hndef_mc : pl.isUndefWeakTarget memcpyTarget = false := by rfl)
    (hndef_mm : pl.isUndefWeakTarget memmoveTarget = false := by rfl)
    (hven : ∀ off, pl.veneerAt growAtom.id off = none)
    (encode : T → List (BitVec 8)) (henc : ∀ x, (encode x).length = p.elemSize)
    (dqPtr oldPtr : BitVec 64) (elemAlign minCap oldCap head : Nat)
    (xs : List T) (b : B)
    (growOneFrameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded growAtom pl)
    (hgrow_one : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget growOneTarget 0) ctx
        (rawVecGrowOnePoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap bs b
          growOneFrameStack maxReq))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget memcpyTarget 0) ctx
        (VerifiedLibraries.MuslRust.memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.resolveTarget memmoveTarget 0) ctx
        (VerifiedLibraries.MuslRust.memmoveUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.atomAddr growAtom.id) ctx
      (vecDequeGrowHOPoolSpec ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap head
        (fun addr x => ptsTo addr .full (encode x)) xs b growOneFrameStack maxReq) :=
  lift_vec_deque_grow_ho_flat ops dqPtr oldPtr elemAlign p.elemSize minCap oldCap head encode henc
    xs b growOneFrameStack maxReq
    (vec_deque_grow_shiftadd_template_atom_ok ops p hp growOneTarget memcpyTarget memmoveTarget
      growAtom hok hndef_go hndef_mc hndef_mm hven dqPtr oldPtr elemAlign minCap oldCap head
      xs.length (xs.flatMap encode) b growOneFrameStack maxReq hcode hgrow_one hmemcpy hmemmove)

end VerifiedLibraries.RustStd

end
