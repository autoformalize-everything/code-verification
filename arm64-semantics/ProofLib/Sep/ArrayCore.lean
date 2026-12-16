/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.Pure.Bytes
public import ProofLib.IPM.Core
public import ProofLib.Logic.SepPropCore
public import ProofLib.Sep.TacticsCore
public import ProofLib.Sep.FocusCore
public meta import Lean
public meta import AsmCore.Pure.Bytes
public meta import ProofLib.Pure.Bytes
public meta import ProofLib.Sep.TacticsCore
public meta import ProofLib.Sep.FocusCore

/-!
# Architecture-Neutral Upward & Downward Indexed Array Combinators (`ProofLib.Sep.ArrayCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Purpose**: Provides per-slot address-indexed spatial arrays (`PtsToArrayAtG`, `PtsToArrayG`,
  `PtsToArrayBelowG`, `PtsToArrayHoleG`) and scalar specializations over any `[IpmLogic Prop_]`
  carrier, pure downward-address canonicalization lemmas, and the multi-logic `ptsTo_array_focus`
  / `ptsTo_array_unfocus` tactic engine dispatching over `ArrayOps` + `SepOpsNames`.
-/

public section

set_option autoImplicit false

namespace AtomSep

open AtomSep.IPM

/-! ## Pure Pair Encoders & Pointer Canonicalization Helpers -/

/-- Encode a pair of 64-bit little-endian words `(lo, hi)` as 16 bytes. -/
@[expose] def encodeU64Pair (p : BitVec 64 × BitVec 64) : List (BitVec 8) :=
  AsmCore.leBytes64 p.1 ++ AsmCore.leBytes64 p.2

/-- Rewrite `BitVec.ofNat 64 0` to `0#64` for array slot offset normalization. -/
theorem array_bv64_ofNat_zero : BitVec.ofNat 64 0 = 0#64 := rfl

/-- Universe-polymorphic `List` indexing wrapper `xs[i]'hi` used when building `ptsTo_array_focus` proof terms. -/
@[expose] def arrayListGetElem.{u} {α : Type u} (xs : List α) (i : Nat) (hi : i < xs.length) : α :=
  xs[i]'hi

/-- Split a 128-bit little-endian encoding `leBytes128 (q1 ++ q0)` into low/high 64-bit chunks `leBytes64 q0 ++ leBytes64 q1`. -/
theorem array_leBytes128_append64 (q1 q0 : BitVec 64) :
    AsmCore.leBytes128 (q1 ++ q0) = AsmCore.leBytes64 q0 ++ AsmCore.leBytes64 q1 := by
  unfold AsmCore.leBytes128
  have hlo : (q1 ++ q0).extractLsb' 0 64 = q0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  have hhi : (q1 ++ q0).extractLsb' 64 64 = q1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hge : ¬ (64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp [hi, hge, hsub]
  rw [hlo, hhi]

/-- Canonicalize downward array pointer addition `topPtr + (0 - n)` to `topPtr - n`. -/
theorem arrayBelow_addr_add_neg (topPtr : BitVec 64) (n : Nat) :
    topPtr + (BitVec.ofNat 64 0 - BitVec.ofNat 64 n) = topPtr - BitVec.ofNat 64 n := by
  have h0 : BitVec.ofNat 64 0 - BitVec.ofNat 64 n = -BitVec.ofNat 64 n := by
    simp
  rw [h0, BitVec.sub_eq_add_neg]

/-- Step a downward-strided pointer `(topPtr - stride * i) - stride` to `topPtr - stride * (i + 1)`. -/
theorem arrayBelow_addr_step (topPtr : BitVec 64) (stride i : Nat) :
    (topPtr - BitVec.ofNat 64 (stride * i)) - BitVec.ofNat 64 stride =
      topPtr - BitVec.ofNat 64 (stride * (i + 1)) := by
  have hm : stride * (i + 1) = stride * i + stride := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hm, BitVec.ofNat_add]
  have h1 : ((topPtr - BitVec.ofNat 64 (stride * i) - BitVec.ofNat 64 stride) +
      (BitVec.ofNat 64 (stride * i) + BitVec.ofNat 64 stride)) = topPtr := by
    rw [BitVec.add_comm (BitVec.ofNat 64 (stride * i)) (BitVec.ofNat 64 stride),
        ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  have h2 := congrArg (· - (BitVec.ofNat 64 (stride * i) + BitVec.ofNat 64 stride)) h1
  simpa only [BitVec.add_sub_cancel] using h2

/-- Step a downward-strided pointer upward by one stride: `(topPtr - stride * (i + 1)) + stride = topPtr - stride * i`. -/
theorem arrayBelow_addr_add_stride (topPtr : BitVec 64) (stride i : Nat) :
    (topPtr - BitVec.ofNat 64 (stride * (i + 1))) + BitVec.ofNat 64 stride =
      topPtr - BitVec.ofNat 64 (stride * i) := by
  rw [← arrayBelow_addr_step, BitVec.sub_add_cancel]

private theorem bv64_ofNat_shl_eq_mul_pow2 (i k : Nat) (hk : k < 64) :
    (BitVec.ofNat 64 i <<< k) = BitVec.ofNat 64 ((2 ^ k) * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hmod : (i % 2 ^ 64 * 2 ^ k) % 2 ^ 64 = (i * 2 ^ k) % 2 ^ 64 := by
    rw [Nat.mod_mul_mod]
  have _ := hk
  rw [hmod, Nat.mul_comm]

/-- Canonicalize a 16-byte-strided downward pointer `(topPtr - (i <<< 4)) - 16` to `topPtr - 16 * (i + 1)`. -/
theorem arrayBelow_addr_shl4_step (topPtr : BitVec 64) (i : Nat) :
    (topPtr - (BitVec.ofNat 64 i <<< 4)) - 16#64 =
      topPtr - BitVec.ofNat 64 (16 * (i + 1)) := by
  rw [bv64_ofNat_shl_eq_mul_pow2 i 4 (by omega)]
  exact arrayBelow_addr_step topPtr 16 i

/-- Canonicalize an 8-byte-strided downward pointer `(topPtr - (i <<< 3)) - 8` to `topPtr - 8 * (i + 1)`. -/
theorem arrayBelow_addr_shl3_step (topPtr : BitVec 64) (i : Nat) :
    (topPtr - (BitVec.ofNat 64 i <<< 3)) - 8#64 =
      topPtr - BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [bv64_ofNat_shl_eq_mul_pow2 i 3 (by omega)]
  exact arrayBelow_addr_step topPtr 8 i

private theorem flatMap_encode_length {α : Type} {stride : Nat} {encode : α → List (BitVec 8)}
    {xs : List α} (henc : ∀ x ∈ xs, (encode x).length = stride) :
    (xs.flatMap encode).length = stride * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [henc x List.mem_cons_self, ih (fun y hy => henc y (List.mem_cons_of_mem x hy)),
        Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-! ## Generic Indexed Array & Hole Combinators (`[IpmLogic Prop_]`) -/

section GenericArray

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Spatial array over `xs` whose `(startIdx + k)`-th element lives at `addrOf (startIdx + k)`. -/
@[expose] def PtsToArrayAtG {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) : List α → Prop_
  | [] => L.emp
  | x :: xs =>
      L.sepConj (L.ptsTo (addrOf startIdx) dq (encode x))
        (PtsToArrayAtG addrOf dq encode (startIdx + 1) xs)

/-- Auxiliary spatial array context with relative index `relIdx` removed. -/
@[expose] def PtsToArrayHoleAuxG {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) : List α → Nat → Prop_
  | [], _ => L.emp
  | _ :: xs, 0 => PtsToArrayAtG addrOf dq encode (startIdx + 1) xs
  | x :: xs, i + 1 =>
      L.sepConj (L.ptsTo (addrOf startIdx) dq (encode x))
        (PtsToArrayHoleAuxG addrOf dq encode (startIdx + 1) xs i)

/-- Spatial array hole left behind when focusing relative element `i < xs.length` of
    `PtsToArrayAtG addrOf dq encode startIdx xs`. -/
@[expose] def PtsToArrayHoleG {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) : Prop_ :=
  L.sepConj (L.pure (i < xs.length)) (PtsToArrayHoleAuxG addrOf dq encode startIdx xs i)

/-- Upward-strided spatial array starting at `base`, placing element `i` at
    `base + BitVec.ofNat 64 (stride * i)`. -/
@[expose] def PtsToArrayG {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) : Prop_ :=
  PtsToArrayAtG (fun i => base + BitVec.ofNat 64 (stride * i)) dq encode 0 xs

/-- Downward-strided spatial array below `topPtr`, placing element `i` at
    `topPtr - BitVec.ofNat 64 (stride * (i + 1))`. -/
@[expose] def PtsToArrayBelowG {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) : Prop_ :=
  PtsToArrayAtG (fun i => topPtr - BitVec.ofNat 64 (stride * (i + 1))) dq encode 0 xs

/-- Upward-indexed array of 64-bit little-endian words (`stride = 8`). -/
abbrev PtsToU64ArrayG (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) : Prop_ :=
  PtsToArrayG base dq 8 AsmCore.leBytes64 xs

/-- Downward-indexed array of 64-bit little-endian words (`stride = 8`) below `topPtr`. -/
abbrev PtsToU64ArrayBelowG (topPtr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) : Prop_ :=
  PtsToArrayBelowG topPtr dq 8 AsmCore.leBytes64 xs

/-- Upward-indexed array of 128-bit little-endian quad words (`stride = 16`). -/
abbrev PtsToQ128ArrayG (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 128)) : Prop_ :=
  PtsToArrayG base dq 16 AsmCore.leBytes128 xs

/-- Downward-indexed array of 128-bit little-endian quad words (`stride = 16`) below `topPtr`. -/
abbrev PtsToQ128ArrayBelowG (topPtr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 128)) : Prop_ :=
  PtsToArrayBelowG topPtr dq 16 AsmCore.leBytes128 xs

/-- Upward-indexed array of 16-byte `(BitVec 64 × BitVec 64)` pairs (`stride = 16`). -/
abbrev PtsToU64PairArrayG (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64 × BitVec 64)) : Prop_ :=
  PtsToArrayG base dq 16 encodeU64Pair xs

/-- Downward-indexed array of 16-byte `(BitVec 64 × BitVec 64)` pairs (`stride = 16`) below `topPtr`. -/
abbrev PtsToU64PairArrayBelowG (topPtr : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 64 × BitVec 64)) : Prop_ :=
  PtsToArrayBelowG topPtr dq 16 encodeU64Pair xs

/-! ### Persistence Instances (`.discarded`) -/

instance instIsPersistentPtsToArrayAtG {α : Type} (addrOf : Nat → BitVec 64)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) :
    IsPersistent (L := L) (PtsToArrayAtG (L := L) addrOf .discarded encode startIdx xs) := by
  induction xs generalizing startIdx with
  | nil =>
    unfold PtsToArrayAtG
    infer_instance
  | cons x xs ih =>
    unfold PtsToArrayAtG
    have _ := ih (startIdx + 1)
    infer_instance

instance instIsPersistentPtsToArrayHoleAuxG {α : Type} (addrOf : Nat → BitVec 64)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) :
    IsPersistent (L := L) (PtsToArrayHoleAuxG (L := L) addrOf .discarded encode startIdx xs i) := by
  induction xs generalizing startIdx i with
  | nil =>
    unfold PtsToArrayHoleAuxG
    infer_instance
  | cons x xs ih =>
    cases i with
    | zero =>
      unfold PtsToArrayHoleAuxG
      infer_instance
    | succ j =>
      unfold PtsToArrayHoleAuxG
      have _ := ih (startIdx + 1) j
      infer_instance

instance instIsPersistentPtsToArrayHoleG {α : Type} (addrOf : Nat → BitVec 64)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) :
    IsPersistent (L := L) (PtsToArrayHoleG (L := L) addrOf .discarded encode startIdx xs i) := by
  unfold PtsToArrayHoleG
  infer_instance

instance instIsPersistentPtsToArrayG {α : Type} (base : BitVec 64) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) :
    IsPersistent (L := L) (PtsToArrayG (L := L) base .discarded stride encode xs) := by
  unfold PtsToArrayG
  infer_instance

instance instIsPersistentPtsToArrayBelowG {α : Type} (topPtr : BitVec 64) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) :
    IsPersistent (L := L) (PtsToArrayBelowG (L := L) topPtr .discarded stride encode xs) := by
  unfold PtsToArrayBelowG
  infer_instance

/-! ### Zero-Wraparound Focus, Unfocus, & Update Equations (`PtsToArrayAtG`) -/

/-- Address-function extensionality for `PtsToArrayAtG`. -/
theorem PtsToArrayAtG_ext_addr {α : Type} {f g : Nat → BitVec 64} {dq : Dfrac}
    {encode : α → List (BitVec 8)} {s1 s2 : Nat} {xs : List α}
    (hfg : ∀ k, k < xs.length → f (s1 + k) = g (s2 + k)) :
    PtsToArrayAtG (L := L) f dq encode s1 xs = PtsToArrayAtG (L := L) g dq encode s2 xs := by
  induction xs generalizing s1 s2 with
  | nil => rfl
  | cons x xs ih =>
    simp only [PtsToArrayAtG]
    have h0 : f s1 = g s2 := by
      simpa only [Nat.add_zero] using hfg 0 (Nat.zero_lt_succ _)
    have hrest : PtsToArrayAtG (L := L) f dq encode (s1 + 1) xs =
        PtsToArrayAtG (L := L) g dq encode (s2 + 1) xs := by
      apply ih
      intro k hk
      have hidx1 : (s1 + 1) + k = s1 + (k + 1) := by omega
      have hidx2 : (s2 + 1) + k = s2 + (k + 1) := by omega
      rw [hidx1, hidx2]
      exact hfg (k + 1) (Nat.succ_lt_succ hk)
    rw [h0, hrest]

private theorem PtsToArrayAtG_focus_aux {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat)
    (hi : i < xs.length) :
    PtsToArrayAtG (L := L) addrOf dq encode startIdx xs =
      L.sepConj (L.ptsTo (addrOf (startIdx + i)) dq (encode (xs[i]'hi)))
        (PtsToArrayHoleAuxG (L := L) addrOf dq encode startIdx xs i) := by
  induction xs generalizing startIdx i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [PtsToArrayAtG, PtsToArrayHoleAuxG, Nat.add_zero, List.getElem_cons_zero]
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [PtsToArrayAtG, PtsToArrayHoleAuxG, List.getElem_cons_succ]
      rw [ih (startIdx + 1) j hj]
      have hidx : (startIdx + 1) + j = startIdx + (j + 1) := by omega
      rw [hidx, ← L.sepConj_assoc,
          L.sepConj_comm (L.ptsTo (addrOf startIdx) dq (encode x))
            (L.ptsTo (addrOf (startIdx + (j + 1))) dq (encode (xs[j]'hj))),
          L.sepConj_assoc]

/-- Updating the omitted element `i` via `xs.set i v` leaves `PtsToArrayHoleAuxG` unchanged. -/
theorem PtsToArrayHoleAuxG_set {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) (v : α) :
    PtsToArrayHoleAuxG (L := L) addrOf dq encode startIdx (xs.set i v) i =
      PtsToArrayHoleAuxG (L := L) addrOf dq encode startIdx xs i := by
  induction xs generalizing startIdx i with
  | nil => simp [PtsToArrayHoleAuxG]
  | cons x xs ih =>
    cases i with
    | zero => simp [PtsToArrayHoleAuxG]
    | succ j =>
      simp only [List.set_cons_succ, PtsToArrayHoleAuxG]
      rw [ih (startIdx + 1) j]

/-- Focus element `i < xs.length` out of `PtsToArrayAtG`. -/
theorem PtsToArrayAtG_focus_eq {α : Type} {addrOf : Nat → BitVec 64} {dq : Dfrac}
    {encode : α → List (BitVec 8)} {startIdx : Nat} {xs : List α} {i : Nat}
    (hi : i < xs.length) :
    PtsToArrayAtG (L := L) addrOf dq encode startIdx xs =
      L.sepConj (L.ptsTo (addrOf (startIdx + i)) dq (encode (xs[i]'hi)))
        (PtsToArrayHoleG (L := L) addrOf dq encode startIdx xs i) := by
  unfold PtsToArrayHoleG
  have hpure : L.pure (i < xs.length) = L.emp := by
    have hp : (i < xs.length) = True := propext ⟨fun _ => trivial, fun _ => hi⟩
    rw [hp, L.pure_true]
  rw [hpure, L.emp_sepConj]
  exact PtsToArrayAtG_focus_aux addrOf dq encode startIdx xs i hi

/-- Unfocus an unmodified element back into `PtsToArrayHoleG` to restore `PtsToArrayAtG`. -/
theorem PtsToArrayHoleG_unfocus_ro {α : Type} {addrOf : Nat → BitVec 64} {dq : Dfrac}
    {encode : α → List (BitVec 8)} {startIdx : Nat} {xs : List α} {i : Nat}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (haddr : addr = addrOf (startIdx + i))
    (hbs : ∀ (hi : i < xs.length), bs = encode (xs[i]'hi)) :
    L.Entails
      (L.sepConj (L.ptsTo addr dq bs) (PtsToArrayHoleG (L := L) addrOf dq encode startIdx xs i))
      (PtsToArrayAtG (L := L) addrOf dq encode startIdx xs) := by
  subst haddr
  unfold PtsToArrayHoleG
  rw [← L.sepConj_assoc,
      L.sepConj_comm (L.ptsTo (addrOf (startIdx + i)) dq bs) (L.pure (i < xs.length)),
      L.sepConj_assoc, pure_sepConj_left_iffG]
  intro hi
  rw [hbs hi, ← PtsToArrayAtG_focus_aux addrOf dq encode startIdx xs i hi]
  exact L.entails_refl _

/-- Unfocus a modified element `v` into `PtsToArrayHoleG` to obtain `PtsToArrayAtG` over `xs.set i v`. -/
theorem PtsToArrayHoleG_unfocus_set {α : Type} {addrOf : Nat → BitVec 64} {dq : Dfrac}
    {encode : α → List (BitVec 8)} {startIdx : Nat} {xs : List α} {i : Nat} {v : α}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (haddr : addr = addrOf (startIdx + i))
    (hbs : bs = encode v) :
    L.Entails
      (L.sepConj (L.ptsTo addr dq bs) (PtsToArrayHoleG (L := L) addrOf dq encode startIdx xs i))
      (PtsToArrayAtG (L := L) addrOf dq encode startIdx (xs.set i v)) := by
  subst haddr; subst hbs
  unfold PtsToArrayHoleG
  rw [← L.sepConj_assoc,
      L.sepConj_comm (L.ptsTo (addrOf (startIdx + i)) dq (encode v)) (L.pure (i < xs.length)),
      L.sepConj_assoc, pure_sepConj_left_iffG]
  intro hi
  have hi' : i < (xs.set i v).length := by simp [hi]
  rw [PtsToArrayAtG_focus_aux addrOf dq encode startIdx (xs.set i v) i hi']
  rw [PtsToArrayHoleAuxG_set, List.getElem_set_self]
  exact L.entails_refl _

/-! ### Upward `PtsToArrayG` Focus, Unfocus, Structural, & Bridge Lemmas -/

@[simp]
theorem PtsToArrayG_nil {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) :
    PtsToArrayG (L := L) base dq stride encode [] = L.emp := rfl

theorem PtsToArrayG_singleton {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (x : α) :
    PtsToArrayG (L := L) base dq stride encode [x] = L.ptsTo base dq (encode x) := by
  simp [PtsToArrayG, PtsToArrayAtG, IpmLogic.sepConj_emp]

theorem PtsToArrayG_cons {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (x : α) (xs : List α) :
    PtsToArrayG (L := L) base dq stride encode (x :: xs) =
      L.sepConj (L.ptsTo base dq (encode x))
        (PtsToArrayG (L := L) (base + BitVec.ofNat 64 stride) dq stride encode xs) := by
  unfold PtsToArrayG
  simp only [PtsToArrayAtG, Nat.mul_zero, BitVec.add_zero]
  congr 1
  have hshift : ∀ n (ys : List α),
      PtsToArrayAtG (L := L) (fun i => base + BitVec.ofNat 64 (stride * i)) dq encode (n + 1) ys =
        PtsToArrayAtG (L := L) (fun i => (base + BitVec.ofNat 64 stride) + BitVec.ofNat 64 (stride * i))
          dq encode n ys := by
    intro n ys
    apply PtsToArrayAtG_ext_addr
    intro k _
    have hm : stride * ((n + 1) + k) = stride + stride * (n + k) := by
      rw [show (n + 1) + k = 1 + (n + k) by omega, Nat.mul_add, Nat.mul_one]
    rw [hm, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact hshift 0 xs

theorem PtsToArrayG_append {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs ys : List α) :
    PtsToArrayG (L := L) base dq stride encode (xs ++ ys) =
      L.sepConj (PtsToArrayG (L := L) base dq stride encode xs)
        (PtsToArrayG (L := L) (base + BitVec.ofNat 64 (stride * xs.length)) dq stride encode ys) := by
  induction xs generalizing base with
  | nil =>
    simp [PtsToArrayG_nil, L.emp_sepConj]
  | cons x xs ih =>
    rw [List.cons_append, PtsToArrayG_cons, PtsToArrayG_cons, ih, L.sepConj_assoc]
    have hm : stride * (xs.length + 1) = stride + stride * xs.length := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [List.length_cons, hm, BitVec.ofNat_add, ← BitVec.add_assoc]

theorem PtsToArrayG_focus_eq {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = base + BitVec.ofNat 64 (stride * i)) :
    PtsToArrayG (L := L) base dq stride encode xs =
      L.sepConj (L.ptsTo addr dq (encode (xs[i]'hi)))
        (PtsToArrayHoleG (L := L) (fun j => base + BitVec.ofNat 64 (stride * j)) dq encode 0 xs i) := by
  subst haddr
  unfold PtsToArrayG
  simpa only [Nat.zero_add] using
    PtsToArrayAtG_focus_eq (L := L) (addrOf := fun j => base + BitVec.ofNat 64 (stride * j))
      (dq := dq) (encode := encode) (startIdx := 0) hi

theorem PtsToArrayG_focus_eq_bs {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {bs : List (BitVec 8)}
    (hi : i < xs.length)
    (haddr : addr = base + BitVec.ofNat 64 (stride * i))
    (hbs : bs = encode (xs[i]'hi)) :
    PtsToArrayG (L := L) base dq stride encode xs =
      L.sepConj (L.ptsTo addr dq bs)
        (PtsToArrayHoleG (L := L) (fun j => base + BitVec.ofNat 64 (stride * j)) dq encode 0 xs i) := by
  subst hbs
  exact PtsToArrayG_focus_eq hi haddr

theorem PtsToArrayG_unfocus_ro {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {bs : List (BitVec 8)}
    (haddr : addr = base + BitVec.ofNat 64 (stride * i))
    (hbs : ∀ (hi : i < xs.length), bs = encode (xs[i]'hi)) :
    L.Entails
      (L.sepConj (L.ptsTo addr dq bs)
        (PtsToArrayHoleG (L := L) (fun j => base + BitVec.ofNat 64 (stride * j)) dq encode 0 xs i))
      (PtsToArrayG (L := L) base dq stride encode xs) := by
  unfold PtsToArrayG
  exact PtsToArrayHoleG_unfocus_ro (startIdx := 0) (by simpa only [Nat.zero_add] using haddr) hbs

theorem PtsToArrayG_unfocus_set {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {v : α} {bs : List (BitVec 8)}
    (haddr : addr = base + BitVec.ofNat 64 (stride * i))
    (hbs : bs = encode v) :
    L.Entails
      (L.sepConj (L.ptsTo addr dq bs)
        (PtsToArrayHoleG (L := L) (fun j => base + BitVec.ofNat 64 (stride * j)) dq encode 0 xs i))
      (PtsToArrayG (L := L) base dq stride encode (xs.set i v)) := by
  unfold PtsToArrayG
  exact PtsToArrayHoleG_unfocus_set (startIdx := 0) (by simpa only [Nat.zero_add] using haddr) hbs

theorem PtsToArrayG_focus_ro {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = base + BitVec.ofNat 64 (stride * i)) :
    L.Entails (PtsToArrayG (L := L) base dq stride encode xs)
      (L.sepConj (L.ptsTo addr dq (encode (xs[i]'hi)))
        (L.sepImp (L.ptsTo addr dq (encode (xs[i]'hi)))
          (PtsToArrayG (L := L) base dq stride encode xs))) := by
  conv => lhs; rw [PtsToArrayG_focus_eq hi haddr]
  apply IpmLogic.sepConj_mono_right
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  exact PtsToArrayG_unfocus_ro haddr (fun _ => rfl)

theorem PtsToArrayG_focus_rw {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = base + BitVec.ofNat 64 (stride * i)) :
    L.Entails (PtsToArrayG (L := L) base dq stride encode xs)
      (L.sepConj (L.ptsTo addr dq (encode (xs[i]'hi)))
        (L.sepForallT fun v : α =>
          L.sepImp (L.ptsTo addr dq (encode v))
            (PtsToArrayG (L := L) base dq stride encode (xs.set i v)))) := by
  conv => lhs; rw [PtsToArrayG_focus_eq hi haddr]
  apply IpmLogic.sepConj_mono_right
  apply L.sepForallT_intro
  intro v
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  exact PtsToArrayG_unfocus_set haddr rfl

theorem ptsToG_flatMap_eq_PtsToArrayG {α : Type} {base : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride)
    (h264 : stride * xs.length ≤ 2 ^ 64) :
    L.ptsTo base dq (xs.flatMap encode) = PtsToArrayG (L := L) base dq stride encode xs := by
  induction xs generalizing base with
  | nil =>
    simp [PtsToArrayG_nil, L.ptsTo_nil]
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have hx : (encode x).length = stride := henc x List.mem_cons_self
    have hrest : ∀ y ∈ xs, (encode y).length = stride :=
      fun y hy => henc y (List.mem_cons_of_mem x hy)
    have hlen_rest : (xs.flatMap encode).length = stride * xs.length :=
      flatMap_encode_length hrest
    have hsum : (encode x).length + (xs.flatMap encode).length ≤ 2 ^ 64 := by
      rw [hx, hlen_rest]
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at h264
      omega
    have hsub : stride * xs.length ≤ 2 ^ 64 := by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at h264
      omega
    rw [L.ptsTo_append hsum, hx, ih hrest hsub, PtsToArrayG_cons]

theorem ptsToG_flatMap_entails_PtsToArrayG {α : Type} {base : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride) :
    L.Entails (L.ptsTo base dq (xs.flatMap encode)) (PtsToArrayG (L := L) base dq stride encode xs) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le base dq (xs.flatMap encode))) ?_
  rw [pure_sepConj_left_iffG]
  intro hlen
  rw [flatMap_encode_length henc] at hlen
  rw [ptsToG_flatMap_eq_PtsToArrayG henc hlen]
  exact L.entails_refl _

theorem PtsToArrayG_to_ptsToUninitG {α : Type} {base : BitVec 64} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride)
    (h264 : stride * xs.length ≤ 2 ^ 64) :
    L.Entails (PtsToArrayG (L := L) base .full stride encode xs)
      (L.bupd (L.ptsToUninit base (stride * xs.length))) := by
  rw [← ptsToG_flatMap_eq_PtsToArrayG henc h264, ← flatMap_encode_length henc]
  exact L.ptsTo_uninit_of_full base (xs.flatMap encode)

/-! ### Downward `PtsToArrayBelowG` Focus, Unfocus, Structural, & Bridge Lemmas -/

@[simp]
theorem PtsToArrayBelowG_nil {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) :
    PtsToArrayBelowG (L := L) topPtr dq stride encode [] = L.emp := rfl

theorem PtsToArrayBelowG_singleton {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (x : α) :
    PtsToArrayBelowG (L := L) topPtr dq stride encode [x] =
      L.ptsTo (topPtr - BitVec.ofNat 64 stride) dq (encode x) := by
  simp [PtsToArrayBelowG, PtsToArrayAtG, IpmLogic.sepConj_emp]

theorem PtsToArrayBelowG_cons {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (x : α) (xs : List α) :
    PtsToArrayBelowG (L := L) topPtr dq stride encode (x :: xs) =
      L.sepConj (L.ptsTo (topPtr - BitVec.ofNat 64 stride) dq (encode x))
        (PtsToArrayBelowG (L := L) (topPtr - BitVec.ofNat 64 stride) dq stride encode xs) := by
  unfold PtsToArrayBelowG
  simp only [PtsToArrayAtG, Nat.zero_add, Nat.mul_one]
  congr 1
  have hshift : ∀ n (ys : List α),
      PtsToArrayAtG (L := L) (fun i => topPtr - BitVec.ofNat 64 (stride * (i + 1))) dq encode (n + 1) ys =
        PtsToArrayAtG (L := L)
          (fun i => (topPtr - BitVec.ofNat 64 stride) - BitVec.ofNat 64 (stride * (i + 1)))
          dq encode n ys := by
    intro n ys
    apply PtsToArrayAtG_ext_addr
    intro k _
    have hsub : (topPtr - BitVec.ofNat 64 stride) - BitVec.ofNat 64 (stride * (n + k + 1)) =
        topPtr - BitVec.ofNat 64 (stride * ((n + 1) + k + 1)) := by
      have hm : stride * ((n + 1) + k + 1) = stride + stride * (n + k + 1) := by
        rw [show (n + 1) + k + 1 = 1 + (n + k + 1) by omega, Nat.mul_add, Nat.mul_one]
      rw [hm, BitVec.ofNat_add]
      have hc : (((topPtr - BitVec.ofNat 64 stride) - BitVec.ofNat 64 (stride * (n + k + 1))) +
          (BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * (n + k + 1)))) = topPtr := by
        rw [BitVec.add_comm (BitVec.ofNat 64 stride),
            ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
      have hc2 := congrArg (· - (BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * (n + k + 1)))) hc
      simpa only [BitVec.add_sub_cancel] using hc2
    exact hsub.symm
  exact hshift 0 xs

theorem PtsToArrayBelowG_append {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs ys : List α) :
    PtsToArrayBelowG (L := L) topPtr dq stride encode (xs ++ ys) =
      L.sepConj (PtsToArrayBelowG (L := L) topPtr dq stride encode xs)
        (PtsToArrayBelowG (L := L) (topPtr - BitVec.ofNat 64 (stride * xs.length)) dq stride encode ys) := by
  induction xs generalizing topPtr with
  | nil =>
    simp [PtsToArrayBelowG_nil, L.emp_sepConj]
  | cons x xs ih =>
    rw [List.cons_append, PtsToArrayBelowG_cons, PtsToArrayBelowG_cons, ih, L.sepConj_assoc]
    have haddr : (topPtr - BitVec.ofNat 64 stride) - BitVec.ofNat 64 (stride * xs.length) =
        topPtr - BitVec.ofNat 64 (stride * (xs.length + 1)) := by
      have hm : stride * (xs.length + 1) = stride + stride * xs.length := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hm, BitVec.ofNat_add]
      have hc : (((topPtr - BitVec.ofNat 64 stride) - BitVec.ofNat 64 (stride * xs.length)) +
          (BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * xs.length))) = topPtr := by
        rw [BitVec.add_comm (BitVec.ofNat 64 stride),
            ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
      have hc2 := congrArg (· - (BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * xs.length))) hc
      simpa only [BitVec.add_sub_cancel] using hc2
    rw [List.length_cons, haddr]

theorem PtsToArrayBelowG_focus_eq {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1))) :
    PtsToArrayBelowG (L := L) topPtr dq stride encode xs =
      L.sepConj (L.ptsTo addr dq (encode (xs[i]'hi)))
        (PtsToArrayHoleG (L := L) (fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1))) dq encode 0 xs i) := by
  subst haddr
  unfold PtsToArrayBelowG
  simpa only [Nat.zero_add] using
    PtsToArrayAtG_focus_eq (L := L) (addrOf := fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1)))
      (dq := dq) (encode := encode) (startIdx := 0) hi

theorem PtsToArrayBelowG_focus_eq_bs {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {bs : List (BitVec 8)}
    (hi : i < xs.length)
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1)))
    (hbs : bs = encode (xs[i]'hi)) :
    PtsToArrayBelowG (L := L) topPtr dq stride encode xs =
      L.sepConj (L.ptsTo addr dq bs)
        (PtsToArrayHoleG (L := L) (fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1))) dq encode 0 xs i) := by
  subst hbs
  exact PtsToArrayBelowG_focus_eq hi haddr

theorem PtsToArrayBelowG_unfocus_ro {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    {bs : List (BitVec 8)}
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1)))
    (hbs : ∀ (hi : i < xs.length), bs = encode (xs[i]'hi)) :
    L.Entails
      (L.sepConj (L.ptsTo addr dq bs)
        (PtsToArrayHoleG (L := L) (fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1))) dq encode 0 xs i))
      (PtsToArrayBelowG (L := L) topPtr dq stride encode xs) := by
  unfold PtsToArrayBelowG
  exact PtsToArrayHoleG_unfocus_ro (startIdx := 0) (by simpa only [Nat.zero_add] using haddr) hbs

theorem PtsToArrayBelowG_unfocus_set {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {v : α}
    {bs : List (BitVec 8)}
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1)))
    (hbs : bs = encode v) :
    L.Entails
      (L.sepConj (L.ptsTo addr dq bs)
        (PtsToArrayHoleG (L := L) (fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1))) dq encode 0 xs i))
      (PtsToArrayBelowG (L := L) topPtr dq stride encode (xs.set i v)) := by
  unfold PtsToArrayBelowG
  exact PtsToArrayHoleG_unfocus_set (startIdx := 0) (by simpa only [Nat.zero_add] using haddr) hbs

theorem PtsToArrayBelowG_focus_ro {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1))) :
    L.Entails (PtsToArrayBelowG (L := L) topPtr dq stride encode xs)
      (L.sepConj (L.ptsTo addr dq (encode (xs[i]'hi)))
        (L.sepImp (L.ptsTo addr dq (encode (xs[i]'hi)))
          (PtsToArrayBelowG (L := L) topPtr dq stride encode xs))) := by
  conv => lhs; rw [PtsToArrayBelowG_focus_eq hi haddr]
  apply IpmLogic.sepConj_mono_right
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  exact PtsToArrayBelowG_unfocus_ro haddr (fun _ => rfl)

theorem PtsToArrayBelowG_focus_rw {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1))) :
    L.Entails (PtsToArrayBelowG (L := L) topPtr dq stride encode xs)
      (L.sepConj (L.ptsTo addr dq (encode (xs[i]'hi)))
        (L.sepForallT fun v : α =>
          L.sepImp (L.ptsTo addr dq (encode v))
            (PtsToArrayBelowG (L := L) topPtr dq stride encode (xs.set i v)))) := by
  conv => lhs; rw [PtsToArrayBelowG_focus_eq hi haddr]
  apply IpmLogic.sepConj_mono_right
  apply L.sepForallT_intro
  intro v
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  exact PtsToArrayBelowG_unfocus_set haddr rfl

theorem ptsToG_flatMap_reverse_eq_PtsToArrayBelowG {α : Type} {topPtr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride)
    (h264 : stride * xs.length ≤ 2 ^ 64) :
    L.ptsTo (topPtr - BitVec.ofNat 64 (stride * xs.length)) dq (xs.reverse.flatMap encode) =
      PtsToArrayBelowG (L := L) topPtr dq stride encode xs := by
  induction xs generalizing topPtr with
  | nil =>
    simp [PtsToArrayBelowG_nil, L.ptsTo_nil]
  | cons x xs ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.length_cons]
    have hx : (encode x).length = stride := henc x List.mem_cons_self
    have hrest : ∀ y ∈ xs, (encode y).length = stride :=
      fun y hy => henc y (List.mem_cons_of_mem x hy)
    have hrev_mem : ∀ y ∈ xs.reverse, (encode y).length = stride := by
      intro y hy; exact hrest y (List.mem_reverse.mp hy)
    have hlen_rev : (xs.reverse.flatMap encode).length = stride * xs.length := by
      rw [flatMap_encode_length hrev_mem, List.length_reverse]
    have hsum : (xs.reverse.flatMap encode).length + (encode x).length ≤ 2 ^ 64 := by
      rw [hlen_rev, hx]
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at h264
      omega
    have hsub : stride * xs.length ≤ 2 ^ 64 := by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at h264
      omega
    rw [L.ptsTo_append hsum, hlen_rev]
    have htop_last :
        (topPtr - BitVec.ofNat 64 (stride * (xs.length + 1))) + BitVec.ofNat 64 (stride * xs.length) =
          topPtr - BitVec.ofNat 64 stride := by
      have hm : stride * (xs.length + 1) = stride + stride * xs.length := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hm, BitVec.ofNat_add]
      have hc : (((topPtr - (BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * xs.length))) +
          BitVec.ofNat 64 (stride * xs.length)) + BitVec.ofNat 64 stride) = topPtr := by
        rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (stride * xs.length)),
            BitVec.sub_add_cancel]
      have hc2 := congrArg (· - BitVec.ofNat 64 stride) hc
      simpa only [BitVec.add_sub_cancel] using hc2
    have htop_init :
        topPtr - BitVec.ofNat 64 (stride * (xs.length + 1)) =
          (topPtr - BitVec.ofNat 64 stride) - BitVec.ofNat 64 (stride * xs.length) := by
      have hm2 : stride * (xs.length + 1) = stride + stride * xs.length := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hm2, BitVec.ofNat_add]
      have hc : (((topPtr - BitVec.ofNat 64 stride) - BitVec.ofNat 64 (stride * xs.length)) +
          (BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * xs.length))) = topPtr := by
        rw [BitVec.add_comm (BitVec.ofNat 64 stride),
            ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
      have hc2 := congrArg (· - (BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * xs.length))) hc
      have hc3 : (topPtr - BitVec.ofNat 64 stride) - BitVec.ofNat 64 (stride * xs.length) =
          topPtr - (BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * xs.length)) := by
        simpa only [BitVec.add_sub_cancel] using hc2
      exact hc3.symm
    rw [htop_last, htop_init, ih (topPtr := topPtr - BitVec.ofNat 64 stride) hrest hsub,
        L.sepConj_comm, PtsToArrayBelowG_cons]

theorem PtsToArrayBelowG_to_ptsToUninitG {α : Type} {topPtr : BitVec 64} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride)
    (h264 : stride * xs.length ≤ 2 ^ 64) :
    L.Entails (PtsToArrayBelowG (L := L) topPtr .full stride encode xs)
      (L.bupd (L.ptsToUninit (topPtr - BitVec.ofNat 64 (stride * xs.length)) (stride * xs.length))) := by
  have hrev : ∀ x ∈ xs.reverse, (encode x).length = stride :=
    fun x hx => henc x (List.mem_reverse.mp hx)
  have hlen : (xs.reverse.flatMap encode).length = stride * xs.length := by
    rw [flatMap_encode_length hrev, List.length_reverse]
  rw [← ptsToG_flatMap_reverse_eq_PtsToArrayBelowG henc h264, ← hlen]
  exact L.ptsTo_uninit_of_full _ _

end GenericArray

end AtomSep

end

/-! ## Multi-Logic `MetaM` Registry, Engines, & Interactive Tactics -/

@[expose] public meta section

namespace AtomSep.ArrayTacImpl

open Lean Meta Elab Tactic

/-- Per-logic descriptor connecting a registered `SepOpsNames` separation logic to its indexed
    array predicates and focus/unfocus theorems. -/
structure ArrayOps where
  propTy : Name
  ipmInst? : Option Name := none
  ptsToArray : Name
  ptsToArrayBelow : Name
  ptsToArrayAt : Name
  ptsToArrayHole : Name
  extraArrayAbbrevs : Array Name := #[]
  ptsToArrayFocusEq : Name
  ptsToArrayFocusEqBs : Name
  ptsToArrayBelowFocusEq : Name
  ptsToArrayBelowFocusEqBs : Name
  ptsToArrayAtFocusEq : Name
  ptsToArrayUnfocusRo : Name
  ptsToArrayBelowUnfocusRo : Name
  ptsToArrayHoleUnfocusRo : Name
  ptsToArrayUnfocusSet : Name
  ptsToArrayBelowUnfocusSet : Name
  ptsToArrayHoleUnfocusSet : Name
  deriving Inhabited, BEq

/-- Construct an `ArrayOps` entry automatically for any separation logic with an `IpmLogic` instance. -/
def ArrayOps.ofIpmLogic (propTy instNm : Name) : ArrayOps := {
  propTy := propTy
  ipmInst? := some instNm
  ptsToArray := ``AtomSep.PtsToArrayG
  ptsToArrayBelow := ``AtomSep.PtsToArrayBelowG
  ptsToArrayAt := ``AtomSep.PtsToArrayAtG
  ptsToArrayHole := ``AtomSep.PtsToArrayHoleG
  extraArrayAbbrevs := #[
    ``AtomSep.PtsToU64ArrayG, ``AtomSep.PtsToU64ArrayBelowG,
    ``AtomSep.PtsToQ128ArrayG, ``AtomSep.PtsToQ128ArrayBelowG,
    ``AtomSep.PtsToU64PairArrayG, ``AtomSep.PtsToU64PairArrayBelowG
  ]
  ptsToArrayFocusEq := ``AtomSep.PtsToArrayG_focus_eq
  ptsToArrayFocusEqBs := ``AtomSep.PtsToArrayG_focus_eq_bs
  ptsToArrayBelowFocusEq := ``AtomSep.PtsToArrayBelowG_focus_eq
  ptsToArrayBelowFocusEqBs := ``AtomSep.PtsToArrayBelowG_focus_eq_bs
  ptsToArrayAtFocusEq := ``AtomSep.PtsToArrayAtG_focus_eq
  ptsToArrayUnfocusRo := ``AtomSep.PtsToArrayG_unfocus_ro
  ptsToArrayBelowUnfocusRo := ``AtomSep.PtsToArrayBelowG_unfocus_ro
  ptsToArrayHoleUnfocusRo := ``AtomSep.PtsToArrayHoleG_unfocus_ro
  ptsToArrayUnfocusSet := ``AtomSep.PtsToArrayG_unfocus_set
  ptsToArrayBelowUnfocusSet := ``AtomSep.PtsToArrayBelowG_unfocus_set
  ptsToArrayHoleUnfocusSet := ``AtomSep.PtsToArrayHoleG_unfocus_set
}

@[inline] def ArrayOps.mkComb (aops : ArrayOps) (nm : Name) : Expr :=
  match aops.ipmInst? with
  | some instNm => mkApp2 (mkConst nm) (mkConst aops.propTy) (mkConst instNm)
  | none => mkConst nm

initialize arrayOpsExt : SimplePersistentEnvExtension ArrayOps (Array ArrayOps) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun arr entry =>
      if arr.any (fun e => e.propTy == entry.propTy) then arr else arr.push entry
    addImportedFn := fun arrays =>
      arrays.foldl (init := #[]) fun acc a =>
        a.foldl (init := acc) fun acc2 e =>
          if acc2.any (fun x => x.propTy == e.propTy) then acc2 else acc2.push e
  }

/-- Register an `ArrayOps` backend for `ptsTo_array_focus` and `ptsTo_array_unfocus`. -/
def registerArrayOps (aops : ArrayOps) : CoreM Unit :=
  modifyEnv (arrayOpsExt.addEntry · aops)

/-- Look up the `ArrayOps` entry registered for `propTy`. -/
def findArrayOpsForProp? (propTy : Name) : CoreM (Option ArrayOps) := do
  return (arrayOpsExt.getState (← getEnv)).find? (fun a => a.propTy == propTy)

/-- Detect both `SepOpsNames` and its paired `ArrayOps` for a goal type. -/
def detectArrayOpsForGoal? (goalTy : Expr) : MetaM (Option (SepOpsNames × ArrayOps)) := do
  let some ops ← detectSepOpsForGoal? goalTy | return none
  let some aops ← findArrayOpsForProp? ops.propTy | return none
  return some (ops, aops)

def bv64Ty : Expr := FocusImpl.bv64Ty
def bv8Ty : Expr := FocusImpl.bv8Ty
def listBv8Ty : Expr := FocusImpl.listBv8Ty

def evalNatClosed? (e : Expr) : MetaM (Option Nat) :=
  FocusImpl.evalNatClosed? e

inductive ArrayAtomView where
  | upward (elemTy base dq stride encode xs : Expr)
  | downward (elemTy topPtr dq stride encode xs : Expr)
  | generic (elemTy addrOf dq encode startIdx xs : Expr)

/-- Parse `PtsToArray`, `PtsToArrayBelow`, `PtsToArrayAt`, or scalar `abbrev` wrappers under `aops`. -/
partial def asPtsToArrayViewOps? (e : Expr) (aops : ArrayOps) : MetaM (Option ArrayAtomView) := do
  let c := (← instantiateMVars e).cleanupAnnotations
  let off := if aops.ipmInst?.isSome then 2 else 0
  if c.isAppOfArity aops.ptsToArray (6 + off) &&
     (off == 0 || (c.getArg! 0).cleanupAnnotations.isConstOf aops.propTy) then
    return some (.upward (c.getArg! (0 + off)) (c.getArg! (1 + off)) (c.getArg! (2 + off))
      (c.getArg! (3 + off)) (c.getArg! (4 + off)) (c.getArg! (5 + off)))
  if c.isAppOfArity aops.ptsToArrayBelow (6 + off) &&
     (off == 0 || (c.getArg! 0).cleanupAnnotations.isConstOf aops.propTy) then
    return some (.downward (c.getArg! (0 + off)) (c.getArg! (1 + off)) (c.getArg! (2 + off))
      (c.getArg! (3 + off)) (c.getArg! (4 + off)) (c.getArg! (5 + off)))
  if c.isAppOfArity aops.ptsToArrayAt (6 + off) &&
     (off == 0 || (c.getArg! 0).cleanupAnnotations.isConstOf aops.propTy) then
    return some (.generic (c.getArg! (0 + off)) (c.getArg! (1 + off)) (c.getArg! (2 + off))
      (c.getArg! (3 + off)) (c.getArg! (4 + off)) (c.getArg! (5 + off)))
  if let some nm := c.getAppFn.constName? then
    if aops.extraArrayAbbrevs.contains nm then
      if let some u ← unfoldDefinition? c then
        return (← asPtsToArrayViewOps? u aops)
  return none

/-- Parse `PtsToArrayHole` under `aops`, returning `(elemTy, addrOf, dq, encode, startIdx, xs, idxExpr)`. -/
def asPtsToArrayHoleOps? (e : Expr) (aops : ArrayOps) :
    Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr) :=
  let c := e.cleanupAnnotations
  let off := if aops.ipmInst?.isSome then 2 else 0
  if c.isAppOfArity aops.ptsToArrayHole (7 + off) &&
     (off == 0 || (c.getArg! 0).cleanupAnnotations.isConstOf aops.propTy) then
    some (c.getArg! (0 + off), c.getArg! (1 + off), c.getArg! (2 + off),
      c.getArg! (3 + off), c.getArg! (4 + off), c.getArg! (5 + off), c.getArg! (6 + off))
  else
    none

/-- Compute clean slot address `(slotAddr, hAddr)` for upward arrays when constants fold. -/
def mkUpwardSlotAddr (base stride idxExpr : Expr) : MetaM (Expr × Expr) := do
  let rawOff ← mkAppM ``HMul.hMul #[stride, idxExpr]
  let rawAddr ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) rawOff]
  if let (some sN, some iN) := (← evalNatClosed? stride, ← evalNatClosed? idxExpr) then
    let prodN := sN * iN
    if prodN == 0 then
      let hZero : Expr ← do
        let eqTy ← mkEq base rawAddr
        let m ← mkFreshExprSyntheticOpaqueMVar eqTy
        let simpNames := #[``Nat.mul_zero, ``Nat.zero_mul, ``array_bv64_ofNat_zero, ``BitVec.add_zero]
        let mut thms : SimpTheorems := {}
        for nm in simpNames do thms ← thms.addConst nm
        let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[thms])
        let (res?, _) ← simpGoal m.mvarId! ctx
        match res? with
        | none => Pure.pure (← instantiateMVars m)
        | some _ => Pure.pure (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty rawAddr)
      if (← isDefEq (← inferType hZero) (← mkEq base rawAddr)) then
        return (base, hZero)
    else
      let cleanAddr ← mkAppM ``HAdd.hAdd
        #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit prodN)]
      let hRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty cleanAddr
      return (cleanAddr, hRefl)
  return (rawAddr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty rawAddr)

/-- Compute clean slot address `(slotAddr, hAddr)` for downward arrays when constants fold. -/
def mkDownwardSlotAddr (topPtr stride idxExpr : Expr) : MetaM (Expr × Expr) := do
  let idxPlus1 ← mkAppM ``HAdd.hAdd #[idxExpr, mkNatLit 1]
  let rawOff ← mkAppM ``HMul.hMul #[stride, idxPlus1]
  let rawAddr ← mkAppM ``HSub.hSub #[topPtr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) rawOff]
  if let (some sN, some iN) := (← evalNatClosed? stride, ← evalNatClosed? idxExpr) then
    let prodN := sN * (iN + 1)
    let cleanAddr ← mkAppM ``HSub.hSub
      #[topPtr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit prodN)]
    let hRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty cleanAddr
    return (cleanAddr, hRefl)
  return (rawAddr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty rawAddr)

/-- Prove `candAddr = targetAddr` across affine `BitVec 64` forms (`top - (i <<< 4) - 16`, etc.). -/
def proveSlotAddrEq? (candAddr targetAddr : Expr) : MetaM (Option Expr) := do
  let s0 ← saveState
  if (← isDefEq candAddr targetAddr) then
    return some (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Ty candAddr)
  restoreState s0
  let eqTy ← mkEq candAddr targetAddr
  let m ← mkFreshExprSyntheticOpaqueMVar eqTy
  let simpNames := #[
    ``arrayBelow_addr_add_neg, ``arrayBelow_addr_step, ``arrayBelow_addr_add_stride,
    ``arrayBelow_addr_shl4_step, ``arrayBelow_addr_shl3_step,
    ``BitVec.add_zero, ``BitVec.zero_add, ``BitVec.sub_zero,
    ``BitVec.add_assoc, ``BitVec.ofNat_add, ``array_bv64_ofNat_zero,
    ``Nat.zero_add, ``Nat.add_zero, ``Nat.mul_zero, ``Nat.zero_mul, ``Nat.mul_one, ``Nat.one_mul
  ]
  let mut thms : SimpTheorems := {}
  for nm in simpNames do
    thms ← thms.addConst nm
  let ctx ← Simp.mkContext (config := { decide := true, arith := true }) (simpTheorems := #[thms])
  let s1 ← saveState
  try
    let (res?, _) ← simpGoal m.mvarId! ctx
    match res? with
    | none => return some (← instantiateMVars m)
    | some (_, g') =>
      if (← SepTacImpl.tryCloseSideObligation g').isNone then
        return some (← instantiateMVars m)
      restoreState s1
  catch _ =>
    restoreState s1
  let m2 ← mkFreshExprSyntheticOpaqueMVar eqTy
  if (← SepTacImpl.tryCloseSideObligation m2.mvarId!).isNone then
    return some (← instantiateMVars m2)
  return none

/-- Extract concrete `k`-th element if `xs` is a syntactic `List.cons` spine of length `> k`. -/
partial def extractConcreteListElem? (xs : Expr) (k : Nat) : Option Expr :=
  let c := xs.cleanupAnnotations
  if c.isAppOfArity ``List.cons 3 then
    if k == 0 then some (c.getArg! 1)
    else extractConcreteListElem? (c.getArg! 2) (k - 1)
  else
    none

/-- Core implementation of `ptsTo_array_focus i [base]`. -/
def ptsToArrayFocusCore (mvarId : MVarId) (idxExpr : Expr) (baseFilter? : Option Expr) :
    MetaM (List MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let some (ops, aops) ← detectArrayOpsForGoal? goalTy
      | throwError "ptsTo_array_focus: expected a `Reaches`, `Entails` (`⊢`), or `SepProp` equality goal"
    let some preExpr := FocusImpl.getGoalSpatialPreOps? goalTy ops
      | throwError "ptsTo_array_focus: expected a `Reaches`, `Entails` (`⊢`), or `SepProp` equality goal"
    let flat ← flattenSepConjOps preExpr ops
    let mut hit? : Option ArrayAtomView := none
    for atom in flat.atoms do
      if hit?.isNone then
        if let some v ← asPtsToArrayViewOps? atom aops then
          let ok ← match baseFilter?, v with
            | none, _ => Pure.pure true
            | some bf, .upward _ b _ _ _ _ => SepTacImpl.matchSubexprControlled b bf
            | some bf, .downward _ t _ _ _ _ => SepTacImpl.matchSubexprControlled t bf
            | some bf, .generic _ af _ _ _ _ => SepTacImpl.matchSubexprControlled af bf
          if ok then
            hit? := some v
    let some view := hit?
      | throwError "ptsTo_array_focus: no matching `PtsToArray` / `PtsToArrayBelow` / `PtsToArrayAt` found in spatial precondition"
    match view with
    | .upward elemTy base dq stride encode xs =>
      let uLvl ← getDecLevel elemTy
      let lenExpr := mkApp2 (mkConst ``List.length [uLvl]) elemTy xs
      let hiTy ← mkAppM ``LT.lt #[idxExpr, lenExpr]
      let mHi ← mkFreshExprSyntheticOpaqueMVar hiTy `hi
      let sg? ← SepTacImpl.tryCloseSideObligation mHi.mvarId!
      let hiPrf ← instantiateMVars mHi
      let (slotAddr, hAddr) ← mkUpwardSlotAddr base stride idxExpr
      let prf ← do
        if let some k ← evalNatClosed? idxExpr then
          if let some elemK := extractConcreteListElem? xs k then
            let bsK := encode.app elemK
            let getElemE := mkApp4 (mkConst ``arrayListGetElem [uLvl]) elemTy xs idxExpr hiPrf
            let eqTy ← mkEq bsK (encode.app getElemE)
            let hBs ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8Ty bsK) eqTy
            Pure.pure (mkAppN (aops.mkComb aops.ptsToArrayFocusEqBs)
              #[elemTy, base, slotAddr, dq, stride, encode, xs, idxExpr, bsK, hiPrf, hAddr, hBs])
          else
            Pure.pure (mkAppN (aops.mkComb aops.ptsToArrayFocusEq)
              #[elemTy, base, slotAddr, dq, stride, encode, xs, idxExpr, hiPrf, hAddr])
        else
          Pure.pure (mkAppN (aops.mkComb aops.ptsToArrayFocusEq)
            #[elemTy, base, slotAddr, dq, stride, encode, xs, idxExpr, hiPrf, hAddr])
      let gs ← sepRwStepCore mvarId prf
      return gs ++ sg?.toList
    | .downward elemTy topPtr dq stride encode xs =>
      let uLvl ← getDecLevel elemTy
      let lenExpr := mkApp2 (mkConst ``List.length [uLvl]) elemTy xs
      let hiTy ← mkAppM ``LT.lt #[idxExpr, lenExpr]
      let mHi ← mkFreshExprSyntheticOpaqueMVar hiTy `hi
      let sg? ← SepTacImpl.tryCloseSideObligation mHi.mvarId!
      let hiPrf ← instantiateMVars mHi
      let (slotAddr, hAddr) ← mkDownwardSlotAddr topPtr stride idxExpr
      let prf ← do
        if let some k ← evalNatClosed? idxExpr then
          if let some elemK := extractConcreteListElem? xs k then
            let bsK := encode.app elemK
            let getElemE := mkApp4 (mkConst ``arrayListGetElem [uLvl]) elemTy xs idxExpr hiPrf
            let eqTy ← mkEq bsK (encode.app getElemE)
            let hBs ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8Ty bsK) eqTy
            Pure.pure (mkAppN (aops.mkComb aops.ptsToArrayBelowFocusEqBs)
              #[elemTy, topPtr, slotAddr, dq, stride, encode, xs, idxExpr, bsK, hiPrf, hAddr, hBs])
          else
            Pure.pure (mkAppN (aops.mkComb aops.ptsToArrayBelowFocusEq)
              #[elemTy, topPtr, slotAddr, dq, stride, encode, xs, idxExpr, hiPrf, hAddr])
        else
          Pure.pure (mkAppN (aops.mkComb aops.ptsToArrayBelowFocusEq)
            #[elemTy, topPtr, slotAddr, dq, stride, encode, xs, idxExpr, hiPrf, hAddr])
      let gs ← sepRwStepCore mvarId prf
      return gs ++ sg?.toList
    | .generic elemTy addrOf dq encode startIdx xs =>
      let uLvl ← getDecLevel elemTy
      let lenExpr := mkApp2 (mkConst ``List.length [uLvl]) elemTy xs
      let hiTy ← mkAppM ``LT.lt #[idxExpr, lenExpr]
      let mHi ← mkFreshExprSyntheticOpaqueMVar hiTy `hi
      let sg? ← SepTacImpl.tryCloseSideObligation mHi.mvarId!
      let hiPrf ← instantiateMVars mHi
      let prf := mkAppN (aops.mkComb aops.ptsToArrayAtFocusEq)
        #[elemTy, addrOf, dq, encode, startIdx, xs, idxExpr, hiPrf]
      let gs ← sepRwStepCore mvarId prf
      return gs ++ sg?.toList

/-- Recognize `addrOf` lambda shapes produced by `PtsToArray` vs `PtsToArrayBelow`. -/
inductive HoleKind where
  | upward (base stride : Expr)
  | downward (topPtr stride : Expr)
  | generic

def classifyHoleAddrOf (addrOf startIdx : Expr) : MetaM HoleKind := do
  if (← evalNatClosed? startIdx) != some 0 then
    return .generic
  let c := (← instantiateMVars addrOf).cleanupAnnotations
  let .lam _ _ body _ := c | return .generic
  let bc := body.cleanupAnnotations
  -- Upward: `fun j => base + BitVec.ofNat 64 (stride * j)`
  if bc.isAppOfArity ``HAdd.hAdd 6 then
    let base := bc.getArg! 4
    let rhs := (bc.getArg! 5).cleanupAnnotations
    if !base.hasLooseBVars && rhs.isAppOfArity ``BitVec.ofNat 2 then
      let mulE := (rhs.getArg! 1).cleanupAnnotations
      if mulE.isAppOfArity ``HMul.hMul 6 then
        let stride := mulE.getArg! 4
        let idxBv := (mulE.getArg! 5).cleanupAnnotations
        if !stride.hasLooseBVars && idxBv == .bvar 0 then
          return .upward base stride
  -- Downward: `fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1))`
  if bc.isAppOfArity ``HSub.hSub 6 then
    let topPtr := bc.getArg! 4
    let rhs := (bc.getArg! 5).cleanupAnnotations
    if !topPtr.hasLooseBVars && rhs.isAppOfArity ``BitVec.ofNat 2 then
      let mulE := (rhs.getArg! 1).cleanupAnnotations
      if mulE.isAppOfArity ``HMul.hMul 6 then
        let stride := mulE.getArg! 4
        let addE := (mulE.getArg! 5).cleanupAnnotations
        if !stride.hasLooseBVars && addE.isAppOfArity ``HAdd.hAdd 6 then
          if (addE.getArg! 4).cleanupAnnotations == .bvar 0 &&
             SepTacImpl.asNatLitVal? (addE.getArg! 5) == some 1 then
            return .downward topPtr stride
  return .generic

/-- Try solving `encode ?v = patchBs` cleanly (handling `leBytes64`, `leBytes128`, `encodeU64Pair`,
    and general `isDefEq`). -/
def solveEncodedValue? (elemTy encode patchBs : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let vMVar ← mkFreshExprMVar elemTy
  let encApp := (encode.app vMVar).cleanupAnnotations
  let s0 ← saveState
  if (← isDefEq encApp patchBs) then
    let vInst ← instantiateMVars vMVar
    if !vInst.hasExprMVar then
      let eqTy ← mkEq patchBs (encode.app vInst)
      let hRefl ← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8Ty patchBs) eqTy
      return some (vInst, hRefl)
  restoreState s0
  -- Specialize `encodeU64Pair (lo, hi) = leBytes64 lo ++ leBytes64 hi`
  let pc := patchBs.cleanupAnnotations
  if encode.cleanupAnnotations.isConstOf ``encodeU64Pair &&
     pc.isAppOfArity ``HAppend.hAppend 6 then
    let a := (pc.getArg! 4).cleanupAnnotations
    let b := (pc.getArg! 5).cleanupAnnotations
    if a.isAppOfArity ``AsmCore.leBytes64 1 && b.isAppOfArity ``AsmCore.leBytes64 1 then
      let pairVal ← mkAppM ``Prod.mk #[a.getArg! 0, b.getArg! 0]
      if (← isDefEq (← inferType pairVal) elemTy) then
        let eqTy ← mkEq patchBs (encode.app pairVal)
        let hRefl ← mkExpectedTypeHint
          (mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8Ty patchBs) eqTy
        return some (pairVal, hRefl)
  -- Specialize `AsmCore.leBytes128 (hi ++ lo) = AsmCore.leBytes64 lo ++ AsmCore.leBytes64 hi`
  if encode.cleanupAnnotations.isConstOf ``AsmCore.leBytes128 &&
     pc.isAppOfArity ``HAppend.hAppend 6 then
    let a := (pc.getArg! 4).cleanupAnnotations
    let b := (pc.getArg! 5).cleanupAnnotations
    if a.isAppOfArity ``AsmCore.leBytes64 1 && b.isAppOfArity ``AsmCore.leBytes64 1 then
      let lo := a.getArg! 0
      let hi := b.getArg! 0
      let qVal ← mkAppM ``HAppend.hAppend #[hi, lo]
      let hEqSymm ← mkEqSymm (mkApp2 (mkConst ``array_leBytes128_append64) hi lo)
      return some (qVal, hEqSymm)
  return none

/-- Core implementation of `ptsTo_array_unfocus [base]`. -/
def ptsToArrayUnfocusCore (mvarId : MVarId) (baseFilter? : Option Expr) :
    MetaM (List MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let some (ops, aops) ← detectArrayOpsForGoal? goalTy
      | throwError "ptsTo_array_unfocus: expected a `Reaches` or `Entails` (`⊢`) goal"
    let some preExpr := FocusImpl.getGoalSpatialPreOps? goalTy ops
      | throwError "ptsTo_array_unfocus: expected a `Reaches` or `Entails` (`⊢`) goal"
    let flat ← flattenSepConjOps preExpr ops
    let mut holeHit? : Option (Nat × Expr × Expr × Expr × Expr × Expr × Expr × Expr × HoleKind) := none
    for i in [0 : flat.atoms.size] do
      if holeHit?.isNone then
        if let some (elemTy, addrOf, dq, encode, startIdx, xs, idxExpr) :=
            asPtsToArrayHoleOps? flat.atoms[i]! aops then
          let hk ← classifyHoleAddrOf addrOf startIdx
          let ok ← match baseFilter?, hk with
            | none, _ => Pure.pure true
            | some bf, .upward b _ => SepTacImpl.matchSubexprControlled b bf
            | some bf, .downward t _ => SepTacImpl.matchSubexprControlled t bf
            | some bf, .generic => SepTacImpl.matchSubexprControlled addrOf bf
          if ok then
            holeHit? := some (i, elemTy, addrOf, dq, encode, startIdx, xs, idxExpr, hk)
    let some (holeIdx, elemTy, addrOf, dq, encode, startIdx, xs, idxExpr, hk) := holeHit?
      | throwError "ptsTo_array_unfocus: no matching `PtsToArrayHole` found in spatial precondition"
    let expectedAddr ← match hk with
      | .upward base stride =>
        mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64)
          (← mkAppM ``HMul.hMul #[stride, idxExpr])]
      | .downward topPtr stride =>
        mkAppM ``HSub.hSub #[topPtr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64)
          (← mkAppM ``HMul.hMul #[stride, ← mkAppM ``HAdd.hAdd #[idxExpr, mkNatLit 1]])]
      | .generic =>
        Pure.pure (addrOf.beta #[← mkAppM ``HAdd.hAdd #[startIdx, idxExpr]])
    let mut ptsHit? : Option (Expr × Expr × Expr) := none
    for j in [0 : flat.atoms.size] do
      if j != holeIdx && ptsHit?.isNone then
        if let some (candAddr, dqCand, patchBs) := SepTacImpl.asPtsToOps? flat.atoms[j]! ops then
          if (← SepTacImpl.matchSubexprControlled dqCand dq) then
            if let some hAddr ← proveSlotAddrEq? candAddr expectedAddr then
              ptsHit? := some (candAddr, patchBs, hAddr)
    let some (slotAddr, patchBs, hAddr) := ptsHit?
      | throwError "ptsTo_array_unfocus: no `ptsTo` atom found at `{expectedAddr}` matching array hole"
    let uLvl ← getDecLevel elemTy
    let lenExpr := mkApp2 (mkConst ``List.length [uLvl]) elemTy xs
    let hiTy ← mkAppM ``LT.lt #[idxExpr, lenExpr]
    let roLam? ← withLocalDeclD `hi hiTy fun hiVar => do
      let getElemExpr := mkApp4 (mkConst ``arrayListGetElem [uLvl]) elemTy xs idxExpr hiVar
      let origBs := encode.app getElemExpr
      let s ← saveState
      if (← isDefEq patchBs origBs) then
        let eqTy ← mkEq patchBs origBs
        let hEq ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8Ty patchBs) eqTy
        return some (← mkLambdaFVars #[hiVar] hEq)
      restoreState s
      return none
    if let some hBsRo := roLam? then
      let prf := match hk with
        | .upward base stride =>
          mkAppN (aops.mkComb aops.ptsToArrayUnfocusRo)
            #[elemTy, base, slotAddr, dq, stride, encode, xs, idxExpr, patchBs, hAddr, hBsRo]
        | .downward topPtr stride =>
          mkAppN (aops.mkComb aops.ptsToArrayBelowUnfocusRo)
            #[elemTy, topPtr, slotAddr, dq, stride, encode, xs, idxExpr, patchBs, hAddr, hBsRo]
        | .generic =>
          mkAppN (aops.mkComb aops.ptsToArrayHoleUnfocusRo)
            #[elemTy, addrOf, dq, encode, startIdx, xs, idxExpr, slotAddr, patchBs, hAddr, hBsRo]
      return (← sepRwStepCore mvarId prf)
    let some (vVal, hBsSet) ← solveEncodedValue? elemTy encode patchBs
      | throwError "ptsTo_array_unfocus: could not match slot bytes `{patchBs}` as `{encode} v`"
    let prf := match hk with
      | .upward base stride =>
        mkAppN (aops.mkComb aops.ptsToArrayUnfocusSet)
          #[elemTy, base, slotAddr, dq, stride, encode, xs, idxExpr, vVal, patchBs, hAddr, hBsSet]
      | .downward topPtr stride =>
        mkAppN (aops.mkComb aops.ptsToArrayBelowUnfocusSet)
          #[elemTy, topPtr, slotAddr, dq, stride, encode, xs, idxExpr, vVal, patchBs, hAddr, hBsSet]
      | .generic =>
        mkAppN (aops.mkComb aops.ptsToArrayHoleUnfocusSet)
          #[elemTy, addrOf, dq, encode, startIdx, xs, idxExpr, vVal, slotAddr, patchBs, hAddr, hBsSet]
    sepRwStepCore mvarId prf

end AtomSep.ArrayTacImpl

namespace AtomSep

open Lean Elab Tactic

/-- `ptsTo_array_focus <i> [<baseOrTop>]` focuses element `i : Nat` out of a structured strided
    array predicate (`PtsToArray`, `PtsToU64Array`, `PtsToU32Array`, `PtsToQ128Array`,
    `PtsToU64PairArray`, `PtsToArrayBelow`, `PtsTo*ArrayBelow`, or `PtsToArrayAt`) in a `Reaches`
    or `⊢` precondition, producing `ptsTo slotAddr dq (encode xs[i]) ∗ PtsToArrayHole ... xs i`.
    Discharges `i < xs.length` automatically when available in context, or opens a bound subgoal;
    optional `<baseOrTop>` disambiguates when multiple arrays are present.

    **Pitfall:** Requires a `PtsToArray` / `PtsTo*Array` / `PtsToArrayBelow` / `PtsToArrayAt`
    atom — it does **not** work on raw `ptsTo addr dq bytes` byte slices (use `ptsTo_focus` and
    `ptsTo_unfocus` for raw `ptsTo` byte windows). -/
syntax (name := ptsToArrayFocusTac) "ptsTo_array_focus " colGt term:max (ppSpace colGt term:max)? : tactic

/-- `ptsTo_array_unfocus [<baseOrTop>]` folds a focused element `ptsTo` (or `ptsToU*`) and its
    matching `PtsToArrayHole` back into `PtsToArray` / `PtsToArrayBelow` / `PtsToArrayAt`,
    restoring `xs` when unchanged or updating to `xs.set i v'` by inverting standard element
    encoders (`leBytes64`, `leBytes128`, `encodeU64Pair`, etc.).

    **Pitfall:** Pairs only with `ptsTo_array_focus` (`PtsToArrayHole`); to close a raw byte-slice
    zipper (`PtsToFocusedRest`) opened by `ptsTo_focus`, use `ptsTo_unfocus` instead. -/
syntax (name := ptsToArrayUnfocusTac) "ptsTo_array_unfocus" (ppSpace colGt term:max)? : tactic

@[tactic ptsToArrayFocusTac]
def evalPtsToArrayFocus : Tactic := fun stx => do
  match stx with
  | `(tactic| ptsTo_array_focus $iStx) =>
    withMainContext do
      let idxE ← elabTermEnsuringType iStx (mkConst ``Nat)
      let gs ← ArrayTacImpl.ptsToArrayFocusCore (← getMainGoal) idxE none
      replaceMainGoal gs
  | `(tactic| ptsTo_array_focus $iStx $baseStx) =>
    withMainContext do
      let idxE ← elabTermEnsuringType iStx (mkConst ``Nat)
      let baseE ← elabTerm baseStx none
      let gs ← ArrayTacImpl.ptsToArrayFocusCore (← getMainGoal) idxE (some baseE)
      replaceMainGoal gs
  | _ => throwUnsupportedSyntax

@[tactic ptsToArrayUnfocusTac]
def evalPtsToArrayUnfocus : Tactic := fun stx => do
  match stx with
  | `(tactic| ptsTo_array_unfocus) =>
    withMainContext do
      let gs ← ArrayTacImpl.ptsToArrayUnfocusCore (← getMainGoal) none
      replaceMainGoal gs
  | `(tactic| ptsTo_array_unfocus $baseStx) =>
    withMainContext do
      let baseE ← elabTerm baseStx none
      let gs ← ArrayTacImpl.ptsToArrayUnfocusCore (← getMainGoal) (some baseE)
      replaceMainGoal gs
  | _ => throwUnsupportedSyntax

end AtomSep

end
