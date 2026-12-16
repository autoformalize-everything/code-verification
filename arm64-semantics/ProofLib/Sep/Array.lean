/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure.Bytes
public import ProofLib.Logic.Hoare
public import ProofLib.Sep.Tactics
public import ProofLib.Sep.ArrayCore
import ProofLib.IPM.Arm64
public meta import Lean
public meta import ProofLib.Pure.Bytes
public meta import ProofLib.Logic.Hoare
public meta import ProofLib.Sep.Tactics
public meta import ProofLib.Sep.ArrayCore

/-!
# Upward & Downward Indexed Array Combinators for AArch64 (`ProofLib.Sep.Array`)

- **Layer / Role**: Untrusted AArch64 separation-logic backend (`ProofLib:Proof`).
- **Purpose**: Specializes the architecture-neutral strided array combinators from
  `ProofLib.Sep.ArrayCore` to `AtomSep.SepProp` (`PtsToArrayAt`, `PtsToArray`, `PtsToArrayBelow`,
  scalar `abbrev`s, `SepPersistent` and `SepNoStop` instances) and registers `carbonArrayOps`
  for `ptsTo_array_focus` / `ptsTo_array_unfocus`.
-/

public section

namespace AtomSep

/-! ## Core Indexed Array & Hole Combinators -/

/-- Spatial array over `xs` whose `(startIdx + k)`-th element lives at `addrOf (startIdx + k)`. -/
@[expose] def PtsToArrayAt {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) : List α → SepProp
  | [] => emp
  | x :: xs =>
      ptsTo (addrOf startIdx) dq (encode x) ∗
      PtsToArrayAt addrOf dq encode (startIdx + 1) xs

/-- Auxiliary spatial array context with relative index `relIdx` removed. -/
@[expose] def PtsToArrayHoleAux {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) : List α → Nat → SepProp
  | [], _ => emp
  | _ :: xs, 0 => PtsToArrayAt addrOf dq encode (startIdx + 1) xs
  | x :: xs, i + 1 =>
      ptsTo (addrOf startIdx) dq (encode x) ∗
      PtsToArrayHoleAux addrOf dq encode (startIdx + 1) xs i

/-- Spatial array hole left behind when focusing relative element `i < xs.length` of
    `PtsToArrayAt addrOf dq encode startIdx xs`. -/
@[expose] def PtsToArrayHole {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) : SepProp :=
  ⌜i < xs.length⌝ ∗ PtsToArrayHoleAux addrOf dq encode startIdx xs i

/-- Upward-strided spatial array starting at `base`, placing element `i` at
    `base + BitVec.ofNat 64 (stride * i)`. -/
@[expose] def PtsToArray {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) : SepProp :=
  PtsToArrayAt (fun i => base + BitVec.ofNat 64 (stride * i)) dq encode 0 xs

/-- Downward-strided spatial array below `topPtr`, placing element `i` at
    `topPtr - BitVec.ofNat 64 (stride * (i + 1))`. -/
@[expose] def PtsToArrayBelow {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) : SepProp :=
  PtsToArrayAt (fun i => topPtr - BitVec.ofNat 64 (stride * (i + 1))) dq encode 0 xs

/-- Upward-indexed array of 64-bit little-endian words (`stride = 8`). -/
abbrev PtsToU64Array (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) : SepProp :=
  PtsToArray base dq 8 AsmCore.leBytes64 xs

/-- Downward-indexed array of 64-bit little-endian words (`stride = 8`) below `topPtr`. -/
abbrev PtsToU64ArrayBelow (topPtr : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 64)) : SepProp :=
  PtsToArrayBelow topPtr dq 8 AsmCore.leBytes64 xs

/-- Upward-indexed array of 128-bit little-endian SIMD/quad words (`stride = 16`). -/
abbrev PtsToQ128Array (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 128)) : SepProp :=
  PtsToArray base dq 16 AsmCore.leBytes128 xs

/-- Downward-indexed array of 128-bit little-endian SIMD/quad words (`stride = 16`) below `topPtr`. -/
abbrev PtsToQ128ArrayBelow (topPtr : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 128)) : SepProp :=
  PtsToArrayBelow topPtr dq 16 AsmCore.leBytes128 xs

/-- Upward-indexed array of 16-byte `(BitVec 64 × BitVec 64)` pairs (`stride = 16`). -/
abbrev PtsToU64PairArray (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 64 × BitVec 64)) : SepProp :=
  PtsToArray base dq 16 encodeU64Pair xs

/-- Downward-indexed array of 16-byte `(BitVec 64 × BitVec 64)` pairs (`stride = 16`) below `topPtr`. -/
abbrev PtsToU64PairArrayBelow (topPtr : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 64 × BitVec 64)) : SepProp :=
  PtsToArrayBelow topPtr dq 16 encodeU64Pair xs

private theorem PtsToArrayAt_eq_G {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) :
    PtsToArrayAt addrOf dq encode startIdx xs =
      PtsToArrayAtG (Prop_ := SepProp) addrOf dq encode startIdx xs := by
  induction xs generalizing startIdx with
  | nil => rfl
  | cons x xs ih =>
    simp only [PtsToArrayAt, PtsToArrayAtG]
    exact congrArg (sepConj (ptsTo (addrOf startIdx) dq (encode x))) (ih (startIdx + 1))

private theorem PtsToArrayHoleAux_eq_G {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) :
    PtsToArrayHoleAux addrOf dq encode startIdx xs i =
      PtsToArrayHoleAuxG (Prop_ := SepProp) addrOf dq encode startIdx xs i := by
  induction xs generalizing startIdx i with
  | nil => simp only [PtsToArrayHoleAux, PtsToArrayHoleAuxG]; rfl
  | cons x xs ih =>
    cases i with
    | zero => exact PtsToArrayAt_eq_G addrOf dq encode (startIdx + 1) xs
    | succ j =>
      simp only [PtsToArrayHoleAux, PtsToArrayHoleAuxG]
      exact congrArg (sepConj (ptsTo (addrOf startIdx) dq (encode x))) (ih (startIdx + 1) j)

private theorem PtsToArrayHole_eq_G {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) :
    PtsToArrayHole addrOf dq encode startIdx xs i =
      PtsToArrayHoleG (Prop_ := SepProp) addrOf dq encode startIdx xs i :=
  congrArg (sepConj ⌜i < xs.length⌝) (PtsToArrayHoleAux_eq_G addrOf dq encode startIdx xs i)

private theorem PtsToArray_eq_G {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) :
    PtsToArray base dq stride encode xs =
      PtsToArrayG (Prop_ := SepProp) base dq stride encode xs :=
  PtsToArrayAt_eq_G (fun i => base + BitVec.ofNat 64 (stride * i)) dq encode 0 xs

private theorem PtsToArrayBelow_eq_G {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) :
    PtsToArrayBelow topPtr dq stride encode xs =
      PtsToArrayBelowG (Prop_ := SepProp) topPtr dq stride encode xs :=
  PtsToArrayAt_eq_G (fun i => topPtr - BitVec.ofNat 64 (stride * (i + 1))) dq encode 0 xs

/-! ## Persistence & `SepNoStop` Instances -/

/-- Read-only `.discarded` `PtsToArrayAt` is persistent (`SepPersistent`). -/
instance instSepPersistentPtsToArrayAt {α : Type} (addrOf : Nat → BitVec 64)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) :
    SepPersistent (PtsToArrayAt addrOf .discarded encode startIdx xs) := by
  rw [PtsToArrayAt_eq_G]
  exact (instIsPersistentPtsToArrayAtG (Prop_ := SepProp) addrOf encode startIdx xs).persistent

/-- Read-only `.discarded` `PtsToArrayHoleAux` is persistent (`SepPersistent`). -/
instance instSepPersistentPtsToArrayHoleAux {α : Type} (addrOf : Nat → BitVec 64)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) :
    SepPersistent (PtsToArrayHoleAux addrOf .discarded encode startIdx xs i) := by
  rw [PtsToArrayHoleAux_eq_G]
  exact (instIsPersistentPtsToArrayHoleAuxG (Prop_ := SepProp) addrOf encode startIdx xs i).persistent

/-- Read-only `.discarded` `PtsToArrayHole` is persistent (`SepPersistent`). -/
instance instSepPersistentPtsToArrayHole {α : Type} (addrOf : Nat → BitVec 64)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) :
    SepPersistent (PtsToArrayHole addrOf .discarded encode startIdx xs i) := by
  rw [PtsToArrayHole_eq_G]
  exact (instIsPersistentPtsToArrayHoleG (Prop_ := SepProp) addrOf encode startIdx xs i).persistent

/-- Read-only `.discarded` upward `PtsToArray` is persistent (`SepPersistent`). -/
instance instSepPersistentPtsToArray {α : Type} (base : BitVec 64) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) :
    SepPersistent (PtsToArray base .discarded stride encode xs) := by
  unfold PtsToArray
  infer_instance

/-- Read-only `.discarded` downward `PtsToArrayBelow` is persistent (`SepPersistent`). -/
instance instSepPersistentPtsToArrayBelow {α : Type} (topPtr : BitVec 64) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) :
    SepPersistent (PtsToArrayBelow topPtr .discarded stride encode xs) := by
  unfold PtsToArrayBelow
  infer_instance

/-- `SepNoStop` instance for `PtsToArrayAt`. -/
instance instSepNoStopPtsToArrayAt {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) :
    SepNoStop (PtsToArrayAt addrOf dq encode startIdx xs) := by
  induction xs generalizing startIdx with
  | nil => unfold PtsToArrayAt; infer_instance
  | cons x xs ih => unfold PtsToArrayAt; have _ := ih (startIdx + 1); infer_instance

/-- `SepNoStop` instance for `PtsToArrayHoleAux`. -/
instance instSepNoStopPtsToArrayHoleAux {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) :
    SepNoStop (PtsToArrayHoleAux addrOf dq encode startIdx xs i) := by
  induction xs generalizing startIdx i with
  | nil => unfold PtsToArrayHoleAux; infer_instance
  | cons x xs ih =>
    cases i with
    | zero => unfold PtsToArrayHoleAux; infer_instance
    | succ j => unfold PtsToArrayHoleAux; have _ := ih (startIdx + 1) j; infer_instance

/-- `SepNoStop` instance for `PtsToArrayHole`. -/
instance instSepNoStopPtsToArrayHole {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) :
    SepNoStop (PtsToArrayHole addrOf dq encode startIdx xs i) := by
  unfold PtsToArrayHole; infer_instance

/-- `SepNoStop` instance for `PtsToArray`. -/
instance instSepNoStopPtsToArray {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) :
    SepNoStop (PtsToArray base dq stride encode xs) := by
  unfold PtsToArray; infer_instance

/-- `SepNoStop` instance for `PtsToArrayBelow`. -/
instance instSepNoStopPtsToArrayBelow {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs : List α) :
    SepNoStop (PtsToArrayBelow topPtr dq stride encode xs) := by
  unfold PtsToArrayBelow; infer_instance

/-! ## Zero-Wraparound Focus, Unfocus, & Update Equations -/

/-- Address-function extensionality for `PtsToArrayAt`: equal slot addresses over `k < xs.length` give equal `SepProp`s. -/
theorem PtsToArrayAt_ext_addr {α : Type} {f g : Nat → BitVec 64} {dq : Dfrac}
    {encode : α → List (BitVec 8)} {s1 s2 : Nat} {xs : List α}
    (hfg : ∀ k, k < xs.length → f (s1 + k) = g (s2 + k)) :
    PtsToArrayAt f dq encode s1 xs = PtsToArrayAt g dq encode s2 xs := by
  rw [PtsToArrayAt_eq_G, PtsToArrayAt_eq_G]
  exact PtsToArrayAtG_ext_addr hfg

/-- Updating the omitted element `i` via `xs.set i v` leaves the array hole `PtsToArrayHoleAux` unchanged. -/
theorem PtsToArrayHoleAux_set {α : Type} (addrOf : Nat → BitVec 64) (dq : Dfrac)
    (encode : α → List (BitVec 8)) (startIdx : Nat) (xs : List α) (i : Nat) (v : α) :
    PtsToArrayHoleAux addrOf dq encode startIdx (xs.set i v) i =
      PtsToArrayHoleAux addrOf dq encode startIdx xs i := by
  rw [PtsToArrayHoleAux_eq_G, PtsToArrayHoleAux_eq_G]
  exact PtsToArrayHoleAuxG_set addrOf dq encode startIdx xs i v

/-- Focus element `i < xs.length` out of `PtsToArrayAt` as `ptsTo (addrOf (startIdx + i))` plus `PtsToArrayHole`. -/
theorem PtsToArrayAt_focus_eq {α : Type} {addrOf : Nat → BitVec 64} {dq : Dfrac}
    {encode : α → List (BitVec 8)} {startIdx : Nat} {xs : List α} {i : Nat}
    (hi : i < xs.length) :
    PtsToArrayAt addrOf dq encode startIdx xs =
      (ptsTo (addrOf (startIdx + i)) dq (encode (xs[i]'hi)) ∗
       PtsToArrayHole addrOf dq encode startIdx xs i) := by
  rw [PtsToArrayAt_eq_G, PtsToArrayHole_eq_G]
  exact PtsToArrayAtG_focus_eq hi

/-- Unfocus an unmodified element back into `PtsToArrayHole` to restore `PtsToArrayAt` for any `dq : Dfrac`. -/
theorem PtsToArrayHole_unfocus_ro {α : Type} {addrOf : Nat → BitVec 64} {dq : Dfrac}
    {encode : α → List (BitVec 8)} {startIdx : Nat} {xs : List α} {i : Nat}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (haddr : addr = addrOf (startIdx + i))
    (hbs : ∀ (hi : i < xs.length), bs = encode (xs[i]'hi)) :
    (ptsTo addr dq bs ∗ PtsToArrayHole addrOf dq encode startIdx xs i) ⊢
      PtsToArrayAt addrOf dq encode startIdx xs := by
  rw [PtsToArrayHole_eq_G, PtsToArrayAt_eq_G]
  exact PtsToArrayHoleG_unfocus_ro haddr hbs

/-- Unfocus a modified element `v` into `PtsToArrayHole` to obtain `PtsToArrayAt` over `xs.set i v`. -/
theorem PtsToArrayHole_unfocus_set {α : Type} {addrOf : Nat → BitVec 64} {dq : Dfrac}
    {encode : α → List (BitVec 8)} {startIdx : Nat} {xs : List α} {i : Nat} {v : α}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (haddr : addr = addrOf (startIdx + i))
    (hbs : bs = encode v) :
    (ptsTo addr dq bs ∗ PtsToArrayHole addrOf dq encode startIdx xs i) ⊢
      PtsToArrayAt addrOf dq encode startIdx (xs.set i v) := by
  rw [PtsToArrayHole_eq_G, PtsToArrayAt_eq_G]
  exact PtsToArrayHoleG_unfocus_set haddr hbs

/-! ## Upward `PtsToArray` Focus, Unfocus, Structural, & Bridge Lemmas -/

/-- Empty upward spatial array `PtsToArray base dq stride encode []` equals `emp`. -/
@[simp]
theorem PtsToArray_nil {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) :
    PtsToArray base dq stride encode [] = emp := rfl

/-- Singleton upward spatial array `PtsToArray base dq stride encode [x]` equals `ptsTo base dq (encode x)`. -/
theorem PtsToArray_singleton {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (x : α) :
    PtsToArray base dq stride encode [x] = ptsTo base dq (encode x) := by
  rw [PtsToArray_eq_G]; exact PtsToArrayG_singleton base dq stride encode x

/-- Peel the leading element `x` off upward spatial array `PtsToArray base dq stride encode (x :: xs)`. -/
theorem PtsToArray_cons {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (x : α) (xs : List α) :
    PtsToArray base dq stride encode (x :: xs) =
      (ptsTo base dq (encode x) ∗
       PtsToArray (base + BitVec.ofNat 64 stride) dq stride encode xs) := by
  rw [PtsToArray_eq_G, PtsToArray_eq_G]; exact PtsToArrayG_cons base dq stride encode x xs

/-- Split upward spatial array `PtsToArray` over `xs ++ ys` at `base + stride * xs.length`. -/
theorem PtsToArray_append {α : Type} (base : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs ys : List α) :
    PtsToArray base dq stride encode (xs ++ ys) =
      (PtsToArray base dq stride encode xs ∗
       PtsToArray (base + BitVec.ofNat 64 (stride * xs.length)) dq stride encode ys) := by
  rw [PtsToArray_eq_G, PtsToArray_eq_G, PtsToArray_eq_G]
  exact PtsToArrayG_append base dq stride encode xs ys

/-- Focus element `i` out of upward `PtsToArray` at `addr = base + stride * i` plus `PtsToArrayHole`. -/
theorem PtsToArray_focus_eq {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = base + BitVec.ofNat 64 (stride * i)) :
    PtsToArray base dq stride encode xs =
      (ptsTo addr dq (encode (xs[i]'hi)) ∗
       PtsToArrayHole (fun j => base + BitVec.ofNat 64 (stride * j)) dq encode 0 xs i) := by
  rw [PtsToArray_eq_G, PtsToArrayHole_eq_G]; exact PtsToArrayG_focus_eq hi haddr

/-- Focus element `i` out of upward `PtsToArray` with simplified byte list `bs = encode xs[i]`. -/
theorem PtsToArray_focus_eq_bs {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {bs : List (BitVec 8)}
    (hi : i < xs.length)
    (haddr : addr = base + BitVec.ofNat 64 (stride * i))
    (hbs : bs = encode (xs[i]'hi)) :
    PtsToArray base dq stride encode xs =
      (ptsTo addr dq bs ∗
       PtsToArrayHole (fun j => base + BitVec.ofNat 64 (stride * j)) dq encode 0 xs i) := by
  rw [PtsToArray_eq_G, PtsToArrayHole_eq_G]; exact PtsToArrayG_focus_eq_bs hi haddr hbs

/-- Unfocus an unmodified element back into upward `PtsToArrayHole` to restore `PtsToArray`. -/
theorem PtsToArray_unfocus_ro {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {bs : List (BitVec 8)}
    (haddr : addr = base + BitVec.ofNat 64 (stride * i))
    (hbs : ∀ (hi : i < xs.length), bs = encode (xs[i]'hi)) :
    (ptsTo addr dq bs ∗
     PtsToArrayHole (fun j => base + BitVec.ofNat 64 (stride * j)) dq encode 0 xs i) ⊢
      PtsToArray base dq stride encode xs := by
  rw [PtsToArrayHole_eq_G, PtsToArray_eq_G]; exact PtsToArrayG_unfocus_ro haddr hbs

/-- Unfocus a modified element `v` into upward `PtsToArrayHole` to obtain `PtsToArray` over `xs.set i v`. -/
theorem PtsToArray_unfocus_set {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {v : α} {bs : List (BitVec 8)}
    (haddr : addr = base + BitVec.ofNat 64 (stride * i))
    (hbs : bs = encode v) :
    (ptsTo addr dq bs ∗
     PtsToArrayHole (fun j => base + BitVec.ofNat 64 (stride * j)) dq encode 0 xs i) ⊢
      PtsToArray base dq stride encode (xs.set i v) := by
  rw [PtsToArrayHole_eq_G, PtsToArray_eq_G]; exact PtsToArrayG_unfocus_set haddr hbs

/-- Focus element `i` of upward `PtsToArray` for read-only access with a magic-wand (`-∗`) closer back to `xs`. -/
theorem PtsToArray_focus_ro {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = base + BitVec.ofNat 64 (stride * i)) :
    PtsToArray base dq stride encode xs ⊢
      ptsTo addr dq (encode (xs[i]'hi)) ∗
      (ptsTo addr dq (encode (xs[i]'hi)) -∗ PtsToArray base dq stride encode xs) := by
  rw [PtsToArray_eq_G]; exact PtsToArrayG_focus_ro hi haddr

/-- Focus element `i` of upward `PtsToArray` for read/write update with a universal magic-wand (`∀ₛ v, ... -∗`) closer. -/
theorem PtsToArray_focus_rw {α : Type} {base addr : BitVec 64} {dq : Dfrac} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = base + BitVec.ofNat 64 (stride * i)) :
    PtsToArray base dq stride encode xs ⊢
      ptsTo addr dq (encode (xs[i]'hi)) ∗
      (∀ₛ v, ptsTo addr dq (encode v) -∗ PtsToArray base dq stride encode (xs.set i v)) := by
  rw [PtsToArray_eq_G]
  simp only [PtsToArray_eq_G]
  exact PtsToArrayG_focus_rw hi haddr

/-- Equate contiguous `ptsTo base dq (xs.flatMap encode)` with upward `PtsToArray` for fixed-stride encodings. -/
theorem ptsTo_flatMap_eq_PtsToArray {α : Type} {base : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride)
    (h264 : stride * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (xs.flatMap encode) = PtsToArray base dq stride encode xs := by
  rw [PtsToArray_eq_G]; exact ptsToG_flatMap_eq_PtsToArrayG henc h264

/-- Convert contiguous `ptsTo base dq (xs.flatMap encode)` to upward `PtsToArray` without an explicit `2 ^ 64` bound. -/
theorem ptsTo_flatMap_entails_PtsToArray {α : Type} {base : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride) :
    ptsTo base dq (xs.flatMap encode) ⊢ PtsToArray base dq stride encode xs := by
  rw [PtsToArray_eq_G]; exact ptsToG_flatMap_entails_PtsToArrayG henc

/-- Reclaim an exclusive fixed-stride upward `PtsToArray` as uninitialized memory `ptsToUninit` via `|==>`. -/
theorem PtsToArray_to_ptsToUninit {α : Type} {base : BitVec 64} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride)
    (h264 : stride * xs.length ≤ 2 ^ 64) :
    PtsToArray base .full stride encode xs ⊢ |==> ptsToUninit base (stride * xs.length) := by
  rw [PtsToArray_eq_G]; exact PtsToArrayG_to_ptsToUninitG henc h264

/-! ## Downward `PtsToArrayBelow` Focus, Unfocus, & Bridge Lemmas -/

/-- Empty downward spatial array `PtsToArrayBelow topPtr dq stride encode []` equals `emp`. -/
@[simp]
theorem PtsToArrayBelow_nil {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) :
    PtsToArrayBelow topPtr dq stride encode [] = emp := rfl

/-- Singleton downward spatial array `PtsToArrayBelow topPtr dq stride encode [x]` lives at `topPtr - stride`. -/
theorem PtsToArrayBelow_singleton {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (x : α) :
    PtsToArrayBelow topPtr dq stride encode [x] =
      ptsTo (topPtr - BitVec.ofNat 64 stride) dq (encode x) := by
  rw [PtsToArrayBelow_eq_G]; exact PtsToArrayBelowG_singleton topPtr dq stride encode x

/-- Peel the highest element `x` at `topPtr - stride` off downward spatial array `PtsToArrayBelow`. -/
theorem PtsToArrayBelow_cons {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (x : α) (xs : List α) :
    PtsToArrayBelow topPtr dq stride encode (x :: xs) =
      (ptsTo (topPtr - BitVec.ofNat 64 stride) dq (encode x) ∗
       PtsToArrayBelow (topPtr - BitVec.ofNat 64 stride) dq stride encode xs) := by
  rw [PtsToArrayBelow_eq_G, PtsToArrayBelow_eq_G]; exact PtsToArrayBelowG_cons topPtr dq stride encode x xs

/-- Split downward spatial array `PtsToArrayBelow` over `xs ++ ys` at `topPtr - stride * xs.length`. -/
theorem PtsToArrayBelow_append {α : Type} (topPtr : BitVec 64) (dq : Dfrac) (stride : Nat)
    (encode : α → List (BitVec 8)) (xs ys : List α) :
    PtsToArrayBelow topPtr dq stride encode (xs ++ ys) =
      (PtsToArrayBelow topPtr dq stride encode xs ∗
       PtsToArrayBelow (topPtr - BitVec.ofNat 64 (stride * xs.length)) dq stride encode ys) := by
  rw [PtsToArrayBelow_eq_G, PtsToArrayBelow_eq_G, PtsToArrayBelow_eq_G]
  exact PtsToArrayBelowG_append topPtr dq stride encode xs ys

/-- Focus element `i` out of downward `PtsToArrayBelow` at `topPtr - stride * (i + 1)` plus `PtsToArrayHole`. -/
theorem PtsToArrayBelow_focus_eq {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1))) :
    PtsToArrayBelow topPtr dq stride encode xs =
      (ptsTo addr dq (encode (xs[i]'hi)) ∗
       PtsToArrayHole (fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1))) dq encode 0 xs i) := by
  rw [PtsToArrayBelow_eq_G, PtsToArrayHole_eq_G]; exact PtsToArrayBelowG_focus_eq hi haddr

/-- Focus element `i` out of downward `PtsToArrayBelow` with simplified byte list `bs = encode xs[i]`. -/
theorem PtsToArrayBelow_focus_eq_bs {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {bs : List (BitVec 8)}
    (hi : i < xs.length)
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1)))
    (hbs : bs = encode (xs[i]'hi)) :
    PtsToArrayBelow topPtr dq stride encode xs =
      (ptsTo addr dq bs ∗
       PtsToArrayHole (fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1))) dq encode 0 xs i) := by
  rw [PtsToArrayBelow_eq_G, PtsToArrayHole_eq_G]; exact PtsToArrayBelowG_focus_eq_bs hi haddr hbs

/-- Unfocus an unmodified element back into downward `PtsToArrayHole` to restore `PtsToArrayBelow`. -/
theorem PtsToArrayBelow_unfocus_ro {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    {bs : List (BitVec 8)}
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1)))
    (hbs : ∀ (hi : i < xs.length), bs = encode (xs[i]'hi)) :
    (ptsTo addr dq bs ∗
     PtsToArrayHole (fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1))) dq encode 0 xs i) ⊢
      PtsToArrayBelow topPtr dq stride encode xs := by
  rw [PtsToArrayHole_eq_G, PtsToArrayBelow_eq_G]; exact PtsToArrayBelowG_unfocus_ro haddr hbs

/-- Unfocus a modified element `v` into downward `PtsToArrayHole` to obtain `PtsToArrayBelow` over `xs.set i v`. -/
theorem PtsToArrayBelow_unfocus_set {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat} {v : α}
    {bs : List (BitVec 8)}
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1)))
    (hbs : bs = encode v) :
    (ptsTo addr dq bs ∗
     PtsToArrayHole (fun j => topPtr - BitVec.ofNat 64 (stride * (j + 1))) dq encode 0 xs i) ⊢
      PtsToArrayBelow topPtr dq stride encode (xs.set i v) := by
  rw [PtsToArrayHole_eq_G, PtsToArrayBelow_eq_G]; exact PtsToArrayBelowG_unfocus_set haddr hbs

/-- Focus element `i` of downward `PtsToArrayBelow` for read-only access with a magic-wand (`-∗`) closer. -/
theorem PtsToArrayBelow_focus_ro {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1))) :
    PtsToArrayBelow topPtr dq stride encode xs ⊢
      ptsTo addr dq (encode (xs[i]'hi)) ∗
      (ptsTo addr dq (encode (xs[i]'hi)) -∗ PtsToArrayBelow topPtr dq stride encode xs) := by
  rw [PtsToArrayBelow_eq_G]; exact PtsToArrayBelowG_focus_ro hi haddr

/-- Focus element `i` of downward `PtsToArrayBelow` for read/write update with a universal magic-wand (`∀ₛ v, ... -∗`) closer. -/
theorem PtsToArrayBelow_focus_rw {α : Type} {topPtr addr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α} {i : Nat}
    (hi : i < xs.length)
    (haddr : addr = topPtr - BitVec.ofNat 64 (stride * (i + 1))) :
    PtsToArrayBelow topPtr dq stride encode xs ⊢
      ptsTo addr dq (encode (xs[i]'hi)) ∗
      (∀ₛ v, ptsTo addr dq (encode v) -∗
        PtsToArrayBelow topPtr dq stride encode (xs.set i v)) := by
  rw [PtsToArrayBelow_eq_G]
  simp only [PtsToArrayBelow_eq_G]
  exact PtsToArrayBelowG_focus_rw hi haddr

/-- Equate contiguous `ptsTo` over reversed `xs.reverse.flatMap encode` below `topPtr` with downward `PtsToArrayBelow`. -/
theorem ptsTo_flatMap_reverse_eq_PtsToArrayBelow {α : Type} {topPtr : BitVec 64} {dq : Dfrac}
    {stride : Nat} {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride)
    (h264 : stride * xs.length ≤ 2 ^ 64) :
    ptsTo (topPtr - BitVec.ofNat 64 (stride * xs.length)) dq (xs.reverse.flatMap encode) =
      PtsToArrayBelow topPtr dq stride encode xs := by
  rw [PtsToArrayBelow_eq_G]; exact ptsToG_flatMap_reverse_eq_PtsToArrayBelowG henc h264

/-- Reclaim an exclusive fixed-stride downward `PtsToArrayBelow` as uninitialized memory `ptsToUninit` via `|==>`. -/
theorem PtsToArrayBelow_to_ptsToUninit {α : Type} {topPtr : BitVec 64} {stride : Nat}
    {encode : α → List (BitVec 8)} {xs : List α}
    (henc : ∀ x ∈ xs, (encode x).length = stride)
    (h264 : stride * xs.length ≤ 2 ^ 64) :
    PtsToArrayBelow topPtr .full stride encode xs ⊢
      |==> ptsToUninit (topPtr - BitVec.ofNat 64 (stride * xs.length)) (stride * xs.length) := by
  rw [PtsToArrayBelow_eq_G]; exact PtsToArrayBelowG_to_ptsToUninitG henc h264

end AtomSep

end

/-! ## AArch64 `ArrayOps` Registration & Compatibility Wrappers -/

@[expose] public meta section

namespace AtomSep.ArrayTacImpl

open Lean Meta

/-- Direct zero-overhead `ArrayOps` backend for AArch64 `AtomSep.SepProp`. -/
def carbonArrayOps : ArrayOps := {
  propTy := ``AtomSep.SepProp
  ipmInst? := none
  ptsToArray := ``AtomSep.PtsToArray
  ptsToArrayBelow := ``AtomSep.PtsToArrayBelow
  ptsToArrayAt := ``AtomSep.PtsToArrayAt
  ptsToArrayHole := ``AtomSep.PtsToArrayHole
  extraArrayAbbrevs := #[
    ``AtomSep.PtsToU64Array, ``AtomSep.PtsToU64ArrayBelow,
    ``AtomSep.PtsToQ128Array, ``AtomSep.PtsToQ128ArrayBelow,
    ``AtomSep.PtsToU64PairArray, ``AtomSep.PtsToU64PairArrayBelow
  ]
  ptsToArrayFocusEq := ``AtomSep.PtsToArray_focus_eq
  ptsToArrayFocusEqBs := ``AtomSep.PtsToArray_focus_eq_bs
  ptsToArrayBelowFocusEq := ``AtomSep.PtsToArrayBelow_focus_eq
  ptsToArrayBelowFocusEqBs := ``AtomSep.PtsToArrayBelow_focus_eq_bs
  ptsToArrayAtFocusEq := ``AtomSep.PtsToArrayAt_focus_eq
  ptsToArrayUnfocusRo := ``AtomSep.PtsToArray_unfocus_ro
  ptsToArrayBelowUnfocusRo := ``AtomSep.PtsToArrayBelow_unfocus_ro
  ptsToArrayHoleUnfocusRo := ``AtomSep.PtsToArrayHole_unfocus_ro
  ptsToArrayUnfocusSet := ``AtomSep.PtsToArray_unfocus_set
  ptsToArrayBelowUnfocusSet := ``AtomSep.PtsToArrayBelow_unfocus_set
  ptsToArrayHoleUnfocusSet := ``AtomSep.PtsToArrayHole_unfocus_set
}

run_meta registerArrayOps carbonArrayOps

/-- Extract spatial precondition `P` from AArch64 `Reaches`, `Entails`, or `SepProp` equality. -/
def getGoalSpatialPre? (goalTy : Expr) : Option Expr :=
  FocusImpl.getGoalSpatialPreOps? goalTy carbonSepOps

/-- AArch64 default wrapper around `asPtsToArrayViewOps?`. -/
def asPtsToArrayView? (e : Expr) : MetaM (Option ArrayAtomView) :=
  asPtsToArrayViewOps? e carbonArrayOps

end AtomSep.ArrayTacImpl

end

/-! ## Self-Contained Smoke Tests (`private`) -/

section SmokeTests

open AtomSep

private theorem test_upward_array_focus_unfocus_ro (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 64)) (i : Nat) (hi : i < xs.length) (frame : SepProp) :
    (frame ∗ PtsToU64Array base dq xs) ⊢ (PtsToU64Array base dq xs ∗ frame) := by
  ptsTo_array_focus i base
  ptsTo_array_unfocus base
  sep_perm

private theorem test_downward_array_focus_update (topPtr : BitVec 64)
    (xs : List (BitVec 64 × BitVec 64)) (i : Nat) (hi : i < xs.length)
    (newPair : BitVec 64 × BitVec 64) (frame : SepProp) :
    (frame ∗ PtsToU64PairArrayBelow topPtr .full xs ∗
     (ptsTo (topPtr - BitVec.ofNat 64 (16 * (i + 1))) .full (encodeU64Pair (xs[i]'hi)) -∗
      ptsTo (topPtr - BitVec.ofNat 64 (16 * (i + 1))) .full
        (AsmCore.leBytes64 newPair.1 ++ AsmCore.leBytes64 newPair.2))) ⊢
    (PtsToU64PairArrayBelow topPtr .full (xs.set i newPair) ∗ frame) := by
  ptsTo_array_focus i topPtr
  sep_apply (sepImp_mp
    (ptsTo (topPtr - BitVec.ofNat 64 (16 * (i + 1))) .full (encodeU64Pair (xs[i]'hi)))
    (ptsTo (topPtr - BitVec.ofNat 64 (16 * (i + 1))) .full
      (AsmCore.leBytes64 newPair.1 ++ AsmCore.leBytes64 newPair.2)))
  ptsTo_array_unfocus topPtr
  sep_perm

private theorem test_downward_array_reaches (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pc topPtr : BitVec 64) (w0 w1 w2 wNew : BitVec 64) (post : BitVec 64 → SepProp)
    (h : Reaches onExit pc (PtsToU64ArrayBelow topPtr .full [w0, wNew, w2]) post) :
    Reaches onExit pc
      ((ptsTo (topPtr - 16#64) .full (AsmCore.leBytes64 w1) -∗ ptsToU64 (topPtr - 16#64) .full wNew) ∗
       PtsToU64ArrayBelow topPtr .full [w0, w1, w2]) post := by
  ptsTo_array_focus 1 topPtr
  sep_apply (sepImp_mp
    (ptsTo (topPtr - 16#64) .full (AsmCore.leBytes64 w1))
    (ptsToU64 (topPtr - 16#64) .full wNew))
  ptsTo_array_unfocus topPtr
  refine Reaches.mono_pre ?_ h
  dsimp only [List.set]
  sep_perm

end SmokeTests
