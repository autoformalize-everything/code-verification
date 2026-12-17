/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Fast Kernel-Reducible Execution Data Structures (`ProofLib.Core.FastExec.Data`)

- **Layer / Role**: ISA-agnostic, pure kernel-reducible building blocks (`ProofLibFastExecCore`,
  zero target-ISA or `Iris` dependencies).
- **Purpose & Key Exports**:
  1. Call-by-value WHNF forcing combinators (`forceNat`, `forceBool`, `forceBv`, `forceBv8`,
     `forceBv32`, `forceBv64`, `forceBv128`, `forceOption`, `forceList`, `forceListSpine`,
     `withForcedNat`, `withForcedBool`, `withForcedBv`) preventing thunk accumulation during
     kernel reduction.
  2. 32-entry balanced binary tree (`R32`) for flat register files (`get`, `set`, `const`,
     `ofFn`, `ofFnBv`, `forceBv`, `forceBv64`, `forceBv128`).
  3. Sparse octal radix maps (`Oct1`, `Page4096`, `DirtyMap`) keyed by full 64-bit addresses
     without collisions, with `O(1)` empty fast-path (`DirtyMap.isEmpty`), 8-byte leaf fast
     paths (`getLeaf8?`, `setLeaf8`), byte-level `erase`, and page-range erasure
     (`erasePage`, `erasePages`).
  4. Balanced 8-byte-chunk `ByteTree` with unboxed `Chunk8` leaves, 4-byte little-endian reads
     (`get4?`), balanced construction (`ofBytes`, `ofList`), and DAG-shared zero trees
     (`zeroTree`).
  5. Scoped `rfl_kernel` tactic closing `lhs = rhs` by assigning `@Eq.refl _ lhs` directly for
     kernel-only definitional equality checking without elaborator WHNF unfolding.
-/

set_option autoImplicit false

namespace ProofLib.Core.FastExec

public section

universe u v

/-! ## 1. CPS / WHNF Forcing Combinators -/

/-- Force `n` to a ground `Nat` literal in kernel WHNF before invoking `k`.
    Definitionally equal to `k n` on symbolic `n` (`forceNat_eq` holds by `rfl`). -/
@[expose, inline] def forceNat {α : Type u} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) (n + 1) (k 0) k

@[simp] theorem forceNat_eq {α : Type u} (n : Nat) (k : Nat → α) :
    forceNat n k = k n := rfl

/-- Force `b` to `false` or `true` in kernel WHNF before invoking `k`. -/
@[expose, inline] def forceBool {α : Type u} (b : Bool) (k : Bool → α) : α :=
  cond b (k true) (k false)

@[simp] theorem forceBool_eq {α : Type u} (b : Bool) (k : Bool → α) :
    forceBool b k = k b := by
  cases b <;> rfl

/-- Force `v : BitVec w` to a ground `BitVec.ofNat w n` literal before invoking `k`. -/
@[expose, inline] def forceBv {w : Nat} {α : Type u} (v : BitVec w) (k : BitVec w → α) : α :=
  forceNat v.toNat fun n => k (BitVec.ofNat w n)

@[simp] theorem forceBv_eq {w : Nat} {α : Type u} (v : BitVec w) (k : BitVec w → α) :
    forceBv v k = k v := by
  simp only [forceBv, forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Force a `BitVec 8` to a ground literal before invoking `k`. -/
@[expose, inline] def forceBv8 {α : Type u} (v : BitVec 8) (k : BitVec 8 → α) : α :=
  forceNat v.toNat fun n => k (BitVec.ofNat 8 n)

@[simp] theorem forceBv8_eq {α : Type u} (v : BitVec 8) (k : BitVec 8 → α) :
    forceBv8 v k = k v := by
  simp only [forceBv8, forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Force a `BitVec 32` to a ground literal before invoking `k`. -/
@[expose, inline] def forceBv32 {α : Type u} (v : BitVec 32) (k : BitVec 32 → α) : α :=
  forceNat v.toNat fun n => k (BitVec.ofNat 32 n)

@[simp] theorem forceBv32_eq {α : Type u} (v : BitVec 32) (k : BitVec 32 → α) :
    forceBv32 v k = k v := by
  simp only [forceBv32, forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Force a `BitVec 64` to a ground literal before invoking `k`. -/
@[expose, inline] def forceBv64 {α : Type u} (v : BitVec 64) (k : BitVec 64 → α) : α :=
  forceNat v.toNat fun n => k (BitVec.ofNat 64 n)

@[simp] theorem forceBv64_eq {α : Type u} (v : BitVec 64) (k : BitVec 64 → α) :
    forceBv64 v k = k v := by
  simp only [forceBv64, forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Force a `BitVec 128` to a ground literal before invoking `k`. -/
@[expose, inline] def forceBv128 {α : Type u} (v : BitVec 128) (k : BitVec 128 → α) : α :=
  forceNat v.toNat fun n => k (BitVec.ofNat 128 n)

@[simp] theorem forceBv128_eq {α : Type u} (v : BitVec 128) (k : BitVec 128 → α) :
    forceBv128 v k = k v := by
  simp only [forceBv128, forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Force an `Option α` constructor to WHNF (`none` or `some a`) before invoking `k`. -/
@[expose, inline] def forceOption {α : Type u} {β : Type v} (o : Option α)
    (k : Option α → β) : β :=
  Option.casesOn (motive := fun _ => β) o (k none) fun a => k (some a)

@[simp] theorem forceOption_eq {α : Type u} {β : Type v} (o : Option α) (k : Option α → β) :
    forceOption o k = k o := by
  cases o <;> rfl

/-- Force the head constructor of a `List α` (`[]` or `h :: t`) in `O(1)` before invoking `k`. -/
@[expose, inline] def forceList {α : Type u} {β : Type v} (xs : List α) (k : List α → β) : β :=
  List.casesOn (motive := fun _ => β) xs (k []) fun h t => k (h :: t)

@[simp] theorem forceList_eq {α : Type u} {β : Type v} (xs : List α) (k : List α → β) :
    forceList xs k = k xs := by
  cases xs <;> rfl

/-- Force the entire cons-cell spine of a `List α` in CPS before invoking `k`. -/
@[expose] def forceListSpine {α : Type u} {β : Type v} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => forceListSpine xs fun xs' => k (x :: xs')

@[simp] theorem forceListSpine_eq {α : Type u} {β : Type v} (xs : List α) (k : List α → β) :
    forceListSpine xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => exact ih (fun xs' => k (x :: xs'))

/-- Alias for `forceNat` using `withForced*` naming. -/
@[expose, inline] def withForcedNat {α : Type u} (n : Nat) (k : Nat → α) : α :=
  forceNat n k

@[simp] theorem withForcedNat_eq {α : Type u} (n : Nat) (k : Nat → α) :
    withForcedNat n k = k n := rfl

/-- Alias for `forceBool` using `withForced*` naming. -/
@[expose, inline] def withForcedBool {α : Type u} (b : Bool) (k : Bool → α) : α :=
  forceBool b k

@[simp] theorem withForcedBool_eq {α : Type u} (b : Bool) (k : Bool → α) :
    withForcedBool b k = k b :=
  forceBool_eq b k

/-- Alias for `forceBv` using `withForced*` naming. -/
@[expose, inline] def withForcedBv {w : Nat} {α : Type u} (v : BitVec w) (k : BitVec w → α) : α :=
  forceBv v k

@[simp] theorem withForcedBv_eq {w : Nat} {α : Type u} (v : BitVec w) (k : BitVec w → α) :
    withForcedBv v k = k v :=
  forceBv_eq v k

/-! ## 2. 32-Entry Balanced Binary Tree (`R32`) -/

structure R2 (α : Type u) where
  b0 : α
  b1 : α
  deriving Repr, Inhabited

structure R4 (α : Type u) where
  b0 : R2 α
  b1 : R2 α
  deriving Repr, Inhabited

structure R8 (α : Type u) where
  b0 : R4 α
  b1 : R4 α
  deriving Repr, Inhabited

structure R16 (α : Type u) where
  b0 : R8 α
  b1 : R8 α
  deriving Repr, Inhabited

/-- 32-entry depth-5 balanced binary tree indexed by `BitVec 5`. -/
structure R32 (α : Type u) where
  b0 : R16 α
  b1 : R16 α
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for R2, R4, R8, R16, R32
end

@[expose, inline] def forceR2 {α : Type u} {β : Type v} (t : R2 α) (k : R2 α → β) : β :=
  R2.casesOn (motive := fun _ => β) t fun b0 b1 => k ⟨b0, b1⟩

@[expose, inline] def forceR4 {α : Type u} {β : Type v} (t : R4 α) (k : R4 α → β) : β :=
  R4.casesOn (motive := fun _ => β) t fun b0 b1 => k ⟨b0, b1⟩

@[expose, inline] def forceR8 {α : Type u} {β : Type v} (t : R8 α) (k : R8 α → β) : β :=
  R8.casesOn (motive := fun _ => β) t fun b0 b1 => k ⟨b0, b1⟩

@[expose, inline] def forceR16 {α : Type u} {β : Type v} (t : R16 α) (k : R16 α → β) : β :=
  R16.casesOn (motive := fun _ => β) t fun b0 b1 => k ⟨b0, b1⟩

@[expose, inline] def forceR32 {α : Type u} {β : Type v} (t : R32 α) (k : R32 α → β) : β :=
  R32.casesOn (motive := fun _ => β) t fun b0 b1 => k ⟨b0, b1⟩

@[simp] theorem forceR2_eq {α : Type u} {β : Type v} (t : R2 α) (k : R2 α → β) :
    forceR2 t k = k t := by cases t; rfl

@[simp] theorem forceR4_eq {α : Type u} {β : Type v} (t : R4 α) (k : R4 α → β) :
    forceR4 t k = k t := by cases t; rfl

@[simp] theorem forceR8_eq {α : Type u} {β : Type v} (t : R8 α) (k : R8 α → β) :
    forceR8 t k = k t := by cases t; rfl

@[simp] theorem forceR16_eq {α : Type u} {β : Type v} (t : R16 α) (k : R16 α → β) :
    forceR16 t k = k t := by cases t; rfl

@[simp] theorem forceR32_eq {α : Type u} {β : Type v} (t : R32 α) (k : R32 α → β) :
    forceR32 t k = k t := by cases t; rfl

@[expose, inline] def forceR2Bv {w : Nat} {β : Type v} (t : R2 (BitVec w))
    (k : R2 (BitVec w) → β) : β :=
  R2.casesOn (motive := fun _ => β) t fun a0 a1 =>
    forceBv a0 fun v0 => forceBv a1 fun v1 => k ⟨v0, v1⟩

@[expose, inline] def forceR4Bv {w : Nat} {β : Type v} (t : R4 (BitVec w))
    (k : R4 (BitVec w) → β) : β :=
  R4.casesOn (motive := fun _ => β) t fun a0 a1 =>
    forceR2Bv a0 fun v0 => forceR2Bv a1 fun v1 => k ⟨v0, v1⟩

@[expose, inline] def forceR8Bv {w : Nat} {β : Type v} (t : R8 (BitVec w))
    (k : R8 (BitVec w) → β) : β :=
  R8.casesOn (motive := fun _ => β) t fun a0 a1 =>
    forceR4Bv a0 fun v0 => forceR4Bv a1 fun v1 => k ⟨v0, v1⟩

@[expose, inline] def forceR16Bv {w : Nat} {β : Type v} (t : R16 (BitVec w))
    (k : R16 (BitVec w) → β) : β :=
  R16.casesOn (motive := fun _ => β) t fun a0 a1 =>
    forceR8Bv a0 fun v0 => forceR8Bv a1 fun v1 => k ⟨v0, v1⟩

@[expose, inline] def forceR32Bv {w : Nat} {β : Type v} (t : R32 (BitVec w))
    (k : R32 (BitVec w) → β) : β :=
  R32.casesOn (motive := fun _ => β) t fun a0 a1 =>
    forceR16Bv a0 fun v0 => forceR16Bv a1 fun v1 => k ⟨v0, v1⟩

@[simp] theorem forceR2Bv_eq {w : Nat} {β : Type v} (t : R2 (BitVec w))
    (k : R2 (BitVec w) → β) : forceR2Bv t k = k t := by
  cases t; simp only [forceR2Bv, forceBv_eq]

@[simp] theorem forceR4Bv_eq {w : Nat} {β : Type v} (t : R4 (BitVec w))
    (k : R4 (BitVec w) → β) : forceR4Bv t k = k t := by
  cases t; simp only [forceR4Bv, forceR2Bv_eq]

@[simp] theorem forceR8Bv_eq {w : Nat} {β : Type v} (t : R8 (BitVec w))
    (k : R8 (BitVec w) → β) : forceR8Bv t k = k t := by
  cases t; simp only [forceR8Bv, forceR4Bv_eq]

@[simp] theorem forceR16Bv_eq {w : Nat} {β : Type v} (t : R16 (BitVec w))
    (k : R16 (BitVec w) → β) : forceR16Bv t k = k t := by
  cases t; simp only [forceR16Bv, forceR8Bv_eq]

@[simp] theorem forceR32Bv_eq {w : Nat} {β : Type v} (t : R32 (BitVec w))
    (k : R32 (BitVec w) → β) : forceR32Bv t k = k t := by
  cases t; simp only [forceR32Bv, forceR16Bv_eq]

@[expose, inline] def R2.get {α : Type u} (t : R2 α) (b : Bool) : α :=
  cond b t.b1 t.b0

@[expose, inline] def R4.get {α : Type u} (t : R4 α) (b1 b0 : Bool) : α :=
  (cond b1 t.b1 t.b0).get b0

@[expose, inline] def R8.get {α : Type u} (t : R8 α) (b2 b1 b0 : Bool) : α :=
  (cond b2 t.b1 t.b0).get b1 b0

@[expose, inline] def R16.get {α : Type u} (t : R16 α) (b3 b2 b1 b0 : Bool) : α :=
  (cond b3 t.b1 t.b0).get b2 b1 b0

/-- Read entry `i` from a 32-entry balanced tree in 5 bit tests. -/
@[expose] def R32.get {α : Type u} (t : R32 α) (i : BitVec 5) : α :=
  (cond (i.getLsbD 4) t.b1 t.b0).get
    (i.getLsbD 3) (i.getLsbD 2) (i.getLsbD 1) (i.getLsbD 0)

@[expose, inline] def R2.set {α : Type u} (t : R2 α) (b : Bool) (v : α) : R2 α :=
  R2.casesOn (motive := fun _ => R2 α) t fun b0 b1 => cond b ⟨b0, v⟩ ⟨v, b1⟩

@[expose, inline] def R4.set {α : Type u} (t : R4 α) (b1 b0 : Bool) (v : α) : R4 α :=
  R4.casesOn (motive := fun _ => R4 α) t fun x0 x1 =>
    cond b1
      (forceR2 (x1.set b0 v) fun y1 => ⟨x0, y1⟩)
      (forceR2 (x0.set b0 v) fun y0 => ⟨y0, x1⟩)

@[expose, inline] def R8.set {α : Type u} (t : R8 α) (b2 b1 b0 : Bool) (v : α) : R8 α :=
  R8.casesOn (motive := fun _ => R8 α) t fun x0 x1 =>
    cond b2
      (forceR4 (x1.set b1 b0 v) fun y1 => ⟨x0, y1⟩)
      (forceR4 (x0.set b1 b0 v) fun y0 => ⟨y0, x1⟩)

@[expose, inline] def R16.set {α : Type u} (t : R16 α) (b3 b2 b1 b0 : Bool) (v : α) : R16 α :=
  R16.casesOn (motive := fun _ => R16 α) t fun x0 x1 =>
    cond b3
      (forceR8 (x1.set b2 b1 b0 v) fun y1 => ⟨x0, y1⟩)
      (forceR8 (x0.set b2 b1 b0 v) fun y0 => ⟨y0, x1⟩)

/-- Update entry `i` in a 32-entry balanced tree, forcing modified nodes to WHNF. -/
@[expose] def R32.set {α : Type u} (t : R32 α) (i : BitVec 5) (v : α) : R32 α :=
  R32.casesOn (motive := fun _ => R32 α) t fun x0 x1 =>
    cond (i.getLsbD 4)
      (forceR16 (x1.set (i.getLsbD 3) (i.getLsbD 2) (i.getLsbD 1) (i.getLsbD 0) v) fun y1 => ⟨x0, y1⟩)
      (forceR16 (x0.set (i.getLsbD 3) (i.getLsbD 2) (i.getLsbD 1) (i.getLsbD 0) v) fun y0 => ⟨y0, x1⟩)

/-- Constant DAG-shared 32-entry tree where every entry holds `v`. -/
@[expose] def R32.const {α : Type u} (v : α) : R32 α :=
  let r2 : R2 α := ⟨v, v⟩
  let r4 : R4 α := ⟨r2, r2⟩
  let r8 : R8 α := ⟨r4, r4⟩
  let r16 : R16 α := ⟨r8, r8⟩
  ⟨r16, r16⟩

/-- Tabulate `f : BitVec 5 → α` into an `R32 α`. -/
@[expose] def R32.ofFn {α : Type u} (f : BitVec 5 → α) : R32 α :=
  let mk2 (p : BitVec 5) : R2 α := ⟨f p, f (p ||| 1#5)⟩
  let mk4 (p : BitVec 5) : R4 α := ⟨mk2 p, mk2 (p ||| 2#5)⟩
  let mk8 (p : BitVec 5) : R8 α := ⟨mk4 p, mk4 (p ||| 4#5)⟩
  let mk16 (p : BitVec 5) : R16 α := ⟨mk8 p, mk8 (p ||| 8#5)⟩
  ⟨mk16 0#5, mk16 16#5⟩

/-- Tabulate `f : BitVec 5 → BitVec n` while forcing every leaf and internal node to WHNF. -/
@[expose] def R32.ofFnBv {n : Nat} (f : BitVec 5 → BitVec n) : R32 (BitVec n) :=
  let mk2 (p : BitVec 5) : R2 (BitVec n) :=
    forceBv (f p) fun v0 => forceBv (f (p ||| 1#5)) fun v1 => ⟨v0, v1⟩
  let mk4 (p : BitVec 5) : R4 (BitVec n) :=
    forceR2 (mk2 p) fun x0 => forceR2 (mk2 (p ||| 2#5)) fun x1 => ⟨x0, x1⟩
  let mk8 (p : BitVec 5) : R8 (BitVec n) :=
    forceR4 (mk4 p) fun x0 => forceR4 (mk4 (p ||| 4#5)) fun x1 => ⟨x0, x1⟩
  let mk16 (p : BitVec 5) : R16 (BitVec n) :=
    forceR8 (mk8 p) fun x0 => forceR8 (mk8 (p ||| 8#5)) fun x1 => ⟨x0, x1⟩
  forceR16 (mk16 0#5) fun x0 => forceR16 (mk16 16#5) fun x1 => ⟨x0, x1⟩

/-- Deeply force all 32 `BitVec w` entries and internal nodes of an `R32 (BitVec w)`. -/
@[expose] def R32.forceBv {w : Nat} (t : R32 (BitVec w)) : R32 (BitVec w) :=
  forceR32Bv t id

/-- Deeply force all 32 `BitVec 64` entries and internal nodes of an `R32 (BitVec 64)`. -/
@[expose] def R32.forceBv64 (t : R32 (BitVec 64)) : R32 (BitVec 64) :=
  forceR32Bv t id

/-- Deeply force all 32 `BitVec 128` entries and internal nodes of an `R32 (BitVec 128)`. -/
@[expose] def R32.forceBv128 (t : R32 (BitVec 128)) : R32 (BitVec 128) :=
  forceR32Bv t id

@[simp] theorem R32.forceBv_eq {w : Nat} (t : R32 (BitVec w)) : t.forceBv = t :=
  forceR32Bv_eq t id

@[simp] theorem R32.forceBv64_eq (t : R32 (BitVec 64)) : t.forceBv64 = t :=
  forceR32Bv_eq t id

@[simp] theorem R32.forceBv128_eq (t : R32 (BitVec 128)) : t.forceBv128 = t :=
  forceR32Bv_eq t id

theorem R32.ofFnBv_eq {n : Nat} (f : BitVec 5 → BitVec n) :
    R32.ofFnBv f = R32.ofFn f := by
  simp only [R32.ofFnBv, R32.ofFn, FastExec.forceBv_eq, forceR2_eq, forceR4_eq, forceR8_eq, forceR16_eq]

@[simp] theorem R32.get_const {α : Type u} (v : α) (i : BitVec 5) :
    (R32.const v).get i = v := by
  unfold R32.const R32.get R16.get R8.get R4.get R2.get
  cases i.getLsbD 4 <;> cases i.getLsbD 3 <;> cases i.getLsbD 2 <;>
    cases i.getLsbD 1 <;> cases i.getLsbD 0 <;> rfl

private theorem R32.get_ofFn_aux {α : Type u} (f : BitVec 5 → α) (n : Nat) (hn : n < 32) :
    (R32.ofFn f).get (BitVec.ofNat 5 n) = f (BitVec.ofNat 5 n) := by
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
  | _ + 32, hn => omega

@[simp] theorem R32.get_ofFn {α : Type u} (f : BitVec 5 → α) (i : BitVec 5) :
    (R32.ofFn f).get i = f i := by
  simpa using R32.get_ofFn_aux f i.toNat i.isLt

@[simp] theorem R32.get_ofFnBv {n : Nat} (f : BitVec 5 → BitVec n) (i : BitVec 5) :
    (R32.ofFnBv f).get i = f i := by
  rw [R32.ofFnBv_eq, R32.get_ofFn]

theorem R2.get_set {α : Type u} (t : R2 α) (b b' : Bool) (v : α) :
    (t.set b v).get b' = if b' = b then v else t.get b' := by
  cases t; cases b <;> cases b' <;> rfl

theorem R4.get_set {α : Type u} (t : R4 α) (b1 b0 b1' b0' : Bool) (v : α) :
    (t.set b1 b0 v).get b1' b0' = if (b1' = b1 ∧ b0' = b0) then v else t.get b1' b0' := by
  cases t; cases b1 <;> cases b1' <;> cases b0 <;> cases b0' <;> rfl

theorem R8.get_set {α : Type u} (t : R8 α) (b2 b1 b0 b2' b1' b0' : Bool) (v : α) :
    (t.set b2 b1 b0 v).get b2' b1' b0' =
      if (b2' = b2 ∧ b1' = b1 ∧ b0' = b0) then v else t.get b2' b1' b0' := by
  cases t; cases b2 <;> cases b2' <;> simp [R8.set, R8.get, R4.get_set]

theorem R16.get_set {α : Type u} (t : R16 α) (b3 b2 b1 b0 b3' b2' b1' b0' : Bool) (v : α) :
    (t.set b3 b2 b1 b0 v).get b3' b2' b1' b0' =
      if (b3' = b3 ∧ b2' = b2 ∧ b1' = b1 ∧ b0' = b0) then v else t.get b3' b2' b1' b0' := by
  cases t; cases b3 <;> cases b3' <;> simp [R16.set, R16.get, R8.get_set]

theorem R32.get_set {α : Type u} (t : R32 α) (i j : BitVec 5) (v : α) :
    (t.set i v).get j = if j = i then v else t.get j := by
  have heq_iff : (j = i) ↔
      (j.getLsbD 4 = i.getLsbD 4 ∧ j.getLsbD 3 = i.getLsbD 3 ∧
       j.getLsbD 2 = i.getLsbD 2 ∧ j.getLsbD 1 = i.getLsbD 1 ∧
       j.getLsbD 0 = i.getLsbD 0) := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨h4, h3, h2, h1, h0⟩
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      match k, hk with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact h3
      | 4, _ => exact h4
      | _ + 5, hk => omega
  cases t
  unfold R32.get R32.set
  cases h4i : i.getLsbD 4 <;> cases h4j : j.getLsbD 4
  · simp only [Bool.cond_false, forceR16_eq, R16.get_set]
    by_cases hrest : j.getLsbD 3 = i.getLsbD 3 ∧ j.getLsbD 2 = i.getLsbD 2 ∧
        j.getLsbD 1 = i.getLsbD 1 ∧ j.getLsbD 0 = i.getLsbD 0
    · have hj : j = i := heq_iff.mpr ⟨h4j.trans h4i.symm, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
      simp only [hj, and_self, ↓reduceIte]
    · have hj : j ≠ i := fun he => hrest (heq_iff.mp he).2
      simp only [hrest, hj, ↓reduceIte]
  · simp only [Bool.cond_false, Bool.cond_true, forceR16_eq]
    have hj : j ≠ i := fun he => by have := heq_iff.mp he; rw [h4i, h4j] at this; cases this.1
    simp only [hj, ↓reduceIte]
  · simp only [Bool.cond_false, Bool.cond_true, forceR16_eq]
    have hj : j ≠ i := fun he => by have := heq_iff.mp he; rw [h4i, h4j] at this; cases this.1
    simp only [hj, ↓reduceIte]
  · simp only [Bool.cond_true, forceR16_eq, R16.get_set]
    by_cases hrest : j.getLsbD 3 = i.getLsbD 3 ∧ j.getLsbD 2 = i.getLsbD 2 ∧
        j.getLsbD 1 = i.getLsbD 1 ∧ j.getLsbD 0 = i.getLsbD 0
    · have hj : j = i := heq_iff.mpr ⟨h4j.trans h4i.symm, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
      simp only [hj, and_self, ↓reduceIte]
    · have hj : j ≠ i := fun he => hrest (heq_iff.mp he).2
      simp only [hrest, hj, ↓reduceIte]

@[simp] theorem R32.get_set_eq {α : Type u} (t : R32 α) (i : BitVec 5) (v : α) :
    (t.set i v).get i = v := by
  simp [R32.get_set]

theorem R32.get_set_ne {α : Type u} (t : R32 α) {i j : BitVec 5} (h : j ≠ i) (v : α) :
    (t.set i v).get j = t.get j := by
  simp [R32.get_set, h]

private theorem R2.ext {α : Type u} {a b : R2 α} (h : ∀ x, a.get x = b.get x) : a = b := by
  cases a; cases b
  have h0 := h false; have h1 := h true
  exact congr (congrArg R2.mk h0) h1

private theorem R4.ext {α : Type u} {a b : R4 α} (h : ∀ x y, a.get x y = b.get x y) : a = b := by
  cases a; cases b
  exact congr (congrArg R4.mk (R2.ext fun y => h false y)) (R2.ext fun y => h true y)

private theorem R8.ext {α : Type u} {a b : R8 α}
    (h : ∀ x y z, a.get x y z = b.get x y z) : a = b := by
  cases a; cases b
  exact congr (congrArg R8.mk (R4.ext fun y z => h false y z)) (R4.ext fun y z => h true y z)

private theorem R16.ext {α : Type u} {a b : R16 α}
    (h : ∀ w x y z, a.get w x y z = b.get w x y z) : a = b := by
  cases a; cases b
  exact congr (congrArg R16.mk (R8.ext fun x y z => h false x y z))
    (R8.ext fun x y z => h true x y z)

private def bv5OfBools (b4 b3 b2 b1 b0 : Bool) : BitVec 5 :=
  cond b4 16#5 0#5 ||| cond b3 8#5 0#5 ||| cond b2 4#5 0#5 ||| cond b1 2#5 0#5 ||| cond b0 1#5 0#5

private theorem getLsbD_bv5OfBools (b4 b3 b2 b1 b0 : Bool) :
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 4 = b4 ∧
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 3 = b3 ∧
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 2 = b2 ∧
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 1 = b1 ∧
    (bv5OfBools b4 b3 b2 b1 b0).getLsbD 0 = b0 := by
  cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

theorem R32.ext {α : Type u} {t1 t2 : R32 α} (h : ∀ i : BitVec 5, t1.get i = t2.get i) :
    t1 = t2 := by
  cases t1; cases t2
  refine congr (congrArg R32.mk (R16.ext fun b3 b2 b1 b0 => ?_))
    (R16.ext fun b3 b2 b1 b0 => ?_)
  · have hq := h (bv5OfBools false b3 b2 b1 b0)
    have ⟨h4, h3, h2, h1, h0⟩ := getLsbD_bv5OfBools false b3 b2 b1 b0
    simp only [R32.get, h4, h3, h2, h1, h0, Bool.cond_false] at hq
    exact hq
  · have hq := h (bv5OfBools true b3 b2 b1 b0)
    have ⟨h4, h3, h2, h1, h0⟩ := getLsbD_bv5OfBools true b3 b2 b1 b0
    simp only [R32.get, h4, h3, h2, h1, h0, Bool.cond_true] at hq
    exact hq

/-! ## 3. Sparse Octal Radix Maps (`Oct1`, `Page4096`, `DirtyMap`) -/

/-- Sparse 8-way radix node (`none` represents an all-default subtree). -/
inductive Oct1 (α : Type) where
  | none
  | branch (c0 c1 c2 c3 c4 c5 c6 c7 : α)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for Oct1
end

/-- Force an `Oct1 α` node to WHNF before invoking `k`. -/
@[expose, inline] def forceOct1 {α β : Type} : Oct1 α → (Oct1 α → β) → β
  | .none, k => k .none
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, k => k (.branch c0 c1 c2 c3 c4 c5 c6 c7)

@[simp] theorem forceOct1_eq {α β : Type} (t : Oct1 α) (k : Oct1 α → β) :
    forceOct1 t k = k t := by
  cases t <;> rfl

/-- Convert an `Oct1 α` node into `Option (Oct1 α)`, mapping `.none` to `none`. -/
@[expose, inline] def oct1ToOption {α : Type} : Oct1 α → Option (Oct1 α)
  | .none => none
  | leaf => some leaf

/-- Lookup child `k ∈ [0, 8)` in `Oct1 α`, returning `d` when sparse. -/
@[expose, inline] def Oct1.get {α : Type} (d : α) : Oct1 α → Nat → α
  | .none, _ => d
  | .branch c0 _ _ _ _ _ _ _, 0 => c0
  | .branch _ c1 _ _ _ _ _ _, 1 => c1
  | .branch _ _ c2 _ _ _ _ _, 2 => c2
  | .branch _ _ _ c3 _ _ _ _, 3 => c3
  | .branch _ _ _ _ c4 _ _ _, 4 => c4
  | .branch _ _ _ _ _ c5 _ _, 5 => c5
  | .branch _ _ _ _ _ _ c6 _, 6 => c6
  | .branch _ _ _ _ _ _ _ c7, _ => c7

@[simp] theorem Oct1.get_none {α : Type} (d : α) (k : Nat) :
    Oct1.get d .none k = d := rfl

/-- Update child `k ∈ [0, 8)` in `Oct1 α`, materializing default `d` siblings if sparse. -/
@[expose] def Oct1.set {α : Type} (d : α) : Oct1 α → Nat → α → Oct1 α
  | .none, 0, v => .branch v d d d d d d d
  | .none, 1, v => .branch d v d d d d d d
  | .none, 2, v => .branch d d v d d d d d
  | .none, 3, v => .branch d d d v d d d d
  | .none, 4, v => .branch d d d d v d d d
  | .none, 5, v => .branch d d d d d v d d
  | .none, 6, v => .branch d d d d d d v d
  | .none, _, v => .branch d d d d d d d v
  | .branch _ c1 c2 c3 c4 c5 c6 c7, 0, v => .branch v c1 c2 c3 c4 c5 c6 c7
  | .branch c0 _ c2 c3 c4 c5 c6 c7, 1, v => .branch c0 v c2 c3 c4 c5 c6 c7
  | .branch c0 c1 _ c3 c4 c5 c6 c7, 2, v => .branch c0 c1 v c3 c4 c5 c6 c7
  | .branch c0 c1 c2 _ c4 c5 c6 c7, 3, v => .branch c0 c1 c2 v c4 c5 c6 c7
  | .branch c0 c1 c2 c3 _ c5 c6 c7, 4, v => .branch c0 c1 c2 c3 v c5 c6 c7
  | .branch c0 c1 c2 c3 c4 _ c6 c7, 5, v => .branch c0 c1 c2 c3 c4 v c6 c7
  | .branch c0 c1 c2 c3 c4 c5 _ c7, 6, v => .branch c0 c1 c2 c3 c4 c5 v c7
  | .branch c0 c1 c2 c3 c4 c5 c6 _, _, v => .branch c0 c1 c2 c3 c4 c5 c6 v

/-- Modify child `k ∈ [0, 8)` in `Oct1 α` via `f`. -/
@[expose] def Oct1.modify {α : Type} (d : α) : Oct1 α → Nat → (α → α) → Oct1 α
  | .none, 0, f => .branch (f d) d d d d d d d
  | .none, 1, f => .branch d (f d) d d d d d d
  | .none, 2, f => .branch d d (f d) d d d d d
  | .none, 3, f => .branch d d d (f d) d d d d
  | .none, 4, f => .branch d d d d (f d) d d d
  | .none, 5, f => .branch d d d d d (f d) d d
  | .none, 6, f => .branch d d d d d d (f d) d
  | .none, _, f => .branch d d d d d d d (f d)
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 0, f => .branch (f c0) c1 c2 c3 c4 c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 1, f => .branch c0 (f c1) c2 c3 c4 c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 2, f => .branch c0 c1 (f c2) c3 c4 c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 3, f => .branch c0 c1 c2 (f c3) c4 c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 4, f => .branch c0 c1 c2 c3 (f c4) c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 5, f => .branch c0 c1 c2 c3 c4 (f c5) c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 6, f => .branch c0 c1 c2 c3 c4 c5 (f c6) c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, _, f => .branch c0 c1 c2 c3 c4 c5 c6 (f c7)

/-- Strictly modify child `k ∈ [0, 8)` in `Oct1 α`, forcing the updated child via `forceChild`. -/
@[expose] def Oct1.modifyStrict {α : Type} (d : α) :
    Oct1 α → Nat → (α → α) → (α → (α → Oct1 α) → Oct1 α) → Oct1 α
  | .none, 0, f, forceChild => forceChild (f d) fun v => .branch v d d d d d d d
  | .none, 1, f, forceChild => forceChild (f d) fun v => .branch d v d d d d d d
  | .none, 2, f, forceChild => forceChild (f d) fun v => .branch d d v d d d d d
  | .none, 3, f, forceChild => forceChild (f d) fun v => .branch d d d v d d d d
  | .none, 4, f, forceChild => forceChild (f d) fun v => .branch d d d d v d d d
  | .none, 5, f, forceChild => forceChild (f d) fun v => .branch d d d d d v d d
  | .none, 6, f, forceChild => forceChild (f d) fun v => .branch d d d d d d v d
  | .none, _, f, forceChild => forceChild (f d) fun v => .branch d d d d d d d v
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 0, f, forceChild =>
    forceChild (f c0) fun v => .branch v c1 c2 c3 c4 c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 1, f, forceChild =>
    forceChild (f c1) fun v => .branch c0 v c2 c3 c4 c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 2, f, forceChild =>
    forceChild (f c2) fun v => .branch c0 c1 v c3 c4 c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 3, f, forceChild =>
    forceChild (f c3) fun v => .branch c0 c1 c2 v c4 c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 4, f, forceChild =>
    forceChild (f c4) fun v => .branch c0 c1 c2 c3 v c5 c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 5, f, forceChild =>
    forceChild (f c5) fun v => .branch c0 c1 c2 c3 c4 v c6 c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, 6, f, forceChild =>
    forceChild (f c6) fun v => .branch c0 c1 c2 c3 c4 c5 v c7
  | .branch c0 c1 c2 c3 c4 c5 c6 c7, _, f, forceChild =>
    forceChild (f c7) fun v => .branch c0 c1 c2 c3 c4 c5 c6 v

private theorem nat_lt8_cases {n : Nat} (hn : n < 8) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega

theorem Oct1.get_set {α : Type} (d : α) (t : Oct1 α) {k k' : Nat} (hk : k < 8) (hk' : k' < 8)
    (v : α) :
    Oct1.get d (Oct1.set d t k v) k' = if k' = k then v else Oct1.get d t k' := by
  rcases nat_lt8_cases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases nat_lt8_cases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases t <;> rfl

theorem Oct1.modify_eq {α : Type} (d : α) (t : Oct1 α) (k : Nat) (f : α → α) :
    Oct1.modify d t k f = Oct1.set d t k (f (Oct1.get d t k)) := by
  cases t <;> match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

theorem Oct1.modifyStrict_eq {α : Type} (d : α) (t : Oct1 α) (k : Nat) (f : α → α)
    (forceChild : α → (α → Oct1 α) → Oct1 α)
    (hforce : ∀ x g, forceChild x g = g x) :
    Oct1.modifyStrict d t k f forceChild = Oct1.set d t k (f (Oct1.get d t k)) := by
  cases t <;> match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 =>
      simp only [Oct1.modifyStrict, Oct1.set, Oct1.get, hforce]

theorem Oct1.get_modifyStrict {α : Type} (d : α) (t : Oct1 α) {k k' : Nat}
    (hk : k < 8) (hk' : k' < 8) (f : α → α)
    (forceChild : α → (α → Oct1 α) → Oct1 α)
    (hforce : ∀ x g, forceChild x g = g x) :
    Oct1.get d (Oct1.modifyStrict d t k f forceChild) k' =
      if k' = k then f (Oct1.get d t k) else Oct1.get d t k' := by
  rw [Oct1.modifyStrict_eq d t k f forceChild hforce]
  exact Oct1.get_set d t hk hk' _

/-- 4-level sparse octal page (`8^4 = 4096` byte slots). -/
abbrev Page4096 (α : Type) := Oct1 (Oct1 (Oct1 (Oct1 (Option α))))

@[expose] def Page4096.empty {α : Type} : Page4096 α := .none

@[expose, inline] def Page4096.leaf8 {α : Type} (p : Page4096 α) (off : Nat) : Oct1 (Option α) :=
  let t1 := Oct1.get .none p ((off >>> 9) &&& 7)
  let t2 := Oct1.get .none t1 ((off >>> 6) &&& 7)
  Oct1.get .none t2 ((off >>> 3) &&& 7)

@[expose, inline] def Page4096.modifyLeaf8 {α : Type} (p : Page4096 α) (off : Nat)
    (f : Oct1 (Option α) → Oct1 (Option α)) : Page4096 α :=
  Oct1.modifyStrict .none p ((off >>> 9) &&& 7) (fun t1 =>
    Oct1.modifyStrict .none t1 ((off >>> 6) &&& 7) (fun t2 =>
      Oct1.modifyStrict .none t2 ((off >>> 3) &&& 7) f forceOct1) forceOct1) forceOct1

@[expose] def Page4096.get? {α : Type} (p : Page4096 α) (off : Nat) : Option α :=
  forceNat off fun o => Oct1.get none (p.leaf8 o) (o &&& 7)

@[expose] def Page4096.setOpt {α : Type} (p : Page4096 α) (off : Nat) (v : Option α) : Page4096 α :=
  forceNat off fun o => p.modifyLeaf8 o fun t3 => Oct1.set none t3 (o &&& 7) v

@[expose, inline] def Page4096.set {α : Type} (p : Page4096 α) (off : Nat) (v : α) : Page4096 α :=
  Page4096.setOpt p off (some v)

@[expose, inline] def Page4096.erase {α : Type} (p : Page4096 α) (off : Nat) : Page4096 α :=
  Page4096.setOpt p off none

@[expose] def Page4096.getLeaf8? {α : Type} (p : Page4096 α) (off : Nat) :
    Option (Oct1 (Option α)) :=
  forceNat off fun o => oct1ToOption (p.leaf8 o)

@[expose] def Page4096.setLeaf8 {α : Type} (p : Page4096 α) (off : Nat)
    (leaf : Oct1 (Option α)) : Page4096 α :=
  forceNat off fun o => p.modifyLeaf8 o fun _ => leaf

private theorem and7_eq_mod (n : Nat) : n &&& 7 = n % 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 3

private theorem and7_lt_8 (n : Nat) : n &&& 7 < 8 := by
  rw [and7_eq_mod]; omega

private theorem div8_eq_of_octs3 {a b : Nat} (ha : a < 4096) (hb : b < 4096)
    (h0 : (a >>> 9) &&& 7 = (b >>> 9) &&& 7)
    (h1 : (a >>> 6) &&& 7 = (b >>> 6) &&& 7)
    (h2 : (a >>> 3) &&& 7 = (b >>> 3) &&& 7) : a >>> 3 = b >>> 3 := by
  simp only [and7_eq_mod, Nat.shiftRight_eq_div_pow] at h0 h1 h2 ⊢
  omega

private theorem octs3_of_div8_eq {a b : Nat} (h : a >>> 3 = b >>> 3) :
    ((a >>> 9) &&& 7 = (b >>> 9) &&& 7) ∧
    ((a >>> 6) &&& 7 = (b >>> 6) &&& 7) ∧
    ((a >>> 3) &&& 7 = (b >>> 3) &&& 7) := by
  simp only [and7_eq_mod, Nat.shiftRight_eq_div_pow] at h ⊢
  omega

private theorem Page4096.leaf8_modifyLeaf8 {α : Type} (p : Page4096 α) {off off' : Nat}
    (ho : off < 4096) (ho' : off' < 4096) (f : Oct1 (Option α) → Oct1 (Option α)) :
    (p.modifyLeaf8 off f).leaf8 off' =
      if (off' >>> 3) = (off >>> 3) then f (p.leaf8 off) else p.leaf8 off' := by
  unfold Page4096.leaf8 Page4096.modifyLeaf8; dsimp only
  rw [Oct1.get_modifyStrict Oct1.none p (and7_lt_8 _) (and7_lt_8 _) _ forceOct1 forceOct1_eq]
  by_cases h0 : ((off' >>> 9) &&& 7) = ((off >>> 9) &&& 7)
  · simp only [h0, ↓reduceIte]
    rw [Oct1.get_modifyStrict Oct1.none _ (and7_lt_8 _) (and7_lt_8 _) _ forceOct1 forceOct1_eq]
    by_cases h1 : ((off' >>> 6) &&& 7) = ((off >>> 6) &&& 7)
    · simp only [h1, ↓reduceIte]
      rw [Oct1.get_modifyStrict Oct1.none _ (and7_lt_8 _) (and7_lt_8 _) _ forceOct1 forceOct1_eq]
      by_cases h2 : ((off' >>> 3) &&& 7) = ((off >>> 3) &&& 7)
      · simp [div8_eq_of_octs3 ho' ho h0 h1 h2]
      · have hne : (off' >>> 3) ≠ (off >>> 3) := fun he => h2 (octs3_of_div8_eq he).2.2
        simp [h2, hne]
    · have hne : (off' >>> 3) ≠ (off >>> 3) := fun he => h1 (octs3_of_div8_eq he).2.1
      simp [h1, hne]
  · have hne : (off' >>> 3) ≠ (off >>> 3) := fun he => h0 (octs3_of_div8_eq he).1
    simp [h0, hne]

@[simp] theorem Page4096.get?_empty {α : Type} (off : Nat) :
    (Page4096.empty : Page4096 α).get? off = none := rfl

theorem Page4096.get?_setOpt {α : Type} (p : Page4096 α) {off off' : Nat}
    (ho : off < 4096) (ho' : off' < 4096) (v : Option α) :
    (p.setOpt off v).get? off' = if off' = off then v else p.get? off' := by
  unfold Page4096.get? Page4096.setOpt; dsimp only [forceNat_eq]
  rw [Page4096.leaf8_modifyLeaf8 p ho ho']
  by_cases hdiv : (off' >>> 3) = (off >>> 3)
  · simp only [hdiv, ↓reduceIte, Oct1.get_set none _ (and7_lt_8 _) (and7_lt_8 _)]
    have ⟨h0, h1, h2⟩ := octs3_of_div8_eq hdiv
    have hleaf : p.leaf8 off = p.leaf8 off' := by
      unfold Page4096.leaf8; rw [h0, h1, h2]
    by_cases h3 : (off' &&& 7) = (off &&& 7)
    · have heq : off' = off := by
        simp only [and7_eq_mod, Nat.shiftRight_eq_div_pow] at hdiv h3; omega
      simp [heq]
    · have hne : off' ≠ off := fun he => h3 (by rw [he])
      simp [h3, hne, hleaf]
  · have hne : off' ≠ off := fun he => hdiv (by rw [he])
    simp [hdiv, hne]

theorem Page4096.get?_set {α : Type} (p : Page4096 α) {off off' : Nat}
    (ho : off < 4096) (ho' : off' < 4096) (v : α) :
    (p.set off v).get? off' = if off' = off then some v else p.get? off' :=
  Page4096.get?_setOpt p ho ho' (some v)

theorem Page4096.get?_erase {α : Type} (p : Page4096 α) {off off' : Nat}
    (ho : off < 4096) (ho' : off' < 4096) :
    (p.erase off).get? off' = if off' = off then none else p.get? off' :=
  Page4096.get?_setOpt p ho ho' none

theorem Page4096.get?_setLeaf8 {α : Type} (p : Page4096 α) {off off' : Nat}
    (ho : off < 4096) (ho' : off' < 4096) (leaf : Oct1 (Option α)) :
    (p.setLeaf8 off leaf).get? off' =
      if (off' >>> 3) = (off >>> 3) then Oct1.get none leaf (off' &&& 7) else p.get? off' := by
  unfold Page4096.get? Page4096.setLeaf8; dsimp only [forceNat_eq]
  rw [Page4096.leaf8_modifyLeaf8 p ho ho']
  split <;> rfl

theorem Page4096.getLeaf8?_eq {α : Type} (p : Page4096 α) {off off' : Nat}
    (hdiv : off' >>> 3 = off >>> 3) {leaf : Oct1 (Option α)}
    (h : p.getLeaf8? off = some leaf) :
    p.get? off' = Oct1.get none leaf (off' &&& 7) := by
  have ⟨h0, h1, h2⟩ := octs3_of_div8_eq hdiv
  have hleaf : p.leaf8 off' = p.leaf8 off := by unfold Page4096.leaf8; rw [h0, h1, h2]
  unfold Page4096.getLeaf8? at h; dsimp only [forceNat_eq] at h
  cases ht3 : p.leaf8 off with
  | none => rw [ht3] at h; cases h
  | branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    rw [ht3] at h; injection h with hEq; subst hEq
    unfold Page4096.get?; dsimp only [forceNat_eq]; rw [hleaf, ht3]

theorem Page4096.getLeaf8?_none {α : Type} (p : Page4096 α) {off off' : Nat}
    (hdiv : off' >>> 3 = off >>> 3) (h : p.getLeaf8? off = none) :
    p.get? off' = none := by
  have ⟨h0, h1, h2⟩ := octs3_of_div8_eq hdiv
  have hleaf : p.leaf8 off' = p.leaf8 off := by unfold Page4096.leaf8; rw [h0, h1, h2]
  unfold Page4096.getLeaf8? at h; dsimp only [forceNat_eq] at h
  cases ht3 : p.leaf8 off with
  | none => unfold Page4096.get?; dsimp only [forceNat_eq]; rw [hleaf, ht3]; rfl
  | branch _ _ _ _ _ _ _ _ => rw [ht3] at h; cases h

/-- Collision-free 64-bit sparse byte-granular map: 512-bucket 3-level octal index on the low
    9 bits of the 52-bit page number, resolving full 52-bit page keys via bucket association
    lists and 4-level `Page4096 α` tries within each 4 KiB page. -/
abbrev DirtyMap (α : Type) := Oct1 (Oct1 (Oct1 (List (Nat × Page4096 α))))

@[expose] def assocGet? {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, q => cond (q == k) (some v) (assocGet? rest q)

@[expose] def assocSet {α : Type} : List (Nat × α) → Nat → α → List (Nat × α)
  | [], k, v => [(k, v)]
  | (k0, v0) :: rest, k, v =>
    cond (k == k0) ((k, v) :: rest) ((k0, v0) :: assocSet rest k v)

@[expose] def assocErase {α : Type} : List (Nat × α) → Nat → List (Nat × α)
  | [], _ => []
  | (k0, v0) :: rest, k =>
    cond (k == k0) (assocErase rest k) ((k0, v0) :: assocErase rest k)

@[expose] def assocModifyIfPresent {α : Type} (f : Page4096 α → Page4096 α) (k : Nat) :
    List (Nat × Page4096 α) → List (Nat × Page4096 α)
  | [] => []
  | (k0, v0) :: rest =>
    cond (k == k0)
      (forceOct1 (f v0) fun v' => (k0, v') :: rest)
      ((k0, v0) :: assocModifyIfPresent f k rest)

private theorem assocGet?_set {α : Type} (xs : List (Nat × α)) (k q : Nat) (v : α) :
    assocGet? (assocSet xs k v) q = if q = k then some v else assocGet? xs q := by
  induction xs with
  | nil =>
    simp only [assocSet, assocGet?]
    by_cases h : q = k <;> simp [h]
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    simp only [assocSet]
    by_cases hk : k = k0
    · simp only [hk, beq_self_eq_true, Bool.cond_true, assocGet?]
      by_cases hq : q = k0 <;> simp [hq]
    · have hkb : (k == k0) = false := beq_false_of_ne hk
      simp only [hkb, Bool.cond_false, assocGet?]
      by_cases hq0 : q = k0
      · have hqk : k0 ≠ k := fun h => hk h.symm
        subst hq0; simp [hqk]
      · have hqb : (q == k0) = false := beq_false_of_ne hq0
        simp only [hqb, Bool.cond_false]; exact ih

private theorem assocGet?_erase {α : Type} (xs : List (Nat × α)) (k q : Nat) :
    assocGet? (assocErase xs k) q = if q = k then none else assocGet? xs q := by
  induction xs with
  | nil =>
    simp only [assocErase, assocGet?]
    split <;> rfl
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    simp only [assocErase]
    by_cases hk : k = k0
    · subst hk
      simp only [beq_self_eq_true, Bool.cond_true, ih, assocGet?]
      by_cases hq : q = k <;> simp [hq]
    · have hkb : (k == k0) = false := beq_false_of_ne hk
      simp only [hkb, Bool.cond_false, assocGet?, ih]
      by_cases hq0 : q = k0
      · have hqk : k0 ≠ k := fun h => hk h.symm
        subst hq0; simp [hqk]
      · have hqb : (q == k0) = false := beq_false_of_ne hq0
        simp only [hqb, Bool.cond_false]

private theorem assocGet?_modifyIfPresent {α : Type} (f : Page4096 α → Page4096 α)
    (xs : List (Nat × Page4096 α)) (k q : Nat) :
    assocGet? (assocModifyIfPresent f k xs) q =
      if q = k then (assocGet? xs q).map f else assocGet? xs q := by
  induction xs with
  | nil =>
    simp only [assocModifyIfPresent, assocGet?]
    split <;> rfl
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    simp only [assocModifyIfPresent]
    by_cases hk : k = k0
    · subst hk
      simp only [beq_self_eq_true, Bool.cond_true, forceOct1_eq, assocGet?]
      by_cases hq : q = k <;> simp [hq]
    · have hkb : (k == k0) = false := beq_false_of_ne hk
      simp only [hkb, Bool.cond_false, assocGet?]
      by_cases hq0 : q = k0
      · have hqk : k0 ≠ k := fun h => hk h.symm
        subst hq0; simp [hqk]
      · have hqb : (q == k0) = false := beq_false_of_ne hq0
        simp only [hqb, Bool.cond_false]; exact ih

@[expose] def DirtyMap.empty {α : Type} : DirtyMap α := .none

/-- `O(1)` conservative empty check (`true` implies every lookup returns `none`). -/
@[expose, inline] def DirtyMap.isEmpty {α : Type} : DirtyMap α → Bool
  | .none => true
  | .branch _ _ _ _ _ _ _ _ => false

/-- Force the root node of a `DirtyMap α` to WHNF before invoking `k`. -/
@[expose, inline] def DirtyMap.force {α β : Type} (dm : DirtyMap α) (k : DirtyMap α → β) : β :=
  forceOct1 dm k

@[simp] theorem DirtyMap.isEmpty_empty {α : Type} :
    (DirtyMap.empty : DirtyMap α).isEmpty = true := rfl

@[simp] theorem DirtyMap.force_eq {α β : Type} (dm : DirtyMap α) (k : DirtyMap α → β) :
    dm.force k = k dm :=
  forceOct1_eq dm k

@[expose, inline] def DirtyMap.bucket {α : Type} (dm : DirtyMap α) (page : Nat) :
    List (Nat × Page4096 α) :=
  let t1 := Oct1.get .none dm ((page >>> 6) &&& 7)
  let t2 := Oct1.get .none t1 ((page >>> 3) &&& 7)
  Oct1.get [] t2 (page &&& 7)

@[expose, inline] def DirtyMap.modifyBucket {α : Type} (dm : DirtyMap α) (page : Nat)
    (f : List (Nat × Page4096 α) → List (Nat × Page4096 α)) : DirtyMap α :=
  Oct1.modifyStrict .none dm ((page >>> 6) &&& 7) (fun t1 =>
    Oct1.modifyStrict .none t1 ((page >>> 3) &&& 7) (fun t2 =>
      Oct1.modifyStrict [] t2 (page &&& 7) f forceList) forceOct1) forceOct1

/-- Look up 64-bit address `a` in `dm` (`O(1)` fast path when `dm` is `.none`). -/
@[expose] def DirtyMap.get? {α : Type} : DirtyMap α → BitVec 64 → Option α
  | .none, _ => none
  | dm@(.branch _ _ _ _ _ _ _ _), a =>
    forceNat a.toNat fun an =>
      forceNat (an >>> 12) fun page =>
        Option.casesOn (motive := fun _ => Option α) (assocGet? (dm.bucket page) page)
          none fun pg => pg.get? (an &&& 0xfff)

/-- Insert or overwrite entry `a ↦ v` in `dm`, forcing modified spine nodes to WHNF. -/
@[expose] def DirtyMap.set {α : Type} (dm : DirtyMap α) (a : BitVec 64) (v : α) : DirtyMap α :=
  forceNat a.toNat fun an =>
    forceNat (an >>> 12) fun page =>
      let off := an &&& 0xfff
      dm.modifyBucket page fun bkt =>
        let pg := (assocGet? bkt page).getD Page4096.empty
        forceOct1 (pg.set off v) fun pg'' => assocSet bkt page pg''

/-- Erase a single 64-bit address `a` from `dm` without allocating pages when absent. -/
@[expose] def DirtyMap.erase {α : Type} : DirtyMap α → BitVec 64 → DirtyMap α
  | .none, _ => .none
  | dm@(.branch _ _ _ _ _ _ _ _), a =>
    forceNat a.toNat fun an =>
      forceNat (an >>> 12) fun page =>
        let off := an &&& 0xfff
        dm.modifyBucket page fun bkt =>
          assocModifyIfPresent (fun pg => pg.erase off) page bkt

/-- Retrieve the 8-byte aligned leaf covering `a`, if materialized in `dm`. -/
@[expose] def DirtyMap.getLeaf8? {α : Type} : DirtyMap α → BitVec 64 → Option (Oct1 (Option α))
  | .none, _ => none
  | dm@(.branch _ _ _ _ _ _ _ _), a =>
    forceNat a.toNat fun an =>
      forceNat (an >>> 12) fun page =>
        Option.casesOn (motive := fun _ => Option (Oct1 (Option α)))
          (assocGet? (dm.bucket page) page) none fun pg => pg.getLeaf8? (an &&& 0xfff)

/-- Replace the entire 8-byte aligned leaf covering `a` in `dm`. -/
@[expose] def DirtyMap.setLeaf8 {α : Type} (dm : DirtyMap α) (a : BitVec 64)
    (leaf : Oct1 (Option α)) : DirtyMap α :=
  forceNat a.toNat fun an =>
    forceNat (an >>> 12) fun page =>
      let off := an &&& 0xfff
      dm.modifyBucket page fun bkt =>
        let pg := (assocGet? bkt page).getD Page4096.empty
        forceOct1 (pg.setLeaf8 off leaf) fun pg'' => assocSet bkt page pg''

/-- Erase all entries belonging to 4 KiB page `page = a.toNat >>> 12`. -/
@[expose] def DirtyMap.erasePage {α : Type} (dm : DirtyMap α) (page : Nat) : DirtyMap α :=
  forceNat page fun p => dm.modifyBucket p fun bkt => assocErase bkt p

/-- Erase `np` consecutive 4 KiB pages starting at `p0`. -/
@[expose] def DirtyMap.erasePages {α : Type} (dm : DirtyMap α) : Nat → Nat → DirtyMap α
  | _, 0 => dm
  | p0, k + 1 => DirtyMap.erasePages (dm.erasePage p0) (p0 + 1) k

private def DirtyMap.getAux {α : Type} (dm : DirtyMap α) (a : BitVec 64) : Option α :=
  Option.casesOn (motive := fun _ => Option α)
    (assocGet? (dm.bucket (a.toNat >>> 12)) (a.toNat >>> 12))
    none fun pg => pg.get? (a.toNat &&& 0xfff)

private theorem DirtyMap.get?_eq_getAux {α : Type} (dm : DirtyMap α) (a : BitVec 64) :
    dm.get? a = dm.getAux a := by
  cases dm <;> rfl

private def DirtyMap.getLeaf8Aux {α : Type} (dm : DirtyMap α) (a : BitVec 64) :
    Option (Oct1 (Option α)) :=
  Option.casesOn (motive := fun _ => Option (Oct1 (Option α)))
    (assocGet? (dm.bucket (a.toNat >>> 12)) (a.toNat >>> 12))
    none fun pg => pg.getLeaf8? (a.toNat &&& 0xfff)

private theorem DirtyMap.getLeaf8?_eq_getLeaf8Aux {α : Type} (dm : DirtyMap α) (a : BitVec 64) :
    dm.getLeaf8? a = dm.getLeaf8Aux a := by
  cases dm <;> rfl

private theorem DirtyMap.getPage?_modifyBucket {α : Type} (dm : DirtyMap α) (p p' : Nat)
    (f : List (Nat × Page4096 α) → List (Nat × Page4096 α))
    (hf : ∀ bkt q, q ≠ p → assocGet? (f bkt) q = assocGet? bkt q) :
    assocGet? ((dm.modifyBucket p f).bucket p') p' =
      if p' = p then assocGet? (f (dm.bucket p)) p else assocGet? (dm.bucket p') p' := by
  unfold DirtyMap.bucket DirtyMap.modifyBucket; dsimp only
  rw [Oct1.get_modifyStrict Oct1.none dm (and7_lt_8 _) (and7_lt_8 _) _ forceOct1 forceOct1_eq]
  by_cases h0 : ((p' >>> 6) &&& 7) = ((p >>> 6) &&& 7)
  · simp only [h0, ↓reduceIte]
    rw [Oct1.get_modifyStrict Oct1.none _ (and7_lt_8 _) (and7_lt_8 _) _ forceOct1 forceOct1_eq]
    by_cases h1 : ((p' >>> 3) &&& 7) = ((p >>> 3) &&& 7)
    · simp only [h1, ↓reduceIte]
      rw [Oct1.get_modifyStrict [] _ (and7_lt_8 _) (and7_lt_8 _) _ forceList forceList_eq]
      by_cases h2 : (p' &&& 7) = (p &&& 7)
      · simp only [h2, ↓reduceIte]
        by_cases hp : p' = p
        · subst hp; simp
        · simp [hp, hf _ _ hp]
      · have hne : p' ≠ p := fun h => h2 (by rw [h])
        simp [h2, hne]
    · have hne : p' ≠ p := fun h => h1 (by rw [h])
      simp [h1, hne]
  · have hne : p' ≠ p := fun h => h0 (by rw [h])
    simp [h0, hne]

@[simp] theorem DirtyMap.get?_empty {α : Type} (a : BitVec 64) :
    (DirtyMap.empty : DirtyMap α).get? a = none := rfl

theorem DirtyMap.get?_of_isEmpty {α : Type} {dm : DirtyMap α} (h : dm.isEmpty = true)
    (a : BitVec 64) : dm.get? a = none := by
  cases dm with
  | none => rfl
  | branch _ _ _ _ _ _ _ _ => cases h

private theorem andfff_lt_4096 (n : Nat) : n &&& 0xfff < 4096 := by
  have : n &&& 0xfff = n % 4096 := Nat.and_two_pow_sub_one_eq_mod n 12
  omega

private theorem bv64_eq_of_page_off {a a' : BitVec 64}
    (hp : a'.toNat >>> 12 = a.toNat >>> 12)
    (hoff : (a'.toNat &&& 0xfff) = (a.toNat &&& 0xfff)) : a' = a := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Nat.and_two_pow_sub_one_eq_mod a'.toNat 12
  have h2 := Nat.and_two_pow_sub_one_eq_mod a.toNat 12
  change a'.toNat &&& 4095 = a'.toNat % 4096 at h1
  change a.toNat &&& 4095 = a.toNat % 4096 at h2
  have hhi : a'.toNat / 4096 = a.toNat / 4096 := by
    simpa [Nat.shiftRight_eq_div_pow] using hp
  omega

theorem DirtyMap.get?_set {α : Type} (dm : DirtyMap α) (a a' : BitVec 64) (v : α) :
    (dm.set a v).get? a' = if a' = a then some v else dm.get? a' := by
  rw [DirtyMap.get?_eq_getAux, DirtyMap.get?_eq_getAux]
  unfold DirtyMap.getAux DirtyMap.set; dsimp only [forceNat_eq]
  rw [DirtyMap.getPage?_modifyBucket dm (a.toNat >>> 12) (a'.toNat >>> 12) _
    (fun bkt q hq => by simp [forceOct1_eq, assocGet?_set, hq])]
  by_cases hp : (a'.toNat >>> 12) = (a.toNat >>> 12)
  · simp only [hp, ↓reduceIte, forceOct1_eq, assocGet?_set]
    rw [Page4096.get?_set _ (andfff_lt_4096 a.toNat) (andfff_lt_4096 a'.toNat)]
    by_cases hoff : (a'.toNat &&& 0xfff) = (a.toNat &&& 0xfff)
    · simp [bv64_eq_of_page_off hp hoff]
    · have hne : a' ≠ a := fun h => hoff (by rw [h])
      simp only [hoff, ↓reduceIte, hne]
      cases assocGet? (dm.bucket (a.toNat >>> 12)) (a.toNat >>> 12) <;> rfl
  · have hne : a' ≠ a := fun h => hp (by rw [h])
    simp [hp, hne]

@[simp] theorem DirtyMap.get?_set_eq {α : Type} (dm : DirtyMap α) (a : BitVec 64) (v : α) :
    (dm.set a v).get? a = some v := by
  simp [DirtyMap.get?_set]

theorem DirtyMap.get?_set_ne {α : Type} (dm : DirtyMap α) {a a' : BitVec 64} (h : a' ≠ a) (v : α) :
    (dm.set a v).get? a' = dm.get? a' := by
  simp [DirtyMap.get?_set, h]

theorem DirtyMap.get?_erase {α : Type} (dm : DirtyMap α) (a a' : BitVec 64) :
    (dm.erase a).get? a' = if a' = a then none else dm.get? a' := by
  cases dm with
  | none =>
    simp only [DirtyMap.erase, DirtyMap.get?]
    split <;> rfl
  | branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    rw [DirtyMap.get?_eq_getAux, DirtyMap.get?_eq_getAux]
    unfold DirtyMap.getAux DirtyMap.erase; dsimp only [forceNat_eq]
    rw [DirtyMap.getPage?_modifyBucket _ (a.toNat >>> 12) (a'.toNat >>> 12) _
      (fun bkt q hq => by simp [assocGet?_modifyIfPresent, hq])]
    by_cases hp : (a'.toNat >>> 12) = (a.toNat >>> 12)
    · simp only [hp, ↓reduceIte, assocGet?_modifyIfPresent]
      cases assocGet? (DirtyMap.bucket (.branch c0 c1 c2 c3 c4 c5 c6 c7) (a.toNat >>> 12))
          (a.toNat >>> 12) with
      | none => dsimp only [Option.map]; split <;> rfl
      | some pg =>
        dsimp only [Option.map]
        rw [Page4096.get?_erase pg (andfff_lt_4096 a.toNat) (andfff_lt_4096 a'.toNat)]
        by_cases hoff : (a'.toNat &&& 0xfff) = (a.toNat &&& 0xfff)
        · simp [bv64_eq_of_page_off hp hoff]
        · have hne : a' ≠ a := fun h => hoff (by rw [h])
          simp [hoff, hne]
    · have hne : a' ≠ a := fun h => hp (by rw [h])
      simp [hp, hne]

@[simp] theorem DirtyMap.get?_erase_eq {α : Type} (dm : DirtyMap α) (a : BitVec 64) :
    (dm.erase a).get? a = none := by
  simp [DirtyMap.get?_erase]

theorem DirtyMap.get?_erase_ne {α : Type} (dm : DirtyMap α) {a a' : BitVec 64} (h : a' ≠ a) :
    (dm.erase a).get? a' = dm.get? a' := by
  simp [DirtyMap.get?_erase, h]

private theorem div8_split (a b : Nat) :
    (a >>> 3 = b >>> 3) ↔ (a >>> 12 = b >>> 12 ∧ (a &&& 0xfff) >>> 3 = (b &&& 0xfff) >>> 3) := by
  have ha : a &&& 0xfff = a % 4096 := Nat.and_two_pow_sub_one_eq_mod a 12
  have hb : b &&& 0xfff = b % 4096 := Nat.and_two_pow_sub_one_eq_mod b 12
  simp only [Nat.shiftRight_eq_div_pow, ha, hb]
  omega

private theorem andfff_and7 (n : Nat) : (n &&& 0xfff) &&& 7 = n &&& 7 := by
  have h1 := Nat.and_two_pow_sub_one_eq_mod n 12
  have h2 := Nat.and_two_pow_sub_one_eq_mod (n &&& 0xfff) 3
  have h3 := Nat.and_two_pow_sub_one_eq_mod n 3
  change n &&& 4095 = n % 4096 at h1
  change (n &&& 0xfff) &&& 7 = (n &&& 0xfff) % 8 at h2
  change n &&& 7 = n % 8 at h3
  omega

theorem DirtyMap.get?_setLeaf8 {α : Type} (dm : DirtyMap α) (a a' : BitVec 64)
    (leaf : Oct1 (Option α)) :
    (dm.setLeaf8 a leaf).get? a' =
      if (a'.toNat >>> 3) = (a.toNat >>> 3) then Oct1.get none leaf (a'.toNat &&& 7)
      else dm.get? a' := by
  rw [DirtyMap.get?_eq_getAux, DirtyMap.get?_eq_getAux]
  unfold DirtyMap.getAux DirtyMap.setLeaf8; dsimp only [forceNat_eq]
  rw [DirtyMap.getPage?_modifyBucket dm (a.toNat >>> 12) (a'.toNat >>> 12) _
    (fun bkt q hq => by simp [forceOct1_eq, assocGet?_set, hq])]
  by_cases hp : (a'.toNat >>> 12) = (a.toNat >>> 12)
  · simp only [hp, ↓reduceIte, forceOct1_eq, assocGet?_set]
    rw [Page4096.get?_setLeaf8 _ (andfff_lt_4096 a.toNat) (andfff_lt_4096 a'.toNat)]
    by_cases hoff : ((a'.toNat &&& 0xfff) >>> 3) = ((a.toNat &&& 0xfff) >>> 3)
    · have hdiv : a'.toNat >>> 3 = a.toNat >>> 3 := (div8_split a'.toNat a.toNat).mpr ⟨hp, hoff⟩
      simp only [hoff, ↓reduceIte, hdiv, andfff_and7]
    · have hndiv : a'.toNat >>> 3 ≠ a.toNat >>> 3 :=
        fun he => hoff ((div8_split a'.toNat a.toNat).mp he).2
      simp only [hoff, ↓reduceIte, hndiv]
      cases assocGet? (dm.bucket (a.toNat >>> 12)) (a.toNat >>> 12) <;> rfl
  · have hndiv : a'.toNat >>> 3 ≠ a.toNat >>> 3 :=
      fun he => hp ((div8_split a'.toNat a.toNat).mp he).1
    simp [hp, hndiv]

theorem DirtyMap.getLeaf8?_eq {α : Type} (dm : DirtyMap α) {a a' : BitVec 64}
    (hdiv : a'.toNat >>> 3 = a.toNat >>> 3) {leaf : Oct1 (Option α)}
    (h : dm.getLeaf8? a = some leaf) :
    dm.get? a' = Oct1.get none leaf (a'.toNat &&& 7) := by
  have ⟨hp, hoff⟩ := (div8_split a'.toNat a.toNat).mp hdiv
  rw [DirtyMap.getLeaf8?_eq_getLeaf8Aux] at h
  rw [DirtyMap.get?_eq_getAux]
  unfold DirtyMap.getLeaf8Aux at h; unfold DirtyMap.getAux
  rw [hp]
  cases hpg : assocGet? (dm.bucket (a.toNat >>> 12)) (a.toNat >>> 12) with
  | none => rw [hpg] at h; cases h
  | some pg =>
    rw [hpg] at h
    simpa [andfff_and7] using Page4096.getLeaf8?_eq pg hoff h

theorem DirtyMap.getLeaf8?_add_eq {α : Type} (dm : DirtyMap α) {a : BitVec 64}
    {leaf : Oct1 (Option α)} (h : dm.getLeaf8? a = some leaf)
    {i : Nat} (hi : (a.toNat &&& 7) + i < 8) :
    dm.get? (a + BitVec.ofNat 64 i) = Oct1.get none leaf ((a.toNat &&& 7) + i) := by
  have hlt64 : a.toNat < 2 ^ 64 := a.isLt
  have hmod8 : a.toNat &&& 7 = a.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  have htoNat : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdiv : (a + BitVec.ofNat 64 i).toNat >>> 3 = a.toNat >>> 3 := by
    rw [htoNat]; simp only [Nat.shiftRight_eq_div_pow]; omega
  have hand : (a + BitVec.ofNat 64 i).toNat &&& 7 = (a.toNat &&& 7) + i := by
    rw [htoNat, Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
  rw [DirtyMap.getLeaf8?_eq dm hdiv h, hand]

theorem DirtyMap.getLeaf8?_none {α : Type} (dm : DirtyMap α) {a a' : BitVec 64}
    (hdiv : a'.toNat >>> 3 = a.toNat >>> 3) (h : dm.getLeaf8? a = none) :
    dm.get? a' = none := by
  have ⟨hp, hoff⟩ := (div8_split a'.toNat a.toNat).mp hdiv
  rw [DirtyMap.getLeaf8?_eq_getLeaf8Aux] at h
  rw [DirtyMap.get?_eq_getAux]
  unfold DirtyMap.getLeaf8Aux at h; unfold DirtyMap.getAux
  rw [hp]
  cases hpg : assocGet? (dm.bucket (a.toNat >>> 12)) (a.toNat >>> 12) with
  | none => rfl
  | some pg => rw [hpg] at h; exact Page4096.getLeaf8?_none pg hoff h

theorem DirtyMap.getLeaf8?_add_none {α : Type} (dm : DirtyMap α) {a : BitVec 64}
    (h : dm.getLeaf8? a = none) {i : Nat} (hi : (a.toNat &&& 7) + i < 8) :
    dm.get? (a + BitVec.ofNat 64 i) = none := by
  have hlt64 : a.toNat < 2 ^ 64 := a.isLt
  have hmod8 : a.toNat &&& 7 = a.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  have htoNat : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdiv : (a + BitVec.ofNat 64 i).toNat >>> 3 = a.toNat >>> 3 := by
    rw [htoNat]; simp only [Nat.shiftRight_eq_div_pow]; omega
  exact DirtyMap.getLeaf8?_none dm hdiv h

theorem DirtyMap.get?_erasePage {α : Type} (dm : DirtyMap α) (page : Nat) (a : BitVec 64) :
    (dm.erasePage page).get? a = if (a.toNat >>> 12) = page then none else dm.get? a := by
  rw [DirtyMap.get?_eq_getAux, DirtyMap.get?_eq_getAux]
  unfold DirtyMap.getAux DirtyMap.erasePage; dsimp only [forceNat_eq]
  rw [DirtyMap.getPage?_modifyBucket dm page (a.toNat >>> 12) _
    (fun bkt q hq => by simp [assocGet?_erase, hq])]
  by_cases hp : (a.toNat >>> 12) = page <;> simp [hp, assocGet?_erase]

theorem DirtyMap.get?_erasePages {α : Type} (dm : DirtyMap α) (p0 np : Nat) (a : BitVec 64) :
    (dm.erasePages p0 np).get? a =
      if p0 ≤ (a.toNat >>> 12) ∧ (a.toNat >>> 12) < p0 + np then none else dm.get? a := by
  induction np generalizing dm p0 with
  | zero =>
    have hf : ¬ (p0 ≤ (a.toNat >>> 12) ∧ (a.toNat >>> 12) < p0 + 0) := by omega
    simp only [DirtyMap.erasePages, hf, ↓reduceIte]
  | succ k ih =>
    simp only [DirtyMap.erasePages, ih, DirtyMap.get?_erasePage]
    by_cases h1 : p0 + 1 ≤ (a.toNat >>> 12) ∧ (a.toNat >>> 12) < (p0 + 1) + k
    · have h2 : p0 ≤ (a.toNat >>> 12) ∧ (a.toNat >>> 12) < p0 + (k + 1) := by omega
      simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h0 : (a.toNat >>> 12) = p0
      · simp only [h0, Nat.le_refl, show p0 < p0 + (k + 1) by omega, and_self, ↓reduceIte]
      · have h2 : ¬ (p0 ≤ (a.toNat >>> 12) ∧ (a.toNat >>> 12) < p0 + (k + 1)) := by omega
        simp only [h0, h2, ↓reduceIte]

/-! ## 4. Balanced 8-Byte-Chunk `ByteTree` -/

/-- Unboxed 8-byte leaf chunk for `O(log N)` byte and 32-bit word lookups. -/
structure Chunk8 where
  b0 : BitVec 8
  b1 : BitVec 8
  b2 : BitVec 8
  b3 : BitVec 8
  b4 : BitVec 8
  b5 : BitVec 8
  b6 : BitVec 8
  b7 : BitVec 8
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for Chunk8
end

/-- All-zero 8-byte leaf chunk. -/
@[expose] def Chunk8.zero : Chunk8 :=
  ⟨0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8⟩

@[expose, inline] def Chunk8.get? (c : Chunk8) : Nat → Option (BitVec 8)
  | 0 => some c.b0
  | 1 => some c.b1
  | 2 => some c.b2
  | 3 => some c.b3
  | 4 => some c.b4
  | 5 => some c.b5
  | 6 => some c.b6
  | 7 => some c.b7
  | _ => none

@[expose] def Chunk8.toList (c : Chunk8) : List (BitVec 8) :=
  [c.b0, c.b1, c.b2, c.b3, c.b4, c.b5, c.b6, c.b7]

theorem Chunk8.get?_eq_toList (c : Chunk8) (i : Nat) :
    c.get? i = c.toList[i]? := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

/-- Little-endian 32-bit word read from `Chunk8` at byte offset `0..4`. -/
@[expose, inline] def Chunk8.get4? (c : Chunk8) : Nat → Option (BitVec 32)
  | 0 => some (c.b3 ++ c.b2 ++ c.b1 ++ c.b0)
  | 1 => some (c.b4 ++ c.b3 ++ c.b2 ++ c.b1)
  | 2 => some (c.b5 ++ c.b4 ++ c.b3 ++ c.b2)
  | 3 => some (c.b6 ++ c.b5 ++ c.b4 ++ c.b3)
  | 4 => some (c.b7 ++ c.b6 ++ c.b5 ++ c.b4)
  | _ => none

theorem Chunk8.get4?_eq_some (c : Chunk8) (i : Nat) (w : BitVec 32) :
    c.get4? i = some w ↔
      ∃ b0 b1 b2 b3,
        c.get? i = some b0 ∧ c.get? (i + 1) = some b1 ∧
        c.get? (i + 2) = some b2 ∧ c.get? (i + 3) = some b3 ∧
        w = b3 ++ b2 ++ b1 ++ b0 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 =>
    simp [Chunk8.get4?, Chunk8.get?]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | 5 | 6 | 7 | _ + 8 =>
    simp [Chunk8.get4?, Chunk8.get?]

/-- Balanced binary tree over byte slices with unboxed 8-byte `Chunk8` leaves. -/
inductive ByteTree where
  | empty
  | oct (c : Chunk8)
  | chunk (len : Nat) (bs : List (BitVec 8))
  | node (leftLen : Nat) (l r : ByteTree)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for ByteTree
end

@[expose] def ByteTree.len : ByteTree → Nat
  | .empty => 0
  | .oct _ => 8
  | .chunk len _ => len
  | .node leftLen _ r => leftLen + r.len

@[expose] def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

theorem listGetOpt_eq_getElem? {α : Type} (xs : List α) (i : Nat) :
    listGetOpt xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n

@[expose] def ByteTree.get? : ByteTree → Nat → Option (BitVec 8)
  | .empty, _ => none
  | .oct c, i => c.get? i
  | .chunk _ bs, i => listGetOpt bs i
  | .node leftLen l r, i => if i < leftLen then l.get? i else r.get? (i - leftLen)

@[expose] def listGet4? : List (BitVec 8) → Nat → Option (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: _, 0 => some (b3 ++ b2 ++ b1 ++ b0)
  | _ :: xs, n + 1 => listGet4? xs n
  | _, _ => none

theorem listGet4?_eq_some (bs : List (BitVec 8)) (i : Nat) (w : BitVec 32) :
    listGet4? bs i = some w ↔
      ∃ b0 b1 b2 b3,
        listGetOpt bs i = some b0 ∧ listGetOpt bs (i + 1) = some b1 ∧
        listGetOpt bs (i + 2) = some b2 ∧ listGetOpt bs (i + 3) = some b3 ∧
        w = b3 ++ b2 ++ b1 ++ b0 := by
  induction bs generalizing i with
  | nil => cases i <;> simp [listGet4?, listGetOpt]
  | cons x xs ih =>
    cases i with
    | zero =>
      rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩ <;>
        simp [listGet4?, listGetOpt]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    | succ n =>
      simpa [listGet4?, listGetOpt, Nat.succ_add] using ih n

@[expose, inline] def combine4Opt :
    Option (BitVec 8) → Option (BitVec 8) → Option (BitVec 8) → Option (BitVec 8) →
    Option (BitVec 32)
  | some b0, some b1, some b2, some b3 => some (b3 ++ b2 ++ b1 ++ b0)
  | _, _, _, _ => none

/-- Little-endian 32-bit word lookup at byte offset `i` in `ByteTree`. -/
@[expose] def ByteTree.get4? : ByteTree → Nat → Option (BitVec 32)
  | .empty, _ => none
  | .oct c, i => c.get4? i
  | .chunk _ bs, i => listGet4? bs i
  | .node leftLen l r, i =>
    if i + 4 ≤ leftLen then l.get4? i
    else if leftLen ≤ i then r.get4? (i - leftLen)
    else
      combine4Opt
        (l.get? i)
        (if i + 1 < leftLen then l.get? (i + 1) else r.get? (i + 1 - leftLen))
        (if i + 2 < leftLen then l.get? (i + 2) else r.get? (i + 2 - leftLen))
        (r.get? (i + 3 - leftLen))

theorem ByteTree.get4?_eq_some (t : ByteTree) (i : Nat) (w : BitVec 32) :
    t.get4? i = some w ↔
      ∃ b0 b1 b2 b3,
        t.get? i = some b0 ∧
        t.get? (i + 1) = some b1 ∧
        t.get? (i + 2) = some b2 ∧
        t.get? (i + 3) = some b3 ∧
        w = b3 ++ b2 ++ b1 ++ b0 := by
  induction t generalizing i with
  | empty => simp [ByteTree.get4?, ByteTree.get?]
  | oct c => exact Chunk8.get4?_eq_some c i w
  | chunk _ bs => exact listGet4?_eq_some bs i w
  | node leftLen l r ihl ihr =>
    unfold ByteTree.get4?
    by_cases h1 : i + 4 ≤ leftLen
    · have hi0 : i < leftLen := by omega
      have hi1 : i + 1 < leftLen := by omega
      have hi2 : i + 2 < leftLen := by omega
      have hi3 : i + 3 < leftLen := by omega
      simp only [h1, ↓reduceIte, ByteTree.get?, hi0, hi1, hi2, hi3]
      exact ihl i
    · simp only [h1, ↓reduceIte]
      by_cases h2 : leftLen ≤ i
      · have hn0 : ¬ (i < leftLen) := by omega
        have hn1 : ¬ (i + 1 < leftLen) := by omega
        have hn2 : ¬ (i + 2 < leftLen) := by omega
        have hn3 : ¬ (i + 3 < leftLen) := by omega
        have hd1 : i + 1 - leftLen = (i - leftLen) + 1 := by omega
        have hd2 : i + 2 - leftLen = (i - leftLen) + 2 := by omega
        have hd3 : i + 3 - leftLen = (i - leftLen) + 3 := by omega
        simp only [h2, ↓reduceIte, ByteTree.get?, hn0, hn1, hn2, hn3, hd1, hd2, hd3]
        exact ihr (i - leftLen)
      · have hi0 : i < leftLen := by omega
        have hn3 : ¬ (i + 3 < leftLen) := by omega
        simp only [h2, ↓reduceIte, ByteTree.get?, hi0, hn3]
        cases l.get? i <;>
          cases (if i + 1 < leftLen then l.get? (i + 1) else r.get? (i + 1 - leftLen)) <;>
          cases (if i + 2 < leftLen then l.get? (i + 2) else r.get? (i + 2 - leftLen)) <;>
          cases r.get? (i + 3 - leftLen) <;>
          simp [combine4Opt, eq_comm]

/-- Soundness predicate asserting `t` has the exact length and byte contents of `bs`. -/
@[expose] def ByteTree.Matches (t : ByteTree) (bs : List (BitVec 8)) : Prop :=
  t.len = bs.length ∧ ∀ i, t.get? i = bs[i]?

theorem ByteTree.matches_empty : ByteTree.empty.Matches [] :=
  ⟨rfl, fun _ => rfl⟩

theorem ByteTree.matches_oct (c : Chunk8) :
    (ByteTree.oct c).Matches c.toList :=
  ⟨rfl, fun i => c.get?_eq_toList i⟩

theorem ByteTree.matches_chunk (bs : List (BitVec 8)) :
    (ByteTree.chunk bs.length bs).Matches bs :=
  ⟨rfl, fun i => listGetOpt_eq_getElem? bs i⟩

theorem ByteTree.matches_node {l r : ByteTree} {bs1 bs2 : List (BitVec 8)}
    (hl : l.Matches bs1) (hr : r.Matches bs2) :
    (ByteTree.node bs1.length l r).Matches (bs1 ++ bs2) := by
  refine ⟨by simp [ByteTree.len, hr.1, List.length_append], fun i => ?_⟩
  simp only [ByteTree.get?]
  by_cases hlt : i < bs1.length
  · simp [hlt, hl.2 i, List.getElem?_append_left hlt]
  · simp [hlt, hr.2 (i - bs1.length), List.getElem?_append_right (Nat.le_of_not_lt hlt)]

@[expose] def ByteTree.toLeaves : List (BitVec 8) → List ByteTree
  | [] => []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    .oct ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ :: toLeaves rest
  | [b0] => [.chunk 1 [b0]]
  | [b0, b1] => [.chunk 2 [b0, b1]]
  | [b0, b1, b2] => [.chunk 3 [b0, b1, b2]]
  | [b0, b1, b2, b3] => [.chunk 4 [b0, b1, b2, b3]]
  | [b0, b1, b2, b3, b4] => [.chunk 5 [b0, b1, b2, b3, b4]]
  | [b0, b1, b2, b3, b4, b5] => [.chunk 6 [b0, b1, b2, b3, b4, b5]]
  | [b0, b1, b2, b3, b4, b5, b6] => [.chunk 7 [b0, b1, b2, b3, b4, b5, b6]]

@[expose] def ByteTree.mergePairs : List ByteTree → List ByteTree
  | [] => []
  | [t] => [t]
  | l :: r :: rest => .node l.len l r :: mergePairs rest

@[expose] def ByteTree.foldTrees : List ByteTree → ByteTree
  | [] => .empty
  | [t] => t
  | t :: rest => .node t.len t (foldTrees rest)

@[expose] def ByteTree.mergeRounds : Nat → List ByteTree → ByteTree
  | _, [] => .empty
  | _, [t] => t
  | 0, ts => foldTrees ts
  | fuel + 1, ts => mergeRounds fuel (mergePairs ts)

/-- Build a balanced `ByteTree` from a byte list (depth `≤ 24` for slices up to 128 MiB). -/
@[expose] def ByteTree.ofBytes (bs : List (BitVec 8)) : ByteTree :=
  ByteTree.mergeRounds 24 (ByteTree.toLeaves bs)

/-- Alias for `ByteTree.ofBytes`. -/
@[expose, inline] def ByteTree.ofList (bs : List (BitVec 8)) : ByteTree :=
  ByteTree.ofBytes bs

private def ByteTree.toFlatBytes : ByteTree → List (BitVec 8)
  | .empty => []
  | .oct c => c.toList
  | .chunk _ bs => bs
  | .node _ l r => l.toFlatBytes ++ r.toFlatBytes

private def ByteTree.WellFormed : ByteTree → Prop
  | .empty => True
  | .oct _ => True
  | .chunk len bs => len = bs.length
  | .node leftLen l r => leftLen = l.toFlatBytes.length ∧ l.WellFormed ∧ r.WellFormed

private theorem ByteTree.wellFormed_matches {t : ByteTree} (hw : t.WellFormed) :
    t.Matches t.toFlatBytes := by
  induction t with
  | empty => exact ByteTree.matches_empty
  | oct c => exact ByteTree.matches_oct c
  | chunk len bs => rcases hw with rfl; exact ByteTree.matches_chunk bs
  | node leftLen l r ihl ihr =>
    rcases hw with ⟨rfl, hwl, hwr⟩
    exact ByteTree.matches_node (ihl hwl) (ihr hwr)

private theorem ByteTree.len_eq_toFlatBytes {t : ByteTree} (hw : t.WellFormed) :
    t.len = t.toFlatBytes.length :=
  (ByteTree.wellFormed_matches hw).1

private def ByteTree.listFlatBytes (ts : List ByteTree) : List (BitVec 8) :=
  (ts.map ByteTree.toFlatBytes).flatten

private theorem ByteTree.toLeaves_spec (bs : List (BitVec 8)) :
    (∀ t ∈ ByteTree.toLeaves bs, t.WellFormed) ∧
      ByteTree.listFlatBytes (ByteTree.toLeaves bs) = bs := by
  match bs with
  | [] => exact ⟨(fun _ h => nomatch h), rfl⟩
  | [b0] => exact ⟨(by intro t ht; simp [ByteTree.toLeaves] at ht; subst ht; rfl), rfl⟩
  | [b0, b1] => exact ⟨(by intro t ht; simp [ByteTree.toLeaves] at ht; subst ht; rfl), rfl⟩
  | [b0, b1, b2] => exact ⟨(by intro t ht; simp [ByteTree.toLeaves] at ht; subst ht; rfl), rfl⟩
  | [b0, b1, b2, b3] => exact ⟨(by intro t ht; simp [ByteTree.toLeaves] at ht; subst ht; rfl), rfl⟩
  | [b0, b1, b2, b3, b4] =>
    exact ⟨(by intro t ht; simp [ByteTree.toLeaves] at ht; subst ht; rfl), rfl⟩
  | [b0, b1, b2, b3, b4, b5] =>
    exact ⟨(by intro t ht; simp [ByteTree.toLeaves] at ht; subst ht; rfl), rfl⟩
  | [b0, b1, b2, b3, b4, b5, b6] =>
    exact ⟨(by intro t ht; simp [ByteTree.toLeaves] at ht; subst ht; rfl), rfl⟩
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    have ⟨hwRest, hfRest⟩ := ByteTree.toLeaves_spec rest
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [ByteTree.toLeaves, List.mem_cons] at ht
      rcases ht with rfl | hmem
      · trivial
      · exact hwRest t hmem
    · simp only [ByteTree.toLeaves, ByteTree.listFlatBytes, List.map_cons, List.flatten_cons,
        ByteTree.toFlatBytes, Chunk8.toList]
      change [b0, b1, b2, b3, b4, b5, b6, b7] ++ ByteTree.listFlatBytes (ByteTree.toLeaves rest) = _
      rw [hfRest]
      rfl

private theorem ByteTree.mergePairs_spec (ts : List ByteTree) (hw : ∀ t ∈ ts, t.WellFormed) :
    (∀ t ∈ ByteTree.mergePairs ts, t.WellFormed) ∧
      ByteTree.listFlatBytes (ByteTree.mergePairs ts) = ByteTree.listFlatBytes ts := by
  match ts with
  | [] => exact ⟨hw, rfl⟩
  | [t] => exact ⟨hw, rfl⟩
  | l :: r :: rest =>
    have hwl : l.WellFormed := hw l List.mem_cons_self
    have hwr : r.WellFormed := hw r (List.mem_cons_of_mem _ List.mem_cons_self)
    have hwRest : ∀ t ∈ rest, t.WellFormed :=
      fun t ht => hw t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    have ⟨hwM, hfM⟩ := ByteTree.mergePairs_spec rest hwRest
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [ByteTree.mergePairs, List.mem_cons] at ht
      rcases ht with rfl | hmem
      · exact ⟨ByteTree.len_eq_toFlatBytes hwl, hwl, hwr⟩
      · exact hwM t hmem
    · simp only [ByteTree.mergePairs, ByteTree.listFlatBytes, List.map_cons, List.flatten_cons,
        ByteTree.toFlatBytes, List.append_assoc]
      exact congrArg (fun x => l.toFlatBytes ++ (r.toFlatBytes ++ x)) hfM

private theorem ByteTree.foldTrees_spec (ts : List ByteTree) (hw : ∀ t ∈ ts, t.WellFormed) :
    (ByteTree.foldTrees ts).WellFormed ∧
      (ByteTree.foldTrees ts).toFlatBytes = ByteTree.listFlatBytes ts := by
  match ts with
  | [] => exact ⟨trivial, rfl⟩
  | [t] =>
    exact ⟨hw t List.mem_cons_self, by simp [ByteTree.foldTrees, ByteTree.listFlatBytes]⟩
  | t :: r :: rest =>
    have hwt : t.WellFormed := hw t List.mem_cons_self
    have hwTail : ∀ x ∈ r :: rest, x.WellFormed :=
      fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have ⟨hwF, hfF⟩ := ByteTree.foldTrees_spec (r :: rest) hwTail
    refine ⟨⟨ByteTree.len_eq_toFlatBytes hwt, hwt, hwF⟩, ?_⟩
    simp only [ByteTree.foldTrees, ByteTree.toFlatBytes, ByteTree.listFlatBytes,
      List.map_cons, List.flatten_cons]
    rw [hfF]
    rfl

private theorem ByteTree.mergeRounds_spec (fuel : Nat) (ts : List ByteTree)
    (hw : ∀ t ∈ ts, t.WellFormed) :
    (ByteTree.mergeRounds fuel ts).WellFormed ∧
      (ByteTree.mergeRounds fuel ts).toFlatBytes = ByteTree.listFlatBytes ts := by
  induction fuel generalizing ts with
  | zero =>
    cases ts with
    | nil => exact ⟨trivial, rfl⟩
    | cons t rest =>
      cases rest with
      | nil =>
        exact ⟨hw t List.mem_cons_self, by simp [ByteTree.mergeRounds, ByteTree.listFlatBytes]⟩
      | cons r rs =>
        simpa [ByteTree.mergeRounds] using ByteTree.foldTrees_spec (t :: r :: rs) hw
  | succ f ih =>
    cases ts with
    | nil => exact ⟨trivial, rfl⟩
    | cons t rest =>
      cases rest with
      | nil =>
        exact ⟨hw t List.mem_cons_self, by simp [ByteTree.mergeRounds, ByteTree.listFlatBytes]⟩
      | cons r rs =>
        have ⟨hwM, hfM⟩ := ByteTree.mergePairs_spec (t :: r :: rs) hw
        have ⟨hwR, hfR⟩ := ih (ByteTree.mergePairs (t :: r :: rs)) hwM
        exact ⟨hwR, hfR.trans hfM⟩

/-- Unconditional correctness of `ByteTree.ofBytes` for byte lists of any length. -/
theorem ByteTree.ofBytes_matches (bs : List (BitVec 8)) :
    (ByteTree.ofBytes bs).Matches bs := by
  have ⟨hwL, hfL⟩ := ByteTree.toLeaves_spec bs
  have ⟨hwR, hfR⟩ := ByteTree.mergeRounds_spec 24 (ByteTree.toLeaves bs) hwL
  have hm := ByteTree.wellFormed_matches hwR
  rw [hfR, hfL] at hm
  exact hm

theorem ByteTree.ofList_matches (bs : List (BitVec 8)) :
    (ByteTree.ofList bs).Matches bs :=
  ByteTree.ofBytes_matches bs

@[simp] theorem ByteTree.get?_ofBytes (bs : List (BitVec 8)) (i : Nat) :
    (ByteTree.ofBytes bs).get? i = bs[i]? :=
  (ByteTree.ofBytes_matches bs).2 i

@[simp] theorem ByteTree.get?_ofList (bs : List (BitVec 8)) (i : Nat) :
    (ByteTree.ofList bs).get? i = bs[i]? :=
  ByteTree.get?_ofBytes bs i

/-- Build a list of `n` zero bytes. -/
@[expose] def zeroList : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => 0#8 :: zeroList n

private theorem zeroList_eq_replicate (n : Nat) :
    zeroList n = List.replicate n 0#8 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [zeroList, List.replicate_succ, ih]

private theorem replicate_append_eq {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, Nat.succ_add, ih]

@[expose] def ByteTree.zeroChunksLinear : Nat → ByteTree
  | 0 => .empty
  | 1 => .oct Chunk8.zero
  | q + 2 => .node 8 (.oct Chunk8.zero) (zeroChunksLinear (q + 1))

/-- DAG-shared balanced binary tree of `q` all-zero 8-byte chunks (`q * 8` bytes). -/
@[expose] def ByteTree.zeroChunksTree : Nat → Nat → ByteTree
  | _, 0 => .empty
  | _, 1 => .oct Chunk8.zero
  | 0, q + 2 => zeroChunksLinear (q + 2)
  | fuel + 1, q + 2 =>
    let qTot := q + 2
    let qL := qTot / 2
    let qR := qTot - qL
    cond (qL == qR)
      (let t := zeroChunksTree fuel qL; .node (qL * 8) t t)
      (.node (qL * 8) (zeroChunksTree fuel qL) (zeroChunksTree fuel qR))

/-- DAG-shared balanced `ByteTree` of `n` zero bytes (`O(log n)` time and memory). -/
@[expose] def ByteTree.zeroTree (n : Nat) : ByteTree :=
  let q := n / 8
  let r := n % 8
  cond (q == 0)
    (cond (r == 0) .empty (.chunk r (zeroList r)))
    (cond (r == 0) (ByteTree.zeroChunksTree 24 q)
      (.node (q * 8) (ByteTree.zeroChunksTree 24 q) (.chunk r (zeroList r))))

private theorem ByteTree.zeroChunksLinear_matches (q : Nat) :
    (ByteTree.zeroChunksLinear q).Matches (List.replicate (q * 8) 0#8) := by
  induction q with
  | zero => exact ByteTree.matches_empty
  | succ k ih =>
    cases k with
    | zero => exact ByteTree.matches_oct Chunk8.zero
    | succ m =>
      have h8 : (ByteTree.oct Chunk8.zero).Matches (List.replicate 8 0#8) :=
        ByteTree.matches_oct Chunk8.zero
      have hnode := ByteTree.matches_node h8 ih
      have hrep : List.replicate 8 (0#8 : BitVec 8) ++ List.replicate ((m + 1) * 8) 0#8 =
          List.replicate ((m + 2) * 8) 0#8 := by
        rw [replicate_append_eq]; congr 1; omega
      rw [List.length_replicate, hrep] at hnode
      exact hnode

theorem ByteTree.zeroChunksTree_matches (fuel q : Nat) :
    (ByteTree.zeroChunksTree fuel q).Matches (List.replicate (q * 8) 0#8) := by
  induction fuel generalizing q with
  | zero =>
    match q with
    | 0 => exact ByteTree.matches_empty
    | 1 => exact ByteTree.matches_oct Chunk8.zero
    | m + 2 => exact ByteTree.zeroChunksLinear_matches (m + 2)
  | succ f ih =>
    match q with
    | 0 => exact ByteTree.matches_empty
    | 1 => exact ByteTree.matches_oct Chunk8.zero
    | m + 2 =>
      unfold ByteTree.zeroChunksTree
      dsimp only
      let qL := (m + 2) / 2
      let qR := (m + 2) - qL
      have hsum : qL * 8 + qR * 8 = (m + 2) * 8 := by omega
      have hrep : List.replicate (qL * 8) (0#8 : BitVec 8) ++ List.replicate (qR * 8) 0#8 =
          List.replicate ((m + 2) * 8) 0#8 := by
        rw [replicate_append_eq, hsum]
      by_cases heq : qL = qR
      · have hbt : (qL == qR) = true := beq_iff_eq.mpr heq
        change ByteTree.Matches (cond (qL == qR) _ _) _
        rw [hbt, Bool.cond_true]
        have hnode := ByteTree.matches_node (ih qL) (ih qL)
        have hrep' : List.replicate (qL * 8) (0#8 : BitVec 8) ++ List.replicate (qL * 8) 0#8 =
            List.replicate ((m + 2) * 8) 0#8 := by
          rw [← heq] at hrep; exact hrep
        rw [List.length_replicate, hrep'] at hnode
        exact hnode
      · have hbf : (qL == qR) = false := beq_false_of_ne heq
        change ByteTree.Matches (cond (qL == qR) _ _) _
        rw [hbf, Bool.cond_false]
        have hnode := ByteTree.matches_node (ih qL) (ih qR)
        rw [List.length_replicate, hrep] at hnode
        exact hnode

/-- Unconditional correctness of `ByteTree.zeroTree` for any byte count `n`. -/
theorem ByteTree.zeroTree_matches (n : Nat) :
    (ByteTree.zeroTree n).Matches (List.replicate n 0#8) := by
  unfold ByteTree.zeroTree
  dsimp only
  by_cases hq : n / 8 = 0
  · simp only [hq, beq_self_eq_true, Bool.cond_true]
    by_cases hr : n % 8 = 0
    · have hn : n = 0 := by omega
      simp only [hn, beq_self_eq_true, Bool.cond_true]
      exact ByteTree.matches_empty
    · have hrf : (n % 8 == 0) = false := beq_false_of_ne hr
      have hn : n % 8 = n := by omega
      rw [hrf, Bool.cond_false, zeroList_eq_replicate, hn]
      simpa [List.length_replicate] using ByteTree.matches_chunk (List.replicate n 0#8)
  · have hqf : (n / 8 == 0) = false := beq_false_of_ne hq
    simp only [hqf, Bool.cond_false]
    by_cases hr : n % 8 = 0
    · have hn : n / 8 * 8 = n := by omega
      simp only [hr, beq_self_eq_true, Bool.cond_true]
      simpa [hn] using ByteTree.zeroChunksTree_matches 24 (n / 8)
    · have hrf : (n % 8 == 0) = false := beq_false_of_ne hr
      simp only [hrf, Bool.cond_false, zeroList_eq_replicate]
      have hleft := ByteTree.zeroChunksTree_matches 24 (n / 8)
      have hright : (ByteTree.chunk (n % 8) (List.replicate (n % 8) 0#8)).Matches
          (List.replicate (n % 8) 0#8) := by
        simpa [List.length_replicate] using ByteTree.matches_chunk (List.replicate (n % 8) 0#8)
      have hnode := ByteTree.matches_node hleft hright
      have hrep : List.replicate (n / 8 * 8) (0#8 : BitVec 8) ++ List.replicate (n % 8) 0#8 =
          List.replicate n 0#8 := by
        rw [replicate_append_eq]; congr 1; omega
      rw [List.length_replicate, hrep] at hnode
      exact hnode

@[simp] theorem ByteTree.get?_zeroTree (n i : Nat) :
    (ByteTree.zeroTree n).get? i = if i < n then some 0#8 else none := by
  have hm := (ByteTree.zeroTree_matches n).2 i
  rw [hm]
  by_cases h : i < n
  · simp [h]
  · simp [h]

/-! ## 5. Lightweight Kernel Reflexivity Tactic (`rfl_kernel`) -/

/-- Close an equality goal `lhs = rhs` by assigning `@Eq.refl _ lhs` directly to the goal
    metavariable so the Lean kernel verifies definitional equality without elaborator WHNF
    unfolding. -/
scoped syntax (name := rflKernelTac) "rfl_kernel" : tactic

end

public meta section

open Lean Meta Elab Tactic in
@[tactic rflKernelTac]
public def evalRflKernel : Tactic := fun _ => do
  let mut g ← getMainGoal
  while (← instantiateMVars (← g.getType)).isLet do
    let (_, g') ← g.intro1P
    g := g'
  g.withContext do
    let some (_, lhs, _) := (← instantiateMVars (← g.getType)).eq?
      | throwError "rfl_kernel: expected equality goal"
    g.assign (← mkEqRefl lhs)
  replaceMainGoal []

end

end ProofLib.Core.FastExec
