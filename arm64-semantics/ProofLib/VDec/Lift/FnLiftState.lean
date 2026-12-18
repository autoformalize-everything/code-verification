/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.BV.Regs
public import ProofLib.VDec.Lift.FnCFG

/-!
# Function Lifter Frame Layout, Symbolic Values, & Abstract State (`VDec.Lift.FnLiftState`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Contents**:
  - Total stack frame partition (`FrameLayout`) splitting `[entrySp - frameSize, entrySp)` into
    disjoint `alloca` (IR-visible), `slot` (private 4/8/16B save/spill), and `pad` intervals.
  - Abstract-location domain `Loc` (`gpr`, `vreg`, `slot`) and symbolic value domain `SymVal`
    (`.ssa`, `.entrySp`, `.savedCallee`).
  - Per-block entry certificates (`FnBlockInHint`, `FnHints`) and lifter state (`FnLiftState`)
    with register/slot manipulation, `.entrySp` materialization, call clobbering, and strict
    frame-pointer-relative private slot resolution.
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 AtomSep AtomSep.ObjLink VDec.IR

/-! ## 0. Balanced Depth-5 Register Tree (`RegTree`) & SSA Index Helpers -/

/-- Balanced binary tree for O(5) kernel-whnf lookup/update over GPR indices `0..31`. -/
inductive RegTree (α : Type) where
  | leaf (v : α)
  | node (l r : RegTree α)
  deriving DecidableEq, BEq, Repr

/-- Constant 32-entry register tree. -/
@[expose] def RegTree.mk32 {α : Type} (v : α) : RegTree α :=
  let t1 := RegTree.node (.leaf v) (.leaf v)
  let t2 := RegTree.node t1 t1
  let t3 := RegTree.node t2 t2
  let t4 := RegTree.node t3 t3
  RegTree.node t4 t4

/-- Recursive fallback lookup indexed by `idx : Nat` (used only for trees deeper than 5). -/
@[expose] def RegTree.getRec {α : Type} : RegTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 1) 0 with
      | true => l.getRec (Nat.shiftRight idx 1)
      | false => r.getRec (Nat.shiftRight idx 1)

/-- Non-recursive 5-level unrolled lookup (depth 0..4 via `Nat.land idx {1,2,4,8,16}` + `match`,
    zero `RegTree.rec`, zero `ite`, zero division/modulo on standard 32-entry depth-5 trees). -/
@[expose] def RegTree.get0 {α : Type} : RegTree α → Nat → α
  | .leaf v, _ => v
  | t, idx => t.getRec (Nat.shiftRight idx 5)

@[expose] def RegTree.get1 {α : Type} : RegTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 16) 0 with
      | true => l.get0 idx
      | false => r.get0 idx

@[expose] def RegTree.get2 {α : Type} : RegTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 8) 0 with
      | true => l.get1 idx
      | false => r.get1 idx

@[expose] def RegTree.get3 {α : Type} : RegTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 4) 0 with
      | true => l.get2 idx
      | false => r.get2 idx

@[expose] def RegTree.get4 {α : Type} : RegTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 2) 0 with
      | true => l.get3 idx
      | false => r.get3 idx

/-- Fast lookup indexed by `idx : Nat` (lowest 5 bits unrolled without recursion). -/
@[expose] def RegTree.get {α : Type} : RegTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 1) 0 with
      | true => l.get4 idx
      | false => r.get4 idx

/-- Recursive fallback update indexed by `idx : Nat` (used only for trees deeper than 5). -/
@[expose] def RegTree.setRec {α : Type} (v : α) : RegTree α → Nat → RegTree α
  | .leaf _, _ => .leaf v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 1) 0 with
      | true => .node (l.setRec v (Nat.shiftRight idx 1)) r
      | false => .node l (r.setRec v (Nat.shiftRight idx 1))

@[expose] def RegTree.set0 {α : Type} (v : α) : RegTree α → Nat → RegTree α
  | .leaf _, _ => .leaf v
  | t, idx => t.setRec v (Nat.shiftRight idx 5)

@[expose] def RegTree.set1 {α : Type} (v : α) : RegTree α → Nat → RegTree α
  | .leaf _, _ => .leaf v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 16) 0 with
      | true => .node (l.set0 v idx) r
      | false => .node l (r.set0 v idx)

@[expose] def RegTree.set2 {α : Type} (v : α) : RegTree α → Nat → RegTree α
  | .leaf _, _ => .leaf v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 8) 0 with
      | true => .node (l.set1 v idx) r
      | false => .node l (r.set1 v idx)

@[expose] def RegTree.set3 {α : Type} (v : α) : RegTree α → Nat → RegTree α
  | .leaf _, _ => .leaf v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 4) 0 with
      | true => .node (l.set2 v idx) r
      | false => .node l (r.set2 v idx)

@[expose] def RegTree.set4 {α : Type} (v : α) : RegTree α → Nat → RegTree α
  | .leaf _, _ => .leaf v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 2) 0 with
      | true => .node (l.set3 v idx) r
      | false => .node l (r.set3 v idx)

/-- Fast update indexed by `idx : Nat` (lowest 5 bits unrolled without recursion). -/
@[expose] def RegTree.set {α : Type} (v : α) : RegTree α → Nat → RegTree α
  | .leaf _, _ => .leaf v
  | .node l r, idx =>
      match Nat.beq (Nat.land idx 1) 0 with
      | true => .node (l.set4 v idx) r
      | false => .node l (r.set4 v idx)

private theorem nat_land_pow2_beq_zero (idx k : Nat) :
    Nat.beq (Nat.land idx (2 ^ k)) 0 = Nat.beq (Nat.land (Nat.shiftRight idx k) 1) 0 := by
  have h1 : (Nat.land idx (2 ^ k) = 0) ↔ ((idx >>> k) &&& 1 = 0) := by
    have htest1 : Nat.land idx (2 ^ k) = 0 ↔ idx.testBit k = false := by
      constructor
      · intro h
        have := congrArg (fun n => n.testBit k) h
        simp at this
        exact this
      · intro h
        apply Nat.eq_of_testBit_eq; intro i
        change (idx &&& 2 ^ k).testBit i = (0 : Nat).testBit i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hik : k = i
        · subst hik; simp [h]
        · simp [hik]
    have htest2 : ((idx >>> k) &&& 1 = 0) ↔ idx.testBit k = false := by
      constructor
      · intro h
        have := congrArg (fun n => n.testBit 0) h
        simp at this
        exact this
      · intro h
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, Nat.zero_testBit]
        cases i with
        | zero => simp [h]
        | succ m =>
            have h1z : (1 : Nat).testBit (m + 1) = false := Nat.testBit_lt_two_pow (by
              have : 2 ≤ 2 ^ (m + 1) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
              omega)
            simp [h1z]
    exact htest1.trans htest2.symm
  cases hb : Nat.beq (Nat.land idx (2 ^ k)) 0 with
  | true =>
      have h0 : Nat.land (Nat.shiftRight idx k) 1 = 0 := h1.mp (Nat.eq_of_beq_eq_true hb)
      rw [h0]; rfl
  | false =>
      have hne : Nat.land (Nat.shiftRight idx k) 1 ≠ 0 := fun h => Nat.ne_of_beq_eq_false hb (h1.mpr h)
      cases hb2 : Nat.beq (Nat.land (Nat.shiftRight idx k) 1) 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb2) hne

private theorem nat_shiftRight_one (n : Nat) : Nat.shiftRight n 1 = n / 2 := by
  change n >>> 1 = n / 2; simp [Nat.shiftRight_eq_div_pow]

private theorem nat_land_one_eq_mod2 (n : Nat) : Nat.land n 1 = n % 2 := by
  change n &&& 1 = n % 2; exact Nat.and_one_is_mod n

private theorem RegTree.get0_eq_rec {α : Type} (t : RegTree α) (idx : Nat) :
    t.get0 idx = t.getRec (Nat.shiftRight idx 5) := by
  cases t <;> rfl

private theorem RegTree.get1_eq_rec {α : Type} (t : RegTree α) (idx : Nat) :
    t.get1 idx = t.getRec (Nat.shiftRight idx 4) := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.get1 RegTree.getRec; dsimp only []
      rw [show (16 : Nat) = 2 ^ 4 from rfl, nat_land_pow2_beq_zero idx 4]
      have hsh : Nat.shiftRight (Nat.shiftRight idx 4) 1 = Nat.shiftRight idx 5 := by
        simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      cases Nat.beq (Nat.land (Nat.shiftRight idx 4) 1) 0 <;> simp only [RegTree.get0_eq_rec, hsh]

private theorem RegTree.get2_eq_rec {α : Type} (t : RegTree α) (idx : Nat) :
    t.get2 idx = t.getRec (Nat.shiftRight idx 3) := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.get2 RegTree.getRec; dsimp only []
      rw [show (8 : Nat) = 2 ^ 3 from rfl, nat_land_pow2_beq_zero idx 3]
      have hsh : Nat.shiftRight (Nat.shiftRight idx 3) 1 = Nat.shiftRight idx 4 := by
        simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      cases Nat.beq (Nat.land (Nat.shiftRight idx 3) 1) 0 <;> simp only [RegTree.get1_eq_rec, hsh]

private theorem RegTree.get3_eq_rec {α : Type} (t : RegTree α) (idx : Nat) :
    t.get3 idx = t.getRec (Nat.shiftRight idx 2) := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.get3 RegTree.getRec; dsimp only []
      rw [show (4 : Nat) = 2 ^ 2 from rfl, nat_land_pow2_beq_zero idx 2]
      have hsh : Nat.shiftRight (Nat.shiftRight idx 2) 1 = Nat.shiftRight idx 3 := by
        simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      cases Nat.beq (Nat.land (Nat.shiftRight idx 2) 1) 0 <;> simp only [RegTree.get2_eq_rec, hsh]

private theorem RegTree.get4_eq_rec {α : Type} (t : RegTree α) (idx : Nat) :
    t.get4 idx = t.getRec (Nat.shiftRight idx 1) := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.get4 RegTree.getRec; dsimp only []
      rw [show (2 : Nat) = 2 ^ 1 from rfl, nat_land_pow2_beq_zero idx 1]
      have hsh : Nat.shiftRight (Nat.shiftRight idx 1) 1 = Nat.shiftRight idx 2 := by
        simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      cases Nat.beq (Nat.land (Nat.shiftRight idx 1) 1) 0 <;> simp only [RegTree.get3_eq_rec, hsh]

theorem RegTree.get_eq_rec {α : Type} (t : RegTree α) (idx : Nat) :
    t.get idx = t.getRec idx := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.get RegTree.getRec; dsimp only []
      cases Nat.beq (Nat.land idx 1) 0 <;> simp only [RegTree.get4_eq_rec]

theorem RegTree.get_node {α : Type} (l r : RegTree α) (idx : Nat) :
    (RegTree.node l r).get idx =
      if Nat.beq (idx % 2) 0 then l.get (idx / 2) else r.get (idx / 2) := by
  rw [RegTree.get_eq_rec, RegTree.get_eq_rec, RegTree.get_eq_rec]
  change (match Nat.beq (Nat.land idx 1) 0 with
    | true => l.getRec (Nat.shiftRight idx 1)
    | false => r.getRec (Nat.shiftRight idx 1)) = _
  rw [nat_land_one_eq_mod2, nat_shiftRight_one]
  cases Nat.beq (idx % 2) 0 <;> rfl

private theorem RegTree.set0_eq_rec {α : Type} (v : α) (t : RegTree α) (idx : Nat) :
    t.set0 v idx = t.setRec v (Nat.shiftRight idx 5) := by
  cases t <;> rfl

private theorem RegTree.set1_eq_rec {α : Type} (v : α) (t : RegTree α) (idx : Nat) :
    t.set1 v idx = t.setRec v (Nat.shiftRight idx 4) := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.set1 RegTree.setRec; dsimp only []
      rw [show (16 : Nat) = 2 ^ 4 from rfl, nat_land_pow2_beq_zero idx 4]
      have hsh : Nat.shiftRight (Nat.shiftRight idx 4) 1 = Nat.shiftRight idx 5 := by
        simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      cases Nat.beq (Nat.land (Nat.shiftRight idx 4) 1) 0 <;> simp only [RegTree.set0_eq_rec, hsh]

private theorem RegTree.set2_eq_rec {α : Type} (v : α) (t : RegTree α) (idx : Nat) :
    t.set2 v idx = t.setRec v (Nat.shiftRight idx 3) := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.set2 RegTree.setRec; dsimp only []
      rw [show (8 : Nat) = 2 ^ 3 from rfl, nat_land_pow2_beq_zero idx 3]
      have hsh : Nat.shiftRight (Nat.shiftRight idx 3) 1 = Nat.shiftRight idx 4 := by
        simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      cases Nat.beq (Nat.land (Nat.shiftRight idx 3) 1) 0 <;> simp only [RegTree.set1_eq_rec, hsh]

private theorem RegTree.set3_eq_rec {α : Type} (v : α) (t : RegTree α) (idx : Nat) :
    t.set3 v idx = t.setRec v (Nat.shiftRight idx 2) := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.set3 RegTree.setRec; dsimp only []
      rw [show (4 : Nat) = 2 ^ 2 from rfl, nat_land_pow2_beq_zero idx 2]
      have hsh : Nat.shiftRight (Nat.shiftRight idx 2) 1 = Nat.shiftRight idx 3 := by
        simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      cases Nat.beq (Nat.land (Nat.shiftRight idx 2) 1) 0 <;> simp only [RegTree.set2_eq_rec, hsh]

private theorem RegTree.set4_eq_rec {α : Type} (v : α) (t : RegTree α) (idx : Nat) :
    t.set4 v idx = t.setRec v (Nat.shiftRight idx 1) := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.set4 RegTree.setRec; dsimp only []
      rw [show (2 : Nat) = 2 ^ 1 from rfl, nat_land_pow2_beq_zero idx 1]
      have hsh : Nat.shiftRight (Nat.shiftRight idx 1) 1 = Nat.shiftRight idx 2 := by
        simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      cases Nat.beq (Nat.land (Nat.shiftRight idx 1) 1) 0 <;> simp only [RegTree.set3_eq_rec, hsh]

theorem RegTree.set_eq_rec {α : Type} (v : α) (t : RegTree α) (idx : Nat) :
    t.set v idx = t.setRec v idx := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      unfold RegTree.set RegTree.setRec; dsimp only []
      cases Nat.beq (Nat.land idx 1) 0 <;> simp only [RegTree.set4_eq_rec]

theorem RegTree.get_mk32 {α : Type} (v : α) (idx : Nat) : (RegTree.mk32 v).get idx = v := by
  dsimp only [RegTree.mk32, RegTree.get, RegTree.get4, RegTree.get3, RegTree.get2, RegTree.get1, RegTree.get0]
  cases Nat.beq (Nat.land idx 1) 0 <;> dsimp only [] <;>
  cases Nat.beq (Nat.land idx 2) 0 <;> dsimp only [] <;>
  cases Nat.beq (Nat.land idx 4) 0 <;> dsimp only [] <;>
  cases Nat.beq (Nat.land idx 8) 0 <;> dsimp only [] <;>
  cases Nat.beq (Nat.land idx 16) 0 <;> rfl

private theorem RegTree.getRec_setRec_same {α : Type} :
    ∀ (t : RegTree α) (v : α) (idx : Nat), (t.setRec v idx).getRec idx = v
  | .leaf _, _, _ => rfl
  | .node l r, v, idx => by
      unfold RegTree.setRec
      cases h : Nat.beq (Nat.land idx 1) 0 with
      | true =>
          dsimp only []; unfold RegTree.getRec
          rw [h]; exact RegTree.getRec_setRec_same l v (Nat.shiftRight idx 1)
      | false =>
          dsimp only []; unfold RegTree.getRec
          rw [h]; exact RegTree.getRec_setRec_same r v (Nat.shiftRight idx 1)

theorem RegTree.get_set_same_aux {α : Type} (t : RegTree α) (v : α) (idx : Nat) :
    (t.set v idx).get idx = v := by
  rw [RegTree.get_eq_rec, RegTree.set_eq_rec]
  exact RegTree.getRec_setRec_same t v idx

/-- Height predicate for `RegTree`: a tree of exact uniform depth `d` distinguishes all `i, j < 2 ^ d`. -/
@[expose] def RegTree.HasDepth {α : Type} : Nat → RegTree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.HasDepth d ∧ r.HasDepth d
  | _, _ => False

theorem RegTree.hasDepth_mk32 {α : Type} (v : α) : (RegTree.mk32 v).HasDepth 5 := by
  simp [RegTree.mk32, RegTree.HasDepth]

private theorem RegTree.hasDepth_setRec {α : Type} :
    ∀ {d : Nat} {t : RegTree α} (v : α) (idx : Nat),
      t.HasDepth d → (t.setRec v idx).HasDepth d
  | 0, .leaf _, _, _, _ => trivial
  | d + 1, .node l r, v, idx, ⟨hl, hr⟩ => by
      unfold RegTree.setRec
      cases Nat.beq (Nat.land idx 1) 0 with
      | true => exact ⟨hasDepth_setRec v (Nat.shiftRight idx 1) hl, hr⟩
      | false => exact ⟨hl, hasDepth_setRec v (Nat.shiftRight idx 1) hr⟩

theorem RegTree.hasDepth_set {α : Type} {d : Nat} {t : RegTree α} (v : α) (idx : Nat)
    (h : t.HasDepth d) : (t.set v idx).HasDepth d := by
  rw [RegTree.set_eq_rec]
  exact RegTree.hasDepth_setRec v idx h

private theorem RegTree.getRec_setRec_ne {α : Type} :
    ∀ {d : Nat} {t : RegTree α} (v : α) {i j : Nat},
      t.HasDepth d → i < 2 ^ d → j < 2 ^ d → i ≠ j →
      (t.setRec v i).getRec j = t.getRec j
  | 0, .leaf _, _, i, j, _, hi, hj, hne => by omega
  | d + 1, .node l r, v, i, j, ⟨hl, hr⟩, hi, hj, hne => by
      unfold RegTree.setRec
      cases hi2 : Nat.beq (Nat.land i 1) 0 with
      | true =>
          dsimp only []; unfold RegTree.getRec
          cases hj2 : Nat.beq (Nat.land j 1) 0 with
          | true =>
              dsimp only []
              have him : i % 2 = 0 := by rw [← nat_land_one_eq_mod2]; exact Nat.eq_of_beq_eq_true hi2
              have hjm : j % 2 = 0 := by rw [← nat_land_one_eq_mod2]; exact Nat.eq_of_beq_eq_true hj2
              rw [nat_shiftRight_one, nat_shiftRight_one]
              exact getRec_setRec_ne v hl (by omega) (by omega) (by omega)
          | false => rfl
      | false =>
          dsimp only []; unfold RegTree.getRec
          cases hj2 : Nat.beq (Nat.land j 1) 0 with
          | true => rfl
          | false =>
              dsimp only []
              have him : i % 2 ≠ 0 := by rw [← nat_land_one_eq_mod2]; exact Nat.ne_of_beq_eq_false hi2
              have hjm : j % 2 ≠ 0 := by rw [← nat_land_one_eq_mod2]; exact Nat.ne_of_beq_eq_false hj2
              rw [nat_shiftRight_one, nat_shiftRight_one]
              exact getRec_setRec_ne v hr (by omega) (by omega) (by omega)

theorem RegTree.get_set_ne {α : Type} {d : Nat} {t : RegTree α} (v : α) {i j : Nat}
    (hd : t.HasDepth d) (hi : i < 2 ^ d) (hj : j < 2 ^ d) (hne : i ≠ j) :
    (t.set v i).get j = t.get j := by
  rw [RegTree.get_eq_rec, RegTree.get_eq_rec, RegTree.set_eq_rec]
  exact RegTree.getRec_setRec_ne v hd hi hj hne

/-- Convert a forward SSA id `id` (`< nextId`) to a De Bruijn index at `nextId`. -/
@[expose, inline] def toDeBruijn (nextId id : Nat) : Nat :=
  nextId - 1 - id

/-- Convert `RegWidth` to `LowIR.Ty`. -/
@[expose, inline] def tyOfWidth : RegWidth → Ty
  | .W32 => .i32
  | .W64 => .i64

/-! ## 1. Total Stack Frame Partition (`FrameLayout`) -/

/-- A contiguous region inside `[entrySp - frameSize, entrySp)`, addressed by offset `off`
    from the bottom of the frame (`entrySp - frameSize`). -/
inductive FrameRegion where
  | alloca (id : Nat) (off : Nat) (sz : Nat)
  | slot (id : Nat) (off : Nat) (width : Nat)
  | pad (off : Nat) (sz : Nat)
  deriving Repr

/-- Complete static stack-frame partition for a function, plus optional byte size (multiple of 8)
    of the read-only incoming caller stack argument area `[entrySp + 0, entrySp + stackArgsBytes)`. -/
structure FrameLayout where
  frameSize : Nat
  maxCalleeStack : Nat
  regions : List FrameRegion
  stackArgsBytes : Nat := 0
  deriving Repr

/-- Number of 8-byte read-only incoming caller stack argument slots. -/
@[expose] def FrameLayout.numStackArgs (lay : FrameLayout) : Nat :=
  lay.stackArgsBytes / 8

/-- Check that `regions` form an exact contiguous partition of `[curOff, frameSize)` with
    sequential alloca/slot IDs and aligned 4/8/16-byte private slots. -/
@[expose] def checkFramePartitionAux (frameSize : Nat) :
    Nat → Nat → Nat → List FrameRegion → Bool
  | curOff, _, _, [] => curOff == frameSize
  | curOff, nextAlloca, nextSlot, .alloca id off sz :: rest =>
      (id == nextAlloca) && (off == curOff) && decide (0 < sz) &&
      checkFramePartitionAux frameSize (curOff + sz) (nextAlloca + 1) nextSlot rest
  | curOff, nextAlloca, nextSlot, .slot id off w :: rest =>
      (id == nextSlot) && (off == curOff) &&
      (w == 4 || w == 8 || w == 16) && (off % w == 0) &&
      checkFramePartitionAux frameSize (curOff + w) nextAlloca (nextSlot + 1) rest
  | curOff, nextAlloca, nextSlot, .pad off sz :: rest =>
      (off == curOff) && decide (0 < sz) &&
      checkFramePartitionAux frameSize (curOff + sz) nextAlloca nextSlot rest

/-- Validate frame alignment, size cap (`≤ 1048576`), caller stack-arg alignment/cap, and total partition. -/
@[expose] def FrameLayout.checkValid (lay : FrameLayout) : Bool :=
  (lay.frameSize % 16 == 0) &&
  decide (lay.frameSize ≤ 1048576) &&
  (lay.stackArgsBytes % 8 == 0) &&
  decide (lay.stackArgsBytes ≤ 1048576) &&
  checkFramePartitionAux lay.frameSize 0 0 0 lay.regions

/-- Check that every escaped `alloca` starts at an 8-byte aligned offset from frame bottom. -/
@[expose] def FrameLayout.allAllocasAligned8 (lay : FrameLayout) : Bool :=
  lay.regions.all fun
    | .alloca _ off _ => off % 8 == 0
    | _ => true

/-- Check that every escaped `alloca` is guaranteed non-null (either `0 < maxCalleeStack`
    or every alloca sits at a strictly positive offset from frame bottom). -/
@[expose] def FrameLayout.allAllocasNonNull (lay : FrameLayout) : Bool :=
  decide (0 < lay.maxCalleeStack) ||
  lay.regions.all fun
    | .alloca _ off _ => decide (0 < off)
    | _ => true

/-- Overriding `maxCalleeStack` to any strictly positive `mcs` guarantees `allAllocasNonNull = true`
    even when `mcs` is symbolic (so callers do not depend on `by decide`). -/
theorem FrameLayout.allAllocasNonNull_withMaxCalleeStack (lay : FrameLayout) {mcs : Nat}
    (hpos : 0 < mcs) :
    ({ lay with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true := by
  simp [FrameLayout.allAllocasNonNull, hpos]

/-- Alias for `FrameLayout.allAllocasNonNull_withMaxCalleeStack` highlighting the `0 < mcs` guard. -/
theorem FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_pos (lay : FrameLayout) {mcs : Nat}
    (hpos : 0 < mcs) :
    ({ lay with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
  FrameLayout.allAllocasNonNull_withMaxCalleeStack lay hpos

/-- Monotonicity of `FrameLayout.allAllocasNonNull` when increasing `maxCalleeStack`. -/
theorem FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le (lay : FrameLayout) {mcs : Nat}
    (h : lay.allAllocasNonNull = true) (hle : lay.maxCalleeStack ≤ mcs) :
    ({ lay with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true := by
  simp only [FrameLayout.allAllocasNonNull, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with hpos | hall
  · left; omega
  · right; exact hall

/-- Setting `maxCalleeStack` to any `mcs` preserves `allAllocasNonNull` when it already holds at `0`. -/
theorem FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero (lay : FrameLayout) (mcs : Nat)
    (h : ({ lay with maxCalleeStack := 0 } : FrameLayout).allAllocasNonNull = true) :
    ({ lay with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
  FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le { lay with maxCalleeStack := 0 } h (Nat.zero_le mcs)

/-- Byte sizes of all escaped `alloca` regions in order `0 .. n-1`. -/
@[expose] def FrameLayout.allocaSizesAux : List FrameRegion → List Nat
  | [] => []
  | .alloca _ _ sz :: rest => sz :: allocaSizesAux rest
  | _ :: rest => allocaSizesAux rest

@[expose] def FrameLayout.allocaSizes (lay : FrameLayout) : List Nat :=
  FrameLayout.allocaSizesAux lay.regions

/-- Offset (from frame bottom `entrySp - frameSize`) of alloca `id`. -/
@[expose] def FrameLayout.allocaOffAux (target : Nat) : List FrameRegion → Option Nat
  | [] => none
  | .alloca id off _ :: rest => if id == target then some off else allocaOffAux target rest
  | _ :: rest => allocaOffAux target rest

/-- Slot metadata `(off, width)` for all private slots in order `0 .. m-1`. -/
@[expose] def FrameLayout.slotMetaAux : List FrameRegion → List (Nat × Nat)
  | [] => []
  | .slot _ off w :: rest => (off, w) :: slotMetaAux rest
  | _ :: rest => slotMetaAux rest

@[expose] def FrameLayout.slotMeta (lay : FrameLayout) : List (Nat × Nat) :=
  FrameLayout.slotMetaAux lay.regions

@[expose] def FrameLayout.numSlots (lay : FrameLayout) : Nat :=
  lay.slotMeta.length

/-- Look up a private slot matching exact `(off, width)` (offset from frame bottom). -/
@[expose] def FrameLayout.findSlotExactAux (off width : Nat) : List FrameRegion → Option Nat
  | [] => none
  | .slot id sOff sW :: rest =>
      if sOff == off && sW == width then some id else findSlotExactAux off width rest
  | _ :: rest => findSlotExactAux off width rest

@[expose] def FrameLayout.findSlotExact (lay : FrameLayout) (off width : Nat) : Option Nat :=
  FrameLayout.findSlotExactAux off width lay.regions

/-- Check whether `[off, off + width)` lies completely inside some private `.pad` region. -/
@[expose] def FrameLayout.isInPadAux (off width : Nat) : List FrameRegion → Bool
  | [] => false
  | .pad pOff pSz :: rest =>
      (decide (pOff ≤ off) && decide (off + width ≤ pOff + pSz)) || isInPadAux off width rest
  | _ :: rest => isInPadAux off width rest

@[expose] def FrameLayout.isInPad (lay : FrameLayout) (off width : Nat) : Bool :=
  FrameLayout.isInPadAux off width lay.regions

/-- Look up an escaped `alloca` whose `[aOff, aOff + sz)` contains `[off, off + width)`. -/
@[expose] def FrameLayout.findAllocaMemAux (off width : Nat) : List FrameRegion → Option (Nat × Int)
  | [] => none
  | .alloca id aOff sz :: rest =>
      if decide (aOff ≤ off) && decide (off + width ≤ aOff + sz) then
        some (id, Int.ofNat (off - aOff))
      else findAllocaMemAux off width rest
  | _ :: rest => findAllocaMemAux off width rest

@[expose] def FrameLayout.findAllocaMem (lay : FrameLayout) (off width : Nat) : Option (Nat × Int) :=
  FrameLayout.findAllocaMemAux off width lay.regions

/-- First pass for `findAllocaPtr`: prefer a strictly interior alloca (`aOff ≤ off < aOff + sz`)
    so adjacent allocas `[0, 16)` and `[16, 32)` resolve `off = 16` to `(1, 0)`. -/
@[expose] def FrameLayout.findAllocaPtrStrictAux (off : Nat) : List FrameRegion → Option (Nat × Int)
  | [] => none
  | .alloca id aOff sz :: rest =>
      if decide (aOff ≤ off) && decide (off < aOff + sz) then
        some (id, Int.ofNat (off - aOff))
      else findAllocaPtrStrictAux off rest
  | _ :: rest => findAllocaPtrStrictAux off rest

/-- Fallback pass for `findAllocaPtr`: allow one-past-end pointers (`aOff ≤ off ≤ aOff + sz`)
    for loop bounds when no strictly interior alloca contains `off`. -/
@[expose] def FrameLayout.findAllocaPtrAux (off : Nat) : List FrameRegion → Option (Nat × Int)
  | [] => none
  | .alloca id aOff sz :: rest =>
      if decide (aOff ≤ off) && decide (off ≤ aOff + sz) then
        some (id, Int.ofNat (off - aOff))
      else findAllocaPtrAux off rest
  | _ :: rest => findAllocaPtrAux off rest

/-- Look up an escaped `alloca` for materializing an escaped pointer, preferring strictly interior
    allocas (`aOff ≤ off < aOff + sz`) before falling back to one-past-end (`aOff ≤ off ≤ aOff + sz`). -/
@[expose] def FrameLayout.findAllocaPtr (lay : FrameLayout) (off : Nat) : Option (Nat × Int) :=
  match FrameLayout.findAllocaPtrStrictAux off lay.regions with
  | some res => some res
  | none => FrameLayout.findAllocaPtrAux off lay.regions

/-! ## 2. Abstract Locations, Symbolic Values, & Per-Block Certificates -/

/-- AAPCS64 callee-saved GPRs (`x19`–`x29`), link register `x30`, plus platform register `x18`
    (tracked under `AbiFlavor.fixedX18`). -/
inductive CalleeReg where
  | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 | x28 | x29 | x30
  deriving Repr

@[expose] def CalleeReg.toIdx : CalleeReg → BitVec 5
  | .x18 => 18#5
  | .x19 => 19#5 | .x20 => 20#5 | .x21 => 21#5 | .x22 => 22#5
  | .x23 => 23#5 | .x24 => 24#5 | .x25 => 25#5 | .x26 => 26#5
  | .x27 => 27#5 | .x28 => 28#5 | .x29 => 29#5 | .x30 => 30#5

/-- Core Linux/SysV callee-saved GPRs (`x19`–`x29`) plus link register `x30`. -/
@[expose] def CalleeReg.all : List CalleeReg :=
  [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- Callee-saved GPRs plus `x30` required to be restored under `flavor`. -/
@[expose] def CalleeReg.allFor : AtomSep.AbiFlavor → List CalleeReg
  | .sysv => CalleeReg.all
  | .fixedX18 => .x18 :: CalleeReg.all

/-- AAPCS64 callee-saved SIMD registers (`d8`–`d15`, low 64 bits). -/
inductive SimdCalleeReg where
  | d8 | d9 | d10 | d11 | d12 | d13 | d14 | d15
  deriving Repr

@[expose] def SimdCalleeReg.toIdx : SimdCalleeReg → BitVec 5
  | .d8  => 8#5  | .d9  => 9#5  | .d10 => 10#5 | .d11 => 11#5
  | .d12 => 12#5 | .d13 => 13#5 | .d14 => 14#5 | .d15 => 15#5

@[expose] def SimdCalleeReg.bitIdx : SimdCalleeReg → Nat
  | .d8  => 0 | .d9  => 1 | .d10 => 2 | .d11 => 3
  | .d12 => 4 | .d13 => 5 | .d14 => 6 | .d15 => 7

@[expose] def SimdCalleeReg.ofVReg? : VReg → Option SimdCalleeReg
  | 8#5  => some .d8  | 9#5  => some .d9  | 10#5 => some .d10 | 11#5 => some .d11
  | 12#5 => some .d12 | 13#5 => some .d13 | 14#5 => some .d14 | 15#5 => some .d15
  | _ => none

@[expose] def SimdCalleeReg.all : List SimdCalleeReg :=
  [.d8, .d9, .d10, .d11, .d12, .d13, .d14, .d15]

/-- Symbolic value carried in an abstract location (GPR or private stack slot). -/
inductive SymVal where
  | ssa (id : Nat) (ty : Ty)
  | entrySp (off : Int)
  | savedCallee (r : CalleeReg)
  | savedD (r : SimdCalleeReg)
  | symPage (symId : SymId) (target : TargetRef) (addend : Int)
  | gotPage (symId : SymId) (target : TargetRef)
  | codeAnchor (anchorOff : Nat)
  | codeTarget (anchorOff : Nat) (offId : Nat) (shift : Nat)
  deriving Repr

/-- Whether `sv` is a pure symbolic (non-SSA) value allowed in `FnBlockInHint.symLocs`. -/
@[expose] def SymVal.isSymbolic : SymVal → Bool
  | .entrySp _ => true
  | .savedCallee _ => true
  | .savedD _ => true
  | .symPage _ _ _ => true
  | .gotPage _ _ => true
  | .codeAnchor _ => true
  | .codeTarget _ _ _ => false
  | .ssa _ _ => false

/-- Unified abstract location (register, private stack slot, SIMD vector register,
    or read-only incoming caller stack argument slot). -/
inductive Loc where
  | gpr (idx : BitVec 5)
  | slot (id : Nat)
  | vreg (idx : BitVec 5)
  | stackArg (idx : Nat)
  deriving Repr

/-- Per-block entry certificate emitted by `arm64-decompile` and checked at every edge. -/
structure FnBlockInHint where
  spOff : Int
  symLocs : List (Loc × SymVal) := []
  ssaLocs : List (Loc × Ty) := []
  hasFlags : Bool := false
  dSaved : BitVec 8 := 0xff#8
  deriving Repr, Inhabited

/-- Complete function-level decompilation hints. -/
structure FnHints where
  layout : FrameLayout
  blockIns : List FnBlockInHint
  retRegs : List (Reg × Ty) := []
  retVRegs : List VReg := []
  deriving Repr

/-! ## 3. Function Lifter State (`FnLiftState`) & Helpers -/

structure FnLiftState where
  spOff : Int
  gpr : RegTree (Option SymVal)
  vreg : RegTree (Option Nat)
  slots : List (Option SymVal)
  flags : Option Nat
  nextId : Nat
  revOps : List Op
  dSaved : BitVec 8 := 0xff#8
  deriving Repr

@[expose] section
deriving instance DecidableEq for FrameRegion, FrameLayout, CalleeReg, SimdCalleeReg, SymVal, Loc,
  FnBlockInHint, FnHints, FnLiftState
end

@[expose, inline] def CalleeReg.beq (a b : CalleeReg) : Bool :=
  Nat.beq a.ctorIdx b.ctorIdx

instance instBEqCalleeReg : BEq CalleeReg := ⟨CalleeReg.beq⟩

instance instLawfulBEqCalleeReg : LawfulBEq CalleeReg where
  rfl {a} := Nat.beq_refl a.ctorIdx
  eq_of_beq {a b} h := by
    have := Nat.eq_of_beq_eq_true h
    cases a <;> cases b <;> first | rfl | cases this

@[expose, inline] def SimdCalleeReg.beq (a b : SimdCalleeReg) : Bool :=
  Nat.beq a.ctorIdx b.ctorIdx

instance instBEqSimdCalleeReg : BEq SimdCalleeReg := ⟨SimdCalleeReg.beq⟩

instance instLawfulBEqSimdCalleeReg : LawfulBEq SimdCalleeReg where
  rfl {a} := Nat.beq_refl a.ctorIdx
  eq_of_beq {a b} h := by
    have := Nat.eq_of_beq_eq_true h
    cases a <;> cases b <;> first | rfl | cases this

@[expose] def targetRefBeq : TargetRef → TargetRef → Bool
  | .atom id1 o1, .atom id2 o2 => (id1.unit == id2.unit) && Nat.beq id1.idx id2.idx && Nat.beq o1 o2
  | .sym n1 w1, .sym n2 w2 => (n1 == n2) && boolBeq w1 w2
  | _, _ => false

private theorem targetRefBeq_refl (t : TargetRef) : targetRefBeq t t = true := by
  cases t with
  | atom id o => simp [targetRefBeq, Nat.beq_refl]
  | sym n w => cases w <;> simp [targetRefBeq, boolBeq]

private theorem eq_of_targetRefBeq {t1 t2 : TargetRef} (h : targetRefBeq t1 t2 = true) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp only [targetRefBeq] at h
  · simp only [Bool.and_eq_true] at h
    rename_i id1 o1 id2 o2
    cases id1; cases id2
    simp only at h
    rw [eq_of_beq h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
  · cases h
  · cases h
  · simp only [Bool.and_eq_true] at h
    rename_i n1 w1 n2 w2
    have hw : w1 = w2 := by cases w1 <;> cases w2 <;> first | rfl | cases h.2
    rw [eq_of_beq h.1, hw]

@[expose] def SymVal.beq : SymVal → SymVal → Bool
  | .ssa i1 t1, .ssa i2 t2 => Nat.beq i1 i2 && Ty.beq t1 t2
  | .entrySp o1, .entrySp o2 => intBeq o1 o2
  | .savedCallee r1, .savedCallee r2 => Nat.beq r1.ctorIdx r2.ctorIdx
  | .savedD r1, .savedD r2 => Nat.beq r1.ctorIdx r2.ctorIdx
  | .symPage s1 t1 a1, .symPage s2 t2 a2 => Nat.beq s1 s2 && targetRefBeq t1 t2 && intBeq a1 a2
  | .gotPage s1 t1, .gotPage s2 t2 => Nat.beq s1 s2 && targetRefBeq t1 t2
  | .codeAnchor a1, .codeAnchor a2 => Nat.beq a1 a2
  | .codeTarget a1 o1 s1, .codeTarget a2 o2 s2 => Nat.beq a1 a2 && Nat.beq o1 o2 && Nat.beq s1 s2
  | _, _ => false

instance instBEqSymVal : BEq SymVal := ⟨SymVal.beq⟩

private theorem intBeq_refl' (a : Int) : intBeq a a = true := by
  cases a <;> exact Nat.beq_refl _

private theorem eq_of_intBeq' {a b : Int} (h : intBeq a b = true) : a = b := by
  cases a <;> cases b
  · exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  · cases h
  · cases h
  · exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)

instance instLawfulBEqSymVal : LawfulBEq SymVal where
  rfl {a} := by
    cases a <;> simp [BEq.beq, SymVal.beq, Nat.beq_refl, intBeq_refl', targetRefBeq_refl,
      show ∀ t : Ty, Ty.beq t t = true from fun t => beq_self_eq_true t]
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp only [BEq.beq, SymVal.beq] at h
    all_goals try cases h
    · simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, eq_of_beq (α := Ty) h.2]
    · rw [eq_of_intBeq' h]
    · rw [eq_of_beq (α := CalleeReg) h]
    · rw [eq_of_beq (α := SimdCalleeReg) h]
    · simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1.1, eq_of_targetRefBeq h.1.2, eq_of_intBeq' h.2]
    · simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, eq_of_targetRefBeq h.2]
    · rw [Nat.eq_of_beq_eq_true h]
    · simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]

@[expose] def Loc.beq : Loc → Loc → Bool
  | .gpr i1, .gpr i2 => bvBeq i1 i2
  | .slot i1, .slot i2 => Nat.beq i1 i2
  | .vreg i1, .vreg i2 => bvBeq i1 i2
  | .stackArg i1, .stackArg i2 => Nat.beq i1 i2
  | _, _ => false

instance instBEqLoc : BEq Loc := ⟨Loc.beq⟩

instance instLawfulBEqLoc : LawfulBEq Loc where
  rfl {a} := by cases a <;> exact Nat.beq_refl _
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp only [BEq.beq, Loc.beq] at h
    all_goals try cases h
    · exact congrArg Loc.gpr (BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h)))
    · exact congrArg Loc.slot (Nat.eq_of_beq_eq_true h)
    · exact congrArg Loc.vreg (BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h)))
    · exact congrArg Loc.stackArg (Nat.eq_of_beq_eq_true h)

@[expose] def FrameRegion.beq : FrameRegion → FrameRegion → Bool
  | .alloca i1 o1 s1, .alloca i2 o2 s2 => Nat.beq i1 i2 && Nat.beq o1 o2 && Nat.beq s1 s2
  | .slot i1 o1 w1, .slot i2 o2 w2 => Nat.beq i1 i2 && Nat.beq o1 o2 && Nat.beq w1 w2
  | .pad o1 s1, .pad o2 s2 => Nat.beq o1 o2 && Nat.beq s1 s2
  | _, _ => false

instance instBEqFrameRegion : BEq FrameRegion := ⟨FrameRegion.beq⟩

instance instLawfulBEqFrameRegion : LawfulBEq FrameRegion where
  rfl {a} := by cases a <;> simp [BEq.beq, FrameRegion.beq, Nat.beq_refl]
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp only [BEq.beq, FrameRegion.beq] at h
    all_goals try cases h
    · simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
    · simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
    · simp only [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

@[expose] def FnLiftState.pushOp (st : FnLiftState) (op : Op) : Nat × FnLiftState :=
  (st.nextId, { st with nextId := st.nextId + 1, revOps := op :: st.revOps })

@[expose] def FnLiftState.pushPairOp (st : FnLiftState) (op : Op) : Nat × FnLiftState :=
  (st.nextId, { st with nextId := st.nextId + 2, revOps := op :: st.revOps })

@[expose] def FnLiftState.pushEffect (st : FnLiftState) (op : Op) : FnLiftState :=
  { st with revOps := op :: st.revOps }

@[expose] def FnLiftState.pushCallOp (st : FnLiftState) (op : Op) (retCount : Nat) :
    Nat × FnLiftState :=
  (st.nextId, { st with
    nextId := st.nextId + retCount
    revOps := op :: st.revOps })

@[expose] def FnLiftState.pushCall (st : FnLiftState) (sym : SymId) (argDbs : List Nat)
    (retCount : Nat) (vretCount : Nat := 0) : Nat × FnLiftState :=
  (st.nextId, { st with
    nextId := st.nextId + (retCount + vretCount)
    revOps := .call sym argDbs retCount vretCount :: st.revOps })

/-- Predicate selecting AAPCS64 callee-saved SIMD registers (`d8..d15`). -/
@[expose] def isCalleeSavedVregIdx (idx : Nat) : Bool :=
  decide (8 ≤ idx) && decide (idx ≤ 15)

@[expose] def FnLiftState.getLoc (st : FnLiftState) : Loc → Option SymVal
  | .gpr idx => if decide (idx.toNat < 31) then st.gpr.get idx.toNat else none
  | .slot id => (st.slots[id]?).join
  | .vreg idx => (st.vreg.get idx.toNat).map (fun id => .ssa id .v128)
  | .stackArg _ => none

@[expose] def FnLiftState.setLoc (st : FnLiftState) : Loc → Option SymVal → Option FnLiftState
  | .gpr idx, v =>
      if decide (idx.toNat < 31) then some { st with gpr := st.gpr.set v idx.toNat } else none
  | .slot id, v =>
      if decide (id < st.slots.length) then some { st with slots := st.slots.set id v } else none
  | .vreg idx, none =>
      some { st with vreg := st.vreg.set none idx.toNat }
  | .vreg idx, some (.ssa id .v128) =>
      some { st with vreg := st.vreg.set (some id) idx.toNat }
  | .vreg _, some _ => none
  | .stackArg _, _ => none

@[expose] def FnLiftState.writeGpr (st : FnLiftState) (rd : Reg) (v : SymVal) : Option FnLiftState :=
  match rd with
  | .xzr => some st
  | .sp => none
  | .gpr idx =>
      if decide (idx.toNat < 31) then some { st with gpr := st.gpr.set (some v) idx.toNat } else none

/-- Read the tracked symbolic value of a general-purpose register (`x0..x30`; `sp`/`xzr` return `none`). -/
@[expose] def FnLiftState.readGpr (st : FnLiftState) (r : Reg) : Option SymVal :=
  match r with
  | .gpr idx => if decide (idx.toNat < 31) then st.gpr.get idx.toNat else none
  | .sp | .xzr => none

/-- Clear the `dSaved` preservation bit for `vd` if `vd` is one of `v8..v15`. -/
@[expose] def clearDSaved (mask : BitVec 8) (vd : VReg) : BitVec 8 :=
  match SimdCalleeReg.ofVReg? vd with
  | some c => mask &&& ~~~(1#8 <<< c.bitIdx)
  | none => mask

/-- Set the `dSaved` preservation bit for callee-saved SIMD register `c`. -/
@[expose] def setDSaved (mask : BitVec 8) (c : SimdCalleeReg) : BitVec 8 :=
  mask ||| (1#8 <<< c.bitIdx)

/-- Write a `.v128` SSA value to a SIMD register (clearing its `dSaved` bit if `v8..v15`). -/
@[expose] def FnLiftState.writeVreg (st : FnLiftState) (vd : VReg) (id : Nat) : Option FnLiftState :=
  some { st with
    vreg := st.vreg.set (some id) vd.toNat
    dSaved := clearDSaved st.dSaved vd }

/-- Mark callee-saved SIMD register `c` (`d8..d15`) restored from a private stack slot,
    setting its `dSaved` bit and clearing any stale `.v128` SSA binding at `c`. -/
@[expose] def FnLiftState.restoreDSaved (st : FnLiftState) (c : SimdCalleeReg) : FnLiftState :=
  { st with
    vreg := st.vreg.set none c.toIdx.toNat
    dSaved := setDSaved st.dSaved c }

/-- Read a live `.v128` SSA ID from a SIMD vector register. -/
@[expose] def FnLiftState.readVreg (st : FnLiftState) (vn : VReg) : Option Nat :=
  st.vreg.get vn.toNat

@[expose] def FnLiftState.emit0 (st : FnLiftState) (op : PureOp) : Nat × FnLiftState :=
  st.pushOp (.pure op [])

@[expose] def FnLiftState.emit1 (st : FnLiftState) (op : PureOp) (a : Nat) : Nat × FnLiftState :=
  st.pushOp (.pure op [toDeBruijn st.nextId a])

@[expose] def FnLiftState.emit2 (st : FnLiftState) (op : PureOp) (a b : Nat) : Nat × FnLiftState :=
  st.pushOp (.pure op [toDeBruijn st.nextId a, toDeBruijn st.nextId b])

@[expose] def FnLiftState.emit3 (st : FnLiftState) (op : PureOp) (a b c : Nat) : Nat × FnLiftState :=
  st.pushOp (.pure op [toDeBruijn st.nextId a, toDeBruijn st.nextId b, toDeBruijn st.nextId c])

/-- Read a `.v128` SSA ID from a SIMD vector register, materializing an undefined register
    (`none`) via two `.undef64` ops combined with `.fmovDFrom64` + `.fmovHiDFrom64`. -/
@[expose] def FnLiftState.readVregOrUndef (st : FnLiftState) (vn : VReg) : Nat × FnLiftState :=
  match st.readVreg vn with
  | some id => (id, st)
  | none =>
      let (lo, st1) := st.pushOp .undef64
      let (hi, st2) := st1.pushOp .undef64
      let (v0, st3) := st2.emit1 .fmovDFrom64 lo
      st3.emit2 .fmovHiDFrom64 v0 hi

/-- Materialize an `.entrySp off` symbolic pointer as a `PureOp.allocaAddr` SSA value using `lay`. -/
@[expose] def materializeEntrySp (lay : FrameLayout) (st : FnLiftState) (off : Int) :
    Option (Nat × FnLiftState) :=
  let relInt : Int := Int.ofNat lay.frameSize + off
  if decide (0 ≤ relInt) then
    match lay.findAllocaPtr relInt.toNat with
    | some (aId, delta) => some (st.emit0 (.allocaAddr aId delta))
    | none => none
  else none

/-- Extract the target `AllocaId` emitted by `materializeEntrySp` (if it succeeded). -/
@[expose] def entrySpAllocaId? (mat : Option (Nat × FnLiftState)) : Option Nat :=
  match mat with
  | some (_, st1) =>
      match st1.revOps with
      | .pure (.allocaAddr aId _) [] :: _ => some aId
      | _ => none
  | none => none

/-- Return `true` iff two `materializeEntrySp` results resolve to the same escaped alloca ID. -/
@[expose] def isSameEntrySpAlloca (matBase matTarget : Option (Nat × FnLiftState)) : Bool :=
  match entrySpAllocaId? matBase, entrySpAllocaId? matTarget with
  | some idBase, some idTarget => idBase == idTarget
  | _, _ => false

/-- Materialize a `SymVal` into a 64-bit SSA value (emitting `.undef64` for non-SSA symbolic tokens
    such as untouched callee-saved registers, symbol pages, code anchors, and code targets). -/
@[expose] def materialize64 (lay : FrameLayout) (st : FnLiftState) : SymVal → Option (Nat × FnLiftState)
  | .ssa id .i64 => some (id, st)
  | .ssa id .i32 => some (st.emit1 .zext32to64 id)
  | .ssa _ _ => none
  | .entrySp off => materializeEntrySp lay st off
  | .savedCallee _ | .savedD _ | .symPage _ _ _ | .gotPage _ _ | .codeAnchor _ | .codeTarget _ _ _ =>
      some (st.pushOp .undef64)

/-- Materialize a `SymVal` into a 32-bit SSA value (emitting `.undef64` + `.trunc64to32` for
    non-SSA symbolic tokens such as untouched callee-saved registers and code targets). -/
@[expose] def materialize32 (st : FnLiftState) : SymVal → Option (Nat × FnLiftState)
  | .ssa id .i32 => some (id, st)
  | .ssa id .i64 => some (st.emit1 .trunc64to32 id)
  | .savedCallee _ | .savedD _ | .symPage _ _ _ | .gotPage _ _ | .codeAnchor _ | .codeTarget _ _ _ =>
      let (id64, st1) := st.pushOp .undef64
      some (st1.emit1 .trunc64to32 id64)
  | _ => none

/-- Read register `r` (including `xzr` and `sp`!) as a 64-bit SSA value. -/
@[expose] def FnLiftState.readReg64 (lay : FrameLayout) (st : FnLiftState) (r : Reg) :
    Option (Nat × FnLiftState) :=
  match r with
  | .xzr => some (st.emit0 (.const64 0#64))
  | .sp => materializeEntrySp lay st st.spOff
  | .gpr idx =>
      if decide (idx.toNat < 31) then
        match st.gpr.get idx.toNat with
        | some sv => materialize64 lay st sv
        | none => none
      else none

/-- Read register `r` as a 64-bit SSA value, materializing an undefined GPR (`none`) via `.undef64`.
    Used for sparse call-argument holes and uninitialized store-value padding without masking
    undefined registers in general ALU or address computations. -/
@[expose] def FnLiftState.readReg64OrUndef (lay : FrameLayout) (st : FnLiftState) (r : Reg) :
    Option (Nat × FnLiftState) :=
  match r with
  | .xzr => some (st.emit0 (.const64 0#64))
  | .sp => materializeEntrySp lay st st.spOff
  | .gpr idx =>
      if decide (idx.toNat < 31) then
        match st.gpr.get idx.toNat with
        | some sv => materialize64 lay st sv
        | none => some (st.pushOp .undef64)
      else none

/-- Read register `r` as a 32-bit SSA value. -/
@[expose] def FnLiftState.readReg32 (st : FnLiftState) (r : Reg) : Option (Nat × FnLiftState) :=
  match r with
  | .xzr => some (st.emit0 (.const32 0#32))
  | .sp => none
  | .gpr idx =>
      if decide (idx.toNat < 31) then
        match st.gpr.get idx.toNat with
        | some sv => materialize32 st sv
        | none => none
      else none

/-- Read register `r` as a 32-bit SSA value, materializing an undefined GPR (`none`) via
    `.undef64` + `.trunc64to32`. Used for uninitialized store-value padding. -/
@[expose] def FnLiftState.readReg32OrUndef (st : FnLiftState) (r : Reg) :
    Option (Nat × FnLiftState) :=
  match r with
  | .xzr => some (st.emit0 (.const32 0#32))
  | .sp => none
  | .gpr idx =>
      if decide (idx.toNat < 31) then
        match st.gpr.get idx.toNat with
        | some sv => materialize32 st sv
        | none =>
            let (id64, st1) := st.pushOp .undef64
            some (st1.emit1 .trunc64to32 id64)
      else none

@[expose] def FnLiftState.readRegW (lay : FrameLayout) (st : FnLiftState) (w : RegWidth) (r : Reg) :
    Option (Nat × FnLiftState) :=
  match w with
  | .W64 => st.readReg64 lay r
  | .W32 => st.readReg32 r

/-- Read symbolic value of register `r` (preserving `.entrySp` and `.savedCallee`!). -/
@[expose] def FnLiftState.readRegSym (st : FnLiftState) (r : Reg) : Option SymVal :=
  match r with
  | .sp => some (.entrySp st.spOff)
  | .xzr => none
  | .gpr idx => if decide (idx.toNat < 31) then st.gpr.get idx.toNat else none

/-- Single-pass structural mask over a `RegTree (Option α)` keeping only leaf indices where
    `keep idx = true`. Avoids 20-deep nested `RegTree.set` chains in kernel `whnf` and `decide`. -/
@[expose] def maskRegTreeAux {α : Type} (keep : Nat → Bool) (base step : Nat) :
    RegTree (Option α) → RegTree (Option α)
  | .leaf v => .leaf (if keep base then v else none)
  | .node l r =>
      .node (maskRegTreeAux keep base (step * 2) l)
            (maskRegTreeAux keep (base + step) (step * 2) r)

/-- Predicate selecting AAPCS64 callee-saved GPRs (`x19..x29`). -/
@[expose] def isCalleeSavedGprIdx (idx : Nat) : Bool :=
  decide (19 ≤ idx) && decide (idx ≤ 29)

/-- Predicate selecting callee-saved GPRs preserved across calls under `flavor`
    (`x19..x29` under `.sysv`; `x18..x29` under `.fixedX18`). -/
@[expose] def isCalleeSavedGprIdxFor (flavor : AtomSep.AbiFlavor) (idx : Nat) : Bool :=
  match flavor with
  | .sysv => isCalleeSavedGprIdx idx
  | .fixedX18 => decide (idx = 18) || isCalleeSavedGprIdx idx

/-- Reconstruct preserved low 64-bit callee-saved SIMD registers (`d8..d15`) selected by `mask`
    after a call: for each selected `c` that was tracked in `vregPre`, extract its preserved low
    64 bits via `.fmov64FromD`, pair with an unconstrained `.undef64` upper half via
    `.fmovDFrom64` + `.fmovHiDFrom64`, and record the resulting 128-bit SSA ID in `vreg`. -/
@[expose] def preserveCalleeSavedDAux (vregPre : RegTree (Option Nat)) (mask : BitVec 8) :
    List SimdCalleeReg → FnLiftState → FnLiftState
  | [], st => st
  | c :: rest, st =>
      let st1 :=
        if mask.getLsbD c.bitIdx then
          match vregPre.get c.toIdx.toNat with
          | some oldId =>
              let (loId, stA) := st.emit1 .fmov64FromD oldId
              let (hiId, stB) := stA.pushOp .undef64
              let (v0Id, stC) := stB.emit1 .fmovDFrom64 loId
              let (vNewId, stD) := stC.emit2 .fmovHiDFrom64 v0Id hiId
              { stD with vreg := stD.vreg.set (some vNewId) c.toIdx.toNat }
          | none => st
        else st
      preserveCalleeSavedDAux vregPre mask rest st1

/-- Clobber all caller-saved GPRs (`x0..x18`, `x30` under `.sysv`; `x0..x17`, `x30` under
    `.fixedX18`), `flags`, and SIMD registers (preserving low 64 bits of `d8..d15` selected by
    `preserveDMask` with an `.undef64` upper half). -/
@[expose] def FnLiftState.clobberForCall (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor := .sysv) (preserveDMask : BitVec 8 := 0#8) : FnLiftState :=
  let st0 : FnLiftState := { st with
    gpr := maskRegTreeAux (isCalleeSavedGprIdxFor flavor) 0 1 st.gpr
    vreg := RegTree.mk32 none
    flags := none }
  if preserveDMask == 0#8 then st0
  else preserveCalleeSavedDAux st.vreg preserveDMask SimdCalleeReg.all st0

/-- Resolve a direct frame-pointer-relative address `(baseOff + imm)` to an exact private slot ID.
    Enforces strict stack-slot provenance: only direct `[sp|x29, #imm]` accesses
    may touch private slots! -/
@[expose] def resolveDirectPrivateSlot (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) (width : Nat) : Option Nat :=
  let isFrameBase : Bool :=
    match rn with
    | .sp => true
    | .gpr idx => idx == 29#5
    | .xzr => false
  if !isFrameBase then none
  else
    match st.readRegSym rn with
    | some (.entrySp baseOff) =>
        let effOff : Int := baseOff + imm.toInt
        let relInt : Int := Int.ofNat lay.frameSize + effOff
        if decide (st.spOff ≤ effOff) && decide (0 ≤ relInt) then
          lay.findSlotExact relInt.toNat width
        else none
    | _ => none

/-- Resolve a direct frame-pointer-relative 16-byte pair address `(baseOff + imm)` to two
    adjacent 8-byte private slot IDs `(s1, s2)` at `slotOff` and `slotOff + 8`. -/
@[expose] def resolveDirectPrivateSlotPair (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) : Option (Nat × Nat) :=
  let isFrameBase : Bool :=
    match rn with
    | .sp => true
    | .gpr idx => idx == 29#5
    | .xzr => false
  if !isFrameBase then none
  else
    match st.readRegSym rn with
    | some (.entrySp baseOff) =>
        let effOff : Int := baseOff + imm.toInt
        let relInt : Int := Int.ofNat lay.frameSize + effOff
        if decide (st.spOff ≤ effOff) && decide (0 ≤ relInt) then
          match lay.findSlotExact relInt.toNat 8, lay.findSlotExact (relInt.toNat + 8) 8 with
          | some s1, some s2 => some (s1, s2)
          | _, _ => none
        else none
    | _ => none

/-- Resolve a direct frame-pointer-relative address `(baseOff + imm)` with `effOff ≥ 0` to an
    incoming read-only caller stack argument slot `(slotIdx, byteOff)` where
    `effOff = 8 * slotIdx + byteOff`, `slotIdx < lay.numStackArgs`, and `byteOff + width ≤ 8`. -/
@[expose] def resolveDirectStackArg (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) (width : Nat) : Option (Nat × Nat) :=
  let isFrameBase : Bool :=
    match rn with
    | .sp => true
    | .gpr idx => idx == 29#5
    | .xzr => false
  if !isFrameBase then none
  else
    match st.readRegSym rn with
    | some (.entrySp baseOff) =>
        let effOff : Int := baseOff + imm.toInt
        if decide (0 ≤ effOff) then
          let offNat : Nat := effOff.toNat
          let slotIdx : Nat := offNat / 8
          let byteOff : Nat := offNat % 8
          if decide (slotIdx < lay.numStackArgs) && decide (byteOff + width ≤ 8) then
            some (slotIdx, byteOff)
          else none
        else none
    | _ => none

/-- Resolve a direct frame-pointer-relative 16-byte pair address `(baseOff + imm)` with `effOff ≥ 0`
    and `effOff % 8 = 0` to two adjacent incoming caller stack argument slots `(slotIdx, slotIdx + 1)`. -/
@[expose] def resolveDirectStackArgPair (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) : Option (Nat × Nat) :=
  let isFrameBase : Bool :=
    match rn with
    | .sp => true
    | .gpr idx => idx == 29#5
    | .xzr => false
  if !isFrameBase then none
  else
    match st.readRegSym rn with
    | some (.entrySp baseOff) =>
        let effOff : Int := baseOff + imm.toInt
        if decide (0 ≤ effOff) && (effOff % 8 == 0) then
          let slotIdx : Nat := effOff.toNat / 8
          if decide (slotIdx + 1 < lay.numStackArgs) then
            some (slotIdx, slotIdx + 1)
          else none
        else none
    | _ => none

end VDec.Lift
