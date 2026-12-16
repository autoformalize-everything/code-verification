/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.IntrosortCommon
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.V5Helpers

/-!
# Small-Array Sorting Networks (`len ∈ {2, 3, 4, 5}`) for `std::__1::__introsort<uint16_t*>`

Verifies blocks `B46..B47` (`sort2`), `B44 → B49` (`sort3`), `B48 → B49` (`sort4`), and
`B45` (`sort5`) of `stdIntrosortU16_l2`, each terminating at `B64` (`ret []`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU16Decomp

/-- Helper: step `B64` (`ret []`) directly into `post []`. -/
theorem wpIntrosort_B64 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {P : SepProp}
    (hPost : P ⊢ post []) :
    P ⊢ wpIntrosortBlk ext onExit d ab post 64 [] := by
  prog_enter
  prog_steps_block
  exact hPost

/-- Helper: step `B49` (stores `v` at `addr + 2#64`, i.e. index `i + 1`, then `br B64`). -/
private theorem wpIntrosort_B49 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first : BitVec 64} {xs : List (BitVec 16)} {i : Nat} {v : BitVec 16}
    (hi : i + 1 < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64)
    (hPost : (ptsTo first .full (u16ListBytes (xs.set (i + 1) v)) ∗ F) ⊢ post []) :
    (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 49
        [.int .w64 (first + BitVec.ofNat 64 (2 * i)), .int .w64 (v.zeroExtend 64)] := by
  prog_enter
  prog_pure_n 4
  refine wpOps_store_u16 (i := i + 1) (v := v)
    (by simp [envGet, Val.as64]; bv_omega)
    (by simp [envGet]) hi hBound ?_
  prog_steps_block
  exact hPost

/-- Block `B46` (`len = 2`): branch-based 2-element sort (`B46 → B64` or `B46 → B47 → B64`). -/
theorem wpIntrosort_B46_sort2 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 16)}
    (hLen : xs.length = 2) (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hPost : ∀ sorted : List (BitVec 16), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u16ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 46 [.int .w64 first, .int .w64 last] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hLen
  subst hLast
  prog_enter
  prog_pure_n 2
  refine wpOps_load_u16 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 1
  refine wpOps_load_u16 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_steps_block
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, bv32_zext16_ule]
  cases hCmp : u16Lt b a with
  | false =>
    simp only [Bool.not_false, ite_true]
    refine wpIntrosort_B64 (hPost [a, b] (List.Perm.refl _) ?_)
    rw [← sortedBy_u16_iff_pairwise_le]
    exact sortedBy_two hCmp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    prog_enter
    prog_pure_n 1
    refine wpOps_store_u16 (i := 0) (v := b) (by simp [envGet, Val.as64])
      (by simp [envGet]) (by simp) (by simp) ?_
    prog_pure_n 3
    refine wpOps_store_u16 (i := 1) (v := a) (by simp [envGet, Val.as64])
      (by simp [envGet]) (by simp) (by simp) ?_
    prog_steps_block
    dsimp only [List.set]
    refine hPost [b, a] (List.Perm.swap _ _ _) ?_
    rw [← sortedBy_u16_iff_pairwise_le]
    exact sortedBy_two (strictWeakOrder_u16.le_of_lt hCmp)

/-- Block `B44` (`len = 3`): branchless `sort3` (`B44 → B49 → B64`). -/
theorem wpIntrosort_B44_sort3 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 16)}
    (hLen : xs.length = 3) (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hPost : ∀ sorted : List (BitVec 16), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u16ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 44 [.int .w64 first, .int .w64 last] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hLen
  subst hLast
  prog_enter
  -- Stage 1: cswap(1, 2) -> (b1, c1)
  prog_pure_n 2
  refine wpOps_load_u16 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 13
  refine wpOps_store_u16 (i := 2) (v := (cswap2 u16Lt b c).2)
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_max]) (by simp) (by simp) ?_
  prog_pure_n 3
  refine wpOps_store_u16 (i := 1) (v := (cswap2 u16Lt b c).1)
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_min]) (by simp) (by simp) ?_
  -- Stage 2: cswap(0, 2) -> (a2, c2)
  generalize hp1 : cswap2 u16Lt b c = p1; rcases p1 with ⟨b1, c1⟩
  dsimp only [List.set]
  refine wpOps_load_u16 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 13
  refine wpOps_store_u16 (i := 2) (v := (cswap2 u16Lt a c1).2)
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_max']) (by simp) (by simp) ?_
  -- Stage 3: load 1 (= b1), load 0 (= a), cswap(a2, b1) -> (a3, b3), store a3 at 0, B49 stores b3 at 1
  generalize hp2 : cswap2 u16Lt a c1 = p2; rcases p2 with ⟨a2, c2⟩
  dsimp only [List.set]
  prog_pure_n 2
  refine wpOps_load_u16 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  refine wpOps_load_u16 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 10
  have hLe1 : u16Lt c1 b1 = false := by
    have h := cswap2_ordered strictWeakOrder_u16 b c; rw [hp1] at h; exact h
  have hStore0 : (if (BitVec.setWidth 32 a2).ult (BitVec.setWidth 32 b1) = true
      then BitVec.setWidth 32 a else BitVec.setWidth 32 b1) =
      BitVec.setWidth 32 (cswap2 u16Lt a2 b1).1 := by
    rw [bv32_sw16_ult]
    have hEqA : u16Lt a2 b1 = true → a = a2 := by
      intro hlt
      dsimp [cswap2] at hp2
      cases hca : u16Lt c1 a with
      | false => simp [hca] at hp2; exact hp2.1
      | true =>
        simp [hca] at hp2; rw [← hp2.1] at hlt
        rw [hLe1] at hlt; cases hlt
    cases hlt : u16Lt a2 b1 with
    | true =>
      have ha := hEqA hlt; subst ha
      have h := bv32_sw16_min a b1; rw [bv32_sw16_ult, hlt] at h; simpa using h
    | false =>
      have h := bv32_sw16_min a2 b1; rw [bv32_sw16_ult, hlt] at h; simpa using h
  refine wpOps_store_u16 (i := 0) (v := (cswap2 u16Lt a2 b1).1)
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_min', hp2, hStore0]) (by simp) (by simp) ?_
  prog_steps_block
  refine wpOps_store_u16 (i := 1) (v := (cswap2 u16Lt a2 b1).2)
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_min', hp2, bv32_sw16_max]) (by simp) (by simp) ?_
  prog_steps_block
  generalize hp3 : cswap2 u16Lt a2 b1 = p3; rcases p3 with ⟨a3, b3⟩
  dsimp only [List.set]
  have hEq : [a3, b3, c2] = sort3 u16Lt a b c := by
    simp [sort3, hp1, hp2, hp3]
  rw [hEq]
  exact hPost _ (sort3_perm u16Lt a b c)
    ((sortedBy_u16_iff_pairwise_le _).mp (sort3_sorted strictWeakOrder_u16 a b c))

/-- Block `B48` (`len = 4`): branchless 5-comparator `sort4` (`B48 → B49 → B64`). -/
theorem wpIntrosort_B48_sort4 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 16)}
    (hLen : xs.length = 4) (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hPost : ∀ sorted : List (BitVec 16), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u16ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 48 [.int .w64 first, .int .w64 last] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | _⟩⟩⟩⟩ <;> simp at hLen
  subst hLast
  prog_enter
  -- Stage 1: cswap(0, 2) -> (a1, c1)
  refine wpOps_load_u16 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 13
  refine wpOps_store_u16 (i := 2) (v := (cswap2 u16Lt a c).2)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_max]) (by simp) (by simp) ?_
  prog_pure_n 1
  refine wpOps_store_u16 (i := 0) (v := (cswap2 u16Lt a c).1)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_min]) (by simp) (by simp) ?_
  generalize hp1 : cswap2 u16Lt a c = p1; rcases p1 with ⟨a1, c1⟩
  dsimp only [List.set]
  -- Stage 2: cswap(1, 3) -> (b1, e1), store e1 at 3
  prog_pure_n 2
  refine wpOps_load_u16 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 3) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 13
  refine wpOps_store_u16 (i := 3) (v := (cswap2 u16Lt b e).2)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_max]) (by simp) (by simp) ?_
  generalize hp2 : cswap2 u16Lt b e = p2; rcases p2 with ⟨b1, e1⟩
  dsimp only [List.set]
  -- Stage 3: cswap(0 (=a1), b1) -> (a2, b2), store b2 at 1, a2 at 0
  refine wpOps_load_u16 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 10
  refine wpOps_store_u16 (i := 1) (v := (cswap2 u16Lt a1 b1).2)
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_min, hp2, bv32_sw16_max]) (by simp) (by simp) ?_
  prog_pure_n 1
  refine wpOps_store_u16 (i := 0) (v := (cswap2 u16Lt a1 b1).1)
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_min, hp2, bv32_sw16_min]) (by simp) (by simp) ?_
  generalize hp3 : cswap2 u16Lt a1 b1 = p3; rcases p3 with ⟨a2, b2⟩
  dsimp only [List.set]
  -- Stage 4: cswap(2 (=c1), 3 (=e1)) -> (c2, e2), store e2 at 3
  prog_pure_n 2
  refine wpOps_load_u16 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 3) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 13
  refine wpOps_store_u16 (i := 3) (v := (cswap2 u16Lt c1 e1).2)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_max]) (by simp) (by simp) ?_
  generalize hp4 : cswap2 u16Lt c1 e1 = p4; rcases p4 with ⟨c2, e2⟩
  dsimp only [List.set]
  -- Stage 5: cswap(1 (=b2), c2) -> (b3, c3), store c3 at 2, B49 stores b3 at 1
  prog_pure_n 2
  refine wpOps_load_u16 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 11
  refine wpOps_store_u16 (i := 2) (v := (cswap2 u16Lt b2 c2).2)
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_min, hp4, bv32_sw16_max]) (by simp) (by simp) ?_
  prog_steps_block
  refine wpOps_store_u16 (i := 1) (v := (cswap2 u16Lt b2 c2).1)
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_min, hp4, bv32_sw16_min]) (by simp) (by simp) ?_
  prog_steps_block
  generalize hp5 : cswap2 u16Lt b2 c2 = p5; rcases p5 with ⟨b3, c3⟩
  dsimp only [List.set]
  have hEq : [a2, b3, c3, e2] = sort4 u16Lt a c b e := by
    simp [sort4, hp1, hp2, hp3, hp4, cswap2_comm_fst, cswap2_comm_snd, hp5]
  rw [hEq]
  have hPermIn : [a, c, b, e].Perm [a, b, c, e] := List.Perm.cons a (List.Perm.swap b c [e])
  exact hPost _ ((sort4_perm u16Lt a c b e).trans hPermIn)
    ((sortedBy_u16_iff_pairwise_le _).mp (sort4_sorted strictWeakOrder_u16 a c b e))

/-- Helper for LLVM's `sort3` peephole optimization: if `b1 ≤ c1` and `(a2, c2) = cswap2 a c1`,
    then `if a2 < b1 then a else b1 = (cswap2 a2 b1).1`. -/
private theorem sort3_peephole_min {b c b1 c1 a a2 c2 : BitVec 16}
    (hp1 : cswap2 u16Lt b c = (b1, c1)) (hp2 : cswap2 u16Lt a c1 = (a2, c2)) :
    (if (BitVec.setWidth 32 a2).ult (BitVec.setWidth 32 b1) = true
      then BitVec.setWidth 32 a else BitVec.setWidth 32 b1) =
    BitVec.setWidth 32 (cswap2 u16Lt a2 b1).1 := by
  have hLe1 : u16Lt c1 b1 = false := by
    have h := cswap2_ordered strictWeakOrder_u16 b c; rw [hp1] at h; exact h
  rw [bv32_sw16_ult]
  have hEqA : u16Lt a2 b1 = true → a = a2 := by
    intro hlt
    dsimp [cswap2] at hp2
    cases hca : u16Lt c1 a with
    | false => simp [hca] at hp2; exact hp2.1
    | true =>
      simp [hca] at hp2; rw [← hp2.1] at hlt
      rw [hLe1] at hlt; cases hlt
  cases hlt : u16Lt a2 b1 with
  | true =>
    have ha := hEqA hlt; subst ha
    have h := bv32_sw16_min a b1; rw [bv32_sw16_ult, hlt] at h; simpa using h
  | false =>
    have h := bv32_sw16_min a2 b1; rw [bv32_sw16_ult, hlt] at h; simpa using h

/-- Threshold functor for Knuth's 0-1 Principle on `BitVec 16` comparator networks. -/
private def thresh (t x : BitVec 16) : Bool := decide (t ≤ x)

private def boolCswap (a b : Bool) : Bool × Bool := (a && b, a || b)

private theorem thresh_cswap2_fst (t a b : BitVec 16) :
    thresh t (cswap2 u16Lt a b).1 = (boolCswap (thresh t a) (thresh t b)).1 := by
  dsimp [thresh, boolCswap, cswap2]
  by_cases hba : b < a
  · have hlt : u16Lt b a = true := (u16Lt_eq_true_iff_lt b a).mpr hba
    simp only [hlt, ite_true]
    by_cases htb : t ≤ b
    · have hta : t ≤ a := BitVec.le_trans htb (BitVec.le_of_lt hba)
      simp [htb, hta]
    · simp [htb]
  · have hge : a ≤ b := by
      have h1 : ¬ b.toNat < a.toNat := fun h => hba (BitVec.lt_def.mpr h)
      exact BitVec.le_def.mpr (by omega)
    have hlt : u16Lt b a = false := (u16Lt_eq_false_iff_le a b).mpr hge
    simp only [hlt, Bool.false_eq_true, ite_false]
    by_cases hta : t ≤ a
    · have htb : t ≤ b := BitVec.le_trans hta hge
      simp [hta, htb]
    · simp [hta]

private theorem thresh_cswap2_snd (t a b : BitVec 16) :
    thresh t (cswap2 u16Lt a b).2 = (boolCswap (thresh t a) (thresh t b)).2 := by
  dsimp [thresh, boolCswap, cswap2]
  by_cases hba : b < a
  · have hlt : u16Lt b a = true := (u16Lt_eq_true_iff_lt b a).mpr hba
    simp only [hlt, ite_true]
    by_cases hta : t ≤ a
    · simp [hta]
    · have htb : ¬ t ≤ b := fun h => hta (BitVec.le_trans h (BitVec.le_of_lt hba))
      simp [hta, htb]
  · have hge : a ≤ b := by
      have h1 : ¬ b.toNat < a.toNat := fun h => hba (BitVec.lt_def.mpr h)
      exact BitVec.le_def.mpr (by omega)
    have hlt : u16Lt b a = false := (u16Lt_eq_false_iff_le a b).mpr hge
    simp only [hlt, Bool.false_eq_true, ite_false]
    by_cases htb : t ≤ b
    · simp [htb]
    · have hta : ¬ t ≤ a := fun h => htb (BitVec.le_trans h hge)
      simp [hta, htb]

private theorem le_of_thresh {x y : BitVec 16} (h : ∀ t, thresh t x = true → thresh t y = true) :
    x ≤ y := by
  have h1 := h x (by simp [thresh])
  simpa [thresh] using h1

/-- LLVM 22's 9-comparator branchless `sort5` network, parameterized over any comparator `cs`. -/
private def llvmSort5Net {α : Type} (cs : α → α → α × α) (a b c e f : α) : List α :=
  let (a1, b1) := cs a b
  let (e1, f1) := cs e f
  let (c2, f2) := cs c f1
  let (c3, e2) := cs c2 e1
  let (b2, f3) := cs b1 f2
  let (a2, e3) := cs a1 e2
  let (a3, c4) := cs a2 c3
  let (b3, e4) := cs b2 e3
  let (c5, b4) := cs c4 b3
  [a3, c5, b4, e4, f3]

private theorem llvmSort5Net_bool_sorted :
    ∀ a b c e f : Bool,
      (match llvmSort5Net boolCswap a b c e f with
      | [x0, x1, x2, x3, x4] =>
        (!x0 || x1) && (!x1 || x2) && (!x2 || x3) && (!x3 || x4)
      | _ => false) = true := by
  decide

private theorem llvmSort5Net_u16_perm (a b c e f : BitVec 16) :
    (llvmSort5Net (cswap2 u16Lt) a b c e f).Perm [a, b, c, e, f] := by
  dsimp only [llvmSort5Net]
  have h1 := cswap2_perm u16Lt a b
  have h2 := cswap2_perm u16Lt e f
  generalize hp1 : cswap2 u16Lt a b = p1 at h1 ⊢; rcases p1 with ⟨a1, b1⟩; dsimp only at *
  generalize hp2 : cswap2 u16Lt e f = p2 at h2 ⊢; rcases p2 with ⟨e1, f1⟩; dsimp only at *
  have h3 := cswap2_perm u16Lt c f1
  generalize hp3 : cswap2 u16Lt c f1 = p3 at h3 ⊢; rcases p3 with ⟨c2, f2⟩; dsimp only at *
  have h4 := cswap2_perm u16Lt c2 e1
  generalize hp4 : cswap2 u16Lt c2 e1 = p4 at h4 ⊢; rcases p4 with ⟨c3, e2⟩; dsimp only at *
  have h5 := cswap2_perm u16Lt b1 f2
  generalize hp5 : cswap2 u16Lt b1 f2 = p5 at h5 ⊢; rcases p5 with ⟨b2, f3⟩; dsimp only at *
  have h6 := cswap2_perm u16Lt a1 e2
  generalize hp6 : cswap2 u16Lt a1 e2 = p6 at h6 ⊢; rcases p6 with ⟨a2, e3⟩; dsimp only at *
  have h7 := cswap2_perm u16Lt a2 c3
  generalize hp7 : cswap2 u16Lt a2 c3 = p7 at h7 ⊢; rcases p7 with ⟨a3, c4⟩; dsimp only at *
  have h8 := cswap2_perm u16Lt b2 e3
  generalize hp8 : cswap2 u16Lt b2 e3 = p8 at h8 ⊢; rcases p8 with ⟨b3, e4⟩; dsimp only at *
  have h9 := cswap2_perm u16Lt c4 b3
  generalize hp9 : cswap2 u16Lt c4 b3 = p9 at h9 ⊢; rcases p9 with ⟨c5, b4⟩; dsimp only at *
  rw [List.perm_iff_count] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  intro x
  have c1 := h1 x; have c2 := h2 x; have c3 := h3 x; have c4 := h4 x; have c5 := h5 x
  have c6 := h6 x; have c7 := h7 x; have c8 := h8 x; have c9 := h9 x
  simp only [List.count_cons, List.count_nil] at c1 c2 c3 c4 c5 c6 c7 c8 c9 ⊢
  omega

private theorem llvmSort5Net_u16_pairwise (a b c e f : BitVec 16) :
    (llvmSort5Net (cswap2 u16Lt) a b c e f).Pairwise (· ≤ ·) := by
  have hMap : ∀ t, (llvmSort5Net (cswap2 u16Lt) a b c e f).map (thresh t) =
      llvmSort5Net boolCswap (thresh t a) (thresh t b) (thresh t c) (thresh t e) (thresh t f) := by
    intro t
    dsimp only [llvmSort5Net]
    simp only [List.map_cons, List.map_nil, thresh_cswap2_fst, thresh_cswap2_snd]
  have hLhs : ∀ t, (llvmSort5Net (cswap2 u16Lt) a b c e f).map (thresh t) =
      llvmSort5Net boolCswap (thresh t a) (thresh t b) (thresh t c) (thresh t e) (thresh t f) := hMap
  clear hMap
  dsimp only [llvmSort5Net]
  generalize hp1 : cswap2 u16Lt a b = p1; rcases p1 with ⟨a1, b1⟩; dsimp only
  generalize hp2 : cswap2 u16Lt e f = p2; rcases p2 with ⟨e1, f1⟩; dsimp only
  generalize hp3 : cswap2 u16Lt c f1 = p3; rcases p3 with ⟨c2, f2⟩; dsimp only
  generalize hp4 : cswap2 u16Lt c2 e1 = p4; rcases p4 with ⟨c3, e2⟩; dsimp only
  generalize hp5 : cswap2 u16Lt b1 f2 = p5; rcases p5 with ⟨b2, f3⟩; dsimp only
  generalize hp6 : cswap2 u16Lt a1 e2 = p6; rcases p6 with ⟨a2, e3⟩; dsimp only
  generalize hp7 : cswap2 u16Lt a2 c3 = p7; rcases p7 with ⟨a3, c4⟩; dsimp only
  generalize hp8 : cswap2 u16Lt b2 e3 = p8; rcases p8 with ⟨b3, e4⟩; dsimp only
  generalize hp9 : cswap2 u16Lt c4 b3 = p9; rcases p9 with ⟨c5, b4⟩; dsimp only
  have hadj : a3 ≤ c5 ∧ c5 ≤ b4 ∧ b4 ≤ e4 ∧ e4 ≤ f3 := by
    have hstep : ∀ t, ((!thresh t a3 || thresh t c5) && (!thresh t c5 || thresh t b4) &&
        (!thresh t b4 || thresh t e4) && (!thresh t e4 || thresh t f3)) = true := by
      intro t
      have hm : [thresh t a3, thresh t c5, thresh t b4, thresh t e4, thresh t f3] =
          llvmSort5Net boolCswap (thresh t a) (thresh t b) (thresh t c) (thresh t e) (thresh t f) := by
        rw [← hLhs t]
        simp only [llvmSort5Net, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9,
          List.map_cons, List.map_nil]
      have hb := llvmSort5Net_bool_sorted (thresh t a) (thresh t b) (thresh t c) (thresh t e) (thresh t f)
      rw [← hm] at hb
      exact hb
    refine ⟨le_of_thresh fun t h => ?_, le_of_thresh fun t h => ?_,
            le_of_thresh fun t h => ?_, le_of_thresh fun t h => ?_⟩
    · have hs := hstep t; simp [h] at hs; exact hs.1.1.1
    · have hs := hstep t; simp [h] at hs; exact hs.1.1
    · have hs := hstep t; simp [h] at hs; exact hs.1.2
    · have hs := hstep t; simp [h] at hs; exact hs.2
  rw [← sortedBy_u16_iff_pairwise_le]
  refine sortedBy_of_adjacent strictWeakOrder_u16 fun i hi => ?_
  match i with
  | 0 => exact (u16Lt_eq_false_iff_le a3 c5).mpr hadj.1
  | 1 => exact (u16Lt_eq_false_iff_le c5 b4).mpr hadj.2.1
  | 2 => exact (u16Lt_eq_false_iff_le b4 e4).mpr hadj.2.2.1
  | 3 => exact (u16Lt_eq_false_iff_le e4 f3).mpr hadj.2.2.2
  | n + 4 => simp at hi; omega

private theorem min_peephole {x y z u : BitVec 16}
    (hu : (cswap2 u16Lt x y).1 = u) (hzy : z ≤ y) :
    (if (BitVec.setWidth 32 u).ult (BitVec.setWidth 32 z) = true then
      BitVec.setWidth 32 x
     else BitVec.setWidth 32 z) =
    BitVec.setWidth 32 (cswap2 u16Lt u z).1 := by
  subst hu
  have hlt1 : ∀ p q : BitVec 16, (BitVec.setWidth 32 p).ult (BitVec.setWidth 32 q) = u16Lt p q :=
    bv32_sw16_ult
  rw [hlt1]
  dsimp [cswap2]
  by_cases hxy : u16Lt y x = true
  · simp only [hxy, ite_true]
    have hyz : u16Lt y z = false := (u16Lt_eq_false_iff_le z y).mpr hzy
    simp only [hyz, Bool.false_eq_true, ite_false]
    have hzy' : u16Lt z y = true ∨ z = y := by
      rcases Nat.lt_or_eq_of_le (BitVec.le_def.mp hzy) with h | h
      · exact Or.inl ((u16Lt_eq_true_iff_lt z y).mpr (BitVec.lt_def.mpr h))
      · exact Or.inr (BitVec.eq_of_toNat_eq h)
    rcases hzy' with h | h
    · simp [h]
    · subst h; simp [hyz]
  · have hxy' : u16Lt y x = false := Bool.eq_false_iff.mpr hxy
    simp only [hxy', Bool.false_eq_true, ite_false]
    by_cases hxz : u16Lt x z = true
    · have hzx : u16Lt z x = false := by
        have hlt := (u16Lt_eq_true_iff_lt x z).mp hxz
        exact (u16Lt_eq_false_iff_le x z).mpr (BitVec.le_of_lt hlt)
      simp [hxz, hzx]
    · have hxz' : u16Lt x z = false := Bool.eq_false_iff.mpr hxz
      have hle := (u16Lt_eq_false_iff_le z x).mp hxz'
      rcases Nat.lt_or_eq_of_le (BitVec.le_def.mp hle) with h | h
      · have hzx : u16Lt z x = true := (u16Lt_eq_true_iff_lt z x).mpr (BitVec.lt_def.mpr h)
        simp [hxz', hzx]
      · have hzx : z = x := BitVec.eq_of_toNat_eq h
        subst hzx; simp [hxz']

private theorem cswap2_le_of_eq {x y lo hi : BitVec 16} (h : cswap2 u16Lt x y = (lo, hi)) :
    lo ≤ hi ∧ x ≤ hi ∧ y ≤ hi := by
  dsimp [cswap2] at h
  by_cases hlt : u16Lt y x = true
  · simp only [hlt, ite_true, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have h1 := BitVec.le_of_lt ((u16Lt_eq_true_iff_lt y x).mp hlt)
    exact ⟨h1, BitVec.le_refl _, h1⟩
  · have hlt' : u16Lt y x = false := Bool.eq_false_iff.mpr hlt
    simp only [hlt', Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have h1 := (u16Lt_eq_false_iff_le x y).mp hlt'
    exact ⟨h1, h1, BitVec.le_refl _⟩

private theorem cswap2_snd_le_of {x y hi z : BitVec 16}
    (h : (cswap2 u16Lt x y).2 = hi) (hx : x ≤ z) (hy : y ≤ z) : hi ≤ z := by
  dsimp [cswap2] at h
  by_cases hlt : u16Lt y x = true <;> simp [hlt] at h <;> subst h <;> assumption

/-- Block `B45` (`len = 5`): branchless 9-comparator `sort5` (`B45 → B64`). -/
theorem wpIntrosort_B45_sort5 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 16)}
    (hLen : xs.length = 5) (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hPost : ∀ sorted : List (BitVec 16), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u16ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 45 [.int .w64 first, .int .w64 last] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩ <;> simp at hLen
  subst hLast
  prog_enter
  -- Stage 1: cswap(0, 1) -> (a1, b1)
  refine wpOps_load_u16 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 16
  refine wpOps_store_u16 (i := 1) (v := (cswap2 u16Lt a b).2)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_max]) (by simp) (by simp) ?_
  refine wpOps_store_u16 (i := 0) (v := (cswap2 u16Lt a b).1)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_min]) (by simp) (by simp) ?_
  generalize hp1 : cswap2 u16Lt a b = p1; rcases p1 with ⟨a1, b1⟩
  dsimp only [List.set]
  -- Stage 2: cswap(3, 4) -> (e1, f1)
  refine wpOps_load_u16 (i := 3) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 4) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 18
  refine wpOps_store_u16 (i := 4) (v := (cswap2 u16Lt e f).2)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_max]) (by simp) (by simp) ?_
  refine wpOps_store_u16 (i := 3) (v := (cswap2 u16Lt e f).1)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_min]) (by simp) (by simp) ?_
  generalize hp2 : cswap2 u16Lt e f = p2; rcases p2 with ⟨e1, f1⟩
  dsimp only [List.set]
  -- Stage 3: cswap(2, 4) -> (c2, f2), store f2 at 4
  refine wpOps_load_u16 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 4) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 15
  refine wpOps_store_u16 (i := 4) (v := (cswap2 u16Lt c f1).2)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_max']) (by simp) (by simp) ?_
  generalize hp3 : cswap2 u16Lt c f1 = p3; rcases p3 with ⟨c2, f2⟩
  dsimp only [List.set]
  -- Stage 4: cswap(c2, 3(=e1)) -> (c3, e2), coalesced .w32 store at 2
  refine wpOps_load_u16 (i := 3) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 17
  refine wpOps_store_u32_pair (i := 2)
    (v := bvInsertBits 16 16 (BitVec.setWidth 32 (cswap2 u16Lt c2 e1).1)
      (BitVec.setWidth 32 (cswap2 u16Lt c2 e1).2))
    (by simp [envGet, Val.as64])
    (by simp [envGet, bv32_sw16_min', hp3, sort3_peephole_min hp2 hp3, bv32_sw16_max])
    (by simp) (by simp) ?_
  rw [bv32_insertBits_sw16_lo, bv32_insertBits_sw16_hi]
  generalize hp4 : cswap2 u16Lt c2 e1 = p4; rcases p4 with ⟨c3, e2⟩
  dsimp only [List.set]
  -- Stage 5: cswap(1(=b1), 4(=f2)) -> (b2, f3), store f3 at 4
  refine wpOps_load_u16 (i := 1) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 4) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 15
  refine wpOps_store_u16 (i := 4) (v := (cswap2 u16Lt b1 f2).2)
    (by simp [envGet, Val.as64]) (by simp [envGet, bv32_sw16_max]) (by simp) (by simp) ?_
  generalize hp5 : cswap2 u16Lt b1 f2 = p5; rcases p5 with ⟨b2, f3⟩
  dsimp only [List.set]
  -- Stage 6: load 3(=e2), 0(=a1), 2(=c3); 4 register cswaps abstracted one at a time
  refine wpOps_load_u16 (i := 3) (by simp [envGet, Val.as64]) (by simp) ?_
  refine wpOps_load_u16 (i := 0) (by simp [envGet, Val.as64]) (by simp) ?_
  prog_pure_n 2
  refine wpOps_load_u16 (i := 2) (by simp [envGet, Val.as64]) (by simp) ?_
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, bv32_sw16_min, hp5]
  -- Substage 6a: cswap(a1, e2) -> (a2, e3)
  prog_pure_n 10
  simp only [BitVec.zeroExtend, bv32_sw16_min', bv32_sw16_max, cswap2_comm_snd a1 e2]
  generalize hp6 : cswap2 u16Lt a1 e2 = p6; rcases p6 with ⟨a2, e3⟩
  -- Substage 6b: cswap(a2, c3) -> (a3, c4) (uses min_peephole via c3 ≤ e2)
  have hc3_le_e2 : c3 ≤ e2 := (cswap2_le_of_eq hp4).1
  have ha2_eq : (cswap2 u16Lt a1 e2).1 = a2 := by rw [hp6]
  prog_pure_n 8
  simp only [BitVec.zeroExtend, min_peephole ha2_eq hc3_le_e2, bv32_sw16_max]
  generalize hp7 : cswap2 u16Lt a2 c3 = p7; rcases p7 with ⟨a3, c4⟩
  -- Substage 6c: cswap(b2, e3) -> (b3, e4)
  prog_pure_n 4
  simp only [bv32_sw16_min', bv32_sw16_max, cswap2_comm_snd b2 e3]
  generalize hp8 : cswap2 u16Lt b2 e3 = p8; rcases p8 with ⟨b3, e4⟩
  -- Substage 6d: cswap(c4, b3) -> (c5, b4) (uses min_peephole via c4 ≤ e3) + stores
  have hc4_le_e3 : c4 ≤ e3 :=
    cswap2_snd_le_of (by rw [hp7]) (cswap2_le_of_eq hp6).1
      (BitVec.le_trans hc3_le_e2 (cswap2_le_of_eq hp6).2.2)
  have hb3_eq : (cswap2 u16Lt b2 e3).1 = b3 := by rw [hp8]
  prog_pure_n 12
  simp only [min_peephole hb3_eq hc4_le_e3, bv32_sw16_max,
    cswap2_comm_fst c4 b3, cswap2_comm_snd c4 b3]
  generalize hp9 : cswap2 u16Lt c4 b3 = p9; rcases p9 with ⟨c5, b4⟩
  refine wpOps_store_u16 (i := 0) (v := a3)
    (by simp [envGet, Val.as64]) (by simp [envGet]) (by simp) (by simp) ?_
  refine wpOps_store_u16 (i := 3) (v := e4)
    (by simp [envGet, Val.as64]) (by simp [envGet]) (by simp) (by simp) ?_
  prog_pure_n 3
  refine wpOps_store_u32_pair (i := 1)
    (v := bvInsertBits 16 16 (BitVec.setWidth 32 c5) (BitVec.setWidth 32 b4))
    (by simp [envGet, Val.as64]) (by simp [envGet, BitVec.zeroExtend, BitVec.truncate]) (by simp) (by simp) ?_
  rw [bv32_insertBits_sw16_lo, bv32_insertBits_sw16_hi]
  prog_steps_block
  dsimp only [List.set]
  have hEq : [a3, c5, b4, e4, f3] = llvmSort5Net (cswap2 u16Lt) a b c e f := by
    simp [llvmSort5Net, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9]
  rw [hEq]
  exact hPost _ (llvmSort5Net_u16_perm a b c e f) (llvmSort5Net_u16_pairwise a b c e f)

end VerifiedLibraries.Libcxx.Sort
