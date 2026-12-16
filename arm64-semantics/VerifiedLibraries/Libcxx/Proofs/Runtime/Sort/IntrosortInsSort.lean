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

set_option autoImplicit false

/-! # `std::__1::__introsort<uint16_t*>` — Guarded & Unguarded Insertion Sort (`B50`–`B60`, `B63`, `B65`–`B69`)

Proves `wpIntrosort_B50_insSort` on ProofLib V5 Tier 0 (`MidProg`) covering both paths of `B50`:
- `leftmost = true`: guarded insertion sort (`B51 → B52 → B56/B55` outer loop, `B57 → B58/B59/B53/B60/B54` inner hole-shift loop)
- `leftmost = false`: unguarded insertion sort (`B63 → B66/B65` outer loop, `B67 → B68/B69` inner sentinel-guarded hole-shift loop)
-/

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU16Decomp

private theorem bv64_and1_of_getLsbD (v : BitVec 64) :
    (v &&& 1#64) = if v.getLsbD 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  cases k with
  | zero =>
    cases h0 : v.getLsbD 0 <;>
    · simp only [h0, Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_and]
      decide
  | succ m =>
    have hm : (1#64).getLsbD (m + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    cases h0 : v.getLsbD 0 <;> simp [hm]

private theorem bv64_two_mul_eq_two_iff {j : Nat} (hj : 2 * (j + 1) < 2 ^ 64) :
    (BitVec.ofNat 64 (2 * (j + 1)) == 2#64) = decide (j = 0) := by
  by_cases h : j = 0
  · subst h; decide
  · have hne : BitVec.ofNat 64 (2 * (j + 1)) ≠ 2#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at ht
      omega
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem bv64_two_mul_add_two_eq (i : Nat) :
    BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := by
  rw [show 2 * (i + 1) = 2 * i + 2 by omega, BitVec.ofNat_add]

private theorem bv64_two_mul_succ_sub_two (j : Nat) :
    BitVec.ofNat 64 (2 * (j + 1)) - 2#64 = BitVec.ofNat 64 (2 * j) := by
  rw [← bv64_two_mul_add_two_eq j]; bv_omega

private theorem bv64_ptr_succ_sub_two (first : BitVec 64) (j : Nat) :
    first + BitVec.ofNat 64 (2 * (j + 1)) - 2#64 = first + BitVec.ofNat 64 (2 * j) := by
  rw [← bv64_two_mul_add_two_eq j]; bv_omega

private theorem bv64_ptr_succ2_add_neg4 (first : BitVec 64) (k : Nat) :
    first + BitVec.ofNat 64 (2 * (k + 2)) + 0xfffffffffffffffc#64 =
      first + BitVec.ofNat 64 (2 * k) := by
  have h4 : BitVec.ofNat 64 (2 * (k + 2)) = BitVec.ofNat 64 (2 * k) + 4#64 := by
    rw [show 2 * (k + 2) = 2 * k + 4 by omega, BitVec.ofNat_add]
  rw [h4]; bv_omega

private theorem bv64_ptr_add_two (first : BitVec 64) (i : Nat) :
    first + BitVec.ofNat 64 (2 * i) + 2#64 = first + BitVec.ofNat 64 (2 * (i + 1)) := by
  rw [← bv64_two_mul_add_two_eq i]; bv_omega

private theorem bv32_trunc_zext64_ult_zext16 (a b : BitVec 16) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 a)).ult (BitVec.zeroExtend 32 b) = u16Lt a b := by
  simp only [BitVec.truncate, BitVec.zeroExtend, bv32_sw32_sw64_16, bv32_sw16_ult]

private theorem bv16_trunc_zext64_eq (a : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 a) = a := by
  simp only [BitVec.truncate, BitVec.zeroExtend, bv16_sw16_sw64]

private theorem u16Lt_eq_false_of_uge_true {a b : BitVec 16}
    (h : (BitVec.zeroExtend 32 b).ule (BitVec.zeroExtend 32 a) = true) :
    u16Lt a b = false := by
  rw [u16Lt_eq_false_iff_le]
  simp only [BitVec.zeroExtend, BitVec.ule_eq_decide, decide_eq_true_eq] at h
  have h1 := BitVec.le_def.mp h
  have ha : (BitVec.setWidth 32 a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hb : (BitVec.setWidth 32 b).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha, hb] at h1
  exact BitVec.le_def.mpr h1

private theorem u16Lt_eq_true_of_uge_false {a b : BitVec 16}
    (h : (BitVec.zeroExtend 32 b).ule (BitVec.zeroExtend 32 a) = false) :
    u16Lt a b = true := by
  rw [u16Lt_eq_true_iff_lt]
  simp only [BitVec.zeroExtend, BitVec.ule_eq_decide, decide_eq_false_iff_not] at h
  have ha : (BitVec.setWidth 32 a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hb : (BitVec.setWidth 32 b).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : ¬ b.toNat ≤ a.toNat := fun hle => h (BitVec.le_def.mpr (by omega))
  exact BitVec.lt_def.mpr (by omega)

/-! ## 1. Guarded Insertion Sort (`B51`–`B60`) -/

/-- Inner hole-shifting loop `B58` (guarded, `leftmost = true`), terminating at `B55`. -/
private theorem wpIntrosort_B58_guarded_inner
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 16)} {i : Nat} {v : BitVec 16}
    (j : Nat) (ys : List (BitVec 16))
    (hVa : first.toNat + 2 * ys.length ≤ 2 ^ 48)
    (hInv : InsHoleInv u16Lt xs ys i (j + 1) v)
    (hLt : u16Lt v (ys[j]'(by have := hInv.2.1; have := hInv.2.2.1; omega)) = true)
    (hCont : ∀ ys' : List (BitVec 16),
      ys'.Perm xs → PrefixSorted u16Lt ys' (i + 1) →
      (ptsTo first .full (u16ListBytes ys') ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 55
          [.int .w64 first, .int .w64 last,
           .int .w64 (BitVec.ofNat 64 (2 * i)),
           .int .w64 (first + BitVec.ofNat 64 (2 * i))]) :
    (ptsTo first .full (u16ListBytes ys) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 58
        [.int .w64 first, .int .w64 last,
         .int .w64 (BitVec.ofNat 64 (2 * i)),
         .int .w64 (first + BitVec.ofNat 64 (2 * i)),
         .int .w64 (BitVec.zeroExtend 64 v),
         .int .w64 (BitVec.zeroExtend 64 (ys[j]'(by have := hInv.2.1; have := hInv.2.2.1; omega))),
         .int .w64 (BitVec.ofNat 64 (2 * (j + 1)))] := by
  induction j generalizing ys with
  | zero =>
    have hi : i < ys.length := hInv.2.2.1
    have h1 : 1 < ys.length := by have := hInv.2.1; omega
    have h0 : 0 < ys.length := by omega
    prog_enter
    prog_pure_n 5
    refine wpOps_store_u16 (i := 1) (v := ys[0]'h0)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      h1 (by omega) ?_
    have hInv' := insHoleInv_step_shift hInv hLt
    have hLen1 : (ys.set 1 (ys[0]'h0)).length = ys.length := List.length_set
    -- condBr 2: (2#64 == 2#64) = true -> B53 -> B54 -> B55
    prog_term; prog_term
    prog_enter; prog_pure_n 2; prog_term; prog_term
    prog_enter; prog_pure_n 1
    refine wpOps_store_u16 (i := 0) (v := v)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      (by rw [hLen1]; omega) (by rw [hLen1]; omega) ?_
    prog_term; prog_term
    have hFin := insHoleInv_finish_zero strictWeakOrder_u16 hInv'
    exact hCont _ hFin.1 hFin.2
  | succ k ih =>
    have hi : i < ys.length := hInv.2.2.1
    have hk2 : k + 2 < ys.length := by have := hInv.2.1; omega
    have hk1 : k + 1 < ys.length := by omega
    have hk : k < ys.length := by omega
    prog_enter
    prog_pure_n 5
    refine wpOps_store_u16 (i := k + 2) (v := ys[k + 1]'hk1)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      hk2 (by omega) ?_
    have hInv' := insHoleInv_step_shift hInv hLt
    have hLen1 : (ys.set (k + 2) (ys[k + 1]'hk1)).length = ys.length := List.length_set
    generalize hys1 : ys.set (k + 2) (ys[k + 1]'hk1) = ys1 at hInv' hLen1 ⊢
    have hVa1 : first.toNat + 2 * ys1.length ≤ 2 ^ 48 := by rw [hLen1]; exact hVa
    have hNotEq : (BitVec.ofNat 64 (2 * (k + 2)) == 2#64) = false := by
      have h2 := bv64_two_mul_eq_two_iff (j := k + 1) (by omega)
      simpa using h2
    -- condBr 2: false -> B59
    prog_term; prog_term
    rw [ite_false_branch hNotEq]
    -- B59: load ys1[k] at (first + 2*(k+2)) + (-4) = first + 2*k
    prog_enter
    prog_pure_n 5
    refine wpOps_load_u16 (i := k)
      (by simp [envGet, Val.as64, bv64_ptr_succ2_add_neg4])
      (by rw [hLen1]; exact hk) ?_
    prog_pure_n 4
    prog_term; prog_term
    cases hCmp : u16Lt v (ys1[k]'(by rw [hLen1]; exact hk)) with
    | true =>
      rw [ite_true_branch (by rw [bv32_trunc_zext64_ult_zext16, hCmp])]
      have hSub : BitVec.ofNat 64 (2 * (k + 2)) - 2#64 = BitVec.ofNat 64 (2 * (k + 1)) :=
        bv64_two_mul_succ_sub_two (k + 1)
      simpa only [hSub] using ih ys1 hVa1 hInv' hCmp
    | false =>
      rw [ite_false_branch (by rw [bv32_trunc_zext64_ult_zext16, hCmp])]
      -- B60 -> B54 -> store v at k + 1 -> B55
      prog_enter; prog_pure_n 1; prog_term; prog_term
      prog_enter; prog_pure_n 1
      have hSub : BitVec.ofNat 64 (2 * (k + 2)) - 2#64 = BitVec.ofNat 64 (2 * (k + 1)) :=
        bv64_two_mul_succ_sub_two (k + 1)
      refine wpOps_store_u16 (i := k + 1) (v := v)
        (by simp [envGet, Val.as64, hSub])
        (by simp [envGet])
        (by rw [hLen1]; exact hk1) (by rw [hLen1]; omega) ?_
      prog_term; prog_term
      have hFin := insHoleInv_finish_ge strictWeakOrder_u16 hInv' hCmp
      exact hCont _ hFin.1 hFin.2

/-- Outer loop `B56` (guarded, `leftmost = true`), terminating at `B64`. -/
private theorem wpIntrosort_B56_guarded_outer
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 16)}
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hVa : first.toNat + 2 * xs.length ≤ 2 ^ 48)
    (hPost : ∀ sorted : List (BitVec 16), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u16ListBytes sorted) ∗ F) ⊢ post [])
    (rem : Nat) :
    ∀ (i : Nat) (ys : List (BitVec 16)),
      ys.length - i = rem → 1 ≤ i → i < ys.length →
      ys.Perm xs → PrefixSorted u16Lt ys i →
      (ptsTo first .full (u16ListBytes ys) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 56
          [.int .w64 first, .int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (2 * i)),
           .int .w64 (BitVec.ofNat 64 (2 * i)),
           .int .w64 (first + BitVec.ofNat 64 (2 * (i - 1)))] := by
  induction rem with
  | zero => intro i ys hrem _ hi; omega
  | succ rem' ih =>
    intro i ys hrem hi1 hi hPerm hPref
    have hLen : ys.length = xs.length := hPerm.length_eq
    have hVaY : first.toNat + 2 * ys.length ≤ 2 ^ 48 := by rw [hLen]; exact hVa
    have hContB55 : ∀ ys' : List (BitVec 16),
        ys'.Perm xs → PrefixSorted u16Lt ys' (i + 1) →
        (ptsTo first .full (u16ListBytes ys') ∗ F) ⊢
          wpIntrosortBlk ext onExit d ab post 55
            [.int .w64 first, .int .w64 last,
             .int .w64 (BitVec.ofNat 64 (2 * i)),
             .int .w64 (first + BitVec.ofNat 64 (2 * i))] := by
      intro ys' hPerm' hPref'
      have hLen' : ys'.length = xs.length := hPerm'.length_eq
      prog_enter
      prog_pure_n 5
      prog_term; prog_term
      by_cases hDone : i + 1 = xs.length
      · have hEq : (first + BitVec.ofNat 64 (2 * i) + 2#64 == last) = true := by
          rw [hLast, bv64_ptr_add_two, hDone]; simp
        rw [ite_true_branch hEq]
        prog_enter; prog_term; prog_term
        have hSorted : SortedBy u16Lt ys' :=
          sortedBy_of_prefixSorted_ge (by omega) hPref'
        exact hPost ys' hPerm' ((sortedBy_u16_iff_pairwise_le ys').mp hSorted)
      · have hNe : (first + BitVec.ofNat 64 (2 * i) + 2#64 == last) = false := by
          rw [hLast, bv64_ptr_add_two, bv64_ptr_eq_iff hVa (by omega) (Nat.le_refl _)]
          simp [show i + 1 ≠ xs.length from hDone]
        rw [ite_false_branch hNe]
        rw [bv64_ptr_add_two, bv64_two_mul_add_two_eq]
        have hSub : i + 1 - 1 = i := by omega
        simpa only [hSub] using ih (i + 1) ys' (by omega) (by omega) (by omega) hPerm' hPref'
    have hPrevPtr : first + BitVec.ofNat 64 (2 * (i - 1)) + 2#64 =
        first + BitVec.ofNat 64 (2 * i) := by
      have : i - 1 + 1 = i := by omega
      rw [bv64_ptr_add_two, this]
    prog_enter
    prog_pure_n 2
    refine wpOps_load_u16 (i := i)
      (by simp [envGet, Val.as64, hPrevPtr]) hi ?_
    prog_pure_n 1
    refine wpOps_load_u16 (i := i - 1)
      (by simp [envGet, Val.as64]) (by omega) ?_
    prog_pure_n 6
    prog_term; prog_term
    cases hCmp : (BitVec.zeroExtend 32 (ys[i - 1]'(by omega))).ule
        (BitVec.zeroExtend 32 (ys[i]'hi)) with
    | true =>
      rw [ite_true_branch rfl]
      have hGe : u16Lt (ys[i]'hi) (ys[i - 1]'(by omega)) = false :=
        u16Lt_eq_false_of_uge_true hCmp
      exact hContB55 ys hPerm (prefixSorted_step_no_shift strictWeakOrder_u16 hi (by omega) hPref hGe)
    | false =>
      rw [ite_false_branch rfl]
      -- B57 -> B58 with j = i - 1
      prog_enter; prog_pure_n 2; prog_term; prog_term
      have hLt : u16Lt (ys[i]'hi) (ys[i - 1]'(by omega)) = true :=
        u16Lt_eq_true_of_uge_false hCmp
      have hInv0 : InsHoleInv u16Lt xs ys i (i - 1 + 1) (ys[i]'hi) := by
        have hEq : i - 1 + 1 = i := by omega
        simpa only [hEq] using insHoleInv_init hPerm hi hPref
      have hEqI : i - 1 + 1 = i := by omega
      have hCall := wpIntrosort_B58_guarded_inner (ext := ext) (onExit := onExit) (d := d)
        (ab := ab) (post := post) (F := F) (first := first) (last := last)
        (i := i) (v := ys[i]'hi) (i - 1) ys hVaY hInv0 hLt hContB55
      simpa only [hEqI] using hCall

/-! ## 2. Unguarded Insertion Sort (`B63`, `B65`–`B69`) -/

/-- Inner hole-shifting loop `B68` (unguarded, `leftmost = false`), guarded by sentinel at
`first - 2#64`, terminating at `B65`. -/
private theorem wpIntrosort_B68_unguarded_inner
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 16)} {i : Nat}
    {dqSent : Dfrac} {sentVal v : BitVec 16}
    (hSentStop : u16Lt v sentVal = false)
    (j : Nat) (ys : List (BitVec 16))
    (hVa : first.toNat + 2 * ys.length ≤ 2 ^ 48)
    (hInv : InsHoleInv u16Lt xs ys i (j + 1) v)
    (hLt : u16Lt v (ys[j]'(by have := hInv.2.1; have := hInv.2.2.1; omega)) = true)
    (hCont : ∀ ys' : List (BitVec 16),
      ys'.Perm xs → PrefixSorted u16Lt ys' (i + 1) →
      (ptsTo first .full (u16ListBytes ys') ∗
        ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 65
          [.int .w64 (first + BitVec.ofNat 64 (2 * i)), .int .w64 last]) :
    (ptsTo first .full (u16ListBytes ys) ∗
      ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 68
        [.int .w64 (first + BitVec.ofNat 64 (2 * i)), .int .w64 last,
         .int .w64 (first + BitVec.ofNat 64 (2 * (j + 1))),
         .int .w64 (BitVec.zeroExtend 64 v),
         .int .w64 (BitVec.zeroExtend 64 (ys[j]'(by have := hInv.2.1; have := hInv.2.2.1; omega)))] := by
  induction j generalizing ys with
  | zero =>
    have h1 : 1 < ys.length := by have := hInv.2.1; have := hInv.2.2.1; omega
    have h0 : 0 < ys.length := by omega
    prog_enter
    prog_pure_n 1
    refine wpOps_store_u16 (i := 1) (v := ys[0]'h0)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      h1 (by omega) ?_
    have hInv' := insHoleInv_step_shift hInv hLt
    have hLen1 : (ys.set 1 (ys[0]'h0)).length = ys.length := List.length_set
    generalize hys1 : ys.set 1 (ys[0]'h0) = ys1 at hInv' hLen1 ⊢
    prog_pure_n 2
    -- Load sentinel at first + 2 - 4 = first - 2
    refine Entails.trans
      (Q := ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗
        (ptsTo first .full (u16ListBytes ys1) ∗ F)) (by sep_perm) ?_
    refine wpOps_load_u16_elem (v := sentVal)
      (by simp [envGet, Val.as64]; bv_omega) ?_
    refine Entails.trans
      (Q := ptsTo first .full (u16ListBytes ys1) ∗
        ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) (by sep_perm) ?_
    prog_pure_n 6
    -- Comparison `u16Lt v sentVal = false` stops the loop at B69!
    prog_term; prog_term
    rw [ite_false_branch (by rw [bv32_trunc_zext64_ult_zext16, hSentStop])]
    -- B69: store v at first + 2 - 2 = first (index 0) -> B65
    prog_enter
    prog_pure_n 1
    refine wpOps_store_u16 (i := 0) (v := v)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      (by rw [hLen1]; omega) (by rw [hLen1]; omega) ?_
    prog_term; prog_term
    have hFin := insHoleInv_finish_zero strictWeakOrder_u16 hInv'
    exact hCont _ hFin.1 hFin.2
  | succ k ih =>
    have hk2 : k + 2 < ys.length := by have := hInv.2.1; have := hInv.2.2.1; omega
    have hk1 : k + 1 < ys.length := by omega
    have hk : k < ys.length := by omega
    prog_enter
    prog_pure_n 1
    refine wpOps_store_u16 (i := k + 2) (v := ys[k + 1]'hk1)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      hk2 (by omega) ?_
    have hInv' := insHoleInv_step_shift hInv hLt
    have hLen1 : (ys.set (k + 2) (ys[k + 1]'hk1)).length = ys.length := List.length_set
    generalize hys1 : ys.set (k + 2) (ys[k + 1]'hk1) = ys1 at hInv' hLen1 ⊢
    have hVa1 : first.toNat + 2 * ys1.length ≤ 2 ^ 48 := by rw [hLen1]; exact hVa
    prog_pure_n 2
    refine wpOps_load_u16 (i := k)
      (by simp [envGet, Val.as64, bv64_ptr_succ2_add_neg4])
      (by rw [hLen1]; exact hk) ?_
    prog_pure_n 6
    prog_term; prog_term
    cases hCmp : u16Lt v (ys1[k]'(by rw [hLen1]; exact hk)) with
    | true =>
      rw [ite_true_branch (by rw [bv32_trunc_zext64_ult_zext16, hCmp])]
      rw [bv64_ptr_succ_sub_two]
      exact ih ys1 hVa1 hInv' hCmp
    | false =>
      rw [ite_false_branch (by rw [bv32_trunc_zext64_ult_zext16, hCmp])]
      -- B69: store v at first + 2*(k+1) -> B65
      prog_enter
      prog_pure_n 1
      refine wpOps_store_u16 (i := k + 1) (v := v)
        (by simp [envGet, Val.as64, bv64_ptr_succ_sub_two])
        (by simp [envGet])
        (by rw [hLen1]; exact hk1) (by rw [hLen1]; omega) ?_
      prog_term; prog_term
      have hFin := insHoleInv_finish_ge strictWeakOrder_u16 hInv' hCmp
      exact hCont _ hFin.1 hFin.2

/-- Outer loop `B66` (unguarded, `leftmost = false`), terminating at `B64`. -/
private theorem wpIntrosort_B66_unguarded_outer
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 16)}
    {dqSent : Dfrac} {sentVal : BitVec 16}
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hVa : first.toNat + 2 * xs.length ≤ 2 ^ 48)
    (hSentLe : ∀ x ∈ xs, sentVal ≤ x)
    (hPost : ∀ sorted : List (BitVec 16), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u16ListBytes sorted) ∗
        ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢ post [])
    (rem : Nat) :
    ∀ (i : Nat) (ys : List (BitVec 16)),
      ys.length - i = rem → 1 ≤ i → i < ys.length →
      ys.Perm xs → PrefixSorted u16Lt ys i →
      (ptsTo first .full (u16ListBytes ys) ∗
        ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 66
          [.int .w64 (first + BitVec.ofNat 64 (2 * (i - 1))),
           .int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (2 * i))] := by
  induction rem with
  | zero => intro i ys hrem _ hi; omega
  | succ rem' ih =>
    intro i ys hrem hi1 hi hPerm hPref
    have hLen : ys.length = xs.length := hPerm.length_eq
    have hVaY : first.toNat + 2 * ys.length ≤ 2 ^ 48 := by rw [hLen]; exact hVa
    have hContB65 : ∀ ys' : List (BitVec 16),
        ys'.Perm xs → PrefixSorted u16Lt ys' (i + 1) →
        (ptsTo first .full (u16ListBytes ys') ∗
          ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
          wpIntrosortBlk ext onExit d ab post 65
            [.int .w64 (first + BitVec.ofNat 64 (2 * i)), .int .w64 last] := by
      intro ys' hPerm' hPref'
      have hLen' : ys'.length = xs.length := hPerm'.length_eq
      prog_enter
      prog_pure_n 3
      prog_term; prog_term
      by_cases hDone : i + 1 = xs.length
      · have hEq : (first + BitVec.ofNat 64 (2 * i) + 2#64 == last) = true := by
          rw [hLast, bv64_ptr_add_two, hDone]; simp
        rw [ite_true_branch hEq]
        prog_enter; prog_term; prog_term
        have hSorted : SortedBy u16Lt ys' :=
          sortedBy_of_prefixSorted_ge (by omega) hPref'
        exact hPost ys' hPerm' ((sortedBy_u16_iff_pairwise_le ys').mp hSorted)
      · have hNe : (first + BitVec.ofNat 64 (2 * i) + 2#64 == last) = false := by
          rw [hLast, bv64_ptr_add_two, bv64_ptr_eq_iff hVa (by omega) (Nat.le_refl _)]
          simp [show i + 1 ≠ xs.length from hDone]
        rw [ite_false_branch hNe]
        rw [bv64_ptr_add_two]
        have hSub : i + 1 - 1 = i := by omega
        simpa only [hSub] using ih (i + 1) ys' (by omega) (by omega) (by omega) hPerm' hPref'
    have hPrevPtr : first + BitVec.ofNat 64 (2 * (i - 1)) + 2#64 =
        first + BitVec.ofNat 64 (2 * i) := by
      have : i - 1 + 1 = i := by omega
      rw [bv64_ptr_add_two, this]
    prog_enter
    prog_pure_n 2
    refine wpOps_load_u16 (i := i)
      (by simp [envGet, Val.as64, hPrevPtr]) hi ?_
    prog_pure_n 1
    refine wpOps_load_u16 (i := i - 1)
      (by simp [envGet, Val.as64]) (by omega) ?_
    prog_pure_n 6
    prog_term; prog_term
    cases hCmp : (BitVec.zeroExtend 32 (ys[i - 1]'(by omega))).ule
        (BitVec.zeroExtend 32 (ys[i]'hi)) with
    | true =>
      rw [ite_true_branch rfl]
      have hGe : u16Lt (ys[i]'hi) (ys[i - 1]'(by omega)) = false :=
        u16Lt_eq_false_of_uge_true hCmp
      exact hContB65 ys hPerm (prefixSorted_step_no_shift strictWeakOrder_u16 hi (by omega) hPref hGe)
    | false =>
      rw [ite_false_branch rfl]
      prog_enter; prog_pure_n 2; prog_term; prog_term
      have hLt : u16Lt (ys[i]'hi) (ys[i - 1]'(by omega)) = true :=
        u16Lt_eq_true_of_uge_false hCmp
      have hSentStop : u16Lt (ys[i]'hi) sentVal = false := by
        have hMem : ys[i]'hi ∈ xs := hPerm.subset (List.getElem_mem hi)
        exact (u16Lt_eq_false_iff_le sentVal (ys[i]'hi)).mpr (hSentLe _ hMem)
      have hInv0 : InsHoleInv u16Lt xs ys i (i - 1 + 1) (ys[i]'hi) := by
        have hEq : i - 1 + 1 = i := by omega
        simpa only [hEq] using insHoleInv_init hPerm hi hPref
      have hEqI : i - 1 + 1 = i := by omega
      have hCall := wpIntrosort_B68_unguarded_inner (ext := ext) (onExit := onExit) (d := d)
        (ab := ab) (post := post) (F := F) (first := first) (last := last)
        (i := i) (dqSent := dqSent) (sentVal := sentVal) (v := ys[i]'hi)
        hSentStop (i - 1) ys hVaY hInv0 hLt hContB65
      simpa only [hEqI] using hCall

/-! ## 3. Dispatch Entry `B50` -/

/-- Block `B50`: dispatches on `leftmost` to guarded (`B51`–`B60`) or unguarded (`B63`, `B65`–`B69`)
insertion sort, terminating at `B64` with `sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)`. -/
theorem wpIntrosort_B50_insSort
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last lmVal : BitVec 64} {xs : List (BitVec 16)}
    {leftmost : Bool} {dqSent : Dfrac} {sentVal : BitVec 16}
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hSentLe : leftmost = false → ∀ x ∈ xs, sentVal ≤ x)
    (hPost : ∀ sorted : List (BitVec 16), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u16ListBytes sorted) ∗
        (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) ⊢
        post []) :
    (ptsTo first .full (u16ListBytes xs) ∗
      (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 50
        [.int .w64 first, .int .w64 last, .int .w64 lmVal] := by
  have hAnd : lmVal &&& 1#64 = if leftmost then 1#64 else 0#64 := by
    rw [bv64_and1_of_getLsbD, hLm]
  have hPref1 : PrefixSorted u16Lt xs 1 := by
    intro p q _ _ hpq hq1; omega
  by_cases hLen2 : 2 ≤ xs.length
  · have hNeNil : xs ≠ [] := by intro h; simp [h] at hLen2
    refine Entails.trans
      (sepConj_mono_left _ (ptsTo_u16List_va_bound_full first .full xs hNeNil)) ?_
    refine Entails.trans
      (Q := ⌜first.toNat + 2 * xs.length ≤ 2 ^ 48⌝ ∗
        (ptsTo first .full (u16ListBytes xs) ∗
          (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F))
      (by sep_perm) (pure_sepConj_elim_left fun hVa => ?_)
    have hNe0 : (first != last) = true := by
      rw [hLast]
      have hne := bv64_ptr_eq_iff hVa (Nat.zero_le _) (Nat.le_refl xs.length)
      simp only [Nat.mul_zero, BitVec.add_zero] at hne
      simp [bne, hne, show 0 ≠ xs.length by omega]
    have hNe1 : (first + 2#64 == last) = false := by
      rw [hLast]
      have hne := bv64_ptr_eq_iff hVa (show 1 ≤ xs.length by omega) (Nat.le_refl _)
      simpa [show 1 ≠ xs.length by omega] using hne
    prog_enter
    prog_pure_n 15
    prog_term; prog_term
    cases leftmost with
    | true =>
      simp only [ite_true] at hAnd hPost ⊢
      rw [ite_false_branch (by simp [hAnd])]
      prog_enter; prog_pure_n 4; prog_term; prog_term
      rw [ite_false_branch (by simp [hNe0, hNe1])]
      prog_enter; prog_pure_n 3; prog_term; prog_term
      have hCall := wpIntrosort_B56_guarded_outer (ext := ext) (onExit := onExit) (d := d)
        (ab := ab) (post := post) (F := emp ∗ F) (first := first) (last := last)
        (xs := xs) hLast hVa hPost (xs.length - 1) 1 xs rfl (Nat.le_refl 1) (by omega)
        (List.Perm.refl xs) hPref1
      simpa only [Nat.sub_self, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
        Nat.mul_one] using hCall
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hAnd hPost ⊢
      rw [ite_true_branch (by simp [hAnd])]
      prog_enter; prog_pure_n 4; prog_term; prog_term
      rw [ite_true_branch (by simp [hNe0, hNe1])]
      have hCall := wpIntrosort_B66_unguarded_outer (ext := ext) (onExit := onExit) (d := d)
        (ab := ab) (post := post) (F := F) (first := first) (last := last)
        (xs := xs) (dqSent := dqSent) (sentVal := sentVal)
        hLast hVa (hSentLe rfl) hPost (xs.length - 1) 1 xs rfl (Nat.le_refl 1) (by omega)
        (List.Perm.refl xs) hPref1
      simpa only [Nat.sub_self, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
        Nat.mul_one] using hCall
  · have hSmall : xs.length ≤ 1 := by omega
    have hDone : (if (first != last) = true then first + 2#64 == last else true) = true := by
      rcases xs with _ | ⟨a, _ | _⟩
      · simp [hLast]
      · simp [hLast]
      · simp at hSmall
    have hPW : xs.Pairwise (· ≤ ·) := by
      rcases xs with _ | ⟨a, _ | _⟩ <;> simp at hSmall ⊢
    prog_enter
    prog_pure_n 15
    prog_term; prog_term
    cases leftmost with
    | true =>
      simp only [ite_true] at hAnd hPost ⊢
      rw [ite_false_branch (by simp [hAnd])]
      prog_enter; prog_pure_n 4; prog_term; prog_term
      rw [ite_true_branch (by rw [hDone]; decide)]
      prog_enter; prog_term; prog_term
      exact hPost xs (List.Perm.refl xs) hPW
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hAnd hPost ⊢
      rw [ite_true_branch (by simp [hAnd])]
      prog_enter; prog_pure_n 4; prog_term; prog_term
      rw [ite_false_branch (by rw [hDone]; decide)]
      prog_enter; prog_term; prog_term
      exact hPost xs (List.Perm.refl xs) hPW

end VerifiedLibraries.Libcxx.Sort
