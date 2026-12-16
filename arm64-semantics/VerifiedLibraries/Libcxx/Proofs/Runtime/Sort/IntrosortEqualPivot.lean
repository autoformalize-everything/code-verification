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

/-! # `std::__1::__introsort<uint16_t*>` — Equal-Pivot Partition (`B17`, `B22`–`B40`)

Proves `wpIntrosort_B17_equalPivot` on ProofLib V5 Tier 0 (`MidProg`):
- `B17`: compares sentinel `*(first - 1)` against pivot `*first`.
  - If `sentVal < xs[0]`, dispatches to `B18` (`__bitset_partition`).
  - If `xs[0] ≤ sentVal` (so `xs[0] = sentVal` when `∀ x ∈ xs, sentVal ≤ x`), runs
    `__partition_with_equals_on_left` (`B22`–`B40`) and jumps to `B41` with `ys.Perm xs`
    and `1 ≤ k ≤ ys.length` such that `∀ i < k, ys[i] ≤ pivot` and `∀ j ≥ k, pivot < ys[j]`.
-/

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU16Decomp

/-! ## 1. Pure Comparison & Pointer Helpers -/

private theorem bv64_ptr_add_two_ep (first : BitVec 64) (i : Nat) :
    first + BitVec.ofNat 64 (2 * i) + 2#64 = first + BitVec.ofNat 64 (2 * (i + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]

private theorem bv64_ptr_sub_two_ep (first : BitVec 64) {i : Nat} (hi : 0 < i) :
    first + BitVec.ofNat 64 (2 * i) - 2#64 = first + BitVec.ofNat 64 (2 * (i - 1)) := by
  have h : BitVec.ofNat 64 (2 * i) = BitVec.ofNat 64 (2 * (i - 1)) + 2#64 := by
    rw [← BitVec.ofNat_add, show 2 * (i - 1) + 2 = 2 * i by omega]
  rw [h]; bv_omega

private theorem bv64_ptr_ule_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 2 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (2 * i)).ule (base + BitVec.ofNat 64 (2 * j)) = decide (i ≤ j) := by
  rw [BitVec.ule, bv64_ptr_toNat hva hi, bv64_ptr_toNat hva hj]
  by_cases h : i ≤ j
  · have h' : base.toNat + 2 * i ≤ base.toNat + 2 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 2 * i ≤ base.toNat + 2 * j) := by omega
    simp [h, h']

private theorem bv32_zext16_ule_trunc_zext64 (x p : BitVec 16) :
    (BitVec.zeroExtend 32 x).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 p)) = decide (x ≤ p) := by
  simp only [BitVec.zeroExtend, BitVec.truncate, bv32_sw32_sw64_16, BitVec.ule_eq_decide]
  have hx : (BitVec.setWidth 32 x).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hp : (BitVec.setWidth 32 p).toNat = p.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.le_def, hx, hp]

private theorem bv32_trunc_zext64_ult_zext16_ep (p x : BitVec 16) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 p)).ult (BitVec.zeroExtend 32 x) = decide (p < x) := by
  simp only [BitVec.zeroExtend, BitVec.truncate, bv32_sw32_sw64_16, BitVec.ult]
  have hx : (BitVec.setWidth 32 x).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hp : (BitVec.setWidth 32 p).toNat = p.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.lt_def, hx, hp]

private theorem bv32_zext16_ule_zext16 (x y : BitVec 16) :
    (BitVec.zeroExtend 32 x).ule (BitVec.zeroExtend 32 y) = decide (x ≤ y) := by
  simp only [BitVec.zeroExtend, BitVec.ule_eq_decide]
  have hx : (BitVec.setWidth 32 x).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hy : (BitVec.setWidth 32 y).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.le_def, hx, hy]

/-! ## 2. Epilogue `B38`–`B40` → `B41` -/

/-- Blocks `B38`–`B40`: swaps pivot `ys[0]` into `ys[i - 1]` (if `i ≥ 2`) and branches to `B41`. -/
private theorem wpIntrosort_B38_finish
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last one ab0 depthState : BitVec 64} {xs ys : List (BitVec 16)}
    {pivot : BitVec 16} {i : Nat}
    (hVa : first.toNat + 2 * ys.length ≤ 2 ^ 48)
    (hPerm : ys.Perm xs)
    (hi1 : 1 ≤ i) (hiN : i ≤ ys.length)
    (hPiv0 : ys[0]'(by omega) = pivot)
    (hLeft : ∀ t (ht : t < ys.length), t < i → ys[t]'ht ≤ pivot)
    (hRight : ∀ t (ht : t < ys.length), i ≤ t → pivot < ys[t]'ht)
    (hB41 : ∀ zs : List (BitVec 16), ∀ k : Nat,
      zs.Perm xs → 1 ≤ k → k ≤ zs.length →
      (∀ t (ht : t < zs.length), t < k → zs[t]'ht ≤ pivot) →
      (∀ t (ht : t < zs.length), k ≤ t → pivot < zs[t]'ht) →
      (ptsTo first .full (u16ListBytes zs) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 41
          [.int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * k)), .int .w64 depthState]) :
    (ptsTo first .full (u16ListBytes ys) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 38
        [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
         .int .w64 (first + BitVec.ofNat 64 (2 * i)),
         .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState] := by
  have hSub : first + BitVec.ofNat 64 (2 * i) - 2#64 = first + BitVec.ofNat 64 (2 * (i - 1)) :=
    bv64_ptr_sub_two_ep first (by omega)
  prog_enter
  prog_pure_n 3
  prog_term; prog_term
  by_cases hiEq1 : i = 1
  · subst hiEq1
    have hEq : (first == first + BitVec.ofNat 64 (2 * 1) - 2#64) = true := by
      rw [hSub]; simp
    rw [ite_true_branch hEq]
    -- B40: store pivot at index 0 (no-op since ys[0] = pivot) -> B41
    prog_enter
    prog_pure_n 1
    refine wpOps_store_u16 (i := 0) (v := pivot)
      (by simp [envGet, Val.as64, hSub])
      (by simp [envGet])
      (by omega) (by omega) ?_
    prog_term; prog_term
    have hSame : ys.set 0 pivot = ys := by
      rw [← hPiv0, List.set_getElem_self]
    rw [hSame]
    exact hB41 ys 1 hPerm (Nat.le_refl 1) hiN hLeft hRight
  · have hi2 : 2 ≤ i := by omega
    have hNe : (first == first + BitVec.ofNat 64 (2 * i) - 2#64) = false := by
      rw [hSub]
      have h0 := bv64_ptr_eq_iff hVa (Nat.zero_le _) (show i - 1 ≤ ys.length by omega)
      simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [h0]; simp [show 0 ≠ i - 1 by omega]
    rw [ite_false_branch hNe]
    -- B39: load ys[i - 1], store at 0 -> B40: store pivot at i - 1 -> B41
    prog_enter
    refine wpOps_load_u16 (i := i - 1)
      (by simp [envGet, Val.as64, hSub]) (by omega) ?_
    refine wpOps_store_u16 (i := 0) (v := ys[i - 1]'(by omega))
      (by simp [envGet, Val.as64]) (by simp [envGet])
      (by omega) (by omega) ?_
    prog_term; prog_term
    prog_enter
    prog_pure_n 1
    refine wpOps_store_u16 (i := i - 1) (v := pivot)
      (by simp [envGet, Val.as64, hSub]) (by simp [envGet])
      (by simp; omega) (by simp; omega) ?_
    prog_term; prog_term
    have hSwapEq : (ys.set 0 (ys[i - 1]'(by omega))).set (i - 1) pivot =
        listSwap ys 0 (i - 1) := by
      rw [listSwap_eq_set_set ys (by omega) (by omega), hPiv0]
    rw [hSwapEq]
    have hSwapPerm : (listSwap ys 0 (i - 1)).Perm xs := (listSwap_perm ys 0 (i - 1)).trans hPerm
    have hSwapLen : (listSwap ys 0 (i - 1)).length = ys.length := listSwap_length ys 0 (i - 1)
    have hSwapLeft : ∀ t (ht : t < (listSwap ys 0 (i - 1)).length), t < i →
        (listSwap ys 0 (i - 1))[t]'ht ≤ pivot := by
      intro t ht hti
      by_cases ht0 : t = 0
      · subst ht0; rw [listSwap_getElem_left ys (by omega) (by omega)]
        exact hLeft (i - 1) (by omega) (by omega)
      · by_cases htm : t = i - 1
        · subst htm; rw [listSwap_getElem_right ys (by omega) (by omega), hPiv0]
          exact BitVec.le_refl _
        · rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) ht0 htm]
          exact hLeft t (by omega) hti
    have hSwapRight : ∀ t (ht : t < (listSwap ys 0 (i - 1)).length), i ≤ t →
        pivot < (listSwap ys 0 (i - 1))[t]'ht := by
      intro t ht hti
      rw [listSwap_getElem_other ys (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hRight t (by omega) hti
    exact hB41 (listSwap ys 0 (i - 1)) i hSwapPerm hi1 (by rw [hSwapLen]; exact hiN)
      hSwapLeft hSwapRight

/-! ## 3. Main Hoare Swap Loop `B34`–`B37` -/

/-- Inner left scan `B35`: increments `i` from `i0` until `pivot < ys[i']` (guaranteed by
`ys[j] > pivot` for `i0 < j`). -/
private theorem wpIntrosort_B35_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last one ab0 depthState : BitVec 64} {ys : List (BitVec 16)}
    {pivot : BitVec 16} {j : Nat}
    (hjN : j < ys.length) (hGtJ : pivot < ys[j]'hjN)
    (rem : Nat) :
    ∀ (i : Nat),
      j - i = rem → i < j →
      (∀ t (ht : t < ys.length), t ≤ i → ys[t]'ht ≤ pivot) →
      (∀ i' : Nat, ∀ hi' : i' < ys.length,
        i < i' → i' ≤ j →
        (∀ t (ht : t < ys.length), t < i' → ys[t]'ht ≤ pivot) →
        pivot < ys[i']'hi' →
        (ptsTo first .full (u16ListBytes ys) ∗ F) ⊢
          wpIntrosortBlk ext onExit d ab post 36
            [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
             .int .w64 (first + BitVec.ofNat 64 (2 * i')),
             .int .w64 (first + BitVec.ofNat 64 (2 * j)),
             .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState,
             .int .w64 (BitVec.zeroExtend 64 (ys[i']'hi'))]) →
      (ptsTo first .full (u16ListBytes ys) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 35
          [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * i)),
           .int .w64 (first + BitVec.ofNat 64 (2 * j)),
           .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState] := by
  induction rem with
  | zero => intro i hrem hij; omega
  | succ rem' ih =>
    intro i hrem hij hLeft hCont
    have hi1N : i + 1 < ys.length := by omega
    prog_enter
    prog_pure_n 2
    refine wpOps_load_u16 (i := i + 1)
      (by simp [envGet, Val.as64, bv64_ptr_add_two_ep]) hi1N ?_
    prog_pure_n 4
    prog_term; prog_term
    by_cases hLe : ys[i + 1]'hi1N ≤ pivot
    · rw [ite_true_branch (by rw [bv32_zext16_ule_trunc_zext64]; simp [hLe])]
      have hij1 : i + 1 < j := by
        by_cases hEq : i + 1 = j
        · exfalso; subst hEq; exact (BitVec.not_lt.mpr hLe) hGtJ
        · omega
      have hLeft1 : ∀ t (ht : t < ys.length), t ≤ i + 1 → ys[t]'ht ≤ pivot := by
        intro t ht hti
        by_cases hteq : t = i + 1
        · subst hteq; exact hLe
        · exact hLeft t ht (by omega)
      rw [bv64_ptr_add_two_ep]
      exact ih (i + 1) (by omega) hij1 hLeft1 (fun i' hi' hlt hle hL hG =>
        hCont i' hi' (by omega) hle hL hG)
    · rw [ite_false_branch (by rw [bv32_zext16_ule_trunc_zext64]; simp [hLe])]
      have hGt : pivot < ys[i + 1]'hi1N := by
        have h1 : ¬ (ys[i + 1]'hi1N).toNat ≤ pivot.toNat := fun h => hLe (BitVec.le_def.mpr h)
        exact BitVec.lt_def.mpr (by omega)
      rw [bv64_ptr_add_two_ep]
      exact hCont (i + 1) hi1N (by omega) (by omega)
        (fun t ht hti => hLeft t ht (by omega)) hGt

/-- Inner right scan `B36`: decrements `j` from `j0` until `ys[j'] ≤ pivot` (guaranteed by
`ys[0] = pivot ≤ pivot` and `j0 ≥ 1`). -/
private theorem wpIntrosort_B36_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last one ab0 depthState : BitVec 64} {ys : List (BitVec 16)}
    {pivot vi : BitVec 16} {i : Nat}
    (h0N : 0 < ys.length) (hLe0 : ys[0]'h0N ≤ pivot)
    (j : Nat) :
    1 ≤ j → j < ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → pivot < ys[t]'ht) →
    (∀ j' : Nat, ∀ hj' : j' < ys.length,
      j' < j → ys[j']'hj' ≤ pivot →
      (∀ t (ht : t < ys.length), j' < t → pivot < ys[t]'ht) →
      (ptsTo first .full (u16ListBytes ys) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 37
          [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * i)),
           .int .w64 (first + BitVec.ofNat 64 (2 * j')),
           .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState,
           .int .w64 (BitVec.zeroExtend 64 vi),
           .int .w64 (BitVec.zeroExtend 64 (ys[j']'hj'))]) →
    (ptsTo first .full (u16ListBytes ys) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 36
        [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
         .int .w64 (first + BitVec.ofNat 64 (2 * i)),
         .int .w64 (first + BitVec.ofNat 64 (2 * j)),
         .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState,
         .int .w64 (BitVec.zeroExtend 64 vi)] := by
  induction j with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hk1N hRight hCont
    have hkN : k < ys.length := by omega
    have hSub : first + BitVec.ofNat 64 (2 * (k + 1)) + 0xfffffffffffffffe#64 =
        first + BitVec.ofNat 64 (2 * k) := bv64_ptr_add_neg2 first (by omega)
    prog_enter
    prog_pure_n 2
    refine wpOps_load_u16 (i := k)
      (by simp [envGet, Val.as64, hSub]) hkN ?_
    prog_pure_n 4
    prog_term; prog_term
    by_cases hGt : pivot < ys[k]'hkN
    · rw [ite_true_branch (by rw [bv32_trunc_zext64_ult_zext16_ep]; simp [hGt])]
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · exfalso; subst hk0; exact (BitVec.not_lt.mpr hLe0) hGt
        · omega
      have hRight' : ∀ t (ht : t < ys.length), k ≤ t → pivot < ys[t]'ht := by
        intro t ht hkt
        by_cases htk : t = k
        · subst htk; exact hGt
        · exact hRight t ht (by omega)
      rw [hSub]
      exact ih hk1 hkN hRight' (fun j' hj' hlt hle hR =>
        hCont j' hj' (by omega) hle hR)
    · rw [ite_false_branch (by rw [bv32_trunc_zext64_ult_zext16_ep]; simp [hGt])]
      have hLe : ys[k]'hkN ≤ pivot := by
        have h1 : ¬ pivot.toNat < (ys[k]'hkN).toNat := fun h => hGt (BitVec.lt_def.mpr h)
        exact BitVec.le_def.mpr (by omega)
      have hRight' : ∀ t (ht : t < ys.length), k < t → pivot < ys[t]'ht := by
        intro t ht hkt; exact hRight t ht (by omega)
      rw [hSub]
      exact hCont k hkN (by omega) hLe hRight'

/-- Main Hoare swap loop `B34`: swaps `(i, j)`, scans `i` right (`B35`) and `j` left (`B36`),
repeats while `i < j` (`B37`), and finishes at `B38`. -/
private theorem wpIntrosort_B34_loop
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last one ab0 depthState : BitVec 64} {xs : List (BitVec 16)}
    {pivot : BitVec 16}
    (hVa : first.toNat + 2 * xs.length ≤ 2 ^ 48)
    (hB41 : ∀ zs : List (BitVec 16), ∀ k : Nat,
      zs.Perm xs → 1 ≤ k → k ≤ zs.length →
      (∀ t (ht : t < zs.length), t < k → zs[t]'ht ≤ pivot) →
      (∀ t (ht : t < zs.length), k ≤ t → pivot < zs[t]'ht) →
      (ptsTo first .full (u16ListBytes zs) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 41
          [.int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * k)), .int .w64 depthState])
    (fuel : Nat) :
    ∀ (ys : List (BitVec 16)) (i j : Nat) (hiN : i < ys.length) (hjN : j < ys.length),
      j - i ≤ fuel → ys.Perm xs → 1 ≤ i → i < j →
      ys[0]'(by omega) = pivot →
      (∀ t (ht : t < ys.length), t < i → ys[t]'ht ≤ pivot) →
      pivot < ys[i]'hiN →
      ys[j]'hjN ≤ pivot →
      (∀ t (ht : t < ys.length), j < t → pivot < ys[t]'ht) →
      (ptsTo first .full (u16ListBytes ys) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 34
          [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * i)),
           .int .w64 (first + BitVec.ofNat 64 (2 * j)),
           .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState,
           .int .w64 (BitVec.zeroExtend 64 (ys[i]'hiN)),
           .int .w64 (BitVec.zeroExtend 64 (ys[j]'hjN))] := by
  induction fuel with
  | zero => intro ys i j _ _ hfuel _ _ hij; omega
  | succ fuel' ih =>
    intro ys i j hiN hjN hfuel hPerm hi1 hij hPiv0 hLeft hGtI hLeJ hRight
    have hLenY : ys.length = xs.length := hPerm.length_eq
    have hVaY : first.toNat + 2 * ys.length ≤ 2 ^ 48 := by rw [hLenY]; exact hVa
    prog_enter
    prog_pure_n 1
    refine wpOps_store_u16 (i := i) (v := ys[j]'hjN)
      (by simp [envGet, Val.as64]) (by simp [envGet]) hiN (by omega) ?_
    prog_pure_n 1
    refine wpOps_store_u16 (i := j) (v := ys[i]'hiN)
      (by simp [envGet, Val.as64]) (by simp [envGet])
      (by simp; omega) (by simp; omega) ?_
    prog_term; prog_term
    have hSwapEq : (ys.set i (ys[j]'hjN)).set j (ys[i]'hiN) = listSwap ys i j :=
      (listSwap_eq_set_set ys hiN hjN).symm
    rw [hSwapEq]
    have hSwapPerm : (listSwap ys i j).Perm xs := (listSwap_perm ys i j).trans hPerm
    have hSwapLen : (listSwap ys i j).length = ys.length := listSwap_length ys i j
    have hVa1 : first.toNat + 2 * (listSwap ys i j).length ≤ 2 ^ 48 := by rw [hSwapLen]; exact hVaY
    have h0N1 : 0 < (listSwap ys i j).length := by omega
    have hjN1 : j < (listSwap ys i j).length := by omega
    have hPiv0_1 : (listSwap ys i j)[0]'h0N1 = pivot := by
      rw [listSwap_getElem_other ys hiN hjN (k := 0) (by omega) (by omega) (by omega)]
      exact hPiv0
    have hGtJ_1 : pivot < (listSwap ys i j)[j]'hjN1 := by
      simp only [listSwap_getElem_right ys hiN hjN, hGtI]
    have hLeft1 : ∀ t (ht : t < (listSwap ys i j).length), t ≤ i → (listSwap ys i j)[t]'ht ≤ pivot := by
      intro t ht hti
      by_cases hteq : t = i
      · subst hteq; simp only [listSwap_getElem_left ys hiN hjN, hLeJ]
      · simp only [listSwap_getElem_other ys hiN hjN (by omega) hteq (by omega)]
        exact hLeft t (by omega) (by omega)
    have hRight1 : ∀ t (ht : t < (listSwap ys i j).length), j ≤ t → pivot < (listSwap ys i j)[t]'ht := by
      intro t ht hjt
      by_cases hteq : t = j
      · subst hteq; simp only [listSwap_getElem_right ys hiN hjN, hGtI]
      · simp only [listSwap_getElem_other ys hiN hjN (by omega) (by omega) hteq]
        exact hRight t (by omega) (by omega)
    -- Step B35 scan
    refine wpIntrosort_B35_scan hjN1 hGtJ_1 (j - i) i rfl hij hLeft1 fun i' hi' hltI hleJ hLeft' hGtI' => ?_
    -- Step B36 scan
    refine wpIntrosort_B36_scan h0N1 (by rw [hPiv0_1]; exact BitVec.le_refl _) j (by omega) hjN1
      hRight1 fun j' hj' hltJ hLeJ' hRight' => ?_
    -- Step B37 branch on i' < j'
    prog_enter
    prog_pure_n 1
    prog_term; prog_term
    by_cases hLt : i' < j'
    · rw [ite_true_branch (by rw [bv64_ptr_ult_iff hVa1 (by omega) (by omega)]; simp [hLt])]
      exact ih (listSwap ys i j) i' j' hi' hj' (by omega) hSwapPerm (by omega) hLt hPiv0_1
        hLeft' hGtI' hLeJ' hRight'
    · rw [ite_false_branch (by rw [bv64_ptr_ult_iff hVa1 (by omega) (by omega)]; simp [hLt])]
      have hRightFin : ∀ t (ht : t < (listSwap ys i j).length), i' ≤ t → pivot < (listSwap ys i j)[t]'ht := by
        intro t ht hti
        by_cases hEq : t = i'
        · subst hEq; exact hGtI'
        · exact hRight' t ht (by omega)
      exact wpIntrosort_B38_finish hVa1 hSwapPerm (by omega) (by omega) hPiv0_1
        hLeft' hRightFin hB41

/-! ## 4. Initial Scans `B22`–`B33` & Entry `B17` -/

/-- Guarded initial left scan `B27`–`B28` (when `xs[n - 1] ≤ pivot`). -/
private theorem wpIntrosort_B27_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last one ab0 depthState : BitVec 64} {xs : List (BitVec 16)}
    {pivot : BitVec 16}
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hVa : first.toNat + 2 * xs.length ≤ 2 ^ 48)
    (hB29 : ∀ i : Nat, 1 ≤ i → i ≤ xs.length →
      (∀ t (ht : t < xs.length), t < i → xs[t]'ht ≤ pivot) →
      (∀ hi : i < xs.length, pivot < xs[i]'hi) →
      (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 29
          [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * i)),
           .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState])
    (rem : Nat) :
    ∀ i : Nat, xs.length - i = rem → 1 ≤ i → i ≤ xs.length →
      (∀ t (ht : t < xs.length), t < i → xs[t]'ht ≤ pivot) →
      (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 27
          [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * i)),
           .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState] := by
  induction rem with
  | zero =>
    intro i hrem hi1 hiN hLeft
    have hiEq : i = xs.length := by omega
    subst hiEq
    prog_enter; prog_pure_n 3; prog_term; prog_term
    rw [ite_true_branch (by rw [hLast, bv64_ptr_ule_iff hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
    exact hB29 xs.length hi1 (Nat.le_refl _) hLeft (fun h => by omega)
  | succ rem' ih =>
    intro i hrem hi1 hiN hLeft
    have hiLt : i < xs.length := by omega
    prog_enter; prog_pure_n 3; prog_term; prog_term
    rw [ite_false_branch (by
      rw [hLast, bv64_ptr_ule_iff hVa (Nat.le_refl _) (by omega)]
      simp [show ¬ xs.length ≤ i by omega])]
    -- B28: load xs[i], compare xs[i] ≤ pivot
    prog_enter; prog_pure_n 4
    refine wpOps_load_u16 (i := i) (by simp [envGet, Val.as64]) hiLt ?_
    prog_pure_n 3; prog_term; prog_term
    by_cases hLe : xs[i]'hiLt ≤ pivot
    · rw [ite_true_branch (by rw [bv32_zext16_ule_trunc_zext64]; simp [hLe])]
      rw [bv64_ptr_add_two_ep]
      refine ih (i + 1) (by omega) (by omega) (by omega) (fun t ht hti => ?_)
      by_cases hteq : t = i
      · subst hteq; exact hLe
      · exact hLeft t ht (by omega)
    · rw [ite_false_branch (by rw [bv32_zext16_ule_trunc_zext64]; simp [hLe])]
      have hGt : pivot < xs[i]'hiLt := by
        have h1 : ¬ (xs[i]'hiLt).toNat ≤ pivot.toNat := fun h => hLe (BitVec.le_def.mpr h)
        exact BitVec.lt_def.mpr (by omega)
      exact hB29 i hi1 hiN hLeft (fun _ => hGt)

/-- Unguarded initial left scan `B24`–`B25` (when `pivot < xs[n - 1]`). -/
private theorem wpIntrosort_B24_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last one ab0 depthState : BitVec 64} {xs : List (BitVec 16)}
    {pivot : BitVec 16}
    (hLen : 2 ≤ xs.length) (hGtLast : pivot < xs[xs.length - 1]'(by omega))
    (hB29 : ∀ i : Nat, 1 ≤ i → i ≤ xs.length →
      (∀ t (ht : t < xs.length), t < i → xs[t]'ht ≤ pivot) →
      (∀ hi : i < xs.length, pivot < xs[i]'hi) →
      (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 29
          [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * i)),
           .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState])
    (rem : Nat) :
    ∀ i : Nat, (xs.length - 1) - i = rem → i < xs.length - 1 →
      (∀ t (ht : t < xs.length), t ≤ i → xs[t]'ht ≤ pivot) →
      (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 24
          [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * i)),
           .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState] := by
  induction rem with
  | zero => intro i hrem hi; omega
  | succ rem' ih =>
    intro i hrem hi hLeft
    have hi1N : i + 1 < xs.length := by omega
    prog_enter; prog_pure_n 2
    refine wpOps_load_u16 (i := i + 1)
      (by simp [envGet, Val.as64, bv64_ptr_add_two_ep]) hi1N ?_
    prog_pure_n 3; prog_term; prog_term
    by_cases hLe : xs[i + 1]'hi1N ≤ pivot
    · rw [ite_true_branch (by rw [bv32_zext16_ule_trunc_zext64]; simp [hLe])]
      have hi1Lt : i + 1 < xs.length - 1 := by
        by_cases hEq : i + 1 = xs.length - 1
        · exfalso
          have hVal : xs[i + 1]'hi1N = xs[xs.length - 1]'(by omega) := by congr 1
          rw [hVal] at hLe
          exact (BitVec.not_lt.mpr hLe) hGtLast
        · omega
      rw [bv64_ptr_add_two_ep]
      refine ih (i + 1) (by omega) hi1Lt (fun t ht hti => ?_)
      by_cases hteq : t = i + 1
      · subst hteq; exact hLe
      · exact hLeft t ht (by omega)
    · rw [ite_false_branch (by rw [bv32_zext16_ule_trunc_zext64]; simp [hLe])]
      have hGt : pivot < xs[i + 1]'hi1N := by
        have h1 : ¬ (xs[i + 1]'hi1N).toNat ≤ pivot.toNat := fun h => hLe (BitVec.le_def.mpr h)
        exact BitVec.lt_def.mpr (by omega)
      -- B25 -> B29
      prog_enter; prog_term; prog_term
      rw [bv64_ptr_add_two_ep]
      exact hB29 (i + 1) (by omega) (by omega) (fun t ht hti => hLeft t ht (by omega)) (fun _ => hGt)

/-- Initial right scan `B31`: decrements `j` from `n` until `xs[j - 1] ≤ pivot` (stopped by
`xs[0] = pivot`). -/
private theorem wpIntrosort_B31_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last one ab0 depthState : BitVec 64} {xs : List (BitVec 16)}
    {pivot : BitVec 16} {i : Nat}
    (h0N : 0 < xs.length) (hLe0 : xs[0]'h0N ≤ pivot)
    (j : Nat) :
    1 ≤ j → j ≤ xs.length →
    (∀ t (ht : t < xs.length), j ≤ t → pivot < xs[t]'ht) →
    (∀ j' : Nat, ∀ hj' : j' < xs.length,
      xs[j']'hj' ≤ pivot →
      (∀ t (ht : t < xs.length), j' < t → pivot < xs[t]'ht) →
      (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 32
          [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * i)),
           .int .w64 (first + BitVec.ofNat 64 (2 * j')),
           .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState]) →
    (ptsTo first .full (u16ListBytes xs) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 31
        [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
         .int .w64 (first + BitVec.ofNat 64 (2 * i)),
         .int .w64 (first + BitVec.ofNat 64 (2 * j)),
         .int .w64 (BitVec.zeroExtend 64 pivot), .int .w64 depthState] := by
  induction j with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hk1N hRight hCont
    have hkN : k < xs.length := by omega
    have hSub : first + BitVec.ofNat 64 (2 * (k + 1)) + 0xfffffffffffffffe#64 =
        first + BitVec.ofNat 64 (2 * k) := bv64_ptr_add_neg2 first (by omega)
    prog_enter; prog_pure_n 2
    refine wpOps_load_u16 (i := k)
      (by simp [envGet, Val.as64, hSub]) hkN ?_
    prog_pure_n 3; prog_term; prog_term
    by_cases hGt : pivot < xs[k]'hkN
    · rw [ite_true_branch (by rw [bv32_trunc_zext64_ult_zext16_ep]; simp [hGt])]
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · exfalso; subst hk0; exact (BitVec.not_lt.mpr hLe0) hGt
        · omega
      rw [hSub]
      refine ih hk1 (by omega) (fun t ht hkt => ?_) hCont
      by_cases htk : t = k
      · subst htk; exact hGt
      · exact hRight t ht (by omega)
    · rw [ite_false_branch (by rw [bv32_trunc_zext64_ult_zext16_ep]; simp [hGt])]
      have hLe : xs[k]'hkN ≤ pivot := by
        have h1 : ¬ pivot.toNat < (xs[k]'hkN).toNat := fun h => hGt (BitVec.lt_def.mpr h)
        exact BitVec.le_def.mpr (by omega)
      rw [hSub]
      exact hCont k hkN hLe (fun t ht hkt => hRight t ht (by omega))

/-- Block `B17`: checks sentinel `*(first - 1)` against pivot `*first`.
- If `sentVal < xs[0]`: dispatches to `B18` (`__bitset_partition`).
- If `xs[0] ≤ sentVal`: runs `__partition_with_equals_on_left` (`B22`–`B40`) and dispatches to
  `B41` with `ys.Perm xs`, `1 ≤ k ≤ ys.length`, `∀ t < k, ys[t] = sentVal`, and
  `∀ t ≥ k, sentVal < ys[t]`. -/
theorem wpIntrosort_B17_equalPivot
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last lmVal one ab0 depthState : BitVec 64} {xs : List (BitVec 16)}
    {dqSent : Dfrac} {sentVal : BitVec 16}
    (hLen : 24 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hSentLe : ∀ x ∈ xs, sentVal ≤ x)
    (hB18 :
      (ptsTo first .full (u16ListBytes xs) ∗
        ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 18
          [.int .w64 first, .int .w64 last, .int .w64 lmVal,
           .int .w64 one, .int .w64 ab0, .int .w64 depthState])
    (hB41 : ∀ ys : List (BitVec 16), ∀ k : Nat,
      ys.Perm xs → 1 ≤ k → k ≤ ys.length →
      (∀ t (ht : t < ys.length), t < k → ys[t]'ht = sentVal) →
      (∀ t (ht : t < ys.length), k ≤ t → sentVal < ys[t]'ht) →
      (ptsTo first .full (u16ListBytes ys) ∗
        ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 41
          [.int .w64 last, .int .w64 one, .int .w64 ab0,
           .int .w64 (first + BitVec.ofNat 64 (2 * k)), .int .w64 depthState]) :
    (ptsTo first .full (u16ListBytes xs) ∗
      ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 17
        [.int .w64 first, .int .w64 last, .int .w64 lmVal,
         .int .w64 one, .int .w64 ab0, .int .w64 depthState] := by
  have hNeNil : xs ≠ [] := by intro h; simp [h] at hLen
  refine Entails.trans
    (sepConj_mono_left _ (ptsTo_u16List_va_bound_full first .full xs hNeNil)) ?_
  refine Entails.trans
    (Q := ⌜first.toNat + 2 * xs.length ≤ 2 ^ 48⌝ ∗
      (ptsTo first .full (u16ListBytes xs) ∗
        ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F))
    (by sep_perm) (pure_sepConj_elim_left fun hVa => ?_)
  have h0N : 0 < xs.length := by omega
  prog_enter
  prog_pure_n 2
  -- Load sentinel at first + (-2) = first - 2
  refine Entails.trans
    (Q := ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗
      (ptsTo first .full (u16ListBytes xs) ∗ F)) (by sep_perm) ?_
  refine wpOps_load_u16_elem (v := sentVal)
    (by simp [envGet, Val.as64]; bv_omega) ?_
  refine Entails.trans
    (Q := ptsTo first .full (u16ListBytes xs) ∗
      ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) (by sep_perm) ?_
  refine wpOps_load_u16 (i := 0) (by simp [envGet, Val.as64]) h0N ?_
  prog_pure_n 4
  prog_term; prog_term
  by_cases hEqPiv : xs[0]'h0N ≤ sentVal
  · rw [ite_true_branch (by rw [bv32_zext16_ule_zext16]; simp [hEqPiv])]
    have hPivEq : xs[0]'h0N = sentVal := by
      have hGe := hSentLe (xs[0]'h0N) (List.getElem_mem h0N)
      exact BitVec.le_antisymm hEqPiv hGe
    -- Lift hB41 to pivot = xs[0] = sentVal
    have hB41' : ∀ zs : List (BitVec 16), ∀ k : Nat,
        zs.Perm xs → 1 ≤ k → k ≤ zs.length →
        (∀ t (ht : t < zs.length), t < k → zs[t]'ht ≤ xs[0]'h0N) →
        (∀ t (ht : t < zs.length), k ≤ t → xs[0]'h0N < zs[t]'ht) →
        (ptsTo first .full (u16ListBytes zs) ∗
          ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
          wpIntrosortBlk ext onExit d ab post 41
            [.int .w64 last, .int .w64 one, .int .w64 ab0,
             .int .w64 (first + BitVec.ofNat 64 (2 * k)), .int .w64 depthState] := by
      intro zs k hPerm hk1 hkN hL hR
      refine hB41 zs k hPerm hk1 hkN (fun t ht htk => ?_) (fun t ht htk => ?_)
      · have hle : zs[t]'ht ≤ sentVal := by rw [← hPivEq]; exact hL t ht htk
        have hge : sentVal ≤ zs[t]'ht := hSentLe _ (hPerm.subset (List.getElem_mem ht))
        exact BitVec.le_antisymm hle hge
      · rw [← hPivEq]; exact hR t ht htk
    -- Continuation at B29
    have hB29 : ∀ i : Nat, 1 ≤ i → i ≤ xs.length →
        (∀ t (ht : t < xs.length), t < i → xs[t]'ht ≤ xs[0]'h0N) →
        (∀ hi : i < xs.length, xs[0]'h0N < xs[i]'hi) →
        (ptsTo first .full (u16ListBytes xs) ∗
          ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
          wpIntrosortBlk ext onExit d ab post 29
            [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
             .int .w64 (first + BitVec.ofNat 64 (2 * i)),
             .int .w64 (BitVec.zeroExtend 64 (xs[0]'h0N)), .int .w64 depthState] := by
      intro i hi1 hiN hLeft hGtI
      prog_enter; prog_pure_n 3; prog_term; prog_term
      by_cases hiEnd : i = xs.length
      · subst hiEnd
        rw [ite_true_branch (by rw [hLast, bv64_ptr_ule_iff hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
        -- B32 with i = last, j = last -> uge true -> B38
        prog_enter; prog_pure_n 1; prog_term; prog_term
        rw [ite_true_branch (by rw [hLast, bv64_ptr_ule_iff hVa (Nat.le_refl _) (Nat.le_refl _)]; simp)]
        exact wpIntrosort_B38_finish hVa (List.Perm.refl xs) hi1 (Nat.le_refl _) rfl hLeft
          (fun t ht hge => by omega) hB41'
      · have hiLt : i < xs.length := by omega
        rw [ite_false_branch (by
          rw [hLast, bv64_ptr_ule_iff hVa (Nat.le_refl _) (by omega)]
          simp [show ¬ xs.length ≤ i by omega])]
        -- B30 -> B31 with j = xs.length
        prog_enter; prog_pure_n 2; prog_term; prog_term
        have hB31 : (ptsTo first .full (u16ListBytes xs) ∗
            ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F) ⊢
            wpIntrosortBlk ext onExit d ab post 31
              [.int .w64 first, .int .w64 last, .int .w64 one, .int .w64 ab0,
               .int .w64 (first + BitVec.ofNat 64 (2 * i)),
               .int .w64 (first + BitVec.ofNat 64 (2 * xs.length)),
               .int .w64 (BitVec.zeroExtend 64 (xs[0]'h0N)), .int .w64 depthState] := by
          refine wpIntrosort_B31_scan h0N (BitVec.le_refl _) xs.length (by omega) (Nat.le_refl _)
            (fun t ht hge => by omega) fun j hjN hLeJ hRight => ?_
          -- B32: compare i ≥ j vs i < j
          prog_enter; prog_pure_n 1; prog_term; prog_term
          by_cases hGe : j ≤ i
          · rw [ite_true_branch (by rw [bv64_ptr_ule_iff hVa (by omega) (by omega)]; simp [hGe])]
            have hRightFin : ∀ t (ht : t < xs.length), i ≤ t → xs[0]'h0N < xs[t]'ht := by
              intro t ht hti
              by_cases hEq : t = i
              · subst hEq; exact hGtI hiLt
              · exact hRight t ht (by omega)
            exact wpIntrosort_B38_finish hVa (List.Perm.refl xs) hi1 hiN rfl hLeft hRightFin hB41'
          · have hij : i < j := by omega
            rw [ite_false_branch (by rw [bv64_ptr_ule_iff hVa (by omega) (by omega)]; simp [hGe])]
            -- B33 -> B34
            prog_enter
            refine wpOps_load_u16 (i := i) (by simp [envGet, Val.as64]) hiLt ?_
            prog_pure_n 1
            refine wpOps_load_u16 (i := j) (by simp [envGet, Val.as64]) hjN ?_
            prog_pure_n 1; prog_term; prog_term
            exact wpIntrosort_B34_loop hVa hB41' (j - i) xs i j hiLt hjN (Nat.le_refl _)
              (List.Perm.refl xs) hi1 hij rfl hLeft (hGtI hiLt) hLeJ hRight
        simpa only [← hLast] using hB31
    -- B22: load xs[n - 1] and dispatch to B26/B27 (guarded) or B23/B24 (unguarded)
    have hLastM2 : last + 0xfffffffffffffffe#64 = first + BitVec.ofNat 64 (2 * (xs.length - 1)) := by
      rw [hLast]; exact bv64_ptr_add_neg2 first (by omega)
    prog_enter; prog_pure_n 2
    refine wpOps_load_u16 (i := xs.length - 1)
      (by simp [envGet, Val.as64, hLastM2]) (by omega) ?_
    prog_pure_n 3; prog_term; prog_term
    by_cases hLastLe : xs[xs.length - 1]'(by omega) ≤ xs[0]'h0N
    · rw [ite_true_branch (by rw [bv32_zext16_ule_trunc_zext64]; simp [hLastLe])]
      -- B26 -> B27 with i = 1
      prog_enter; prog_pure_n 2; prog_term; prog_term
      have hCall := wpIntrosort_B27_scan hLast hVa hB29 (xs.length - 1) 1 rfl (Nat.le_refl 1)
        (by omega) (fun t ht ht1 => by
          have ht0 : t = 0 := by omega
          subst ht0; exact BitVec.le_refl _)
      simpa only [Nat.mul_one] using hCall
    · rw [ite_false_branch (by rw [bv32_zext16_ule_trunc_zext64]; simp [hLastLe])]
      have hGtLast : xs[0]'h0N < xs[xs.length - 1]'(by omega) := by
        have h1 : ¬ (xs[xs.length - 1]'(by omega)).toNat ≤ (xs[0]'h0N).toNat :=
          fun h => hLastLe (BitVec.le_def.mpr h)
        exact BitVec.lt_def.mpr (by omega)
      -- B23 -> B24 with i = 0
      prog_enter; prog_pure_n 2; prog_term; prog_term
      have hCall := wpIntrosort_B24_scan (by omega) hGtLast hB29 (xs.length - 1) 0 (by omega)
        (by omega) (fun t ht ht0 => by
          have htz : t = 0 := by omega
          subst htz; exact BitVec.le_refl _)
      simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hCall
  · rw [ite_false_branch (by rw [bv32_zext16_ule_zext16]; simp [hEqPiv])]
    exact hB18

end VerifiedLibraries.Libcxx.Sort
