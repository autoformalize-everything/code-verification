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
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.IntrosortSmall
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.IntrosortInsSort
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.IntrosortPivot
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.IntrosortEqualPivot

set_option autoImplicit false

/-! # `std::__1::__introsort<uint16_t*>` — Outer Loop & Recursive WP (`B0`–`B11`, `B18`–`B21`, `B41`–`B43`, `B61`–`B62`)

Combines the four zero-call subgraph proofs (`IntrosortSmall`, `IntrosortInsSort`, `IntrosortPivot`,
`IntrosortEqualPivot`) with the three external callees (`__bitset_partition`,
`__insertion_sort_incomplete`, `__partial_sort_impl`) and depth-indexed self-recursion to prove
`wpProgCallN_introsort`.
-/

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU16Decomp

/-! ## 1. Pure & Spatial Helpers -/

private theorem bv64_and1_getLsbD_o (v : BitVec 64) :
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

private theorem entails_ite_true {P Q1 Q2 : SepProp} {c : Bool} (hc : c = true) (h : P ⊢ Q1) :
    P ⊢ (if c = true then Q1 else Q2) := by
  rw [hc]; exact h

private theorem entails_ite_false {P Q1 Q2 : SepProp} {c : Bool} (hc : c = false) (h : P ⊢ Q2) :
    P ⊢ (if c = true then Q1 else Q2) := by
  rw [hc]; exact h

private theorem sepExists_sepConj_elim_left {α : Sort _} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (Φ x ∗ F) ⊢ Q) : ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by
  rw [sepExists_sepConj_left]; exact sepExists_elim h

private theorem bv64_zext_trunc32_getLsbD0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

private theorem bv64_zext_trunc32_and1_getLsbD0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v &&& 1#32)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

private theorem bv64_zext_or0_trunc32_getLsbD0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 v)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

private theorem bv64_depth_zero_eq (d : Nat) (hd : d < 2 ^ 64) :
    (1#64 - BitVec.ofNat 64 d == 1#64) = decide (d = 0) := by
  by_cases h0 : d = 0
  · subst h0; decide
  · have hne : 1#64 - BitVec.ofNat 64 d ≠ 1#64 := by
      intro heq
      have h0' : BitVec.ofNat 64 d = 0#64 := by bv_omega
      have ht := congrArg BitVec.toNat h0'
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at ht
      omega
    simp [h0, beq_eq_false_iff_ne.mpr hne]

private theorem bv64_neg_depthState (k : Nat) :
    0#64 - (1#64 - BitVec.ofNat 64 (k + 1)) = BitVec.ofNat 64 k := by
  have h : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
    rw [BitVec.ofNat_add]
  rw [h]; bv_omega

private theorem bv64_depthState_add1 (k : Nat) :
    1#64 - BitVec.ofNat 64 (k + 1) + 1#64 = 1#64 - BitVec.ofNat 64 k := by
  have h : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
    rw [BitVec.ofNat_add]
  rw [h]; bv_omega

private theorem bv64_len_uge2 {n : Nat} (hn : n < 2 ^ 48) :
    (2#64 : BitVec 64).ule (BitVec.ofNat 64 n) = decide (2 ≤ n) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

private theorem bv64_len_sgt2 {n : Nat} (hn : n < 2 ^ 48) :
    (2#64 : BitVec 64).slt (BitVec.ofNat 64 n) = decide (3 ≤ n) := by
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [ite_eq_left (by omega)]
  simp only [BitVec.slt, show (2#64 : BitVec 64).toInt = 2 by decide, h1]
  by_cases h : 3 ≤ n <;> simp [h] <;> omega

private theorem bv64_len_sle23 {n : Nat} (hn : n < 2 ^ 48) :
    (BitVec.ofNat 64 n).sle 23#64 = decide (n ≤ 23) := by
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [ite_eq_left (by omega)]
  simp only [BitVec.sle, show (23#64 : BitVec 64).toInt = 23 by decide, h1]
  by_cases h : n ≤ 23 <;> simp [h] <;> omega

private theorem bv64_len_eq {n k : Nat} (hn : n < 2 ^ 48) (hk : k < 2 ^ 48) :
    (BitVec.ofNat 64 n == BitVec.ofNat 64 k) = decide (n = k) := by
  by_cases h : n = k
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)] at ht
    omega

private theorem u16Array_join2 (base : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 16))
    (hBound : 2 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsTo base dq (u16ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * xs.length)) dq (u16ListBytes ys) =
    ptsTo base dq (u16ListBytes (xs ++ ys)) := by
  have h := u16Array_split_at base dq (xs ++ ys) xs.length (by simp) (by simp; omega)
  simp only [List.take_left, List.drop_left] at h
  exact h.symm

private theorem u16Array_join3 (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 16)) (p : BitVec 16) (ys : List (BitVec 16))
    (hBound : 2 * (xs.length + 1 + ys.length) ≤ 2 ^ 64) :
    ptsTo base dq (u16ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * xs.length)) dq (Arm64.leBytes16 p) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * (xs.length + 1))) dq (u16ListBytes ys) =
    ptsTo base dq (u16ListBytes (xs ++ p :: ys)) := by
  have h := u16Array_split3 base dq (xs ++ p :: ys) xs.length (by simp) (by simp; omega)
  have hTake : (xs ++ p :: ys).take xs.length = xs := List.take_left
  have hElem : (xs ++ p :: ys)[xs.length]'(by simp) = p := by simp
  have hDrop : (xs ++ p :: ys).drop (xs.length + 1) = ys := by
    simp [List.drop_append]
  rw [hTake, hElem, hDrop] at h
  exact h.symm

private theorem bv64_ptr_sub2_of_add {base : BitVec 64} {k : Nat} (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (2 * k) - 2#64 = base + BitVec.ofNat 64 (2 * (k - 1)) := by
  have h : BitVec.ofNat 64 (2 * k) = BitVec.ofNat 64 (2 * (k - 1)) + 2#64 := by
    rw [← BitVec.ofNat_add, show 2 * (k - 1) + 2 = 2 * k by omega]
  rw [h]; bv_omega

private theorem bv64_ptr_succ_sub2 (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (2 * (k + 1)) - 2#64 = base + BitVec.ofNat 64 (2 * k) :=
  bv64_ptr_sub2_of_add (by omega)

private theorem bv64_ptr_add2_o (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (2 * k) + 2#64 = base + BitVec.ofNat 64 (2 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]

private theorem bv64_last_sub_drop (base : BitVec 64) {n k : Nat} (hk : k ≤ n) :
    base + BitVec.ofNat 64 (2 * n) =
      (base + BitVec.ofNat 64 (2 * k)) + BitVec.ofNat 64 (2 * (n - k)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * k + 2 * (n - k) = 2 * n by omega]

private theorem isPartitionedAt_of_bitset {zs : List (BitVec 16)} {k : Nat}
    (hk : k < zs.length)
    (hL : ∀ i, i < k → zs[i]! ≤ zs[k]!)
    (hR : ∀ j, k < j → j < zs.length → zs[k]! ≤ zs[j]!) :
    IsPartitionedAt u16Lt zs k := by
  refine ⟨hk, fun _ i hi hik => ?_, fun _ j hj hkj => ?_⟩
  · rw [u16Lt_eq_false_iff_le]
    have h1 := hL i hik
    simpa [getElem!_pos zs i hi, getElem!_pos zs k hk] using h1
  · rw [u16Lt_eq_false_iff_le]
    have h1 := hR j hkj hj
    simpa [getElem!_pos zs j hj, getElem!_pos zs k hk] using h1

/-! ## 2. Outer Loop `B3` (Strong Induction on `xs.length`) -/

/-- External-call availability predicate for `stdIntrosortU16_l2`'s 3 non-recursive callees
(`sym 0` = `__bitset_partition`, `sym 1` = `__insertion_sort_incomplete`,
`sym 3` = `__partial_sort_impl`). -/
@[expose] def IntrosortExtCalls (ext : Arm64EnvCtx) : Prop :=
  (∀ ys : List (BitVec 16),
    ext.calls 0 1 (V4CallSpec.ofCallSpecExact 1 2 2 (stdBitsetPartitionU16Spec ys 0))) ∧
  (∀ ys : List (BitVec 16),
    ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 2 1 (stdInsertionSortIncompleteU16Spec ys 0))) ∧
  (∀ ys : List (BitVec 16),
    ext.calls 3 4 (V4CallSpec.ofCallSpecExact 4 3 1 (stdPartialSortImplU16Spec ys 0)))

private theorem introsortProg_lookup_ne2 {s : SymId} (hs : s ≠ 2) :
    introsortProg.fns s = none := by
  dsimp [introsortProg]
  rw [MidProg.lookup_add_ne _ _ hs, MidProg.lookup_empty]

/-- Outer-loop WP starting at `B3` under recursion fuel `d`, proved by strong induction on
`xs.length` given a self-recursion hypothesis `hRec` for any `depth' < d`. -/
private theorem wpIntrosort_B3_loop
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (hExt : IntrosortExtCalls ext)
    (hRec : ∀ (xs' : List (BitVec 16)) (first' last' comp' lmVal' : BitVec 64)
        (leftmost' : Bool) (dqSent' : Dfrac) (sentVal' : BitVec 16) (depth' : Nat) (F' : SepProp),
        depth' < d → depth' < 2 ^ 64 →
        last' = first' + BitVec.ofNat 64 (2 * xs'.length) →
        lmVal'.getLsbD 0 = leftmost' →
        (leftmost' = false → ∀ x ∈ xs', sentVal' ≤ x) →
        (ptsTo first' .full (u16ListBytes xs') ∗
          (if leftmost' then emp else ptsTo (first' - 2#64) dqSent' (Arm64.leBytes16 sentVal')) ∗ F') ⊢
          wpProgCallN arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 }
            (fun o _ => onExit o) d 2 3
            [.int .w64 first', .int .w64 last', .int .w64 comp',
             .int .w64 (BitVec.ofNat 64 depth'), .int .w64 lmVal']
            (fun rets =>
              ⌜rets = []⌝ ∗ ∃ₛ sorted : List (BitVec 16),
                ⌜sorted.Perm xs' ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
                ptsTo first' .full (u16ListBytes sorted) ∗
                (if leftmost' then emp else ptsTo (first' - 2#64) dqSent' (Arm64.leBytes16 sentVal')) ∗ F'))
    (n : Nat) :
    ∀ (xs : List (BitVec 16)) (first last lmVal ab0 : BitVec 64)
      (leftmost : Bool) (dqSent : Dfrac) (sentVal : BitVec 16)
      (depthCur : Nat) (F : SepProp),
      xs.length ≤ n → depthCur ≤ d → depthCur < 2 ^ 64 →
      last = first + BitVec.ofNat 64 (2 * xs.length) →
      lmVal.getLsbD 0 = leftmost →
      (leftmost = false → ∀ x ∈ xs, sentVal ≤ x) →
      (∀ sorted : List (BitVec 16), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
        (ptsTo first .full (u16ListBytes sorted) ∗
          (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) ⊢
          post []) →
      (ptsTo first .full (u16ListBytes xs) ∗
        (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post 3
          [.int .w64 last, .int .w64 lmVal, .int .w64 1#64, .int .w64 ab0,
           .int .w64 first, .int .w64 (1#64 - BitVec.ofNat 64 depthCur)] := by
  induction n with
  | zero =>
    intro xs first last lmVal ab0 leftmost dqSent sentVal depthCur F hLen _ _ hLast _ _ hPost
    have hNil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil
    have hLastEq : last = first := by simpa using hLast
    prog_enter; prog_pure_n 10; prog_term; prog_term
    have hSub0 : last - first = 0#64 := by rw [hLastEq]; bv_omega
    refine entails_ite_false (by simp [hSub0]) ?_
    -- B4 -> B64
    prog_enter; prog_term; prog_term
    refine entails_ite_false (by simp [hSub0]) ?_
    exact wpIntrosort_B64 (hPost [] (List.Perm.refl []) List.Pairwise.nil)
  | succ n' ih =>
    intro xs first last lmVal ab0 leftmost dqSent sentVal depthCur F
      hLen hDepthLe hDepth64 hLast hLm hSentLe hPost
    -- Extract length bound 2 * xs.length ≤ 2 ^ 48
    refine Entails.trans
      (sepConj_mono_left _ (ptsTo_u16List_len_bound first .full xs)) ?_
    refine Entails.trans
      (Q := ⌜2 * xs.length ≤ 2 ^ 48⌝ ∗
        (ptsTo first .full (u16ListBytes xs) ∗
          (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F))
      (by sep_perm) (pure_sepConj_elim_left fun hLen48 => ?_)
    have hSubLen : (last - first).sshiftRight 1 = BitVec.ofNat 64 xs.length := by
      rw [hLast]
      have hSub : first + BitVec.ofNat 64 (2 * xs.length) - first =
          BitVec.ofNat 64 (2 * xs.length) := by bv_omega
      rw [hSub]
      exact bv64_asr1_two_mul xs.length (by omega)
    have hLt48 : xs.length < 2 ^ 48 := by omega
    prog_enter; prog_pure_n 10; prog_term; prog_term
    by_cases hGe3 : 3 ≤ xs.length
    · refine entails_ite_true (by rw [hSubLen, bv64_len_sgt2 hLt48]; simp [hGe3]) ?_
      -- B7: check == 3
      prog_enter; prog_pure_n 2; prog_term; prog_term
      by_cases hEq3 : xs.length = 3
      · refine entails_ite_true (by rw [hSubLen, bv64_len_eq hLt48 (by omega)]; simp [hEq3]) ?_
        exact wpIntrosort_B44_sort3 hEq3 hLast hPost
      · refine entails_ite_false (by rw [hSubLen, bv64_len_eq hLt48 (by omega)]; simp [hEq3]) ?_
        -- B8: check == 4
        prog_enter; prog_pure_n 2; prog_term; prog_term
        by_cases hEq4 : xs.length = 4
        · refine entails_ite_true (by rw [hSubLen, bv64_len_eq hLt48 (by omega)]; simp [hEq4]) ?_
          exact wpIntrosort_B48_sort4 hEq4 hLast hPost
        · refine entails_ite_false (by rw [hSubLen, bv64_len_eq hLt48 (by omega)]; simp [hEq4]) ?_
          -- B9: check == 5
          prog_enter; prog_pure_n 2; prog_term; prog_term
          by_cases hEq5 : xs.length = 5
          · refine entails_ite_true (by rw [hSubLen, bv64_len_eq hLt48 (by omega)]; simp [hEq5]) ?_
            exact wpIntrosort_B45_sort5 hEq5 hLast hPost
          · refine entails_ite_false (by rw [hSubLen, bv64_len_eq hLt48 (by omega)]; simp [hEq5]) ?_
            -- B10: check ≤ 23
            prog_enter; prog_pure_n 2; prog_term; prog_term
            by_cases hLe23 : xs.length ≤ 23
            · refine entails_ite_true (by rw [hSubLen, bv64_len_sle23 hLt48]; simp [hLe23]) ?_
              exact wpIntrosort_B50_insSort hLast hLm hSentLe hPost
            · refine entails_ite_false (by rw [hSubLen, bv64_len_sle23 hLt48]; simp [hLe23]) ?_
              have hGe24 : 24 ≤ xs.length := by omega
              -- B11: check depthCur == 0 (i.e. 1 - depthCur == 1)
              prog_enter; prog_pure_n 2; prog_term; prog_term
              cases depthCur with
              | zero =>
                refine entails_ite_true (by decide) ?_
                -- B61: check first == last (false since 24 ≤ xs.length) -> B62 (__partial_sort_impl) -> B64
                have hNeNil : xs ≠ [] := by intro h; simp [h] at hGe24
                refine Entails.trans
                  (sepConj_mono_left _ (ptsTo_u16List_va_bound_full first .full xs hNeNil)) ?_
                refine Entails.trans
                  (Q := ⌜first.toNat + 2 * xs.length ≤ 2 ^ 48⌝ ∗
                    (ptsTo first .full (u16ListBytes xs) ∗
                      (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F))
                  (by sep_perm) (pure_sepConj_elim_left fun hVa => ?_)
                have hNeFL : (first == last) = false := by
                  rw [hLast]
                  have h0 := bv64_ptr_eq_iff hVa (Nat.zero_le _) (Nat.le_refl xs.length)
                  simp only [Nat.mul_zero, BitVec.add_zero] at h0
                  rw [h0]; simp [show 0 ≠ xs.length by omega]
                prog_enter; prog_pure_n 1; prog_term; prog_term
                refine entails_ite_false hNeFL ?_
                -- B62: call sym3 cc4 [first, last, last]
                prog_enter; prog_pure_n 8
                refine wpOps_midCall (wpProgCallN_ext (A := arm64V4Arch)
                  (introsortProg_lookup_ne2 (s := 3) (by decide))
                  (hExt.2.2 xs)
                  (F := (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F)
                  ?_ ?_)
                · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, envGetList, envGet,
                    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                    matchGprList, stdPartialSortImplU16Spec, CallSpec.fn3, CallSpec.a64,
                    CallSpec.listGetD, AbiVal.as64, List.map, Val.as64]
                  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hLast⟩ (Entails.refl _))
                · intro rets
                  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, envGetList, envGet, List.map,
                    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                    matchGprList, stdPartialSortImplU16Spec, CallSpec.fn3, CallSpec.a64,
                    CallSpec.listGetD, AbiVal.as64]
                  refine Entails.trans (sepConj_mono_left _ matchGprList_1_elim) ?_
                  refine sepExists_sepConj_elim_left fun r0 => ?_
                  rw [sepConj_assoc]
                  refine pure_sepConj_elim_left fun hRets => ?_
                  subst hRets
                  dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                  refine sepExists_sepConj_elim_left fun sorted => ?_
                  rw [sepConj_assoc]
                  refine pure_sepConj_elim_left fun ⟨hPermS, hPWS, _⟩ => ?_
                  prog_term; prog_term
                  exact wpIntrosort_B64 (hPost sorted hPermS hPWS)
              | succ k =>
                have hDepthNe : (1#64 - BitVec.ofNat 64 (k + 1) == 1#64) = false := by
                  rw [bv64_depth_zero_eq (k + 1) hDepth64]; simp
                refine entails_ite_false hDepthNe ?_
                -- B12: pivot selection (B16 or B13->B14->B15), gives ys with ys.Perm xs
                rw [hSubLen]
                refine wpIntrosort_B12_pivot (F := (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F)
                  hGe24 hLast hLm fun ys hPermY => ?_
                have hLenY : ys.length = xs.length := hPermY.length_eq
                have hLastY : last = first + BitVec.ofNat 64 (2 * ys.length) := by rw [hLenY]; exact hLast
                -- Shared continuation for B18 (__bitset_partition -> B19/B20/B21/B41/B42)
                have hB18 : (ptsTo first .full (u16ListBytes ys) ∗
                    (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) ⊢
                    wpIntrosortBlk ext onExit d ab post 18
                      [.int .w64 first, .int .w64 last, .int .w64 lmVal,
                       .int .w64 1#64, .int .w64 ab0, .int .w64 (1#64 - BitVec.ofNat 64 (k + 1))] := by
                  prog_enter; prog_pure_n 7
                  refine wpOps_midCall (wpProgCallN_ext (A := arm64V4Arch)
                    (introsortProg_lookup_ne2 (s := 0) (by decide))
                    (hExt.1 ys)
                    (F := (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F)
                    ?_ ?_)
                  · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, envGetList, envGet,
                      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                      matchGprList, stdBitsetPartitionU16Spec, CallSpec.fn2_pair, CallSpec.a64,
                      CallSpec.listGetD, AbiVal.as64, List.map, Val.as64]
                    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hLastY, by omega⟩ (Entails.refl _))
                  · intro rets
                    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, envGetList, envGet, List.map,
                      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                      matchGprList, stdBitsetPartitionU16Spec, CallSpec.fn2_pair, CallSpec.a64,
                      CallSpec.listGetD, AbiVal.as64]
                    refine Entails.trans (sepConj_mono_left _ matchGprList_2_elim) ?_
                    refine sepExists_sepConj_elim_left fun r0 => ?_
                    refine sepExists_sepConj_elim_left fun r1 => ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun hRets => ?_
                    subst hRets
                    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                    refine sepExists_sepConj_elim_left fun zs => ?_
                    refine sepExists_sepConj_elim_left fun pIdx => ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun ⟨hPermZ, hpIdx, hR0, hPartL, hPartR⟩ => ?_
                    subst hR0
                    have hLenZ : zs.length = xs.length := hPermZ.length_eq.trans hLenY
                    have hPermZX : zs.Perm xs := hPermZ.trans hPermY
                    have hPart : IsPartitionedAt u16Lt zs pIdx :=
                      isPartitionedAt_of_bitset hpIdx hPartL hPartR
                    -- Split zs into (zsL, piv, zsR) via u16Array_split3
                    let zsL := zs.take pIdx
                    let piv := zs[pIdx]'hpIdx
                    let zsR := zs.drop (pIdx + 1)
                    have hLenL : zsL.length = pIdx := by simp [zsL]; omega
                    have hLenR : zsR.length = zs.length - (pIdx + 1) := by simp [zsR]
                    have hSplit3 : ptsTo first .full (u16ListBytes zs) =
                        ptsTo first .full (u16ListBytes zsL) ∗
                        ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                        ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes zsR) :=
                      u16Array_split3 first .full zs pIdx hpIdx (by omega)
                    rw [hSplit3]
                    -- Helper: join sorted leftS and rightS back into post []
                    have hJoinPost : ∀ leftS rightS : List (BitVec 16),
                        leftS.Perm zsL → leftS.Pairwise (· ≤ ·) →
                        rightS.Perm zsR → rightS.Pairwise (· ≤ ·) →
                        (ptsTo first .full (u16ListBytes leftS) ∗
                          ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                          ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes rightS) ∗
                          (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) ⊢
                          post [] := by
                      intro leftS rightS hPL hPWL hPR hPWR
                      have hLenLS : leftS.length = pIdx := hPL.length_eq.trans hLenL
                      have hLenRS : rightS.length = zs.length - (pIdx + 1) := hPR.length_eq.trans hLenR
                      have hJoin := introsort_rec_join strictWeakOrder_u16 hPermZX hPart
                        hPL ((sortedBy_u16_iff_pairwise_le leftS).mpr hPWL)
                        hPR ((sortedBy_u16_iff_pairwise_le rightS).mpr hPWR)
                      have hArr : ptsTo first .full (u16ListBytes leftS) ∗
                          ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                          ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes rightS) =
                          ptsTo first .full (u16ListBytes (leftS ++ piv :: rightS)) := by
                        rw [← hLenLS]
                        exact u16Array_join3 first .full leftS piv rightS (by omega)
                      refine Entails.trans
                        (Q := (ptsTo first .full (u16ListBytes leftS) ∗
                            ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                            ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes rightS)) ∗
                          ((if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F))
                        (by sep_perm) ?_
                      rw [hArr]
                      exact hPost _ hJoin.1 ((sortedBy_u16_iff_pairwise_le _).mp hJoin.2)
                    -- Shared B21 handler: recursive call on leftL, then B41 -> B2 -> B3 on rightR
                    have hB21 : ∀ leftL rightR : List (BitVec 16),
                        leftL.Perm zsL → rightR.Perm zsR →
                        (ptsTo first .full (u16ListBytes leftL) ∗
                          ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                          ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes rightR) ∗
                          (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) ⊢
                          wpIntrosortBlk ext onExit d ab post 21
                            [.int .w64 first, .int .w64 last, .int .w64 lmVal,
                             .int .w64 1#64, .int .w64 ab0,
                             .int .w64 (1#64 - BitVec.ofNat 64 (k + 1)),
                             .int .w64 (first + BitVec.ofNat 64 (2 * pIdx))] := by
                      intro leftL rightR hPL hPR
                      have hLenLL : leftL.length = pIdx := hPL.length_eq.trans hLenL
                      have hLenRR : rightR.length = zs.length - (pIdx + 1) := hPR.length_eq.trans hLenR
                      have hSentL : leftmost = false → ∀ x ∈ leftL, sentVal ≤ x := by
                        intro hlm x hx
                        have hxZ : x ∈ zs := List.mem_of_mem_take (hPL.subset hx)
                        exact hSentLe hlm x (hPermZX.subset hxZ)
                      prog_enter; prog_pure_n 13
                      -- Self-recursive call: call sym2 cc3 [first, pivotPtr, 0, k, lmVal & 1]
                      have hRecCall := hRec leftL first (first + BitVec.ofNat 64 (2 * pIdx)) 0#64
                        (BitVec.zeroExtend 64 (BitVec.truncate 32 lmVal &&& 1#32))
                        leftmost dqSent sentVal k
                        (ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                          ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes rightR) ∗ F)
                        (by omega) (by omega)
                        (by rw [hLenLL])
                        (by rw [bv64_zext_trunc32_and1_getLsbD0, hLm])
                        hSentL
                      rw [bv64_neg_depthState]
                      refine wpProgOps_call_depth_lemma (A := arm64V4Arch) (lm := .erased) (F := emp)
                        hRecCall (by change (_ ⊢ _ ∗ emp); sep_perm) fun retsRec => ?_
                      change (_ ∗ emp) ⊢ _
                      rw [sepConj_emp]
                      refine pure_sepConj_elim_left fun hRetsRec => ?_
                      subst hRetsRec
                      refine sepExists_elim fun leftS => ?_
                      refine pure_sepConj_elim_left fun ⟨hPLS, hPWLS⟩ => ?_
                      -- B21 tail -> B41 -> B2 -> B3 on rightR with sentinel piv at first + 2*pIdx
                      prog_pure_n 2; prog_term; prog_term
                      prog_enter; prog_pure_n 3; prog_term; prog_term
                      prog_enter; prog_pure_n 1; prog_term; prog_term
                      rw [bv64_neg_depthState, bv64_ptr_add2_o]
                      have hSentR : false = false → ∀ x ∈ rightR, piv ≤ x := by
                        intro _ x hx
                        have hxDrop : x ∈ zs.drop (pIdx + 1) := hPR.subset hx
                        exact (u16Lt_eq_false_iff_le piv x).mp (introsort_right_sentinel hPart x hxDrop)
                      have hLastR : last = (first + BitVec.ofNat 64 (2 * (pIdx + 1))) +
                          BitVec.ofNat 64 (2 * rightR.length) := by
                        rw [hLast, hLenRR, ← hLenZ]
                        exact bv64_last_sub_drop first (by omega)
                      refine Entails.trans
                        (Q := ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes rightR) ∗
                          ptsTo ((first + BitVec.ofNat 64 (2 * (pIdx + 1))) - 2#64) .full (Arm64.leBytes16 piv) ∗
                          (ptsTo first .full (u16ListBytes leftS) ∗
                            (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F))
                        (by rw [bv64_ptr_succ_sub2]; exact by sep_perm) ?_
                      refine ih rightR (first + BitVec.ofNat 64 (2 * (pIdx + 1))) last 0#64 ab0
                        false .full piv k
                        (ptsTo first .full (u16ListBytes leftS) ∗
                          (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F)
                        (by omega) (by omega) (by omega) hLastR (by decide) hSentR ?_
                      intro rightS hPRS hPWRS
                      simp only [Bool.false_eq_true, ite_false, bv64_ptr_succ_sub2]
                      refine Entails.trans (by sep_perm)
                        (hJoinPost leftS rightS (hPLS.trans hPL) hPWLS (hPRS.trans hPR) hPWRS)
                    -- Now branch in B18 on (r1 &&& 1 == 0)
                    prog_pure_n 6; prog_term; prog_term
                    cases hAlready : r1.getLsbD 0 with
                    | false =>
                      refine entails_ite_true (by rw [bv64_and1_getLsbD_o, hAlready]; decide) ?_
                      exact Entails.trans (by sep_perm) (hB21 zsL zsR (List.Perm.refl zsL) (List.Perm.refl zsR))
                    | true =>
                      refine entails_ite_false (by rw [bv64_and1_getLsbD_o, hAlready]; decide) ?_
                      -- B19: call __insertion_sort_incomplete on left (zsL) then right (zsR)
                      prog_enter; prog_pure_n 7
                      refine wpOps_midCall (wpProgCallN_ext (A := arm64V4Arch)
                        (introsortProg_lookup_ne2 (s := 1) (by decide))
                        (hExt.2.1 zsL)
                        (F := ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                          ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes zsR) ∗
                          (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F)
                        ?_ ?_)
                      · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, envGetList, envGet,
                          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                          matchGprList, stdInsertionSortIncompleteU16Spec, CallSpec.fn2, CallSpec.a64,
                          CallSpec.listGetD, AbiVal.as64, List.map, Val.as64]
                        refine Entails.trans (by sep_perm)
                          (sepConj_mono_left _ (pure_sepConj_intro_left (by rw [hLenL]) (Entails.refl _)))
                      · intro retsL
                        dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, envGetList, envGet, List.map,
                          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                          matchGprList, stdInsertionSortIncompleteU16Spec, CallSpec.fn2, CallSpec.a64,
                          CallSpec.listGetD, AbiVal.as64]
                        refine Entails.trans (sepConj_mono_left _ matchGprList_1_elim) ?_
                        refine sepExists_sepConj_elim_left fun rL => ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun hRetsL => ?_
                        subst hRetsL
                        dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                        refine sepExists_sepConj_elim_left fun zsL1 => ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun ⟨hPermL1, hSortL1⟩ => ?_
                        -- Second call in B19: __insertion_sort_incomplete on right (zsR)
                        prog_pure_n 13
                        have hLastR : last = (first + BitVec.ofNat 64 (2 * (pIdx + 1))) +
                            BitVec.ofNat 64 (2 * zsR.length) := by
                          rw [hLast, hLenR, ← hLenZ]
                          exact bv64_last_sub_drop first (by omega)
                        refine wpOps_midCall (wpProgCallN_ext (A := arm64V4Arch)
                          (introsortProg_lookup_ne2 (s := 1) (by decide))
                          (hExt.2.1 zsR)
                          (F := ptsTo first .full (u16ListBytes zsL1) ∗
                            ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                            (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F)
                          ?_ ?_)
                        · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, envGetList, envGet,
                            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                            matchGprList, stdInsertionSortIncompleteU16Spec, CallSpec.fn2, CallSpec.a64,
                            CallSpec.listGetD, AbiVal.as64, List.map, Val.as64]
                          rw [bv64_ptr_add2_o]
                          refine Entails.trans (by sep_perm)
                            (sepConj_mono_left _ (pure_sepConj_intro_left hLastR (Entails.refl _)))
                        · intro retsR
                          dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, envGetList, envGet, List.map,
                            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                            matchGprList, stdInsertionSortIncompleteU16Spec, CallSpec.fn2, CallSpec.a64,
                            CallSpec.listGetD, AbiVal.as64]
                          rw [bv64_ptr_add2_o]
                          refine Entails.trans (sepConj_mono_left _ matchGprList_1_elim) ?_
                          refine sepExists_sepConj_elim_left fun rR => ?_
                          rw [sepConj_assoc]
                          refine pure_sepConj_elim_left fun hRetsR => ?_
                          subst hRetsR
                          dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                          refine sepExists_sepConj_elim_left fun zsR1 => ?_
                          rw [sepConj_assoc]
                          refine pure_sepConj_elim_left fun ⟨hPermR1, hSortR1⟩ => ?_
                          prog_pure_n 4; prog_term; prog_term
                          cases hrR : rR.getLsbD 0 with
                          | true =>
                            -- Right half is sorted! Branch to B42
                            refine entails_ite_true (by rw [bv64_and1_getLsbD_o, hrR]; decide) ?_
                            have hRightSorted : zsR1.Pairwise (· ≤ ·) := hSortR1 hrR
                            prog_enter; prog_pure_n 8; prog_term; prog_term
                            cases hrL : rL.getLsbD 0 with
                            | true =>
                              -- Both halves sorted! B42 -> B43 -> B64
                              refine entails_ite_false (by
                                rw [bv64_and1_getLsbD_o, bv64_zext_trunc32_getLsbD0, hrL]; decide) ?_
                              prog_enter; prog_term; prog_term
                              exact wpIntrosort_B64
                                (Entails.trans (by sep_perm)
                                  (hJoinPost zsL1 zsR1 hPermL1 (hSortL1 hrL) hPermR1 hRightSorted))
                            | false =>
                              -- Right sorted, left NOT sorted: B42 -> B1 -> B2 -> B3 on zsL1
                              refine entails_ite_true (by
                                rw [bv64_and1_getLsbD_o, bv64_zext_trunc32_getLsbD0, hrL]; decide) ?_
                              prog_enter; prog_pure_n 2; prog_term; prog_term
                              prog_enter; prog_pure_n 1; prog_term; prog_term
                              rw [bv64_neg_depthState]
                              have hLenL1 : zsL1.length = pIdx := hPermL1.length_eq.trans hLenL
                              have hSentL1 : leftmost = false → ∀ x ∈ zsL1, sentVal ≤ x := by
                                intro hlm x hx
                                exact hSentLe hlm x (hPermZX.subset (List.mem_of_mem_take (hPermL1.subset hx)))
                              refine Entails.trans
                                (Q := ptsTo first .full (u16ListBytes zsL1) ∗
                                  (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗
                                  (ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                                    ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes zsR1) ∗ F))
                                (by sep_perm) ?_
                              refine ih zsL1 first (first + BitVec.ofNat 64 (2 * pIdx)) lmVal ab0
                                leftmost dqSent sentVal k
                                (ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗
                                  ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes zsR1) ∗ F)
                                (by omega) (by omega) (by omega) (by rw [hLenL1]) hLm hSentL1 ?_
                              intro leftS hPLS hPWLS
                              exact Entails.trans (by sep_perm)
                                (hJoinPost leftS zsR1 (hPLS.trans hPermL1) hPWLS hPermR1 hRightSorted)
                          | false =>
                            -- Right half NOT sorted! Branch to B20
                            refine entails_ite_false (by rw [bv64_and1_getLsbD_o, hrR]; decide) ?_
                            prog_enter; prog_pure_n 6; prog_term; prog_term
                            cases hrL : rL.getLsbD 0 with
                            | true =>
                              -- Left sorted, right NOT sorted: B20 -> B3 on zsR1 (with lmVal preserved!)
                              refine entails_ite_true (by
                                rw [bv64_and1_getLsbD_o, bv64_zext_trunc32_getLsbD0, hrL]; decide) ?_
                              rw [bv64_depthState_add1]
                              have hLeftSorted : zsL1.Pairwise (· ≤ ·) := hSortL1 hrL
                              have hLenR1 : zsR1.length = zs.length - (pIdx + 1) := hPermR1.length_eq.trans hLenR
                              have hLastR1 : last = (first + BitVec.ofNat 64 (2 * (pIdx + 1))) +
                                  BitVec.ofNat 64 (2 * zsR1.length) := by
                                rw [hLast, hLenR1, ← hLenZ]; exact bv64_last_sub_drop first (by omega)
                              cases leftmost with
                              | true =>
                                simp only [ite_true] at hJoinPost ⊢
                                refine Entails.trans
                                  (Q := ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes zsR1) ∗
                                    emp ∗
                                    (ptsTo first .full (u16ListBytes zsL1) ∗
                                      ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗ F))
                                  (by sep_perm) ?_
                                refine ih zsR1 (first + BitVec.ofNat 64 (2 * (pIdx + 1))) last lmVal ab0
                                  true .full piv k
                                  (ptsTo first .full (u16ListBytes zsL1) ∗
                                    ptsTo (first + BitVec.ofNat 64 (2 * pIdx)) .full (Arm64.leBytes16 piv) ∗ F)
                                  (by omega) (by omega) (by omega) hLastR1 hLm (fun h => by cases h) ?_
                                intro rightS hPRS hPWRS
                                exact Entails.trans (by sep_perm)
                                  (hJoinPost zsL1 rightS hPermL1 hLeftSorted (hPRS.trans hPermR1) hPWRS)
                              | false =>
                                simp only [Bool.false_eq_true, ite_false] at hJoinPost ⊢
                                have hSentR1 : false = false → ∀ x ∈ zsR1, piv ≤ x := by
                                  intro _ x hx
                                  exact (u16Lt_eq_false_iff_le piv x).mp
                                    (introsort_right_sentinel hPart x (hPermR1.subset hx))
                                refine Entails.trans
                                  (Q := ptsTo (first + BitVec.ofNat 64 (2 * (pIdx + 1))) .full (u16ListBytes zsR1) ∗
                                    ptsTo ((first + BitVec.ofNat 64 (2 * (pIdx + 1))) - 2#64) .full (Arm64.leBytes16 piv) ∗
                                    (ptsTo first .full (u16ListBytes zsL1) ∗
                                      ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F))
                                  (by rw [bv64_ptr_succ_sub2]; exact by sep_perm) ?_
                                refine ih zsR1 (first + BitVec.ofNat 64 (2 * (pIdx + 1))) last lmVal ab0
                                  false .full piv k
                                  (ptsTo first .full (u16ListBytes zsL1) ∗
                                    ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F)
                                  (by omega) (by omega) (by omega) hLastR1 hLm hSentR1 ?_
                                intro rightS hPRS hPWRS
                                simp only [Bool.false_eq_true, ite_false, bv64_ptr_succ_sub2]
                                exact Entails.trans (by sep_perm)
                                  (hJoinPost zsL1 rightS hPermL1 hLeftSorted (hPRS.trans hPermR1) hPWRS)
                            | false =>
                              -- Neither half sorted! B20 -> B21
                              refine entails_ite_false (by
                                rw [bv64_and1_getLsbD_o, bv64_zext_trunc32_getLsbD0, hrL]; decide) ?_
                              exact Entails.trans (by sep_perm) (hB21 zsL1 zsR1 hPermL1 hPermR1)
                -- Dispatch from B12's output (leftmost = true -> B18, leftmost = false -> B17)
                cases leftmost with
                | true =>
                  simp only [ite_true] at hB18 ⊢
                  exact hB18
                | false =>
                  simp only [Bool.false_eq_true, ite_false] at hB18 hPost ⊢
                  have hSentY : ∀ x ∈ ys, sentVal ≤ x := fun x hx =>
                    hSentLe rfl x (hPermY.subset hx)
                  refine wpIntrosort_B17_equalPivot (by omega) hLastY hSentY hB18
                    fun zs kEq hPermZ hk1 hkN hEqL hGtR => ?_
                  -- B41 -> B2 -> B3 on zs.drop kEq with sentinel zs[kEq - 1] = sentVal!
                  have hLenZ : zs.length = xs.length := hPermZ.length_eq.trans hLenY
                  have hPermZX : zs.Perm xs := hPermZ.trans hPermY
                  prog_enter; prog_pure_n 3; prog_term; prog_term
                  prog_enter; prog_pure_n 1; prog_term; prog_term
                  rw [bv64_neg_depthState]
                  -- Split zs at kEq, and split zs.take kEq at kEq - 1 to expose sentinel at first + 2*(kEq - 1)!
                  let zsL := zs.take kEq
                  let zsR := zs.drop kEq
                  have hLenL : zsL.length = kEq := by simp [zsL]; omega
                  have hLenR : zsR.length = zs.length - kEq := by simp [zsR]
                  have hSplitAt : ptsTo first .full (u16ListBytes zs) =
                      ptsTo first .full (u16ListBytes zsL) ∗
                      ptsTo (first + BitVec.ofNat 64 (2 * kEq)) .full (u16ListBytes zsR) :=
                    u16Array_split_at first .full zs kEq hkN (by omega)
                  have hLastElem : zsL[kEq - 1]'(by omega) = sentVal := by
                    simp only [zsL, List.getElem_take]
                    exact hEqL (kEq - 1) (by omega) (by omega)
                  have hSplitL : ptsTo first .full (u16ListBytes zsL) =
                      ptsTo first .full (u16ListBytes (zsL.take (kEq - 1))) ∗
                      ptsTo (first + BitVec.ofNat 64 (2 * (kEq - 1))) .full (Arm64.leBytes16 sentVal) := by
                    have h1 := u16Array_split_at first .full zsL (kEq - 1) (by omega) (by omega)
                    have hDrop1 : zsL.drop (kEq - 1) = [sentVal] := by
                      have hd := List.drop_eq_getElem_cons (l := zsL) (i := kEq - 1) (by omega)
                      have hNil' : zsL.drop (kEq - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
                      rw [hd, hLastElem, hNil']
                    rw [hDrop1, u16ListBytes_cons, u16ListBytes_nil, List.append_nil] at h1
                    exact h1
                  rw [hSplitAt, hSplitL]
                  have hLastR : last = (first + BitVec.ofNat 64 (2 * kEq)) +
                      BitVec.ofNat 64 (2 * zsR.length) := by
                    rw [hLast, hLenR, ← hLenZ]; exact bv64_last_sub_drop first hkN
                  have hSentR : false = false → ∀ x ∈ zsR, sentVal ≤ x := by
                    intro _ x hx
                    rw [List.mem_iff_getElem] at hx
                    rcases hx with ⟨j, hj, rfl⟩
                    simp only [zsR, List.getElem_drop]
                    exact BitVec.le_of_lt (hGtR (kEq + j) (by omega) (by omega))
                  refine Entails.trans
                    (Q := ptsTo (first + BitVec.ofNat 64 (2 * kEq)) .full (u16ListBytes zsR) ∗
                      ptsTo ((first + BitVec.ofNat 64 (2 * kEq)) - 2#64) .full (Arm64.leBytes16 sentVal) ∗
                      (ptsTo first .full (u16ListBytes (zsL.take (kEq - 1))) ∗
                        ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F))
                    (by rw [bv64_ptr_sub2_of_add hk1]; exact by sep_perm) ?_
                  refine ih zsR (first + BitVec.ofNat 64 (2 * kEq)) last 0#64 ab0
                    false .full sentVal k
                    (ptsTo first .full (u16ListBytes (zsL.take (kEq - 1))) ∗
                      ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F)
                    (by omega) (by omega) (by omega) hLastR (by decide) hSentR ?_
                  intro rightS hPRS hPWRS
                  simp only [Bool.false_eq_true, ite_false, bv64_ptr_sub2_of_add hk1]
                  have hJoinEq : ptsTo first .full (u16ListBytes (zsL.take (kEq - 1))) ∗
                      ptsTo (first + BitVec.ofNat 64 (2 * (kEq - 1))) .full (Arm64.leBytes16 sentVal) ∗
                      ptsTo (first + BitVec.ofNat 64 (2 * kEq)) .full (u16ListBytes rightS) =
                      ptsTo first .full (u16ListBytes (zsL ++ rightS)) := by
                    have h1 : ptsTo first .full (u16ListBytes (zsL.take (kEq - 1))) ∗
                        ptsTo (first + BitVec.ofNat 64 (2 * (kEq - 1))) .full (Arm64.leBytes16 sentVal) =
                        ptsTo first .full (u16ListBytes zsL) := hSplitL.symm
                    have h2 := u16Array_join2 first .full zsL rightS
                      (by rw [hLenL, hPRS.length_eq, hLenR]; omega)
                    rw [hLenL] at h2
                    rw [← h2, ← h1, sepConj_assoc]
                  have hPermFin : (zsL ++ rightS).Perm xs := by
                    have h1 : (zsL ++ rightS).Perm (zsL ++ zsR) := List.Perm.append_left zsL hPRS
                    have h2 : zsL ++ zsR = zs := List.take_append_drop kEq zs
                    rw [h2] at h1
                    exact h1.trans hPermZX
                  have hSortFin : (zsL ++ rightS).Pairwise (· ≤ ·) := by
                    rw [← sortedBy_u16_iff_pairwise_le]
                    refine sortedBy_of_equal_pivot_join strictWeakOrder_u16 (pivot := sentVal)
                      (k := kEq) (by simp [hLenL]) ?_ ?_ ?_
                    · intro idx hidx hlt
                      have hVal : (zsL ++ rightS)[idx]'hidx = sentVal := by
                        rw [List.getElem_append_left (by omega)]
                        simp only [zsL, List.getElem_take]
                        exact hEqL idx (by omega) hlt
                      rw [hVal]; exact ⟨strictWeakOrder_u16.irrefl _, strictWeakOrder_u16.irrefl _⟩
                    · intro idx hidx hge
                      have hMem : (zsL ++ rightS)[idx]'hidx ∈ rightS := by
                        rw [List.getElem_append_right (by omega)]
                        exact List.getElem_mem _
                      exact (u16Lt_eq_false_iff_le sentVal _).mpr (hSentR rfl _ (hPRS.subset hMem))
                    · have hDr : (zsL ++ rightS).drop kEq = rightS := by
                        simp [hLenL]
                      rw [hDr]
                      exact (sortedBy_u16_iff_pairwise_le rightS).mpr hPWRS
                  refine Entails.trans
                    (Q := (ptsTo first .full (u16ListBytes (zsL.take (kEq - 1))) ∗
                        ptsTo (first + BitVec.ofNat 64 (2 * (kEq - 1))) .full (Arm64.leBytes16 sentVal) ∗
                        ptsTo (first + BitVec.ofNat 64 (2 * kEq)) .full (u16ListBytes rightS)) ∗
                      (ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal) ∗ F))
                    (by sep_perm) ?_
                  rw [hJoinEq]
                  exact hPost (zsL ++ rightS) hPermFin hSortFin
    · -- xs.length ≤ 2
      refine entails_ite_false (by rw [hSubLen, bv64_len_sgt2 hLt48]; simp [hGe3]) ?_
      prog_enter; prog_term; prog_term
      by_cases hGe2 : 2 ≤ xs.length
      · refine entails_ite_true (by rw [hSubLen, bv64_len_uge2 hLt48]; simp [hGe2]) ?_
        have hEq2 : xs.length = 2 := by omega
        -- B5 -> B6 -> B46 (sort2)
        prog_enter; prog_pure_n 2; prog_term; prog_term
        refine entails_ite_false (by rw [hSubLen, hEq2]; decide) ?_
        prog_enter; prog_term; prog_term
        exact wpIntrosort_B46_sort2 hEq2 hLast hPost
      · refine entails_ite_false (by rw [hSubLen, bv64_len_uge2 hLt48]; simp [hGe2]) ?_
        have hPW : xs.Pairwise (· ≤ ·) := by
          rcases xs with _ | ⟨a, _ | _⟩ <;> simp at hGe2 ⊢
        exact wpIntrosort_B64 (hPost xs (List.Perm.refl xs) hPW)

/-! ## 3. Depth-Indexed Self-Recursive `wpProgCallN` Theorem -/

/-- Single-level step from recursive hypothesis `hRec` to `wpProgCallN` at depth `d + 1`. -/
private theorem wpProgCallN_introsort_step
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    (hExt : IntrosortExtCalls ext) (d : Nat)
    (hRec : ∀ (xs' : List (BitVec 16)) (first' last' comp' lmVal' : BitVec 64)
      (leftmost' : Bool) (dqSent' : Dfrac) (sentVal' : BitVec 16)
      (depth' : Nat) (F' : SepProp),
      depth' < d → depth' < 2 ^ 64 →
      last' = first' + BitVec.ofNat 64 (2 * xs'.length) →
      lmVal'.getLsbD 0 = leftmost' →
      (leftmost' = false → ∀ x ∈ xs', sentVal' ≤ x) →
      (ptsTo first' .full (u16ListBytes xs') ∗
        (if leftmost' then emp else ptsTo (first' - 2#64) dqSent' (Arm64.leBytes16 sentVal')) ∗ F') ⊢
        wpProgCallN arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o) d 2 3
          [.int .w64 first', .int .w64 last', .int .w64 comp',
           .int .w64 (BitVec.ofNat 64 depth'), .int .w64 lmVal']
          (fun rets =>
            ⌜rets = []⌝ ∗ ∃ₛ sorted : List (BitVec 16),
              ⌜sorted.Perm xs' ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
              ptsTo first' .full (u16ListBytes sorted) ∗
              (if leftmost' then emp else ptsTo (first' - 2#64) dqSent' (Arm64.leBytes16 sentVal')) ∗ F'))
    (xs : List (BitVec 16)) (first last comp lmVal : BitVec 64)
    (leftmost : Bool) (dqSent : Dfrac) (sentVal : BitVec 16)
    (depthCur : Nat) (F : SepProp)
    (hD : depthCur ≤ d) (hD64 : depthCur < 2 ^ 64)
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hSentLe : leftmost = false → ∀ x ∈ xs, sentVal ≤ x) :
    (ptsTo first .full (u16ListBytes xs) ∗
      (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) ⊢
      wpProgCallN arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) (d + 1) 2 3
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 (BitVec.ofNat 64 depthCur), .int .w64 lmVal]
        (fun rets =>
          ⌜rets = []⌝ ∗ ∃ₛ sorted : List (BitVec 16),
            ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
            ptsTo first .full (u16ListBytes sorted) ∗
            (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) := by
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [12, 1, 3]
  -- B0: store 1-byte comp at ab 0 + 12, jump B0 -> B1 -> B2 -> B3
  prog_enter; prog_pure_n 11
  prog_store
  prog_term; prog_term
  prog_enter; prog_pure_n 2; prog_term; prog_term
  prog_enter; prog_pure_n 1; prog_term; prog_term
  have hLm' : (BitVec.zeroExtend 64 (BitVec.truncate 32 lmVal)).getLsbD 0 = leftmost := by
    rw [bv64_zext_trunc32_getLsbD0, hLm]
  let F_alloca : SepProp :=
    F ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 12 ∗
      ptsTo (ab 0 + 12#64) .full (Val.encodeLE MemW.w8 (Val.int W.w8 (BitVec.truncate 8 comp))) ∗
      ptsToUninit (ab 0 + 13#64) 3
  refine Entails.trans
    (Q := ptsTo first .full (u16ListBytes xs) ∗
      (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F_alloca)
    (by dsimp only [F_alloca]; sep_perm) ?_
  refine wpIntrosort_B3_loop hExt hRec
    xs.length xs first last (BitVec.zeroExtend 64 (BitVec.truncate 32 lmVal)) (ab 0 + 16#64)
    leftmost dqSent sentVal depthCur F_alloca
    (Nat.le_refl _) hD hD64 hLast hLm' hSentLe ?_
  intro sorted hPermS hPWS
  dsimp only [F_alloca]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ sorted)
  exact pure_sepConj_intro_left ⟨hPermS, hPWS⟩ (by sep_perm)

/-- Depth-indexed `wpProgCallN` soundness for `stdIntrosortU16_l2` over `introsortProg`. -/
theorem wpProgCallN_introsort
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    (hExt : IntrosortExtCalls ext) (d : Nat) :
    ∀ (xs : List (BitVec 16)) (first last comp lmVal : BitVec 64)
      (leftmost : Bool) (dqSent : Dfrac) (sentVal : BitVec 16)
      (depthCur : Nat) (F : SepProp),
      depthCur ≤ d → depthCur < 2 ^ 64 →
      last = first + BitVec.ofNat 64 (2 * xs.length) →
      lmVal.getLsbD 0 = leftmost →
      (leftmost = false → ∀ x ∈ xs, sentVal ≤ x) →
      (ptsTo first .full (u16ListBytes xs) ∗
        (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) ⊢
        wpProgCallN arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o) (d + 1) 2 3
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 (BitVec.ofNat 64 depthCur), .int .w64 lmVal]
          (fun rets =>
            ⌜rets = []⌝ ∗ ∃ₛ sorted : List (BitVec 16),
              ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
              ptsTo first .full (u16ListBytes sorted) ∗
              (if leftmost then emp else ptsTo (first - 2#64) dqSent (Arm64.leBytes16 sentVal)) ∗ F) := by
  induction d with
  | zero =>
    exact wpProgCallN_introsort_step hExt 0 (fun _ _ _ _ _ _ _ _ _ _ hlt => by omega)
  | succ d' ih =>
    exact wpProgCallN_introsort_step hExt (d' + 1)
      (fun xs' first' last' comp' lmVal' leftmost' dqSent' sentVal' depth' F' hlt =>
        ih xs' first' last' comp' lmVal' leftmost' dqSent' sentVal' depth' F' (by omega))

end VerifiedLibraries.Libcxx.Sort
