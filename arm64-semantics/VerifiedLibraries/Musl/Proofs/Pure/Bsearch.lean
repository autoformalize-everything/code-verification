/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Binary-Search Model (`VerifiedLibraries.Musl.Proofs.Pure.Bsearch`)

ISA-free pure specification model and lemmas for Zig/musl `bsearch`:
- `bsearchOrdRank`: total rank on `Ordering` (`.lt ↦ 0`, `.eq ↦ 1`, `.gt ↦ 2`)
- `pureBsearchOrd`: midpoint binary search over `[lo, hi)` given a comparator oracle `cmpOrd`
- `bsearchResPtr`: result pointer (`0#64` on `none`, `base + idx * size` on `some idx`)
- Soundness (`pureBsearchOrd_some_spec`) and completeness under antitonicity (`pureBsearchOrd_none_spec`)

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-- Total rank on `Ordering` (`.lt ↦ 0`, `.eq ↦ 1`, `.gt ↦ 2`). -/
@[expose] def bsearchOrdRank : Ordering → Nat
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- Pure midpoint binary search over `[lo, hi)` matching Zig/musl `bsearch` (`mid = lo + (hi - lo) / 2`).
    `cmpOrd mid` represents `compar(key, base + mid * size)`:
    - `.gt` (`> 0`): key is greater than element at `mid`, recurse on `[mid + 1, hi)`
    - `.lt` (`< 0`): key is less than element at `mid`, recurse on `[lo, mid)`
    - `.eq` (`= 0`): found at `mid`. -/
@[expose] def pureBsearchOrd (cmpOrd : Nat → Ordering) (lo hi : Nat) : Option Nat :=
  if _ : lo < hi then
    let mid := lo + (hi - lo) / 2
    match cmpOrd mid with
    | .gt => pureBsearchOrd cmpOrd (mid + 1) hi
    | .lt => pureBsearchOrd cmpOrd lo mid
    | .eq => some mid
  else none
termination_by hi - lo
decreasing_by all_goals omega

/-- Pointer returned by `bsearch`: `0#64` on miss, `base + idx * size` on hit at `idx`. -/
@[expose] def bsearchResPtr (base : BitVec 64) (size : Nat) (res : Option Nat) : BitVec 64 :=
  res.casesOn 0#64 (fun idx => base + BitVec.ofNat 64 (idx * size))

theorem pureBsearchOrd_of_ge (cmpOrd : Nat → Ordering) {lo hi : Nat} (h : hi ≤ lo) :
    pureBsearchOrd cmpOrd lo hi = none := by
  unfold pureBsearchOrd
  have hnot : ¬(lo < hi) := by omega
  simp [hnot]

theorem pureBsearchOrd_step_eq (cmpOrd : Nat → Ordering) {lo hi : Nat} (hlt : lo < hi)
    (heq : cmpOrd (lo + (hi - lo) / 2) = .eq) :
    pureBsearchOrd cmpOrd lo hi = some (lo + (hi - lo) / 2) := by
  unfold pureBsearchOrd
  simp [hlt, heq]

theorem pureBsearchOrd_step_lt (cmpOrd : Nat → Ordering) {lo hi : Nat} (hlt : lo < hi)
    (hltc : cmpOrd (lo + (hi - lo) / 2) = .lt) :
    pureBsearchOrd cmpOrd lo hi = pureBsearchOrd cmpOrd lo (lo + (hi - lo) / 2) := by
  conv => lhs; unfold pureBsearchOrd
  simp [hlt, hltc]

theorem pureBsearchOrd_step_gt (cmpOrd : Nat → Ordering) {lo hi : Nat} (hlt : lo < hi)
    (hgtc : cmpOrd (lo + (hi - lo) / 2) = .gt) :
    pureBsearchOrd cmpOrd lo hi = pureBsearchOrd cmpOrd (lo + (hi - lo) / 2 + 1) hi := by
  conv => lhs; unfold pureBsearchOrd
  simp [hlt, hgtc]

theorem pureBsearchOrd_some_spec (cmpOrd : Nat → Ordering) (lo hi idx : Nat)
    (h : pureBsearchOrd cmpOrd lo hi = some idx) :
    lo ≤ idx ∧ idx < hi ∧ cmpOrd idx = .eq := by
  unfold pureBsearchOrd at h
  split at h
  · dsimp only at h
    rcases hcmp : cmpOrd (lo + (hi - lo) / 2) with _ | _ | _ <;> rw [hcmp] at h
    · obtain ⟨h1, _, h3⟩ := pureBsearchOrd_some_spec cmpOrd lo (lo + (hi - lo) / 2) idx h
      exact ⟨h1, by omega, h3⟩
    · injection h with hidx; subst hidx; exact ⟨by omega, by omega, hcmp⟩
    · obtain ⟨_, h2, h3⟩ := pureBsearchOrd_some_spec cmpOrd (lo + (hi - lo) / 2 + 1) hi idx h
      exact ⟨by omega, h2, h3⟩
  · nomatch h
termination_by hi - lo
decreasing_by all_goals omega

theorem pureBsearchOrd_none_spec {nmemb : Nat} {cmpOrd : Nat → Ordering}
    (hanti : ∀ i j, i ≤ j → j < nmemb → bsearchOrdRank (cmpOrd j) ≤ bsearchOrdRank (cmpOrd i))
    (lo hi : Nat) (hhi : hi ≤ nmemb)
    (hnone : pureBsearchOrd cmpOrd lo hi = none) :
    ∀ k, lo ≤ k → k < hi → cmpOrd k ≠ .eq := by
  intro k hklo hkhi
  unfold pureBsearchOrd at hnone
  split at hnone
  · dsimp only at hnone
    let mid := lo + (hi - lo) / 2
    rcases hcmp : cmpOrd mid with _ | _ | _ <;> rw [hcmp] at hnone
    · by_cases hk : k < mid
      · exact pureBsearchOrd_none_spec hanti lo mid (by omega) hnone k hklo hk
      · intro heq
        have hle := hanti mid k (by omega) (by omega)
        simp [bsearchOrdRank, hcmp, heq] at hle
    · nomatch hnone
    · by_cases hk : mid + 1 ≤ k
      · exact pureBsearchOrd_none_spec hanti (mid + 1) hi hhi hnone k hk hkhi
      · intro heq
        have hle := hanti k mid (by omega) (by omega)
        simp [bsearchOrdRank, hcmp, heq] at hle
  · omega
termination_by hi - lo
decreasing_by all_goals omega

theorem bv32_ushiftRight31_eq_slt (x : BitVec 32) :
    x >>> 31 = (if x.slt 0#32 then 1#32 else 0#32) := by
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : 2 ^ 31 ≤ x.toNat <;> simp [h] <;> omega

end

end VerifiedLibraries.Musl.Pure
