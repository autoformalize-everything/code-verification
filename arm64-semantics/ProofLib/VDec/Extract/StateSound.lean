/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.State
public import ProofLib.VDec.Extract.Sound
public import ProofLib.VDec.Extract.StateSoundW
import ProofLib.Sep.Tactics

/-!
# Once-and-for-All Soundness of `VDec.Extract.State` (`VDec.Extract.StateSound`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Instantiates the world-parametric soundness theorems of `VDec.Extract.StateSoundW`
  at `arm64VDecWorld` (`AtomSep.SepProp`), connecting `evalStateOps`, `evalStateFuel`, and
  `evalState` directly to `VDec.IR.wpOps` and `VDec.IR.IRReaches`.
-/

public section

set_option autoImplicit false

namespace VDec.Extract

open Arm64 AtomSep VDec.IR

/-! ## Read-Write Region Ownership Predicates -/

/-- Byte-by-byte exclusive ownership of a possibly partially initialized buffer:
    `some b` owns `ptsTo base .full [b]`, while `none` owns `ptsToUninit base 1`. -/
@[expose] def rwBytesOwnAux (base : BitVec 64) : List (Option (BitVec 8)) → SepProp
  | [] => emp
  | some b :: rest => ptsTo base .full [b] ∗ rwBytesOwnAux (base + 1#64) rest
  | none :: rest => ptsToUninit base 1 ∗ rwBytesOwnAux (base + 1#64) rest

/-- Exclusive ownership of a read-write byte buffer carrying its 64-bit address-space length bound. -/
@[expose] def rwBytesOwn (base : BitVec 64) (obs : List (Option (BitVec 8))) : SepProp :=
  ⌜obs.length ≤ 2 ^ 64⌝ ∗ rwBytesOwnAux base obs

/-- Separating conjunction of read-write region ownership over a list of `RWRegion`s. -/
@[expose] def rwRegionsOwn : List RWRegion → SepProp
  | [] => emp
  | (base, obs) :: rest => rwBytesOwn base obs ∗ rwRegionsOwn rest

theorem rwBytesOwnAuxW_arm64_eq (base : BitVec 64) (obs : List (Option (BitVec 8))) :
    rwBytesOwnAuxW arm64VDecWorld base obs = rwBytesOwnAux base obs := by
  induction obs generalizing base with
  | nil => rfl
  | cons ob rest ih =>
      cases ob with
      | some b => simp only [rwBytesOwnAuxW, rwBytesOwnAux, ih]; rfl
      | none => simp only [rwBytesOwnAuxW, rwBytesOwnAux, ih]; rfl

theorem rwBytesOwnW_arm64_eq (base : BitVec 64) (obs : List (Option (BitVec 8))) :
    rwBytesOwnW arm64VDecWorld base obs = rwBytesOwn base obs := by
  simp only [rwBytesOwnW, rwBytesOwn, rwBytesOwnAuxW_arm64_eq]; rfl

theorem rwRegionsOwnW_arm64_eq (rw : List RWRegion) :
    rwRegionsOwnW arm64VDecWorld rw = rwRegionsOwn rw := by
  induction rw with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      simp only [rwRegionsOwnW, rwRegionsOwn, rwBytesOwnW_arm64_eq, ih]; rfl

/-- 128-bit little-endian encode-after-decode round-trip on an exact 16-byte list. -/
protected theorem _root_.Arm64.leBytes128_word128OfBytesLE {bs : List (BitVec 8)}
    (h : bs.length = 16) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ bs.length),
      List.drop_zero, List.take_of_length_le (by omega)]

/-! ## Bridge Lemmas (`rwBytesOwn` ↔ `ptsTo` / `ptsToUninit`) -/

theorem rwBytesOwnAux_append (base : BitVec 64) (obs1 obs2 : List (Option (BitVec 8))) :
    rwBytesOwnAux base (obs1 ++ obs2) =
      (rwBytesOwnAux base obs1 ∗ rwBytesOwnAux (base + BitVec.ofNat 64 obs1.length) obs2) := by
  have h := rwBytesOwnAuxW_append arm64VDecWorld base obs1 obs2
  rwa [rwBytesOwnAuxW_arm64_eq, rwBytesOwnAuxW_arm64_eq, rwBytesOwnAuxW_arm64_eq] at h

theorem rwBytesOwn_append {base : BitVec 64} {obs1 obs2 : List (Option (BitVec 8))}
    (h : obs1.length + obs2.length ≤ 2 ^ 64) :
    rwBytesOwn base (obs1 ++ obs2) =
      (rwBytesOwn base obs1 ∗ rwBytesOwn (base + BitVec.ofNat 64 obs1.length) obs2) := by
  have h' := rwBytesOwnW_append (W := arm64VDecWorld) (base := base) h
  rwa [rwBytesOwnW_arm64_eq, rwBytesOwnW_arm64_eq, rwBytesOwnW_arm64_eq] at h'

theorem ptsTo_to_rwBytesOwn (base : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo base .full bs ⊢ rwBytesOwn base (bs.map some) := by
  have h := ptsTo_to_rwBytesOwnW arm64VDecWorld base bs
  rwa [rwBytesOwnW_arm64_eq] at h

theorem rwBytesOwn_to_ptsTo (base : BitVec 64) (bs : List (BitVec 8)) :
    rwBytesOwn base (bs.map some) ⊢ ptsTo base .full bs := by
  have h := rwBytesOwnW_to_ptsTo arm64VDecWorld base bs
  rwa [rwBytesOwnW_arm64_eq] at h

theorem ptsToUninit_to_rwBytesOwn (base : BitVec 64) (len : Nat) :
    ptsToUninit base len ⊢ rwBytesOwn base (List.replicate len none) := by
  have h := ptsToUninit_to_rwBytesOwnW arm64VDecWorld base len
  rwa [rwBytesOwnW_arm64_eq] at h

theorem rwBytesOwn_to_ptsToUninit_exact (base : BitVec 64) (len : Nat) :
    rwBytesOwn base (List.replicate len none) ⊢ ptsToUninit base len := by
  have h := rwBytesOwnW_to_ptsToUninit_exact arm64VDecWorld base len
  rwa [rwBytesOwnW_arm64_eq] at h

theorem rwBytesOwn_to_ptsToUninit (base : BitVec 64) (obs : List (Option (BitVec 8))) :
    rwBytesOwn base obs ⊢ |==> ptsToUninit base obs.length := by
  have h := rwBytesOwnW_to_ptsToUninit arm64VDecWorld base obs
  rwa [rwBytesOwnW_arm64_eq] at h

/-- Non-empty `rwBytesOwn` entails the canonical user virtual-address bound. -/
theorem rwBytesOwn_va_bound {base : BitVec 64} {obs : List (Option (BitVec 8))}
    (hpos : 0 < obs.length) :
    rwBytesOwn base obs ⊢ ⌜base.toNat + obs.length ≤ USER_VA_LIMIT⌝ := by
  have h := rwBytesOwnW_va_bound (W := arm64VDecWorld) (base := base) hpos
  rwa [rwBytesOwnW_arm64_eq] at h

/-- Separating conjunction of `rwBytesOwn` and `ptsTo` entails address-range disjointness. -/
theorem rwBytesOwn_disjoint_ptsTo (a1 : BitVec 64) (obs : List (Option (BitVec 8)))
    (a2 : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (rwBytesOwn a1 obs ∗ ptsTo a2 dq bs) ⊢
      ⌜obs.length = 0 ∨ bs.length = 0 ∨
        a1.toNat + obs.length ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat⌝ := by
  have h := rwBytesOwnW_disjoint_ptsTo arm64VDecWorld a1 obs a2 dq bs
  rwa [rwBytesOwnW_arm64_eq] at h

/-- Separating conjunction of two `rwBytesOwn` regions entails address-range disjointness. -/
theorem rwBytesOwn_disjoint_rwBytesOwn (a1 : BitVec 64) (obs1 : List (Option (BitVec 8)))
    (a2 : BitVec 64) (obs2 : List (Option (BitVec 8))) :
    (rwBytesOwn a1 obs1 ∗ rwBytesOwn a2 obs2) ⊢
      ⌜obs1.length = 0 ∨ obs2.length = 0 ∨
        a1.toNat + obs1.length ≤ a2.toNat ∨ a2.toNat + obs2.length ≤ a1.toNat⌝ := by
  have h := rwBytesOwnW_disjoint_rwBytesOwnW arm64VDecWorld a1 obs1 a2 obs2
  rwa [rwBytesOwnW_arm64_eq, rwBytesOwnW_arm64_eq] at h

/-- Direct non-overlap fact for `readRWRegions` / `writeRWRegions` when reading an RO `ptsTo`
    region separated by `∗` from an RW `rwBytesOwn` region. -/
theorem rwBytesOwn_ptsTo_noOverlap (a1 : BitVec 64) (obs : List (Option (BitVec 8)))
    (a2 : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (rwBytesOwn a1 obs ∗ ptsTo a2 dq bs) ⊢
      ⌜∀ off w, 0 < w → off + w ≤ bs.length →
        ¬ ((a2 + BitVec.ofNat 64 off - a1).toNat + w ≤ obs.length)⌝ := by
  have h := rwBytesOwnW_ptsTo_noOverlap arm64VDecWorld a1 obs a2 dq bs
  rwa [rwBytesOwnW_arm64_eq] at h

/-- Direct non-overlap fact for `readRWRegions` / `writeRWRegions` across two disjoint
    `rwBytesOwn` regions separated by `∗`. -/
theorem rwBytesOwn_rwBytesOwn_noOverlap (a1 : BitVec 64) (obs1 : List (Option (BitVec 8)))
    (a2 : BitVec 64) (obs2 : List (Option (BitVec 8))) :
    (rwBytesOwn a1 obs1 ∗ rwBytesOwn a2 obs2) ⊢
      ⌜∀ off w, 0 < w → off + w ≤ obs2.length →
        ¬ ((a2 + BitVec.ofNat 64 off - a1).toNat + w ≤ obs1.length)⌝ := by
  have h := rwBytesOwnW_rwBytesOwnW_noOverlap arm64VDecWorld a1 obs1 a2 obs2
  rwa [rwBytesOwnW_arm64_eq, rwBytesOwnW_arm64_eq] at h

/-! ## Pairwise Disjointness & Virtual-Address Bounds Extraction -/

private theorem addr_eq_base_add_sub_toNat' (base addr : BitVec 64) :
    addr = base + BitVec.ofNat 64 (addr - base).toNat := by
  have h1 : BitVec.ofNat 64 (addr - base).toNat = addr - base := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [h1, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Extract the canonical user virtual-address bound from a non-empty `ptsTo` while
    preserving ownership. -/
theorem ptsTo_extract_va_bound {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hpos : 0 < bs.length) :
    ptsTo base dq bs ⊢ ⌜base.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo base dq bs :=
  assert_pure_left (ptsTo_va_bound (by intro hnil; simp [hnil] at hpos))

/-- Extract the canonical user virtual-address bound from a non-empty `rwBytesOwn` while
    preserving ownership. -/
theorem rwBytesOwn_extract_va_bound {base : BitVec 64} {obs : List (Option (BitVec 8))}
    (hpos : 0 < obs.length) :
    rwBytesOwn base obs ⊢ ⌜base.toNat + obs.length ≤ USER_VA_LIMIT⌝ ∗ rwBytesOwn base obs :=
  assert_pure_left (rwBytesOwn_va_bound hpos)

/-- Unconditional 64-bit non-wrap bound from `ptsTo` (holds even when `bs = []`). -/
theorem ptsTo_bound64 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo base dq bs ⊢ ⌜base.toNat + bs.length ≤ 2 ^ 64⌝ := by
  by_cases h : bs.length = 0
  · exact pure_intro (by have := base.isLt; omega)
  · have hne : bs ≠ [] := fun hnil => h (by simp [hnil])
    have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    exact Entails.trans (ptsTo_va_bound hne)
      (pure_elim fun hva => pure_intro (Nat.le_trans hva hlim))

/-- Unconditional 64-bit non-wrap bound from `rwBytesOwn` (holds even when `obs = []`). -/
theorem rwBytesOwn_bound64 (base : BitVec 64) (obs : List (Option (BitVec 8))) :
    rwBytesOwn base obs ⊢ ⌜base.toNat + obs.length ≤ 2 ^ 64⌝ := by
  by_cases h : obs.length = 0
  · exact pure_intro (by have := base.isLt; omega)
  · have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    exact Entails.trans (rwBytesOwn_va_bound (Nat.pos_of_ne_zero h))
      (pure_elim fun hva => pure_intro (Nat.le_trans hva hlim))

/-- From `rwRegionsOwn (r :: rest)`, the head region `r` is address-range disjoint from every
    region `r' ∈ rest`. -/
theorem rwRegionsOwn_disjoint_head (r : RWRegion) (rest : List RWRegion) :
    rwRegionsOwn (r :: rest) ⊢
      ⌜∀ r' ∈ rest,
        r.2.length = 0 ∨ r'.2.length = 0 ∨
          r.1.toNat + r.2.length ≤ r'.1.toNat ∨ r'.1.toNat + r'.2.length ≤ r.1.toNat⌝ := by
  rcases r with ⟨a1, obs1⟩
  induction rest with
  | nil => exact pure_intro fun _ h => False.elim (List.not_mem_nil h)
  | cons hd tl ih =>
      rcases hd with ⟨a2, obs2⟩
      have h1 : rwRegionsOwn ((a1, obs1) :: (a2, obs2) :: tl) ⊢
          ⌜obs1.length = 0 ∨ obs2.length = 0 ∨
            a1.toNat + obs1.length ≤ a2.toNat ∨ a2.toNat + obs2.length ≤ a1.toNat⌝ := by
        refine Entails.trans (by simp only [rwRegionsOwn]; sep_perm :
          rwRegionsOwn ((a1, obs1) :: (a2, obs2) :: tl) ⊢
            (rwBytesOwn a1 obs1 ∗ rwBytesOwn a2 obs2) ∗ rwRegionsOwn tl) ?_
        exact Entails.trans (sepConj_elim_left _ _) (rwBytesOwn_disjoint_rwBytesOwn a1 obs1 a2 obs2)
      have h2 : rwRegionsOwn ((a1, obs1) :: (a2, obs2) :: tl) ⊢
          ⌜∀ r' ∈ tl,
            obs1.length = 0 ∨ r'.2.length = 0 ∨
              a1.toNat + obs1.length ≤ r'.1.toNat ∨ r'.1.toNat + r'.2.length ≤ a1.toNat⌝ := by
        refine Entails.trans (by simp only [rwRegionsOwn]; sep_perm :
          rwRegionsOwn ((a1, obs1) :: (a2, obs2) :: tl) ⊢
            rwRegionsOwn ((a1, obs1) :: tl) ∗ rwBytesOwn a2 obs2) ?_
        exact Entails.trans (sepConj_elim_left _ _) ih
      refine Entails.trans (assert_pure_left h1) ?_
      apply pure_sepConj_elim_left; intro hhd
      refine Entails.trans h2 ?_
      refine pure_elim fun htl => pure_intro fun r' hr' => ?_
      rcases List.mem_cons.mp hr' with rfl | hmem
      · exact hhd
      · exact htl r' hmem

/-- From `rwRegionsOwn (r :: rest)`, no non-empty access inside any tail region `r' ∈ rest`
    lands inside the head region `r`. -/
theorem rwRegionsOwn_noOverlap_head (r : RWRegion) (rest : List RWRegion) :
    rwRegionsOwn (r :: rest) ⊢
      ⌜∀ r' ∈ rest, ∀ off w, 0 < w → off + w ≤ r'.2.length →
        ¬ ((r'.1 + BitVec.ofNat 64 off - r.1).toNat + w ≤ r.2.length)⌝ := by
  rcases r with ⟨a1, obs1⟩
  induction rest with
  | nil => exact pure_intro fun _ h => False.elim (List.not_mem_nil h)
  | cons hd tl ih =>
      rcases hd with ⟨a2, obs2⟩
      have h1 : rwRegionsOwn ((a1, obs1) :: (a2, obs2) :: tl) ⊢
          ⌜∀ off w, 0 < w → off + w ≤ obs2.length →
            ¬ ((a2 + BitVec.ofNat 64 off - a1).toNat + w ≤ obs1.length)⌝ := by
        refine Entails.trans (by simp only [rwRegionsOwn]; sep_perm :
          rwRegionsOwn ((a1, obs1) :: (a2, obs2) :: tl) ⊢
            (rwBytesOwn a1 obs1 ∗ rwBytesOwn a2 obs2) ∗ rwRegionsOwn tl) ?_
        exact Entails.trans (sepConj_elim_left _ _) (rwBytesOwn_rwBytesOwn_noOverlap a1 obs1 a2 obs2)
      have h2 : rwRegionsOwn ((a1, obs1) :: (a2, obs2) :: tl) ⊢
          ⌜∀ r' ∈ tl, ∀ off w, 0 < w → off + w ≤ r'.2.length →
            ¬ ((r'.1 + BitVec.ofNat 64 off - a1).toNat + w ≤ obs1.length)⌝ := by
        refine Entails.trans (by simp only [rwRegionsOwn]; sep_perm :
          rwRegionsOwn ((a1, obs1) :: (a2, obs2) :: tl) ⊢
            rwRegionsOwn ((a1, obs1) :: tl) ∗ rwBytesOwn a2 obs2) ?_
        exact Entails.trans (sepConj_elim_left _ _) ih
      refine Entails.trans (assert_pure_left h1) ?_
      apply pure_sepConj_elim_left; intro hhd
      refine Entails.trans h2 ?_
      refine pure_elim fun htl => pure_intro fun r' hr' => ?_
      rcases List.mem_cons.mp hr' with rfl | hmem
      · exact hhd
      · exact htl r' hmem

/-- Pairwise spatial disjointness and canonical user virtual-address bounds for a list of
    read-write regions `rw`. -/
@[expose] def RWRegionsDisjoint : List RWRegion → Prop
  | [] => True
  | r :: rest =>
      (0 < r.2.length → r.1.toNat + r.2.length ≤ USER_VA_LIMIT) ∧
      (∀ r' ∈ rest,
        r.2.length = 0 ∨ r'.2.length = 0 ∨
          r.1.toNat + r.2.length ≤ r'.1.toNat ∨ r'.1.toNat + r'.2.length ≤ r.1.toNat) ∧
      RWRegionsDisjoint rest

/-- Extract pairwise disjointness and user VA bounds `RWRegionsDisjoint rw` from
    `rwRegionsOwn rw`. -/
theorem rwRegionsOwn_disjoint (rw : List RWRegion) :
    rwRegionsOwn rw ⊢ ⌜RWRegionsDisjoint rw⌝ := by
  induction rw with
  | nil => exact pure_intro trivial
  | cons r rest ih =>
      rcases r with ⟨base, obs⟩
      have hva : rwRegionsOwn ((base, obs) :: rest) ⊢
          ⌜0 < obs.length → base.toNat + obs.length ≤ USER_VA_LIMIT⌝ := by
        by_cases hpos : 0 < obs.length
        · refine Entails.trans (by simp only [rwRegionsOwn]; exact sepConj_elim_left _ _) ?_
          exact Entails.trans (rwBytesOwn_va_bound hpos) (pure_elim fun h => pure_intro fun _ => h)
        · exact pure_intro fun h => absurd h hpos
      have hhead := rwRegionsOwn_disjoint_head (base, obs) rest
      have hrest : rwRegionsOwn ((base, obs) :: rest) ⊢ ⌜RWRegionsDisjoint rest⌝ := by
        simp only [rwRegionsOwn]
        exact Entails.trans (sepConj_elim_right _ _) ih
      refine Entails.trans (assert_pure_left hva) ?_
      apply pure_sepConj_elim_left; intro hva'
      refine Entails.trans (assert_pure_left hhead) ?_
      apply pure_sepConj_elim_left; intro hhead'
      refine Entails.trans hrest ?_
      exact pure_elim fun hrest' => pure_intro ⟨hva', hhead', hrest'⟩

/-- Extract `RWRegionsDisjoint rw` from `rwRegionsOwn rw` while preserving ownership. -/
theorem rwRegionsOwn_extract_disjoint (rw : List RWRegion) :
    rwRegionsOwn rw ⊢ ⌜RWRegionsDisjoint rw⌝ ∗ rwRegionsOwn rw :=
  assert_pure_left (rwRegionsOwn_disjoint rw)

/-- Every non-empty region in `RWRegionsDisjoint rw` satisfies the user VA limit bound. -/
theorem RWRegionsDisjoint.va_bound {rw : List RWRegion} (hd : RWRegionsDisjoint rw)
    {r : RWRegion} (hmem : r ∈ rw) (hpos : 0 < r.2.length) :
    r.1.toNat + r.2.length ≤ USER_VA_LIMIT := by
  induction rw with
  | nil => exact False.elim (List.not_mem_nil hmem)
  | cons r0 rest ih =>
      rcases hd with ⟨hva, _, hrest⟩
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hva hpos
      · exact ih hrest htl

/-- Every region in `RWRegionsDisjoint rw` satisfies the 64-bit non-wrap bound. -/
theorem RWRegionsDisjoint.bound64 {rw : List RWRegion} (hd : RWRegionsDisjoint rw)
    {r : RWRegion} (hmem : r ∈ rw) :
    r.1.toNat + r.2.length ≤ 2 ^ 64 := by
  by_cases hpos : 0 < r.2.length
  · have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    exact Nat.le_trans (hd.va_bound hmem hpos) hlim
  · have := r.1.isLt
    omega

/-- Under `RWRegionsDisjoint (r :: rest)`, no non-empty access inside any `r' ∈ rest`
    lands in `r`. -/
theorem RWRegionsDisjoint.noOverlap_head_addr {r : RWRegion} {rest : List RWRegion}
    (hd : RWRegionsDisjoint (r :: rest)) {r' : RWRegion} (hmem : r' ∈ rest)
    {addr : BitVec 64} {w : Nat} (hw : 0 < w) (hoff : (addr - r'.1).toNat + w ≤ r'.2.length) :
    ¬ ((addr - r.1).toNat + w ≤ r.2.length) := by
  by_cases h1 : r.2.length = 0
  · omega
  · have h2 : r'.2.length ≠ 0 := by omega
    have hdisj : r.1.toNat + r.2.length ≤ r'.1.toNat ∨ r'.1.toNat + r'.2.length ≤ r.1.toNat := by
      rcases hd.2.1 r' hmem with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl h
      · exact Or.inr h
    exact not_in_region_of_disjoint (addr_eq_base_add_sub_toNat' r'.1 addr) hw hoff
      (hd.bound64 (List.mem_cons_self ..)) (hd.bound64 (List.mem_cons_of_mem _ hmem)) hdisj

/-- Offset form of `RWRegionsDisjoint.noOverlap_head_addr`. -/
theorem RWRegionsDisjoint.noOverlap_head {r : RWRegion} {rest : List RWRegion}
    (hd : RWRegionsDisjoint (r :: rest)) {r' : RWRegion} (hmem : r' ∈ rest)
    {off w : Nat} (hw : 0 < w) (hoff : off + w ≤ r'.2.length) :
    ¬ ((r'.1 + BitVec.ofNat 64 off - r.1).toNat + w ≤ r.2.length) := by
  have hbnd2 := hd.bound64 (List.mem_cons_of_mem _ hmem)
  have hoff_lt : off < 2 ^ 64 := by omega
  have hsub : (r'.1 + BitVec.ofNat 64 off - r'.1).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt]
  exact hd.noOverlap_head_addr hmem hw (by rwa [hsub])

/-- Index-based pairwise disjointness from `RWRegionsDisjoint rw`. -/
theorem RWRegionsDisjoint.getElem_disjoint {rw : List RWRegion} (hd : RWRegionsDisjoint rw)
    {i j : Nat} (hi : i < rw.length) (hj : j < rw.length) (hne : i ≠ j) :
    rw[i].2.length = 0 ∨ rw[j].2.length = 0 ∨
      rw[i].1.toNat + rw[i].2.length ≤ rw[j].1.toNat ∨
      rw[j].1.toNat + rw[j].2.length ≤ rw[i].1.toNat := by
  induction rw generalizing i j with
  | nil => simp at hi
  | cons r rest ih =>
      rcases hd with ⟨_, hhd, hrest⟩
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ j' =>
              have hj' : j' < rest.length := by simp at hj; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact hhd (rest[j']'hj') (List.getElem_mem hj')
      | succ i' =>
          cases j with
          | zero =>
              have hi' : i' < rest.length := by simp at hi; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              rcases hhd (rest[i']'hi') (List.getElem_mem hi') with h | h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl h))
          | succ j' =>
              simp only [List.getElem_cons_succ]
              exact ih hrest (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Spatial disjointness between every read-write region in `rw` and every read-only region in
    `ro`, together with canonical user virtual-address bounds for all non-empty regions. -/
@[expose] def RWRODisjoint (rw : List RWRegion) (ro : List ReadRegion) : Prop :=
  (∀ r ∈ rw, 0 < r.2.length → r.1.toNat + r.2.length ≤ USER_VA_LIMIT) ∧
  (∀ s ∈ ro, 0 < s.2.length → s.1.toNat + s.2.length ≤ USER_VA_LIMIT) ∧
  (∀ r ∈ rw, ∀ s ∈ ro,
    r.2.length = 0 ∨ s.2.length = 0 ∨
      r.1.toNat + r.2.length ≤ s.1.toNat ∨ s.1.toNat + s.2.length ≤ r.1.toNat)

/-- Extract user VA bounds for all non-empty RO regions in `regionsOwn ro`. -/
theorem regionsOwn_va_bounds (ro : List SepRegion) :
    regionsOwn ro ⊢
      ⌜∀ s ∈ sepRegionsToMem ro, 0 < s.2.length → s.1.toNat + s.2.length ≤ USER_VA_LIMIT⌝ := by
  induction ro with
  | nil => exact pure_intro fun _ h => False.elim (List.not_mem_nil h)
  | cons hd rest ih =>
      rcases hd with ⟨base, dq, bs⟩
      have h1 : regionsOwn ((base, dq, bs) :: rest) ⊢
          ⌜0 < bs.length → base.toNat + bs.length ≤ USER_VA_LIMIT⌝ := by
        by_cases hpos : 0 < bs.length
        · have hne : bs ≠ [] := fun hnil => by simp [hnil] at hpos
          refine Entails.trans (by simp only [regionsOwn]; exact sepConj_elim_left _ _) ?_
          exact Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => pure_intro fun _ => h)
        · exact pure_intro fun h => absurd h hpos
      have h2 : regionsOwn ((base, dq, bs) :: rest) ⊢
          ⌜∀ s ∈ sepRegionsToMem rest, 0 < s.2.length → s.1.toNat + s.2.length ≤ USER_VA_LIMIT⌝ := by
        simp only [regionsOwn]
        exact Entails.trans (sepConj_elim_right _ _) ih
      refine Entails.trans (assert_pure_left h1) ?_
      apply pure_sepConj_elim_left; intro hhd
      refine Entails.trans h2 ?_
      refine pure_elim fun htl => pure_intro fun s hs hpos => ?_
      simp only [sepRegionsToMem, List.map_cons] at hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hhd hpos
      · exact htl s hmem hpos

private theorem rwBytesOwn_regionsOwn_disjoint (a1 : BitVec 64) (obs : List (Option (BitVec 8)))
    (ro : List SepRegion) :
    (rwBytesOwn a1 obs ∗ regionsOwn ro) ⊢
      ⌜∀ s ∈ sepRegionsToMem ro,
        obs.length = 0 ∨ s.2.length = 0 ∨
          a1.toNat + obs.length ≤ s.1.toNat ∨ s.1.toNat + s.2.length ≤ a1.toNat⌝ := by
  induction ro with
  | nil => exact pure_intro fun _ h => False.elim (List.not_mem_nil h)
  | cons hd rest ih =>
      rcases hd with ⟨a2, dq2, bs2⟩
      have h1 : (rwBytesOwn a1 obs ∗ regionsOwn ((a2, dq2, bs2) :: rest)) ⊢
          ⌜obs.length = 0 ∨ bs2.length = 0 ∨
            a1.toNat + obs.length ≤ a2.toNat ∨ a2.toNat + bs2.length ≤ a1.toNat⌝ := by
        refine Entails.trans (by simp only [regionsOwn]; sep_perm :
          rwBytesOwn a1 obs ∗ regionsOwn ((a2, dq2, bs2) :: rest) ⊢
            (rwBytesOwn a1 obs ∗ ptsTo a2 dq2 bs2) ∗ regionsOwn rest) ?_
        exact Entails.trans (sepConj_elim_left _ _) (rwBytesOwn_disjoint_ptsTo a1 obs a2 dq2 bs2)
      have h2 : (rwBytesOwn a1 obs ∗ regionsOwn ((a2, dq2, bs2) :: rest)) ⊢
          ⌜∀ s ∈ sepRegionsToMem rest,
            obs.length = 0 ∨ s.2.length = 0 ∨
              a1.toNat + obs.length ≤ s.1.toNat ∨ s.1.toNat + s.2.length ≤ a1.toNat⌝ := by
        refine Entails.trans (by simp only [regionsOwn]; sep_perm :
          rwBytesOwn a1 obs ∗ regionsOwn ((a2, dq2, bs2) :: rest) ⊢
            (rwBytesOwn a1 obs ∗ regionsOwn rest) ∗ ptsTo a2 dq2 bs2) ?_
        exact Entails.trans (sepConj_elim_left _ _) ih
      refine Entails.trans (assert_pure_left h1) ?_
      apply pure_sepConj_elim_left; intro hhd
      refine Entails.trans h2 ?_
      refine pure_elim fun htl => pure_intro fun s hs => ?_
      simp only [sepRegionsToMem, List.map_cons] at hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hhd
      · exact htl s hmem

private theorem rwRegionsOwn_regionsOwn_pairwise_disjoint (rw : List RWRegion)
    (ro : List SepRegion) :
    (rwRegionsOwn rw ∗ regionsOwn ro) ⊢
      ⌜∀ r ∈ rw, ∀ s ∈ sepRegionsToMem ro,
        r.2.length = 0 ∨ s.2.length = 0 ∨
          r.1.toNat + r.2.length ≤ s.1.toNat ∨ s.1.toNat + s.2.length ≤ r.1.toNat⌝ := by
  induction rw with
  | nil => exact pure_intro fun _ h => False.elim (List.not_mem_nil h)
  | cons hd rest ih =>
      rcases hd with ⟨a1, obs1⟩
      have h1 : (rwRegionsOwn ((a1, obs1) :: rest) ∗ regionsOwn ro) ⊢
          ⌜∀ s ∈ sepRegionsToMem ro,
            obs1.length = 0 ∨ s.2.length = 0 ∨
              a1.toNat + obs1.length ≤ s.1.toNat ∨ s.1.toNat + s.2.length ≤ a1.toNat⌝ := by
        refine Entails.trans (by simp only [rwRegionsOwn]; sep_perm :
          rwRegionsOwn ((a1, obs1) :: rest) ∗ regionsOwn ro ⊢
            (rwBytesOwn a1 obs1 ∗ regionsOwn ro) ∗ rwRegionsOwn rest) ?_
        exact Entails.trans (sepConj_elim_left _ _) (rwBytesOwn_regionsOwn_disjoint a1 obs1 ro)
      have h2 : (rwRegionsOwn ((a1, obs1) :: rest) ∗ regionsOwn ro) ⊢
          ⌜∀ r ∈ rest, ∀ s ∈ sepRegionsToMem ro,
            r.2.length = 0 ∨ s.2.length = 0 ∨
              r.1.toNat + r.2.length ≤ s.1.toNat ∨ s.1.toNat + s.2.length ≤ r.1.toNat⌝ := by
        refine Entails.trans (by simp only [rwRegionsOwn]; sep_perm :
          rwRegionsOwn ((a1, obs1) :: rest) ∗ regionsOwn ro ⊢
            (rwRegionsOwn rest ∗ regionsOwn ro) ∗ rwBytesOwn a1 obs1) ?_
        exact Entails.trans (sepConj_elim_left _ _) ih
      refine Entails.trans (assert_pure_left h1) ?_
      apply pure_sepConj_elim_left; intro hhd
      refine Entails.trans h2 ?_
      refine pure_elim fun htl => pure_intro fun r hr => ?_
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact hhd
      · exact htl r hmem

/-- Extract RW-vs-RO disjointness and VA bounds `RWRODisjoint rw (sepRegionsToMem ro)` from
    `rwRegionsOwn rw ∗ regionsOwn ro`. -/
theorem rwRegionsOwn_regionsOwn_disjoint (rw : List RWRegion) (ro : List SepRegion) :
    (rwRegionsOwn rw ∗ regionsOwn ro) ⊢ ⌜RWRODisjoint rw (sepRegionsToMem ro)⌝ := by
  have hrw : (rwRegionsOwn rw ∗ regionsOwn ro) ⊢ ⌜RWRegionsDisjoint rw⌝ :=
    Entails.trans (sepConj_elim_left _ _) (rwRegionsOwn_disjoint rw)
  have hro : (rwRegionsOwn rw ∗ regionsOwn ro) ⊢
      ⌜∀ s ∈ sepRegionsToMem ro, 0 < s.2.length → s.1.toNat + s.2.length ≤ USER_VA_LIMIT⌝ :=
    Entails.trans (sepConj_elim_right _ _) (regionsOwn_va_bounds ro)
  have hpair := rwRegionsOwn_regionsOwn_pairwise_disjoint rw ro
  refine Entails.trans (assert_pure_left hrw) ?_
  apply pure_sepConj_elim_left; intro hrw'
  refine Entails.trans (assert_pure_left hro) ?_
  apply pure_sepConj_elim_left; intro hro'
  refine Entails.trans hpair ?_
  exact pure_elim fun hpair' =>
    pure_intro ⟨fun r hr hpos => hrw'.va_bound hr hpos, hro', hpair'⟩

/-- Extract both `RWRegionsDisjoint rw` and `RWRODisjoint rw (sepRegionsToMem ro)` from
    `rwRegionsOwn rw ∗ regionsOwn ro` while preserving ownership. -/
theorem rwRegionsOwn_regionsOwn_extract_disjoint (rw : List RWRegion) (ro : List SepRegion) :
    (rwRegionsOwn rw ∗ regionsOwn ro) ⊢
      ⌜RWRegionsDisjoint rw ∧ RWRODisjoint rw (sepRegionsToMem ro)⌝ ∗
        (rwRegionsOwn rw ∗ regionsOwn ro) := by
  have hcomb : (rwRegionsOwn rw ∗ regionsOwn ro) ⊢
      ⌜RWRegionsDisjoint rw ∧ RWRODisjoint rw (sepRegionsToMem ro)⌝ := by
    have hrw : (rwRegionsOwn rw ∗ regionsOwn ro) ⊢ ⌜RWRegionsDisjoint rw⌝ :=
      Entails.trans (sepConj_elim_left _ _) (rwRegionsOwn_disjoint rw)
    refine Entails.trans (assert_pure_left hrw) ?_
    apply pure_sepConj_elim_left; intro hrw'
    refine Entails.trans (rwRegionsOwn_regionsOwn_disjoint rw ro) ?_
    exact pure_elim fun hro' => pure_intro ⟨hrw', hro'⟩
  exact assert_pure_left hcomb

/-- Every non-empty RW region in `RWRODisjoint rw ro` satisfies the user VA limit bound. -/
theorem RWRODisjoint.rw_va_bound {rw : List RWRegion} {ro : List ReadRegion}
    (hd : RWRODisjoint rw ro) {r : RWRegion} (hmem : r ∈ rw) (hpos : 0 < r.2.length) :
    r.1.toNat + r.2.length ≤ USER_VA_LIMIT :=
  hd.1 r hmem hpos

/-- Every non-empty RO region in `RWRODisjoint rw ro` satisfies the user VA limit bound. -/
theorem RWRODisjoint.ro_va_bound {rw : List RWRegion} {ro : List ReadRegion}
    (hd : RWRODisjoint rw ro) {s : ReadRegion} (hmem : s ∈ ro) (hpos : 0 < s.2.length) :
    s.1.toNat + s.2.length ≤ USER_VA_LIMIT :=
  hd.2.1 s hmem hpos

/-- Every RW region in `RWRODisjoint rw ro` satisfies the 64-bit non-wrap bound. -/
theorem RWRODisjoint.rw_bound64 {rw : List RWRegion} {ro : List ReadRegion}
    (hd : RWRODisjoint rw ro) {r : RWRegion} (hmem : r ∈ rw) :
    r.1.toNat + r.2.length ≤ 2 ^ 64 := by
  by_cases hpos : 0 < r.2.length
  · have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    exact Nat.le_trans (hd.rw_va_bound hmem hpos) hlim
  · have := r.1.isLt
    omega

/-- Every RO region in `RWRODisjoint rw ro` satisfies the 64-bit non-wrap bound. -/
theorem RWRODisjoint.ro_bound64 {rw : List RWRegion} {ro : List ReadRegion}
    (hd : RWRODisjoint rw ro) {s : ReadRegion} (hmem : s ∈ ro) :
    s.1.toNat + s.2.length ≤ 2 ^ 64 := by
  by_cases hpos : 0 < s.2.length
  · have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    exact Nat.le_trans (hd.ro_va_bound hmem hpos) hlim
  · have := s.1.isLt
    omega

/-- Under `RWRODisjoint rw ro`, no non-empty access inside `(roBase, roBs) ∈ ro` lands in any
    `r ∈ rw`. -/
theorem RWRODisjoint.noOverlap_addr {rw : List RWRegion} {ro : List ReadRegion}
    (hd : RWRODisjoint rw ro) {r : RWRegion} (hr : r ∈ rw)
    {roBase addr : BitVec 64} {roBs : List (BitVec 8)} (hro : (roBase, roBs) ∈ ro)
    {w : Nat} (hw : 0 < w) (hbnd : (addr - roBase).toNat + w ≤ roBs.length) :
    ¬ ((addr - r.1).toNat + w ≤ r.2.length) := by
  by_cases h1 : r.2.length = 0
  · omega
  · have h2 : roBs.length ≠ 0 := by omega
    have hdisj : r.1.toNat + r.2.length ≤ roBase.toNat ∨ roBase.toNat + roBs.length ≤ r.1.toNat := by
      rcases hd.2.2 r hr (roBase, roBs) hro with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl h
      · exact Or.inr h
    exact not_in_region_of_disjoint (addr_eq_base_add_sub_toNat' roBase addr) hw hbnd
      (hd.rw_bound64 hr) (hd.ro_bound64 hro) hdisj

/-- Offset form of `RWRODisjoint.noOverlap_addr`. -/
theorem RWRODisjoint.noOverlap {rw : List RWRegion} {ro : List ReadRegion}
    (hd : RWRODisjoint rw ro) {r : RWRegion} (hr : r ∈ rw)
    {roBase : BitVec 64} {roBs : List (BitVec 8)} (hro : (roBase, roBs) ∈ ro)
    {off w : Nat} (hw : 0 < w) (hoff : off + w ≤ roBs.length) :
    ¬ ((roBase + BitVec.ofNat 64 off - r.1).toNat + w ≤ r.2.length) := by
  have hbnd2 := hd.ro_bound64 hro
  dsimp only at hbnd2
  have hoff_lt : off < 2 ^ 64 := by omega
  have hsub : (roBase + BitVec.ofNat 64 off - roBase).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt]
  exact hd.noOverlap_addr hr hro hw (by rwa [hsub])

private theorem writeRWRegions_preserves_shape {rw rw' : List RWRegion}
    {addr : BitVec 64} {patch : List (BitVec 8)}
    (hwrite : writeRWRegions rw addr patch = some rw') :
    rw'.map (fun r => (r.1, r.2.length)) = rw.map (fun r => (r.1, r.2.length)) := by
  induction rw generalizing rw' with
  | nil => simp [writeRWRegions] at hwrite
  | cons r rest ih =>
      rcases r with ⟨base, obs⟩
      simp only [writeRWRegions] at hwrite
      by_cases hcond : decide ((addr - base).toNat + patch.length ≤ obs.length) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hwrite
        subst hwrite
        have hbnd : (addr - base).toNat + (patch.map some).length ≤ obs.length := by
          simpa using of_decide_eq_true hcond
        simp only [List.map_cons, writeOptSlice_length hbnd]
      · have hcond' : decide ((addr - base).toNat + patch.length ≤ obs.length) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hwrite
        cases hrest : writeRWRegions rest addr patch with
        | none => simp [hrest] at hwrite
        | some rest' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at hwrite
            subst hwrite
            simp only [List.map_cons, ih hrest]

private theorem rwRegionsDisjoint_of_shape_eq :
    ∀ {rw1 rw2 : List RWRegion},
      rw1.map (fun r => (r.1, r.2.length)) = rw2.map (fun r => (r.1, r.2.length)) →
      RWRegionsDisjoint rw2 → RWRegionsDisjoint rw1
  | [], [], _, _ => trivial
  | r1 :: rest1, r2 :: rest2, hmap, hd => by
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨⟨hb, hl⟩, hrestMap⟩
      rcases hd with ⟨hva, hhd, hrest⟩
      refine ⟨?_, ?_, rwRegionsDisjoint_of_shape_eq hrestMap hrest⟩
      · rw [hb, hl]; exact hva
      · intro r' hr'
        have hmemMap : (r'.1, r'.2.length) ∈ rest2.map (fun r => (r.1, r.2.length)) := by
          rw [← hrestMap]
          exact List.mem_map_of_mem hr'
        rcases List.mem_map.mp hmemMap with ⟨r2', hr2', heq⟩
        simp only [Prod.mk.injEq] at heq
        rw [hb, hl, ← heq.1, ← heq.2]
        exact hhd r2' hr2'

private theorem rwRODisjoint_of_shape_eq {rw1 rw2 : List RWRegion} {ro : List ReadRegion}
    (hmap : rw1.map (fun r => (r.1, r.2.length)) = rw2.map (fun r => (r.1, r.2.length)))
    (hd : RWRODisjoint rw2 ro) :
    RWRODisjoint rw1 ro := by
  rcases hd with ⟨hrwVa, hroVa, hdisj⟩
  refine ⟨?_, hroVa, ?_⟩
  · intro r1 hr1 hpos
    have hmemMap : (r1.1, r1.2.length) ∈ rw2.map (fun r => (r.1, r.2.length)) := by
      rw [← hmap]; exact List.mem_map_of_mem hr1
    rcases List.mem_map.mp hmemMap with ⟨r2, hr2, heq⟩
    simp only [Prod.mk.injEq] at heq
    rw [← heq.1, ← heq.2]
    exact hrwVa r2 hr2 (by rw [heq.2]; exact hpos)
  · intro r1 hr1 s hs
    have hmemMap : (r1.1, r1.2.length) ∈ rw2.map (fun r => (r.1, r.2.length)) := by
      rw [← hmap]; exact List.mem_map_of_mem hr1
    rcases List.mem_map.mp hmemMap with ⟨r2, hr2, heq⟩
    simp only [Prod.mk.injEq] at heq
    rw [← heq.1, ← heq.2]
    exact hdisj r2 hr2 s hs

/-- `writeRWRegions` preserves region bases and lengths, hence preserves `RWRegionsDisjoint`. -/
theorem RWRegionsDisjoint.writeRWRegions {rw rw' : List RWRegion}
    {addr : BitVec 64} {patch : List (BitVec 8)}
    (hd : RWRegionsDisjoint rw) (hwrite : writeRWRegions rw addr patch = some rw') :
    RWRegionsDisjoint rw' :=
  rwRegionsDisjoint_of_shape_eq (writeRWRegions_preserves_shape hwrite) hd

/-- `writeRWRegions` preserves region bases and lengths, hence preserves `RWRODisjoint`. -/
theorem RWRODisjoint.writeRWRegions {rw rw' : List RWRegion} {ro : List ReadRegion}
    {addr : BitVec 64} {patch : List (BitVec 8)}
    (hd : RWRODisjoint rw ro) (hwrite : writeRWRegions rw addr patch = some rw') :
    RWRODisjoint rw' ro :=
  rwRODisjoint_of_shape_eq (writeRWRegions_preserves_shape hwrite) hd

/-! ## Disjointness-Driven `readRWRegions` Miss & RO `readStateMem` Reductions -/

private theorem memWidth_bytes_pos' (w : MemWidth) : 0 < w.bytes := by
  cases w <;> decide

/-- If every region in `rw` fails to contain `[addr, addr + w.bytes)`, `readRWRegions` misses. -/
theorem readRWRegions_miss_of_noOverlap {rw : List RWRegion} {addr : BitVec 64} {w : MemWidth}
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + w.bytes ≤ r.2.length)) :
    readRWRegions rw addr w = .miss := by
  induction rw with
  | nil => rfl
  | cons r rest ih =>
      rw [readRWRegions_miss_cons (hno r (List.mem_cons_self ..))]
      exact ih (fun r' hr' => hno r' (List.mem_cons_of_mem _ hr'))

/-- If every region in `rw` fails to contain `[addr, addr + 16)`, `readRWRegions16` misses. -/
theorem readRWRegions16_miss_of_noOverlap {rw : List RWRegion} {addr : BitVec 64}
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + 16 ≤ r.2.length)) :
    readRWRegions16 rw addr = .miss := by
  induction rw with
  | nil => rfl
  | cons r rest ih =>
      rw [readRWRegions16_miss_cons (hno r (List.mem_cons_self ..))]
      exact ih (fun r' hr' => hno r' (List.mem_cons_of_mem _ hr'))

/-- If every region in `rw` fails to contain `[addr, addr + 32)`, `readRWRegions32` misses. -/
theorem readRWRegions32_miss_of_noOverlap {rw : List RWRegion} {addr : BitVec 64}
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + 32 ≤ r.2.length)) :
    readRWRegions32 rw addr = .miss := by
  induction rw with
  | nil => rfl
  | cons r rest ih =>
      rw [readRWRegions32_miss_cons (hno r (List.mem_cons_self ..))]
      exact ih (fun r' hr' => hno r' (List.mem_cons_of_mem _ hr'))

/-- Under `RWRODisjoint rw ro`, any in-bounds `w`-byte access inside `(roBase, roBs) ∈ ro`
    misses every region in `rw`. -/
theorem readRWRegions_miss_of_rwRODisjoint {rw : List RWRegion} {ro : List ReadRegion}
    {roBase addr : BitVec 64} {roBs : List (BitVec 8)} {w : MemWidth}
    (hdisj : RWRODisjoint rw ro)
    (hmem : (roBase, roBs) ∈ ro)
    (hbnd : (addr - roBase).toNat + w.bytes ≤ roBs.length) :
    readRWRegions rw addr w = .miss :=
  readRWRegions_miss_of_noOverlap fun _ hr =>
    hdisj.noOverlap_addr hr hmem (memWidth_bytes_pos' w) hbnd

/-- 16-byte counterpart of `readRWRegions_miss_of_rwRODisjoint`. -/
theorem readRWRegions16_miss_of_rwRODisjoint {rw : List RWRegion} {ro : List ReadRegion}
    {roBase addr : BitVec 64} {roBs : List (BitVec 8)}
    (hdisj : RWRODisjoint rw ro)
    (hmem : (roBase, roBs) ∈ ro)
    (hbnd : (addr - roBase).toNat + 16 ≤ roBs.length) :
    readRWRegions16 rw addr = .miss :=
  readRWRegions16_miss_of_noOverlap fun _ hr =>
    hdisj.noOverlap_addr hr hmem (by decide) hbnd

/-- 32-byte counterpart of `readRWRegions_miss_of_rwRODisjoint`. -/
theorem readRWRegions32_miss_of_rwRODisjoint {rw : List RWRegion} {ro : List ReadRegion}
    {roBase addr : BitVec 64} {roBs : List (BitVec 8)}
    (hdisj : RWRODisjoint rw ro)
    (hmem : (roBase, roBs) ∈ ro)
    (hbnd : (addr - roBase).toNat + 32 ≤ roBs.length) :
    readRWRegions32 rw addr = .miss :=
  readRWRegions32_miss_of_noOverlap fun _ hr =>
    hdisj.noOverlap_addr hr hmem (by decide) hbnd

/-- Direct head-RO reduction for `readStateMem`: when every `r ∈ rw` misses `[addr, addr + w.bytes)`
    and `[addr, addr + w.bytes)` lies inside the head RO region `(roBase, roBs)`, `readStateMem`
    reads directly from `roBs`. -/
theorem readStateMem_ro_of_noOverlap {roBase addr : BitVec 64} {roBs : List (BitVec 8)}
    {roRest : List ReadRegion} {rw : List RWRegion} {w : MemWidth}
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + w.bytes ≤ r.2.length))
    (hbnd : (addr - roBase).toNat + w.bytes ≤ roBs.length) :
    readStateMem ((roBase, roBs) :: roRest) rw addr w =
      some (AtomSep.Pure.readSlice roBs (addr - roBase).toNat w.bytes) :=
  readStateMem_ro_in (readRWRegions_miss_of_noOverlap hno) hbnd

/-- 16-byte counterpart of `readStateMem_ro_of_noOverlap`. -/
theorem readStateMem16_ro_of_noOverlap {roBase addr : BitVec 64} {roBs : List (BitVec 8)}
    {roRest : List ReadRegion} {rw : List RWRegion}
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + 16 ≤ r.2.length))
    (hbnd : (addr - roBase).toNat + 16 ≤ roBs.length) :
    readStateMem16 ((roBase, roBs) :: roRest) rw addr =
      some (AtomSep.Pure.readSlice roBs (addr - roBase).toNat 16) :=
  readStateMem16_ro_in (readRWRegions16_miss_of_noOverlap hno) hbnd

/-- 32-byte counterpart of `readStateMem_ro_of_noOverlap`. -/
theorem readStateMem32_ro_of_noOverlap {roBase addr : BitVec 64} {roBs : List (BitVec 8)}
    {roRest : List ReadRegion} {rw : List RWRegion}
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + 32 ≤ r.2.length))
    (hbnd : (addr - roBase).toNat + 32 ≤ roBs.length) :
    readStateMem32 ((roBase, roBs) :: roRest) rw addr =
      some (AtomSep.Pure.readSlice roBs (addr - roBase).toNat 32) :=
  readStateMem32_ro_in (readRWRegions32_miss_of_noOverlap hno) hbnd

/-- Direct head-RO reduction for `readStateMem` under `RWRODisjoint rw ((roBase, roBs) :: roRest)`. -/
theorem readStateMem_ro_of_rwRODisjoint {roBase addr : BitVec 64} {roBs : List (BitVec 8)}
    {roRest : List ReadRegion} {rw : List RWRegion} {w : MemWidth}
    (hdisj : RWRODisjoint rw ((roBase, roBs) :: roRest))
    (hbnd : (addr - roBase).toNat + w.bytes ≤ roBs.length) :
    readStateMem ((roBase, roBs) :: roRest) rw addr w =
      some (AtomSep.Pure.readSlice roBs (addr - roBase).toNat w.bytes) :=
  readStateMem_ro_in (readRWRegions_miss_of_rwRODisjoint hdisj (List.mem_cons_self ..) hbnd) hbnd

/-- 16-byte counterpart of `readStateMem_ro_of_rwRODisjoint`. -/
theorem readStateMem16_ro_of_rwRODisjoint {roBase addr : BitVec 64} {roBs : List (BitVec 8)}
    {roRest : List ReadRegion} {rw : List RWRegion}
    (hdisj : RWRODisjoint rw ((roBase, roBs) :: roRest))
    (hbnd : (addr - roBase).toNat + 16 ≤ roBs.length) :
    readStateMem16 ((roBase, roBs) :: roRest) rw addr =
      some (AtomSep.Pure.readSlice roBs (addr - roBase).toNat 16) :=
  readStateMem16_ro_in (readRWRegions16_miss_of_rwRODisjoint hdisj (List.mem_cons_self ..) hbnd) hbnd

/-- 32-byte counterpart of `readStateMem_ro_of_rwRODisjoint`. -/
theorem readStateMem32_ro_of_rwRODisjoint {roBase addr : BitVec 64} {roBs : List (BitVec 8)}
    {roRest : List ReadRegion} {rw : List RWRegion}
    (hdisj : RWRODisjoint rw ((roBase, roBs) :: roRest))
    (hbnd : (addr - roBase).toNat + 32 ≤ roBs.length) :
    readStateMem32 ((roBase, roBs) :: roRest) rw addr =
      some (AtomSep.Pure.readSlice roBs (addr - roBase).toNat 32) :=
  readStateMem32_ro_in (readRWRegions32_miss_of_rwRODisjoint hdisj (List.mem_cons_self ..) hbnd) hbnd

/-- From `rwRegionsOwn rw ∗ ptsTo roBase dq roBs`, every in-bounds `w`-byte read inside
    `[roBase, roBase + roBs.length)` misses every region in `rw`. -/
theorem rwRegionsOwn_ptsTo_readRWRegions_miss (rw : List RWRegion)
    (roBase : BitVec 64) (dq : Dfrac) (roBs : List (BitVec 8)) :
    (rwRegionsOwn rw ∗ ptsTo roBase dq roBs) ⊢
      ⌜∀ (addr : BitVec 64) (w : MemWidth),
        (addr - roBase).toNat + w.bytes ≤ roBs.length →
        readRWRegions rw addr w = .miss⌝ := by
  have hro : (rwRegionsOwn rw ∗ ptsTo roBase dq roBs) ⊢
      ⌜RWRODisjoint rw [(roBase, roBs)]⌝ := by
    have h := rwRegionsOwn_regionsOwn_disjoint rw [(roBase, dq, roBs)]
    simp only [regionsOwn, sepConj_emp, sepRegionsToMem, List.map_cons, List.map_nil] at h
    exact h
  exact Entails.trans hro (pure_elim fun hdisj =>
    pure_intro fun addr w hbnd =>
      readRWRegions_miss_of_rwRODisjoint hdisj (List.mem_cons_self ..) hbnd)

/-- From `rwRegionsOwn rw ∗ ptsTo roBase dq roBs`, every in-bounds `w`-byte read inside
    `[roBase, roBase + roBs.length)` misses `rw` and reads directly from the head RO region. -/
theorem rwRegionsOwn_ptsTo_readStateMem_ro (rw : List RWRegion)
    (roBase : BitVec 64) (dq : Dfrac) (roBs : List (BitVec 8)) (roRest : List ReadRegion) :
    (rwRegionsOwn rw ∗ ptsTo roBase dq roBs) ⊢
      ⌜∀ (addr : BitVec 64) (w : MemWidth),
        (addr - roBase).toNat + w.bytes ≤ roBs.length →
        readStateMem ((roBase, roBs) :: roRest) rw addr w =
          some (AtomSep.Pure.readSlice roBs (addr - roBase).toNat w.bytes)⌝ :=
  Entails.trans (rwRegionsOwn_ptsTo_readRWRegions_miss rw roBase dq roBs)
    (pure_elim fun hmiss => pure_intro fun addr w hbnd =>
      readStateMem_ro_in (hmiss addr w hbnd) hbnd)

/-- 16-byte counterpart of `rwRegionsOwn_ptsTo_readStateMem_ro`. -/
theorem rwRegionsOwn_ptsTo_readStateMem16_ro (rw : List RWRegion)
    (roBase : BitVec 64) (dq : Dfrac) (roBs : List (BitVec 8)) (roRest : List ReadRegion) :
    (rwRegionsOwn rw ∗ ptsTo roBase dq roBs) ⊢
      ⌜∀ (addr : BitVec 64),
        (addr - roBase).toNat + 16 ≤ roBs.length →
        readStateMem16 ((roBase, roBs) :: roRest) rw addr =
          some (AtomSep.Pure.readSlice roBs (addr - roBase).toNat 16)⌝ := by
  have hro : (rwRegionsOwn rw ∗ ptsTo roBase dq roBs) ⊢
      ⌜RWRODisjoint rw [(roBase, roBs)]⌝ := by
    have h := rwRegionsOwn_regionsOwn_disjoint rw [(roBase, dq, roBs)]
    simp only [regionsOwn, sepConj_emp, sepRegionsToMem, List.map_cons, List.map_nil] at h
    exact h
  exact Entails.trans hro (pure_elim fun hdisj =>
    pure_intro fun addr hbnd =>
      readStateMem16_ro_in
        (readRWRegions16_miss_of_rwRODisjoint hdisj (List.mem_cons_self ..) hbnd) hbnd)

/-! ## Focusing & Soundness of `readRWRegions`, `readStateMem`, & `writeRWRegions` -/

theorem readRWRegions_sound {rw : List RWRegion} {addr : BitVec 64} {w : MemWidth}
    {bs : List (BitVec 8)}
    (hread : readRWRegions rw addr w = .hit bs) :
    ∃ R : SepProp,
      bs.length = w.bytes ∧
      (rwRegionsOwn rw ⊢ ptsTo addr .full bs ∗ R) ∧
      (ptsTo addr .full bs ∗ R ⊢ rwRegionsOwn rw) := by
  have h := readRWRegions_soundW (W := arm64VDecWorld) hread
  rwa [rwRegionsOwnW_arm64_eq] at h

theorem readStateMem_sound {ro : List SepRegion} {rw : List RWRegion}
    {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    (hread : readStateMem (sepRegionsToMem ro) rw addr w = some bs) :
    ∃ (dq : Dfrac) (R : SepProp),
      bs.length = w.bytes ∧
      (rwRegionsOwn rw ∗ regionsOwn ro ⊢ ptsTo addr dq bs ∗ R) ∧
      (ptsTo addr dq bs ∗ R ⊢ rwRegionsOwn rw ∗ regionsOwn ro) := by
  have h := readStateMem_soundW (W := arm64VDecWorld) hread
  rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h

theorem readRWRegions16_sound {rw : List RWRegion} {addr : BitVec 64}
    {bs : List (BitVec 8)}
    (hread : readRWRegions16 rw addr = .hit bs) :
    ∃ R : SepProp,
      (bs.take 8).length = 8 ∧
      (bs.drop 8).length = 8 ∧
      (rwRegionsOwn rw ⊢ ptsTo addr .full (bs.take 8) ∗ ptsTo (addr + 8#64) .full (bs.drop 8) ∗ R) ∧
      (ptsTo addr .full (bs.take 8) ∗ ptsTo (addr + 8#64) .full (bs.drop 8) ∗ R ⊢ rwRegionsOwn rw) := by
  have h := readRWRegions16_soundW (W := arm64VDecWorld) hread
  rwa [rwRegionsOwnW_arm64_eq] at h

theorem readStateMem16_sound {ro : List SepRegion} {rw : List RWRegion}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hread : readStateMem16 (sepRegionsToMem ro) rw addr = some bs) :
    ∃ (dq : Dfrac) (R : SepProp),
      (bs.take 8).length = 8 ∧
      (bs.drop 8).length = 8 ∧
      (rwRegionsOwn rw ∗ regionsOwn ro ⊢
        ptsTo addr dq (bs.take 8) ∗ ptsTo (addr + 8#64) dq (bs.drop 8) ∗ R) ∧
      (ptsTo addr dq (bs.take 8) ∗ ptsTo (addr + 8#64) dq (bs.drop 8) ∗ R ⊢
        rwRegionsOwn rw ∗ regionsOwn ro) := by
  have h := readStateMem16_soundW (W := arm64VDecWorld) hread
  rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h

theorem readRWRegions32_sound {rw : List RWRegion} {addr : BitVec 64}
    {bs : List (BitVec 8)}
    (hread : readRWRegions32 rw addr = .hit bs) :
    ∃ R : SepProp,
      (bs.take 16).length = 16 ∧
      (bs.drop 16).length = 16 ∧
      (rwRegionsOwn rw ⊢ ptsTo addr .full (bs.take 16) ∗ ptsTo (addr + 16#64) .full (bs.drop 16) ∗ R) ∧
      (ptsTo addr .full (bs.take 16) ∗ ptsTo (addr + 16#64) .full (bs.drop 16) ∗ R ⊢ rwRegionsOwn rw) := by
  have h := readRWRegions32_soundW (W := arm64VDecWorld) hread
  rwa [rwRegionsOwnW_arm64_eq] at h

theorem readStateMem32_sound {ro : List SepRegion} {rw : List RWRegion}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hread : readStateMem32 (sepRegionsToMem ro) rw addr = some bs) :
    ∃ (dq : Dfrac) (R : SepProp),
      (bs.take 16).length = 16 ∧
      (bs.drop 16).length = 16 ∧
      (rwRegionsOwn rw ∗ regionsOwn ro ⊢
        ptsTo addr dq (bs.take 16) ∗ ptsTo (addr + 16#64) dq (bs.drop 16) ∗ R) ∧
      (ptsTo addr dq (bs.take 16) ∗ ptsTo (addr + 16#64) dq (bs.drop 16) ∗ R ⊢
        rwRegionsOwn rw ∗ regionsOwn ro) := by
  have h := readStateMem32_soundW (W := arm64VDecWorld) hread
  rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h

theorem readRWRegionsN_sound {rw : List RWRegion} {addr : BitVec 64} {len : Nat}
    {bs : List (BitVec 8)}
    (hread : readRWRegionsN rw addr len = .hit bs) :
    ∃ R : SepProp,
      bs.length = len ∧
      (rwRegionsOwn rw ⊢ ptsTo addr .full bs ∗ R) ∧
      (ptsTo addr .full bs ∗ R ⊢ rwRegionsOwn rw) := by
  have h := readRWRegionsN_soundW (W := arm64VDecWorld) hread
  rwa [rwRegionsOwnW_arm64_eq] at h

theorem readStateMemN_sound {ro : List SepRegion} {rw : List RWRegion}
    {addr : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    (hread : readStateMemN (sepRegionsToMem ro) rw addr len = some bs) :
    ∃ (dq : Dfrac) (R : SepProp),
      bs.length = len ∧
      (rwRegionsOwn rw ∗ regionsOwn ro ⊢ ptsTo addr dq bs ∗ R) ∧
      (ptsTo addr dq bs ∗ R ⊢ rwRegionsOwn rw ∗ regionsOwn ro) := by
  have h := readStateMemN_soundW (W := arm64VDecWorld) hread
  rwa [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h

theorem writeRWRegions_sound {rw rw' : List RWRegion} {addr : BitVec 64}
    {patch : List (BitVec 8)}
    (hwrite : writeRWRegions rw addr patch = some rw') :
    ∃ R : SepProp,
      (rwRegionsOwn rw ⊢ |==> (ptsToUninit addr patch.length ∗ R)) ∧
      (ptsTo addr .full patch ∗ R ⊢ rwRegionsOwn rw') := by
  have h := writeRWRegions_soundW (W := arm64VDecWorld) hwrite
  rwa [rwRegionsOwnW_arm64_eq, rwRegionsOwnW_arm64_eq] at h

theorem readWriteRWRegions_sound {rw rw' : List RWRegion} {addr : BitVec 64} {w : MemWidth}
    {oldBs newBs : List (BitVec 8)}
    (hread : readRWRegions rw addr w = .hit oldBs)
    (hlenNew : newBs.length = w.bytes)
    (hwrite : writeRWRegions rw addr newBs = some rw') :
    ∃ R : SepProp,
      oldBs.length = w.bytes ∧
      (rwRegionsOwn rw ⊢ ptsTo addr .full oldBs ∗ R) ∧
      (ptsTo addr .full oldBs ∗ R ⊢ rwRegionsOwn rw) ∧
      (ptsTo addr .full newBs ∗ R ⊢ rwRegionsOwn rw') := by
  have h := readWriteRWRegions_soundW (W := arm64VDecWorld) hread hlenNew hwrite
  rwa [rwRegionsOwnW_arm64_eq, rwRegionsOwnW_arm64_eq] at h

/-! ## Soundness of `evalStateOps`, `evalStateFuel`, & `extractState` -/

theorem evalStateOps_sound {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ro : List SepRegion} {ops : List Op} {env env' : List Val}
    {rw rw' : List RWRegion} {R : SepProp} {k : List Val → SepProp → Prop}
    (heval : evalStateOps callees.symAddr (sepRegionsToMem ro) ops env rw = some (env', rw'))
    (hk : wpOps callees ab [] env' (rwRegionsOwn rw' ∗ regionsOwn ro ∗ R) k) :
    wpOps callees ab ops env (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) k := by
  rw [← rwRegionsOwnW_arm64_eq, ← regionsOwnW_arm64_eq] at hk ⊢
  exact wpOps_of_W (evalStateOps_soundW (W := arm64VDecWorld) (callees := callees.toW)
    heval (wpOpsW_of_wpOps hk))

theorem evalStateFuel_sound {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ro : List SepRegion} {post : List Val → SepProp}
    {fuel : Nat} {bid : BlockId} {args retVals : List Val}
    {rw rw' : List RWRegion} {R : SepProp}
    (heval : evalStateFuel fn callees.symAddr (sepRegionsToMem ro) fuel bid args rw =
      some (retVals, rw'))
    (hpost : rwRegionsOwn rw' ∗ regionsOwn ro ∗ R ⊢ post retVals) :
    IRReaches fn callees ab post bid args (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) := by
  rw [← rwRegionsOwnW_arm64_eq, ← regionsOwnW_arm64_eq] at hpost ⊢
  exact irReaches_of_W (evalStateFuel_soundW (W := arm64VDecWorld) (callees := callees.toW)
    heval hpost)

/-- Disjointness-aware variant of `evalStateFuel_sound`: extracts `RWRegionsDisjoint rw` and
    `RWRODisjoint rw (sepRegionsToMem ro)` directly from `rwRegionsOwn rw ∗ regionsOwn ro`
    before evaluating `evalStateFuel`. -/
theorem evalStateFuel_sound_disjoint {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ro : List SepRegion} {post : List Val → SepProp}
    {fuel : Nat} {bid : BlockId} {args retVals : List Val}
    {rw rw' : List RWRegion} {R : SepProp}
    (heval : RWRegionsDisjoint rw → RWRODisjoint rw (sepRegionsToMem ro) →
      evalStateFuel fn callees.symAddr (sepRegionsToMem ro) fuel bid args rw =
        some (retVals, rw'))
    (hpost : rwRegionsOwn rw' ∗ regionsOwn ro ∗ R ⊢ post retVals) :
    IRReaches fn callees ab post bid args (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) := by
  have hdisj : rwRegionsOwn rw ∗ regionsOwn ro ∗ R ⊢
      ⌜RWRegionsDisjoint rw ∧ RWRODisjoint rw (sepRegionsToMem ro)⌝ ∗
        (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) := by
    have h1 := sepConj_mono_left R (rwRegionsOwn_regionsOwn_extract_disjoint rw ro)
    exact Entails.trans (by sep_perm) (Entails.trans h1 (by sep_perm))
  refine IRReaches.conseq hdisj (IRReaches.pure_left fun ⟨hdRW, hdRO⟩ => ?_)
  exact evalStateFuel_sound (heval hdRW hdRO) hpost

/-- Soundness corollary for acyclic state-passing functions certified by `extractState`. -/
theorem extractState_sound {fn : IRFn} {p : StateProg} {callees : CalleeEnv}
    {ab : AllocaId → BitVec 64} {ro : List SepRegion} {post : List Val → SepProp}
    {args retVals : List Val} {rw rw' : List RWRegion} {R : SepProp}
    (hextract : extractState fn = some p)
    (heval : evalState p callees.symAddr (sepRegionsToMem ro) args rw = some (retVals, rw'))
    (hpost : rwRegionsOwn rw' ∗ regionsOwn ro ∗ R ⊢ post retVals) :
    IRReaches fn callees ab post fn.entry args (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) := by
  rw [← rwRegionsOwnW_arm64_eq, ← regionsOwnW_arm64_eq] at hpost ⊢
  exact irReaches_of_W (extractState_soundW (W := arm64VDecWorld) (callees := callees.toW)
    hextract heval hpost)

end VDec.Extract
