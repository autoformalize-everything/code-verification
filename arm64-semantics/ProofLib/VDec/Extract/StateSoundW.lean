/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.State
public import ProofLib.VDec.Extract.SoundW

/-!
# World-Parametric Soundness of `VDec.Extract.State` (`VDec.Extract.StateSoundW`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Connects the state-passing read-write `LowIR` evaluator (`evalStateOps`,
  `evalStateFuel`, `evalState`) directly to `VDec.IR.wpOpsW` and `VDec.IR.IRReachesW` over
  any separation-logic world `W : VDecWorld`.
-/

public section

set_option autoImplicit false

namespace VDec.Extract

open AsmCore AtomSep VDec.IR

/-! ## Read-Write Region Ownership Predicates over `W : VDecWorld` -/

/-- Byte-by-byte exclusive ownership of a possibly partially initialized buffer over `W`. -/
@[expose] def rwBytesOwnAuxW (W : VDecWorld) (base : BitVec 64) :
    List (Option (BitVec 8)) → W.Prop_
  | [] => W.emp
  | some b :: rest => W.sepConj (W.ptsTo base .full [b]) (rwBytesOwnAuxW W (base + 1#64) rest)
  | none :: rest => W.sepConj (W.ptsToUninit base 1) (rwBytesOwnAuxW W (base + 1#64) rest)

/-- Exclusive ownership of a read-write byte buffer carrying its 64-bit address-space length bound. -/
@[expose] def rwBytesOwnW (W : VDecWorld) (base : BitVec 64) (obs : List (Option (BitVec 8))) :
    W.Prop_ :=
  W.sepConj (W.pure (obs.length ≤ 2 ^ 64)) (rwBytesOwnAuxW W base obs)

/-- Separating conjunction of read-write region ownership over a list of `RWRegion`s. -/
@[expose] def rwRegionsOwnW (W : VDecWorld) : List RWRegion → W.Prop_
  | [] => W.emp
  | (base, obs) :: rest => W.sepConj (rwBytesOwnW W base obs) (rwRegionsOwnW W rest)

/-! ## Pure Address & Length Helpers -/

private theorem addr_eq_base_add_sub_toNatW' (base addr : BitVec 64) :
    addr = base + BitVec.ofNat 64 (addr - base).toNat := by
  have h1 : BitVec.ofNat 64 (addr - base).toNat = addr - base := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [h1, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem base_add_one_add_ofNatW (base : BitVec 64) (n : Nat) :
    (base + 1#64) + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]

private theorem encodeStoreVal_lenW (w : MemWidth) (v : Val) :
    (encodeStoreVal w v).length = w.bytes := by
  cases w <;> rfl

/-- Helper: reassociate `((A ∗ (B ∗ C)) ∗ D) = (B ∗ (A ∗ (C ∗ D)))`. -/
private theorem sep_pull_mid4 (W : VDecWorld) (A B C D : W.Prop_) :
    W.sepConj (W.sepConj A (W.sepConj B C)) D =
      W.sepConj B (W.sepConj A (W.sepConj C D)) := by
  rw [W.sepConj_assoc, W.sepConj_assoc, W.sepConj_left_comm A B]

/-- Helper: move `P` past two leading conjuncts: `A ∗ (B ∗ (P ∗ C)) = P ∗ ((A ∗ B) ∗ C)`. -/
private theorem sep_pull_pure_pair (W : VDecWorld) (A B P C : W.Prop_) :
    W.sepConj A (W.sepConj B (W.sepConj P C)) =
      W.sepConj P (W.sepConj (W.sepConj A B) C) := by
  rw [W.sepConj_left_comm B P, W.sepConj_left_comm A P, ← W.sepConj_assoc A B C]

/-! ## Bridge Lemmas (`rwBytesOwnW` ↔ `ptsTo` / `ptsToUninit`) -/

theorem rwBytesOwnAuxW_append (W : VDecWorld) (base : BitVec 64)
    (obs1 obs2 : List (Option (BitVec 8))) :
    rwBytesOwnAuxW W base (obs1 ++ obs2) =
      W.sepConj (rwBytesOwnAuxW W base obs1)
        (rwBytesOwnAuxW W (base + BitVec.ofNat 64 obs1.length) obs2) := by
  induction obs1 generalizing base with
  | nil =>
      simp only [List.nil_append, List.length_nil, rwBytesOwnAuxW, BitVec.add_zero, W.emp_sepConj]
  | cons ob rest ih =>
      cases ob with
      | some b =>
          simp only [List.cons_append, List.length_cons, rwBytesOwnAuxW]
          rw [ih (base + 1#64), base_add_one_add_ofNatW, W.sepConj_assoc]
      | none =>
          simp only [List.cons_append, List.length_cons, rwBytesOwnAuxW]
          rw [ih (base + 1#64), base_add_one_add_ofNatW, W.sepConj_assoc]

theorem rwBytesOwnW_append {W : VDecWorld} {base : BitVec 64}
    {obs1 obs2 : List (Option (BitVec 8))}
    (h : obs1.length + obs2.length ≤ 2 ^ 64) :
    rwBytesOwnW W base (obs1 ++ obs2) =
      W.sepConj (rwBytesOwnW W base obs1)
        (rwBytesOwnW W (base + BitVec.ofNat 64 obs1.length) obs2) := by
  have h12 : (obs1 ++ obs2).length ≤ 2 ^ 64 := by simp; omega
  have h1 : obs1.length ≤ 2 ^ 64 := by omega
  have h2 : obs2.length ≤ 2 ^ 64 := by omega
  unfold rwBytesOwnW
  rw [W.pure_eq_emp_of_true h12, W.pure_eq_emp_of_true h1, W.pure_eq_emp_of_true h2,
      W.emp_sepConj, W.emp_sepConj, W.emp_sepConj, rwBytesOwnAuxW_append]

private theorem ptsTo_eq_rwBytesOwnAuxW {W : VDecWorld} {base : BitVec 64}
    {bs : List (BitVec 8)} (h : bs.length ≤ 2 ^ 64) :
    W.ptsTo base .full bs = rwBytesOwnAuxW W base (bs.map some) := by
  induction bs generalizing base with
  | nil => simp only [List.map_nil, rwBytesOwnAuxW, W.ptsTo_nil]
  | cons b rest ih =>
      have hlen : [b].length + rest.length ≤ 2 ^ 64 := by simp at h ⊢; omega
      have hrest : rest.length ≤ 2 ^ 64 := by simp at h; omega
      have hcons : b :: rest = [b] ++ rest := rfl
      rw [hcons, W.ptsTo_append hlen]
      simp only [List.length_singleton, List.singleton_append, List.map_cons, rwBytesOwnAuxW]
      rw [ih hrest]

theorem ptsTo_to_rwBytesOwnW (W : VDecWorld) (base : BitVec 64) (bs : List (BitVec 8)) :
    W.Entails (W.ptsTo base .full bs) (rwBytesOwnW W base (bs.map some)) := by
  refine W.entails_trans (W.assert_pure_left (W.ptsTo_length_le base .full bs)) ?_
  apply W.pure_sepConj_elim_left
  intro hlen
  unfold rwBytesOwnW
  refine W.pure_sepConj_intro_left (by simpa using hlen) ?_
  exact W.entails_of_eq (ptsTo_eq_rwBytesOwnAuxW hlen)

theorem rwBytesOwnW_to_ptsTo (W : VDecWorld) (base : BitVec 64) (bs : List (BitVec 8)) :
    W.Entails (rwBytesOwnW W base (bs.map some)) (W.ptsTo base .full bs) := by
  unfold rwBytesOwnW
  apply W.pure_sepConj_elim_left
  intro hlen
  have hlen' : bs.length ≤ 2 ^ 64 := by simpa using hlen
  exact W.entails_of_eq (ptsTo_eq_rwBytesOwnAuxW hlen').symm

private theorem ptsToUninit_eq_rwBytesOwnAuxW {W : VDecWorld} {base : BitVec 64} {len : Nat}
    (h : len ≤ 2 ^ 64) :
    W.ptsToUninit base len = rwBytesOwnAuxW W base (List.replicate len none) := by
  induction len generalizing base with
  | zero => simp only [List.replicate_zero, rwBytesOwnAuxW, W.ptsToUninit_zero]
  | succ n ih =>
      have hadd : 1 + n ≤ 2 ^ 64 := by omega
      have hn : n ≤ 2 ^ 64 := by omega
      have hsucc : n + 1 = 1 + n := by omega
      rw [hsucc, W.ptsToUninit_add hadd]
      simp only [← hsucc, List.replicate_succ, rwBytesOwnAuxW]
      rw [ih hn]

theorem ptsToUninit_to_rwBytesOwnW (W : VDecWorld) (base : BitVec 64) (len : Nat) :
    W.Entails (W.ptsToUninit base len) (rwBytesOwnW W base (List.replicate len none)) := by
  refine W.entails_trans (W.assert_pure_left (W.ptsToUninit_length_le base len)) ?_
  apply W.pure_sepConj_elim_left
  intro hlen
  unfold rwBytesOwnW
  refine W.pure_sepConj_intro_left (by simpa using hlen) ?_
  exact W.entails_of_eq (ptsToUninit_eq_rwBytesOwnAuxW hlen)

theorem rwBytesOwnW_to_ptsToUninit_exact (W : VDecWorld) (base : BitVec 64) (len : Nat) :
    W.Entails (rwBytesOwnW W base (List.replicate len none)) (W.ptsToUninit base len) := by
  unfold rwBytesOwnW
  apply W.pure_sepConj_elim_left
  intro hlen
  have hlen' : len ≤ 2 ^ 64 := by simpa using hlen
  exact W.entails_of_eq (ptsToUninit_eq_rwBytesOwnAuxW hlen').symm

private theorem rwBytesOwnAuxW_to_ptsToUninit {W : VDecWorld} {base : BitVec 64}
    {obs : List (Option (BitVec 8))} (h : obs.length ≤ 2 ^ 64) :
    W.Entails (rwBytesOwnAuxW W base obs) (W.bupd (W.ptsToUninit base obs.length)) := by
  induction obs generalizing base with
  | nil =>
      simp only [rwBytesOwnAuxW, List.length_nil, W.ptsToUninit_zero]
      exact W.bupd_intro W.emp
  | cons ob rest ih =>
      have hrest : rest.length ≤ 2 ^ 64 := by simp at h; omega
      have h1r : 1 + rest.length ≤ 2 ^ 64 := by simp at h; omega
      have hlen_eq : (ob :: rest).length = 1 + rest.length := by simp; omega
      rw [hlen_eq, W.ptsToUninit_add h1r]
      cases ob with
      | some b =>
          dsimp only [rwBytesOwnAuxW]
          have hhd : W.Entails (W.ptsTo base .full [b]) (W.bupd (W.ptsToUninit base 1)) :=
            W.ptsTo_uninit_of_full base [b]
          exact W.entails_trans (W.sepConj_mono hhd (ih hrest)) (W.bupd_sepConj _ _)
      | none =>
          dsimp only [rwBytesOwnAuxW]
          have hhd := W.bupd_intro (W.ptsToUninit base 1)
          exact W.entails_trans (W.sepConj_mono hhd (ih hrest)) (W.bupd_sepConj _ _)

theorem rwBytesOwnW_to_ptsToUninit (W : VDecWorld) (base : BitVec 64)
    (obs : List (Option (BitVec 8))) :
    W.Entails (rwBytesOwnW W base obs) (W.bupd (W.ptsToUninit base obs.length)) := by
  unfold rwBytesOwnW
  apply W.pure_sepConj_elim_left
  intro hlen
  exact rwBytesOwnAuxW_to_ptsToUninit hlen

/-- Non-empty `rwBytesOwnW` entails the canonical user virtual-address bound `W.vaLimit`. -/
theorem rwBytesOwnW_va_bound {W : VDecWorld} {base : BitVec 64} {obs : List (Option (BitVec 8))}
    (hpos : 0 < obs.length) :
    W.Entails (rwBytesOwnW W base obs) (W.pure (base.toNat + obs.length ≤ W.vaLimit)) :=
  W.entails_trans (rwBytesOwnW_to_ptsToUninit W base obs)
    (W.entails_trans (W.bupd_mono (W.ptsToUninit_va_bound hpos)) W.bupd_pure_elim)

/-- Separating conjunction of `rwBytesOwnW` and `ptsTo` entails address-range disjointness. -/
theorem rwBytesOwnW_disjoint_ptsTo (W : VDecWorld) (a1 : BitVec 64)
    (obs : List (Option (BitVec 8))) (a2 : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    W.Entails (W.sepConj (rwBytesOwnW W a1 obs) (W.ptsTo a2 dq bs))
      (W.pure (obs.length = 0 ∨ bs.length = 0 ∨
        a1.toNat + obs.length ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat)) :=
  W.entails_trans (W.sepConj_mono_left (W.ptsTo a2 dq bs) (rwBytesOwnW_to_ptsToUninit W a1 obs))
    (W.entails_trans (W.bupd_frame_r _ _)
      (W.entails_trans (W.bupd_mono W.ptsToUninit_disjoint_ptsTo) W.bupd_pure_elim))

/-- Separating conjunction of two `rwBytesOwnW` regions entails address-range disjointness. -/
theorem rwBytesOwnW_disjoint_rwBytesOwnW (W : VDecWorld) (a1 : BitVec 64)
    (obs1 : List (Option (BitVec 8))) (a2 : BitVec 64) (obs2 : List (Option (BitVec 8))) :
    W.Entails (W.sepConj (rwBytesOwnW W a1 obs1) (rwBytesOwnW W a2 obs2))
      (W.pure (obs1.length = 0 ∨ obs2.length = 0 ∨
        a1.toNat + obs1.length ≤ a2.toNat ∨ a2.toNat + obs2.length ≤ a1.toNat)) :=
  W.entails_trans
    (W.sepConj_mono (rwBytesOwnW_to_ptsToUninit W a1 obs1) (rwBytesOwnW_to_ptsToUninit W a2 obs2))
    (W.entails_trans (W.bupd_sepConj _ _)
      (W.entails_trans (W.bupd_mono W.ptsToUninit_disjoint_uninit) W.bupd_pure_elim))

/-- Direct non-overlap fact when reading an RO `ptsTo` separated by `∗` from `rwBytesOwnW`. -/
theorem rwBytesOwnW_ptsTo_noOverlap (W : VDecWorld) (a1 : BitVec 64)
    (obs : List (Option (BitVec 8))) (a2 : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    W.Entails (W.sepConj (rwBytesOwnW W a1 obs) (W.ptsTo a2 dq bs))
      (W.pure (∀ off w, 0 < w → off + w ≤ bs.length →
        ¬ ((a2 + BitVec.ofNat 64 off - a1).toNat + w ≤ obs.length))) := by
  by_cases h1 : obs.length = 0
  · exact W.pure_intro fun _ _ hw _ hle => by omega
  · by_cases h2 : bs.length = 0
    · exact W.pure_intro fun _ _ hw hoff _ => by omega
    · have hva1 : W.Entails (W.sepConj (rwBytesOwnW W a1 obs) (W.ptsTo a2 dq bs))
          (W.pure (a1.toNat + obs.length ≤ W.vaLimit)) :=
        W.entails_trans (W.sepConj_elim_left _ _) (rwBytesOwnW_va_bound (W := W) (Nat.pos_of_ne_zero h1))
      have hne2 : bs ≠ [] := fun hnil => h2 (by simp [hnil])
      have hva2 : W.Entails (W.sepConj (rwBytesOwnW W a1 obs) (W.ptsTo a2 dq bs))
          (W.pure (a2.toNat + bs.length ≤ W.vaLimit)) :=
        W.entails_trans (W.sepConj_elim_right _ _) (W.ptsTo_va_bound hne2)
      refine W.entails_trans (W.assert_pure_left hva1) ?_
      apply W.pure_sepConj_elim_left; intro hva1'
      refine W.entails_trans (W.assert_pure_left hva2) ?_
      apply W.pure_sepConj_elim_left; intro hva2'
      refine W.entails_trans (W.assert_pure_left (rwBytesOwnW_disjoint_ptsTo W a1 obs a2 dq bs)) ?_
      apply W.pure_sepConj_elim_left; intro hdisj
      have hdisj' : a1.toNat + obs.length ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat := by
        rcases hdisj with h | h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact Or.inl h
        · exact Or.inr h
      exact W.pure_intro fun off w hw hoff =>
        not_in_region_of_disjoint rfl hw hoff (Nat.le_trans hva1' W.vaLimit_le)
          (Nat.le_trans hva2' W.vaLimit_le) hdisj'

/-- Direct non-overlap fact across two disjoint `rwBytesOwnW` regions separated by `∗`. -/
theorem rwBytesOwnW_rwBytesOwnW_noOverlap (W : VDecWorld) (a1 : BitVec 64)
    (obs1 : List (Option (BitVec 8))) (a2 : BitVec 64) (obs2 : List (Option (BitVec 8))) :
    W.Entails (W.sepConj (rwBytesOwnW W a1 obs1) (rwBytesOwnW W a2 obs2))
      (W.pure (∀ off w, 0 < w → off + w ≤ obs2.length →
        ¬ ((a2 + BitVec.ofNat 64 off - a1).toNat + w ≤ obs1.length))) := by
  by_cases h1 : obs1.length = 0
  · exact W.pure_intro fun _ _ hw _ hle => by omega
  · by_cases h2 : obs2.length = 0
    · exact W.pure_intro fun _ _ hw hoff _ => by omega
    · have hva1 : W.Entails (W.sepConj (rwBytesOwnW W a1 obs1) (rwBytesOwnW W a2 obs2))
          (W.pure (a1.toNat + obs1.length ≤ W.vaLimit)) :=
        W.entails_trans (W.sepConj_elim_left _ _) (rwBytesOwnW_va_bound (W := W) (Nat.pos_of_ne_zero h1))
      have hva2 : W.Entails (W.sepConj (rwBytesOwnW W a1 obs1) (rwBytesOwnW W a2 obs2))
          (W.pure (a2.toNat + obs2.length ≤ W.vaLimit)) :=
        W.entails_trans (W.sepConj_elim_right _ _) (rwBytesOwnW_va_bound (W := W) (Nat.pos_of_ne_zero h2))
      refine W.entails_trans (W.assert_pure_left hva1) ?_
      apply W.pure_sepConj_elim_left; intro hva1'
      refine W.entails_trans (W.assert_pure_left hva2) ?_
      apply W.pure_sepConj_elim_left; intro hva2'
      refine W.entails_trans (W.assert_pure_left (rwBytesOwnW_disjoint_rwBytesOwnW W a1 obs1 a2 obs2)) ?_
      apply W.pure_sepConj_elim_left; intro hdisj
      have hdisj' : a1.toNat + obs1.length ≤ a2.toNat ∨ a2.toNat + obs2.length ≤ a1.toNat := by
        rcases hdisj with h | h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact Or.inl h
        · exact Or.inr h
      exact W.pure_intro fun off w hw hoff =>
        not_in_region_of_disjoint rfl hw hoff (Nat.le_trans hva1' W.vaLimit_le)
          (Nat.le_trans hva2' W.vaLimit_le) hdisj'

/-! ## Focusing & Soundness of `readRWRegions`, `readStateMem`, & `writeRWRegions` -/

private theorem rwBytesOwnAuxW_split_three {W : VDecWorld} {base addr : BitVec 64}
    {obs : List (Option (BitVec 8))} {off len : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ obs.length) :
    rwBytesOwnAuxW W base obs =
      W.sepConj (rwBytesOwnAuxW W base (obs.take off))
        (W.sepConj (rwBytesOwnAuxW W addr (readOptSlice obs off len))
          (rwBytesOwnAuxW W (base + BitVec.ofNat 64 (off + len)) (obs.drop (off + len)))) := by
  have hpre : (obs.take off).length = off := by simp; omega
  have hmid : (readOptSlice obs off len).length = len := readOptSlice_length hbnd
  have hsp : rwBytesOwnAuxW W base obs =
      rwBytesOwnAuxW W base (obs.take off ++ readOptSlice obs off len ++ obs.drop (off + len)) :=
    congrArg (rwBytesOwnAuxW W base) (split_optSlice_three hbnd)
  rw [hsp, rwBytesOwnAuxW_append, rwBytesOwnAuxW_append, List.length_append, hpre, hmid, ← haddr,
      W.sepConj_assoc]

/-- Common focusing core for any initialized slice `[off, off + len)` inside a single RW region. -/
private theorem rwRegion_focus_sliceW {W : VDecWorld} {base addr : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {len : Nat} {bs : List (BitVec 8)}
    (hbnd : (addr - base).toNat + len ≤ obs.length)
    (hslice : readOptSlice obs (addr - base).toNat len = bs.map some)
    (hlen : bs.length = len) :
    ∃ R : W.Prop_,
      W.Entails (rwRegionsOwnW W ((base, obs) :: rest)) (W.sepConj (W.ptsTo addr .full bs) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr .full bs) R) (rwRegionsOwnW W ((base, obs) :: rest)) := by
  have haddr := addr_eq_base_add_sub_toNatW' base addr
  have hsplit := rwBytesOwnAuxW_split_three (W := W) (obs := obs) haddr hbnd
  let preP := rwBytesOwnAuxW W base (obs.take (addr - base).toNat)
  let sufP := rwBytesOwnAuxW W (base + BitVec.ofNat 64 ((addr - base).toNat + len))
    (obs.drop ((addr - base).toNat + len))
  let restP := rwRegionsOwnW W rest
  let R : W.Prop_ := W.sepConj (W.pure (obs.length ≤ 2 ^ 64)) (W.sepConj preP (W.sepConj sufP restP))
  refine ⟨R, ?_, ?_⟩
  · dsimp only [rwRegionsOwnW, rwBytesOwnW, R, preP, sufP, restP]
    rw [W.sepConj_assoc]
    apply W.pure_sepConj_elim_left; intro h264
    have hbs264 : bs.length ≤ 2 ^ 64 := by omega
    rw [hsplit, hslice, ← ptsTo_eq_rwBytesOwnAuxW hbs264]
    rw [sep_pull_mid4]
    exact W.sepConj_mono_right _ (W.pure_sepConj_intro_left h264 W.entails_refl)
  · dsimp only [rwRegionsOwnW, rwBytesOwnW, R, preP, sufP, restP]
    rw [W.sepConj_left_comm (W.ptsTo addr .full bs) (W.pure (obs.length ≤ 2 ^ 64))]
    apply W.pure_sepConj_elim_left; intro h264
    have hbs264 : bs.length ≤ 2 ^ 64 := by omega
    rw [W.sepConj_assoc, hsplit, hslice, ← ptsTo_eq_rwBytesOwnAuxW hbs264, sep_pull_mid4]
    exact W.pure_sepConj_intro_left h264 W.entails_refl

theorem readRWRegions_soundW {W : VDecWorld} {rw : List RWRegion} {addr : BitVec 64} {w : MemWidth}
    {bs : List (BitVec 8)}
    (hread : readRWRegions rw addr w = .hit bs) :
    ∃ R : W.Prop_,
      bs.length = w.bytes ∧
      W.Entails (rwRegionsOwnW W rw) (W.sepConj (W.ptsTo addr .full bs) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr .full bs) R) (rwRegionsOwnW W rw) := by
  induction rw with
  | nil => simp [readRWRegions] at hread
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      unfold readRWRegions at hread
      dsimp only at hread
      by_cases hcond : decide ((addr - base).toNat + w.bytes ≤ obs.length) = true
      · rw [ite_eq_left hcond] at hread
        have hbnd : (addr - base).toNat + w.bytes ≤ obs.length := of_decide_eq_true hcond
        cases hopt : readOptBytes (readOptSlice obs (addr - base).toNat w.bytes) with
        | none => rw [hopt] at hread; cases hread
        | some bs' =>
            rw [hopt] at hread; cases hread
            have hslice := readOptBytes_eq_some_iff.mp hopt
            have hlen : bs.length = w.bytes := by
              rw [readOptBytes_length hopt, readOptSlice_length hbnd]
            obtain ⟨R, hfwd, hbwd⟩ := rwRegion_focus_sliceW (W := W) (rest := rest) hbnd hslice hlen
            exact ⟨R, hlen, hfwd, hbwd⟩
      · rw [ite_eq_right hcond] at hread
        rcases ih hread with ⟨R', hlen, hfwd, hbwd⟩
        refine ⟨W.sepConj (rwBytesOwnW W base obs) R', hlen, ?_, ?_⟩
        · dsimp only [rwRegionsOwnW]
          exact W.entails_trans (W.sepConj_mono_right _ hfwd)
            (W.entails_of_eq (W.sepConj_left_comm _ _ _))
        · dsimp only [rwRegionsOwnW]
          exact W.entails_trans (W.entails_of_eq (W.sepConj_left_comm _ _ _))
            (W.sepConj_mono_right _ hbwd)

theorem readStateMem_soundW {W : VDecWorld} {ro : List SepRegion} {rw : List RWRegion}
    {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    (hread : readStateMem (sepRegionsToMem ro) rw addr w = some bs) :
    ∃ (dq : Dfrac) (R : W.Prop_),
      bs.length = w.bytes ∧
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro))
        (W.sepConj (W.ptsTo addr dq bs) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr dq bs) R)
        (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro)) := by
  unfold readStateMem at hread
  cases hrw : readRWRegions rw addr w with
  | hit bs' =>
      simp only [hrw, Option.some.injEq] at hread; subst hread
      rcases readRWRegions_soundW (W := W) hrw with ⟨Rrw, hlen, hfwd, hbwd⟩
      refine ⟨.full, W.sepConj Rrw (regionsOwnW W ro), hlen, ?_, ?_⟩
      · exact W.entails_trans (W.sepConj_mono_left _ hfwd)
          (W.entails_of_eq (W.sepConj_assoc _ _ _))
      · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
          (W.sepConj_mono_left _ hbwd)
  | uninit => simp [hrw] at hread
  | miss =>
      simp only [hrw] at hread
      rcases readMemRegions_soundW (W := W) hread with ⟨dq, Rro, hlen, hfwd, hbwd⟩
      refine ⟨dq, W.sepConj (rwRegionsOwnW W rw) Rro, hlen, ?_, ?_⟩
      · exact W.entails_trans (W.sepConj_mono_right _ hfwd)
          (W.entails_of_eq (W.sepConj_left_comm _ _ _))
      · exact W.entails_trans (W.entails_of_eq (W.sepConj_left_comm _ _ _))
          (W.sepConj_mono_right _ hbwd)

theorem readRWRegions16_soundW {W : VDecWorld} {rw : List RWRegion} {addr : BitVec 64}
    {bs : List (BitVec 8)}
    (hread : readRWRegions16 rw addr = .hit bs) :
    ∃ R : W.Prop_,
      (bs.take 8).length = 8 ∧
      (bs.drop 8).length = 8 ∧
      W.Entails (rwRegionsOwnW W rw)
        (W.sepConj (W.ptsTo addr .full (bs.take 8))
          (W.sepConj (W.ptsTo (addr + 8#64) .full (bs.drop 8)) R)) ∧
      W.Entails
        (W.sepConj (W.ptsTo addr .full (bs.take 8))
          (W.sepConj (W.ptsTo (addr + 8#64) .full (bs.drop 8)) R))
        (rwRegionsOwnW W rw) := by
  induction rw with
  | nil => simp [readRWRegions16] at hread
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      unfold readRWRegions16 at hread; dsimp only at hread
      by_cases hcond : decide ((addr - base).toNat + 16 ≤ obs.length) = true
      · rw [ite_eq_left hcond] at hread
        have hbnd : (addr - base).toNat + 16 ≤ obs.length := of_decide_eq_true hcond
        cases hopt : readOptBytes (readOptSlice obs (addr - base).toNat 16) with
        | none => rw [hopt] at hread; cases hread
        | some bs' =>
            rw [hopt] at hread; cases hread
            have hslice := readOptBytes_eq_some_iff.mp hopt
            have hlen : bs.length = 16 := by
              rw [readOptBytes_length hopt, readOptSlice_length hbnd]
            have hlen1 : (bs.take 8).length = 8 := by rw [List.length_take]; omega
            have hlen2 : (bs.drop 8).length = 8 := by rw [List.length_drop]; omega
            have hpair :
                W.ptsTo addr .full bs =
                  W.sepConj (W.ptsTo addr .full (bs.take 8))
                    (W.ptsTo (addr + 8#64) .full (bs.drop 8)) := by
              have happ := W.ptsTo_append (addr := addr) (dq := .full)
                (bs1 := bs.take 8) (bs2 := bs.drop 8) (by rw [hlen1, hlen2]; decide)
              rw [List.take_append_drop, hlen1] at happ
              exact happ
            obtain ⟨R, hfwd, hbwd⟩ := rwRegion_focus_sliceW (W := W) (rest := rest) hbnd hslice hlen
            refine ⟨R, hlen1, hlen2, ?_, ?_⟩
            · rw [hpair, W.sepConj_assoc] at hfwd; exact hfwd
            · rw [hpair, W.sepConj_assoc] at hbwd; exact hbwd
      · rw [ite_eq_right hcond] at hread
        rcases ih hread with ⟨R', hlen1, hlen2, hfwd, hbwd⟩
        refine ⟨W.sepConj (rwBytesOwnW W base obs) R', hlen1, hlen2, ?_, ?_⟩
        · dsimp only [rwRegionsOwnW]
          refine W.entails_trans (W.sepConj_mono_right _ hfwd) ?_
          rw [W.sepConj_left_comm (rwBytesOwnW W base obs),
              W.sepConj_left_comm (rwBytesOwnW W base obs)]
          exact W.entails_refl
        · dsimp only [rwRegionsOwnW]
          refine W.entails_trans ?_ (W.sepConj_mono_right _ hbwd)
          rw [W.sepConj_left_comm (rwBytesOwnW W base obs),
              W.sepConj_left_comm (rwBytesOwnW W base obs)]
          exact W.entails_refl

theorem readStateMem16_soundW {W : VDecWorld} {ro : List SepRegion} {rw : List RWRegion}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hread : readStateMem16 (sepRegionsToMem ro) rw addr = some bs) :
    ∃ (dq : Dfrac) (R : W.Prop_),
      (bs.take 8).length = 8 ∧
      (bs.drop 8).length = 8 ∧
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro))
        (W.sepConj (W.ptsTo addr dq (bs.take 8))
          (W.sepConj (W.ptsTo (addr + 8#64) dq (bs.drop 8)) R)) ∧
      W.Entails
        (W.sepConj (W.ptsTo addr dq (bs.take 8))
          (W.sepConj (W.ptsTo (addr + 8#64) dq (bs.drop 8)) R))
        (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro)) := by
  unfold readStateMem16 at hread
  cases hrw : readRWRegions16 rw addr with
  | hit bs' =>
      simp only [hrw, Option.some.injEq] at hread; subst hread
      rcases readRWRegions16_soundW (W := W) hrw with ⟨Rrw, hlen1, hlen2, hfwd, hbwd⟩
      refine ⟨.full, W.sepConj Rrw (regionsOwnW W ro), hlen1, hlen2, ?_, ?_⟩
      · exact W.entails_trans (W.sepConj_mono_left _ hfwd)
          (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
      · exact W.entails_trans
          (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
          (W.sepConj_mono_left _ hbwd)
  | uninit => simp [hrw] at hread
  | miss =>
      simp only [hrw] at hread
      rcases readMemRegions16_soundW (W := W) hread with ⟨dq, Rro, hlen1, hlen2, hfwd, hbwd⟩
      refine ⟨dq, W.sepConj (rwRegionsOwnW W rw) Rro, hlen1, hlen2, ?_, ?_⟩
      · refine W.entails_trans (W.sepConj_mono_right _ hfwd) ?_
        rw [W.sepConj_left_comm (rwRegionsOwnW W rw), W.sepConj_left_comm (rwRegionsOwnW W rw)]
        exact W.entails_refl
      · refine W.entails_trans ?_ (W.sepConj_mono_right _ hbwd)
        rw [W.sepConj_left_comm (rwRegionsOwnW W rw), W.sepConj_left_comm (rwRegionsOwnW W rw)]
        exact W.entails_refl

theorem readRWRegions32_soundW {W : VDecWorld} {rw : List RWRegion} {addr : BitVec 64}
    {bs : List (BitVec 8)}
    (hread : readRWRegions32 rw addr = .hit bs) :
    ∃ R : W.Prop_,
      (bs.take 16).length = 16 ∧
      (bs.drop 16).length = 16 ∧
      W.Entails (rwRegionsOwnW W rw)
        (W.sepConj (W.ptsTo addr .full (bs.take 16))
          (W.sepConj (W.ptsTo (addr + 16#64) .full (bs.drop 16)) R)) ∧
      W.Entails
        (W.sepConj (W.ptsTo addr .full (bs.take 16))
          (W.sepConj (W.ptsTo (addr + 16#64) .full (bs.drop 16)) R))
        (rwRegionsOwnW W rw) := by
  induction rw with
  | nil => simp [readRWRegions32] at hread
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      unfold readRWRegions32 at hread; dsimp only at hread
      by_cases hcond : decide ((addr - base).toNat + 32 ≤ obs.length) = true
      · rw [ite_eq_left hcond] at hread
        have hbnd : (addr - base).toNat + 32 ≤ obs.length := of_decide_eq_true hcond
        cases hopt : readOptBytes (readOptSlice obs (addr - base).toNat 32) with
        | none => rw [hopt] at hread; cases hread
        | some bs' =>
            rw [hopt] at hread; cases hread
            have hslice := readOptBytes_eq_some_iff.mp hopt
            have hlen : bs.length = 32 := by
              rw [readOptBytes_length hopt, readOptSlice_length hbnd]
            have hlen1 : (bs.take 16).length = 16 := by rw [List.length_take]; omega
            have hlen2 : (bs.drop 16).length = 16 := by rw [List.length_drop]; omega
            have hpair :
                W.ptsTo addr .full bs =
                  W.sepConj (W.ptsTo addr .full (bs.take 16))
                    (W.ptsTo (addr + 16#64) .full (bs.drop 16)) := by
              have happ := W.ptsTo_append (addr := addr) (dq := .full)
                (bs1 := bs.take 16) (bs2 := bs.drop 16) (by rw [hlen1, hlen2]; decide)
              rw [List.take_append_drop, hlen1] at happ
              exact happ
            obtain ⟨R, hfwd, hbwd⟩ := rwRegion_focus_sliceW (W := W) (rest := rest) hbnd hslice hlen
            refine ⟨R, hlen1, hlen2, ?_, ?_⟩
            · rw [hpair, W.sepConj_assoc] at hfwd; exact hfwd
            · rw [hpair, W.sepConj_assoc] at hbwd; exact hbwd
      · rw [ite_eq_right hcond] at hread
        rcases ih hread with ⟨R', hlen1, hlen2, hfwd, hbwd⟩
        refine ⟨W.sepConj (rwBytesOwnW W base obs) R', hlen1, hlen2, ?_, ?_⟩
        · dsimp only [rwRegionsOwnW]
          refine W.entails_trans (W.sepConj_mono_right _ hfwd) ?_
          rw [W.sepConj_left_comm (rwBytesOwnW W base obs),
              W.sepConj_left_comm (rwBytesOwnW W base obs)]
          exact W.entails_refl
        · dsimp only [rwRegionsOwnW]
          refine W.entails_trans ?_ (W.sepConj_mono_right _ hbwd)
          rw [W.sepConj_left_comm (rwBytesOwnW W base obs),
              W.sepConj_left_comm (rwBytesOwnW W base obs)]
          exact W.entails_refl

theorem readStateMem32_soundW {W : VDecWorld} {ro : List SepRegion} {rw : List RWRegion}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hread : readStateMem32 (sepRegionsToMem ro) rw addr = some bs) :
    ∃ (dq : Dfrac) (R : W.Prop_),
      (bs.take 16).length = 16 ∧
      (bs.drop 16).length = 16 ∧
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro))
        (W.sepConj (W.ptsTo addr dq (bs.take 16))
          (W.sepConj (W.ptsTo (addr + 16#64) dq (bs.drop 16)) R)) ∧
      W.Entails
        (W.sepConj (W.ptsTo addr dq (bs.take 16))
          (W.sepConj (W.ptsTo (addr + 16#64) dq (bs.drop 16)) R))
        (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro)) := by
  unfold readStateMem32 at hread
  cases hrw : readRWRegions32 rw addr with
  | hit bs' =>
      simp only [hrw, Option.some.injEq] at hread; subst hread
      rcases readRWRegions32_soundW (W := W) hrw with ⟨Rrw, hlen1, hlen2, hfwd, hbwd⟩
      refine ⟨.full, W.sepConj Rrw (regionsOwnW W ro), hlen1, hlen2, ?_, ?_⟩
      · exact W.entails_trans (W.sepConj_mono_left _ hfwd)
          (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
      · exact W.entails_trans
          (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
          (W.sepConj_mono_left _ hbwd)
  | uninit => simp [hrw] at hread
  | miss =>
      simp only [hrw] at hread
      rcases readMemRegions32_soundW (W := W) hread with ⟨dq, Rro, hlen1, hlen2, hfwd, hbwd⟩
      refine ⟨dq, W.sepConj (rwRegionsOwnW W rw) Rro, hlen1, hlen2, ?_, ?_⟩
      · refine W.entails_trans (W.sepConj_mono_right _ hfwd) ?_
        rw [W.sepConj_left_comm (rwRegionsOwnW W rw), W.sepConj_left_comm (rwRegionsOwnW W rw)]
        exact W.entails_refl
      · refine W.entails_trans ?_ (W.sepConj_mono_right _ hbwd)
        rw [W.sepConj_left_comm (rwRegionsOwnW W rw), W.sepConj_left_comm (rwRegionsOwnW W rw)]
        exact W.entails_refl

theorem readRWRegionsN_soundW {W : VDecWorld} {rw : List RWRegion} {addr : BitVec 64} {len : Nat}
    {bs : List (BitVec 8)}
    (hread : readRWRegionsN rw addr len = .hit bs) :
    ∃ R : W.Prop_,
      bs.length = len ∧
      W.Entails (rwRegionsOwnW W rw) (W.sepConj (W.ptsTo addr .full bs) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr .full bs) R) (rwRegionsOwnW W rw) := by
  induction rw with
  | nil => simp [readRWRegionsN] at hread
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      unfold readRWRegionsN at hread; dsimp only at hread
      by_cases hcond : decide ((addr - base).toNat + len ≤ obs.length) = true
      · rw [ite_eq_left hcond] at hread
        have hbnd : (addr - base).toNat + len ≤ obs.length := of_decide_eq_true hcond
        cases hopt : readOptBytes (readOptSlice obs (addr - base).toNat len) with
        | none => rw [hopt] at hread; cases hread
        | some bs' =>
            rw [hopt] at hread; cases hread
            have hslice := readOptBytes_eq_some_iff.mp hopt
            have hlen : bs.length = len := by
              rw [readOptBytes_length hopt, readOptSlice_length hbnd]
            obtain ⟨R, hfwd, hbwd⟩ := rwRegion_focus_sliceW (W := W) (rest := rest) hbnd hslice hlen
            exact ⟨R, hlen, hfwd, hbwd⟩
      · rw [ite_eq_right hcond] at hread
        rcases ih hread with ⟨R', hlen, hfwd, hbwd⟩
        refine ⟨W.sepConj (rwBytesOwnW W base obs) R', hlen, ?_, ?_⟩
        · dsimp only [rwRegionsOwnW]
          exact W.entails_trans (W.sepConj_mono_right _ hfwd)
            (W.entails_of_eq (W.sepConj_left_comm _ _ _))
        · dsimp only [rwRegionsOwnW]
          exact W.entails_trans (W.entails_of_eq (W.sepConj_left_comm _ _ _))
            (W.sepConj_mono_right _ hbwd)

theorem readStateMemN_soundW {W : VDecWorld} {ro : List SepRegion} {rw : List RWRegion}
    {addr : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    (hread : readStateMemN (sepRegionsToMem ro) rw addr len = some bs) :
    ∃ (dq : Dfrac) (R : W.Prop_),
      bs.length = len ∧
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro))
        (W.sepConj (W.ptsTo addr dq bs) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr dq bs) R)
        (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro)) := by
  unfold readStateMemN at hread
  cases hrw : readRWRegionsN rw addr len with
  | hit bs' =>
      simp only [hrw, Option.some.injEq] at hread; subst hread
      rcases readRWRegionsN_soundW (W := W) hrw with ⟨Rrw, hlen, hfwd, hbwd⟩
      refine ⟨.full, W.sepConj Rrw (regionsOwnW W ro), hlen, ?_, ?_⟩
      · exact W.entails_trans (W.sepConj_mono_left _ hfwd)
          (W.entails_of_eq (W.sepConj_assoc _ _ _))
      · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
          (W.sepConj_mono_left _ hbwd)
  | uninit => simp [hrw] at hread
  | miss =>
      simp only [hrw] at hread
      rcases readMemRegionsN_soundW (W := W) hread with ⟨dq, Rro, hlen, hfwd, hbwd⟩
      refine ⟨dq, W.sepConj (rwRegionsOwnW W rw) Rro, hlen, ?_, ?_⟩
      · exact W.entails_trans (W.sepConj_mono_right _ hfwd)
          (W.entails_of_eq (W.sepConj_left_comm _ _ _))
      · exact W.entails_trans (W.entails_of_eq (W.sepConj_left_comm _ _ _))
          (W.sepConj_mono_right _ hbwd)

theorem writeRWRegions_soundW {W : VDecWorld} {rw rw' : List RWRegion} {addr : BitVec 64}
    {patch : List (BitVec 8)}
    (hwrite : writeRWRegions rw addr patch = some rw') :
    ∃ R : W.Prop_,
      W.Entails (rwRegionsOwnW W rw) (W.bupd (W.sepConj (W.ptsToUninit addr patch.length) R)) ∧
      W.Entails (W.sepConj (W.ptsTo addr .full patch) R) (rwRegionsOwnW W rw') := by
  induction rw generalizing rw' with
  | nil => simp [writeRWRegions] at hwrite
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      unfold writeRWRegions at hwrite; dsimp only at hwrite
      let off := (addr - base).toNat
      by_cases hcond : decide (off + patch.length ≤ obs.length) = true
      · rw [ite_eq_left hcond] at hwrite; cases hwrite
        have hbnd : off + patch.length ≤ obs.length := of_decide_eq_true hcond
        have haddr : addr = base + BitVec.ofNat 64 off := addr_eq_base_add_sub_toNatW' base addr
        have hsplit := rwBytesOwnAuxW_split_three (W := W) (obs := obs) haddr hbnd
        have hmid_len : (readOptSlice obs off patch.length).length = patch.length :=
          readOptSlice_length hbnd
        let preP := rwBytesOwnAuxW W base (obs.take off)
        let sufP := rwBytesOwnAuxW W (base + BitVec.ofNat 64 (off + patch.length))
          (obs.drop (off + patch.length))
        let restP := rwRegionsOwnW W rest
        let R : W.Prop_ :=
          W.sepConj (W.pure (obs.length ≤ 2 ^ 64)) (W.sepConj preP (W.sepConj sufP restP))
        refine ⟨R, ?_, ?_⟩
        · dsimp only [rwRegionsOwnW, rwBytesOwnW, R, preP, sufP, restP]
          rw [W.sepConj_assoc]
          apply W.pure_sepConj_elim_left; intro h264
          have hmid264 : (readOptSlice obs off patch.length).length ≤ 2 ^ 64 := by
            rw [hmid_len]; omega
          rw [hsplit]
          have hmid_upd :
              W.Entails (rwBytesOwnAuxW W addr (readOptSlice obs off patch.length))
                (W.bupd (W.ptsToUninit addr patch.length)) := by
            have hu := rwBytesOwnAuxW_to_ptsToUninit (W := W) (base := addr) hmid264
            rwa [hmid_len] at hu
          have hperm1 :
              W.Entails
                (W.sepConj
                  (W.sepConj preP (W.sepConj (rwBytesOwnAuxW W addr (readOptSlice obs off patch.length)) sufP))
                  restP)
                (W.sepConj (rwBytesOwnAuxW W addr (readOptSlice obs off patch.length)) R) := by
            dsimp only [R]
            rw [sep_pull_mid4]
            exact W.sepConj_mono_right _ (W.pure_sepConj_intro_left h264 W.entails_refl)
          exact W.entails_trans hperm1
            (W.entails_trans (W.sepConj_mono_left R hmid_upd) (W.bupd_frame_r _ R))
        · dsimp only [rwRegionsOwnW, rwBytesOwnW, R, preP, sufP, restP]
          rw [W.sepConj_left_comm (W.ptsTo addr .full patch) (W.pure (obs.length ≤ 2 ^ 64))]
          apply W.pure_sepConj_elim_left; intro h264
          have hp264 : patch.length ≤ 2 ^ 64 := by omega
          have hpre_len : (obs.take off).length = off := by rw [List.length_take]; omega
          have hpm_len : (patch.map some).length = patch.length := List.length_map ..
          have hout_len : (writeOptSlice obs off (patch.map some)).length ≤ 2 ^ 64 := by
            rw [writeOptSlice_length (by rw [hpm_len]; exact hbnd)]
            exact h264
          have hout_split :
              rwBytesOwnAuxW W base (writeOptSlice obs off (patch.map some)) =
                W.sepConj preP (W.sepConj (rwBytesOwnAuxW W addr (patch.map some)) sufP) := by
            unfold writeOptSlice
            rw [rwBytesOwnAuxW_append, rwBytesOwnAuxW_append, List.length_append, hpre_len,
                hpm_len, ← haddr, W.sepConj_assoc]
          rw [W.sepConj_assoc, hout_split, ← ptsTo_eq_rwBytesOwnAuxW hp264, sep_pull_mid4]
          exact W.pure_sepConj_intro_left hout_len W.entails_refl
      · rw [ite_eq_right hcond] at hwrite
        cases hrec : writeRWRegions rest addr patch with
        | none => rw [hrec] at hwrite; cases hwrite
        | some rest' =>
            rw [hrec] at hwrite
            simp only [Option.map_some, Option.some.injEq] at hwrite
            subst hwrite
            rcases ih hrec with ⟨R', hfwd, hbwd⟩
            refine ⟨W.sepConj (rwBytesOwnW W base obs) R', ?_, ?_⟩
            · dsimp only [rwRegionsOwnW]
              refine W.entails_trans (W.sepConj_mono_right _ hfwd) ?_
              refine W.entails_trans (W.bupd_frame_l _ _) ?_
              exact W.bupd_mono (W.entails_of_eq (W.sepConj_left_comm _ _ _))
            · dsimp only [rwRegionsOwnW]
              exact W.entails_trans (W.entails_of_eq (W.sepConj_left_comm _ _ _))
                (W.sepConj_mono_right _ hbwd)

theorem readWriteRWRegions_soundW {W : VDecWorld} {rw rw' : List RWRegion} {addr : BitVec 64}
    {w : MemWidth} {oldBs newBs : List (BitVec 8)}
    (hread : readRWRegions rw addr w = .hit oldBs)
    (hlenNew : newBs.length = w.bytes)
    (hwrite : writeRWRegions rw addr newBs = some rw') :
    ∃ R : W.Prop_,
      oldBs.length = w.bytes ∧
      W.Entails (rwRegionsOwnW W rw) (W.sepConj (W.ptsTo addr .full oldBs) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr .full oldBs) R) (rwRegionsOwnW W rw) ∧
      W.Entails (W.sepConj (W.ptsTo addr .full newBs) R) (rwRegionsOwnW W rw') := by
  induction rw generalizing rw' with
  | nil => simp [readRWRegions] at hread
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      unfold readRWRegions at hread
      unfold writeRWRegions at hwrite
      dsimp only at hread hwrite
      let off := (addr - base).toNat
      by_cases hcond : decide (off + w.bytes ≤ obs.length) = true
      · have hcondW : decide (off + newBs.length ≤ obs.length) = true := by
          rw [hlenNew]; exact hcond
        rw [ite_eq_left hcond] at hread
        rw [ite_eq_left hcondW] at hwrite
        cases hwrite
        have hbnd : off + w.bytes ≤ obs.length := of_decide_eq_true hcond
        cases hopt : readOptBytes (readOptSlice obs off w.bytes) with
        | none => rw [hopt] at hread; cases hread
        | some bs' =>
            rw [hopt] at hread; cases hread
            have hslice := readOptBytes_eq_some_iff.mp hopt
            have hlen : oldBs.length = w.bytes := by
              rw [readOptBytes_length hopt, readOptSlice_length hbnd]
            have haddr : addr = base + BitVec.ofNat 64 off := addr_eq_base_add_sub_toNatW' base addr
            have hsplit := rwBytesOwnAuxW_split_three (W := W) (obs := obs) haddr hbnd
            let preP := rwBytesOwnAuxW W base (obs.take off)
            let sufP := rwBytesOwnAuxW W (base + BitVec.ofNat 64 (off + w.bytes))
              (obs.drop (off + w.bytes))
            let restP := rwRegionsOwnW W rest
            let R : W.Prop_ :=
              W.sepConj (W.pure (obs.length ≤ 2 ^ 64)) (W.sepConj preP (W.sepConj sufP restP))
            refine ⟨R, hlen, ?_, ?_, ?_⟩
            · dsimp only [rwRegionsOwnW, rwBytesOwnW, R, preP, sufP, restP]
              rw [W.sepConj_assoc]
              apply W.pure_sepConj_elim_left; intro h264
              have hbs264 : oldBs.length ≤ 2 ^ 64 := by omega
              rw [hsplit, hslice, ← ptsTo_eq_rwBytesOwnAuxW hbs264, sep_pull_mid4]
              exact W.sepConj_mono_right _ (W.pure_sepConj_intro_left h264 W.entails_refl)
            · dsimp only [rwRegionsOwnW, rwBytesOwnW, R, preP, sufP, restP]
              rw [W.sepConj_left_comm (W.ptsTo addr .full oldBs) (W.pure (obs.length ≤ 2 ^ 64))]
              apply W.pure_sepConj_elim_left; intro h264
              have hbs264 : oldBs.length ≤ 2 ^ 64 := by omega
              rw [W.sepConj_assoc, hsplit, hslice, ← ptsTo_eq_rwBytesOwnAuxW hbs264, sep_pull_mid4]
              exact W.pure_sepConj_intro_left h264 W.entails_refl
            · dsimp only [rwRegionsOwnW, rwBytesOwnW, R, preP, sufP, restP]
              rw [W.sepConj_left_comm (W.ptsTo addr .full newBs) (W.pure (obs.length ≤ 2 ^ 64))]
              apply W.pure_sepConj_elim_left; intro h264
              have hp264 : newBs.length ≤ 2 ^ 64 := by omega
              have hpre_len : (obs.take off).length = off := by rw [List.length_take]; omega
              have hpm_len : (newBs.map some).length = w.bytes := by rw [List.length_map, hlenNew]
              have hout_len : (writeOptSlice obs off (newBs.map some)).length ≤ 2 ^ 64 := by
                rw [writeOptSlice_length (by rw [hpm_len]; exact hbnd)]
                exact h264
              have hout_split :
                  rwBytesOwnAuxW W base (writeOptSlice obs off (newBs.map some)) =
                    W.sepConj preP (W.sepConj (rwBytesOwnAuxW W addr (newBs.map some)) sufP) := by
                unfold writeOptSlice
                rw [rwBytesOwnAuxW_append, rwBytesOwnAuxW_append, List.length_append, hpre_len,
                    hpm_len, ← haddr, W.sepConj_assoc]
              rw [W.sepConj_assoc, hout_split, ← ptsTo_eq_rwBytesOwnAuxW hp264, sep_pull_mid4]
              exact W.pure_sepConj_intro_left hout_len W.entails_refl
      · have hcondW : decide (off + newBs.length ≤ obs.length) ≠ true := by
          rw [hlenNew]; exact hcond
        rw [ite_eq_right hcond] at hread
        rw [ite_eq_right hcondW] at hwrite
        cases hrec : writeRWRegions rest addr newBs with
        | none => rw [hrec] at hwrite; cases hwrite
        | some rest' =>
            rw [hrec] at hwrite
            simp only [Option.map_some, Option.some.injEq] at hwrite
            subst hwrite
            rcases ih hread hrec with ⟨R', hlen, hfwd, hrest, hupd⟩
            refine ⟨W.sepConj (rwBytesOwnW W base obs) R', hlen, ?_, ?_, ?_⟩
            · dsimp only [rwRegionsOwnW]
              exact W.entails_trans (W.sepConj_mono_right _ hfwd)
                (W.entails_of_eq (W.sepConj_left_comm _ _ _))
            · dsimp only [rwRegionsOwnW]
              exact W.entails_trans (W.entails_of_eq (W.sepConj_left_comm _ _ _))
                (W.sepConj_mono_right _ hrest)
            · dsimp only [rwRegionsOwnW]
              exact W.entails_trans (W.entails_of_eq (W.sepConj_left_comm _ _ _))
                (W.sepConj_mono_right _ hupd)

/-! ## Soundness of `evalStateOps`, `evalStateFuel`, & `extractState` over `W : VDecWorld` -/

theorem evalStateOps_soundW [FpSemantics] {W : VDecWorld} {callees : CalleeEnvW W} {ab : AllocaId → BitVec 64}
    {ro : List SepRegion} {ops : List Op} {env env' : List Val}
    {rw rw' : List RWRegion} {R : W.Prop_} {k : List Val → W.Prop_ → Prop}
    (heval : evalStateOps callees.symAddr (sepRegionsToMem ro) ops env rw = some (env', rw'))
    (hk : wpOpsW W callees ab [] env'
      (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) R)) k) :
    wpOpsW W callees ab ops env
      (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) R)) k := by
  induction ops generalizing env rw with
  | nil =>
      simp only [evalStateOps, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      exact hk
  | cons op rest ih =>
      cases op with
      | pure p args =>
          cases p with
          | allocaAddr _ _ | entrySp32 _ _ => simp [evalStateOps] at heval
          | _ =>
              simp only [evalStateOps] at heval
              apply wpOpsW_step
              dsimp only [wpOpStepW]
              rw [evalPureOp_allocaBase_irrel callees.symAddr ab (fun _ => 0#64) _ _
                (by intro _ _ h; cases h) (by intro _ _ h; cases h)]
              exact ih heval
      | load w signed out64 addrIdx =>
          simp only [evalStateOps, bind, Option.bind] at heval
          cases hread : readStateMem (sepRegionsToMem ro) rw (envGet env addrIdx).as64 w with
          | none => simp [hread] at heval
          | some bs =>
              simp only [hread] at heval
              rcases readStateMem_soundW (W := W) hread with ⟨dq, Rmem, hlen, hfwd, hbwd⟩
              apply wpOpsW_step
              refine ⟨dq, bs, W.sepConj Rmem R, hlen, ?_, ?_⟩
              · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                  (W.entails_trans (W.sepConj_mono_left R hfwd)
                    (W.entails_of_eq (W.sepConj_assoc _ _ _)))
              · refine wpOpsW.conseq ?_ (ih heval)
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                  (W.entails_trans (W.sepConj_mono_left R hbwd)
                    (W.entails_of_eq (W.sepConj_assoc _ _ _)))
      | store w addrIdx valIdx =>
          simp only [evalStateOps, bind, Option.bind] at heval
          cases hwrite :
              writeRWRegions rw (envGet env addrIdx).as64 (encodeStoreVal w (envGet env valIdx)) with
          | none => simp [hwrite] at heval
          | some rw1 =>
              simp only [hwrite] at heval
              rcases writeRWRegions_soundW (W := W) hwrite with ⟨Rrw, hfwd, hbwd⟩
              have hlen : (encodeStoreVal w (envGet env valIdx)).length = w.bytes :=
                encodeStoreVal_lenW w (envGet env valIdx)
              rw [hlen] at hfwd
              refine wpOpsW_bupd
                (Q := W.sepConj (W.ptsToUninit (envGet env addrIdx).as64 w.bytes)
                  (W.sepConj Rrw (W.sepConj (regionsOwnW W ro) R))) ?_ ?_
              · refine W.entails_trans (W.sepConj_mono_left _ hfwd) ?_
                refine W.entails_trans (W.bupd_frame_r _ _) ?_
                exact W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _))
              · apply wpOpsW_step
                refine ⟨W.sepConj Rrw (W.sepConj (regionsOwnW W ro) R), Or.inl W.entails_refl, ?_⟩
                refine wpOpsW.conseq ?_ (ih heval)
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                  (W.sepConj_mono_left _ hbwd)
      | loadPair64 addrIdx =>
          simp only [evalStateOps, bind, Option.bind] at heval
          cases hread : readStateMem16 (sepRegionsToMem ro) rw (envGet env addrIdx).as64 with
          | none => simp [hread] at heval
          | some bs =>
              simp only [hread] at heval
              rcases readStateMem16_soundW (W := W) hread with ⟨dq, Rmem, hlen1, hlen2, hfwd, hbwd⟩
              apply wpOpsW_step
              refine ⟨dq, bs.take 8, bs.drop 8, W.sepConj Rmem R, hlen1, hlen2, ?_, ?_⟩
              · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                  (W.entails_trans (W.sepConj_mono_left R hfwd)
                    (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc])))
              · refine wpOpsW.conseq ?_ (ih heval)
                exact W.entails_trans
                  (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
                  (W.entails_trans (W.sepConj_mono_left R hbwd)
                    (W.entails_of_eq (W.sepConj_assoc _ _ _)))
      | loadD addrIdx =>
          simp only [evalStateOps, bind, Option.bind] at heval
          cases hread : readStateMem (sepRegionsToMem ro) rw (envGet env addrIdx).as64 .X64 with
          | none => simp [hread] at heval
          | some bs =>
              simp only [hread] at heval
              rcases readStateMem_soundW (W := W) hread with ⟨dq, Rmem, hlen, hfwd, hbwd⟩
              apply wpOpsW_step
              refine ⟨dq, bs, W.sepConj Rmem R, hlen, ?_, ?_⟩
              · exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                  (W.entails_trans (W.sepConj_mono_left R hfwd)
                    (W.entails_of_eq (W.sepConj_assoc _ _ _)))
              · refine wpOpsW.conseq ?_ (ih heval)
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                  (W.entails_trans (W.sepConj_mono_left R hbwd)
                    (W.entails_of_eq (W.sepConj_assoc _ _ _)))
      | storePair64 addrIdx val1Idx val2Idx =>
          simp only [evalStateOps, bind, Option.bind] at heval
          let bs1 := AsmCore.leBytes64 (envGet env val1Idx).as64
          let bs2 := AsmCore.leBytes64 (envGet env val2Idx).as64
          cases hwrite : writeRWRegions rw (envGet env addrIdx).as64 (bs1 ++ bs2) with
          | none =>
              change (writeRWRegions rw (envGet env addrIdx).as64 (bs1 ++ bs2)).bind _ = _ at heval
              simp [hwrite] at heval
          | some rw1 =>
              change (writeRWRegions rw (envGet env addrIdx).as64 (bs1 ++ bs2)).bind _ = _ at heval
              simp only [hwrite] at heval
              rcases writeRWRegions_soundW (W := W) hwrite with ⟨Rrw, hfwd, hbwd⟩
              have hlen1 : bs1.length = 8 := rfl
              have hlen2 : bs2.length = 8 := rfl
              have hlen16 : (bs1 ++ bs2).length = 16 := rfl
              rw [hlen16] at hfwd
              apply wpOpsW_step
              refine ⟨W.sepConj Rrw (W.sepConj (regionsOwnW W ro) R), ?_, ?_⟩
              · refine W.entails_trans (W.sepConj_mono_left _ hfwd) ?_
                refine W.entails_trans (W.bupd_frame_r _ _) ?_
                exact W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ _ _))
              · refine wpOpsW.conseq ?_ (ih heval)
                have hjoin :
                    W.sepConj (W.ptsTo (envGet env addrIdx).as64 .full bs1)
                      (W.ptsTo ((envGet env addrIdx).as64 + 8#64) .full bs2) =
                      W.ptsTo (envGet env addrIdx).as64 .full (bs1 ++ bs2) := by
                  have happ := W.ptsTo_append (addr := (envGet env addrIdx).as64) (dq := .full)
                    (bs1 := bs1) (bs2 := bs2) (by rw [hlen1, hlen2]; decide)
                  rw [hlen1] at happ
                  exact happ.symm
                rw [← W.sepConj_assoc (W.ptsTo _ .full bs1) (W.ptsTo _ .full bs2), hjoin,
                    ← W.sepConj_assoc (W.ptsTo _ .full (bs1 ++ bs2)) Rrw]
                exact W.sepConj_mono_left _ hbwd
      | undef64 | loadQ _ | loadPairQ _ | loadVecN _ _ _
      | storeD _ _ | storeQ _ _ | storePairQ _ _ _ | storeVecN _ _ _
      | loadAtomic _ _ _ | storeAtomic _ _ _ | atomicRmw _ _ _ _ _ | cas _ _ _ _ _ | stxr _ _ _
      | call _ _ _ _ | callIndirect _ _ _ _ _ _ =>
          simp [evalStateOps] at heval

theorem evalStateFuel_soundW [FpSemantics] {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {ab : AllocaId → BitVec 64} {ro : List SepRegion} {post : List Val → W.Prop_}
    {fuel : Nat} {bid : BlockId} {args retVals : List Val}
    {rw rw' : List RWRegion} {R : W.Prop_}
    (heval : evalStateFuel fn callees.symAddr (sepRegionsToMem ro) fuel bid args rw =
      some (retVals, rw'))
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) R))
      (post retVals)) :
    IRReachesW W fn callees ab post bid args
      (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) R)) := by
  induction fuel generalizing bid args rw with
  | zero => simp [evalStateFuel] at heval
  | succ fuel ih =>
      simp only [evalStateFuel, bind, Option.bind] at heval
      cases hblk : fn.blocks[bid]? with
      | none => simp [hblk] at heval
      | some blk =>
          simp only [hblk] at heval
          cases hops : evalStateOps callees.symAddr (sepRegionsToMem ro) blk.ops args.reverse rw with
          | none => simp [hops] at heval
          | some st =>
              rcases st with ⟨env, rw1⟩
              simp only [hops] at heval
              apply IRReachesW.step hblk
              dsimp only [wpBlockW]
              apply evalStateOps_soundW hops
              apply wpOpsW.nil
              cases hterm : blk.term with
              | ret vs =>
                  simp only [hterm, Option.some.injEq, Prod.mk.injEq] at heval
                  rcases heval with ⟨hret, hrw⟩
                  subst hrw
                  dsimp only [wpTermW]
                  rw [hret]
                  exact W.entails_trans hpost (W.bupd_intro _)
              | jump tgt jargs =>
                  simp only [hterm] at heval
                  dsimp only [wpTermW]
                  exact ih heval
              | condBr c tTgt tArgs fTgt fArgs =>
                  simp only [hterm] at heval
                  dsimp only [wpTermW]
                  constructor
                  · intro ht
                    simp only [ht, ↓reduceIte] at heval
                    exact ih heval
                  · intro hf
                    simp only [hf, Bool.false_eq_true, ↓reduceIte] at heval
                    exact ih heval
              | switch scrut cases =>
                  simp only [hterm] at heval
                  cases hsw : lookupSwitch (envGet env scrut).as64 cases with
                  | none => simp [hsw] at heval
                  | some arm =>
                      rcases arm with ⟨tgt, jargs⟩
                      simp only [hsw] at heval
                      dsimp only [wpTermW]
                      exact wpSwitchW_of_lookupSwitch hsw (ih heval)
              | tailCall _ _ | callNoRet _ _ | tailCallIndirect _ _ _ _ | unreachable =>
                  simp [hterm] at heval

theorem extractState_soundW [FpSemantics] {W : VDecWorld} {fn : IRFn} {p : StateProg} {callees : CalleeEnvW W}
    {ab : AllocaId → BitVec 64} {ro : List SepRegion} {post : List Val → W.Prop_}
    {args retVals : List Val} {rw rw' : List RWRegion} {R : W.Prop_}
    (hextract : extractState fn = some p)
    (heval : evalState p callees.symAddr (sepRegionsToMem ro) args rw = some (retVals, rw'))
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) R))
      (post retVals)) :
    IRReachesW W fn callees ab post fn.entry args
      (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) R)) := by
  have hfn : p.fn = fn := extractState_fn hextract
  unfold evalState at heval
  rw [hfn] at heval
  exact evalStateFuel_soundW heval hpost

end VDec.Extract
