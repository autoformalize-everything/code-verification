/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM

/-!
# Form-1 bridge: generic resource accounting of word-RAM runs (`Accounting`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Accounting

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMSnapshot
  ramStep ramStepWithin ramRunWithin ramLoad ramRunPhase packBits packBitsAux wordsFor)
open OracleComp OracleSpec

variable {r : Nat}

/-- From `c` to `c'`, time is monotone and every query or newly touched cell costs `≥ 1` step. -/
@[expose] def Acc (c c' : RAMCfg r) : Prop :=
  c.time ≤ c'.time ∧ c'.queries + c.time ≤ c.queries + c'.time ∧
    (c'.touched \ c.touched).card + c.time ≤ c'.time

theorem Acc.refl (c : RAMCfg r) : Acc c c := ⟨le_rfl, le_rfl, by simp⟩

theorem Acc.trans {c₁ c₂ c₃ : RAMCfg r} (h₁ : Acc c₁ c₂) (h₂ : Acc c₂ c₃) : Acc c₁ c₃ := by
  obtain ⟨a₁, b₁, d₁⟩ := h₁; obtain ⟨a₂, b₂, d₂⟩ := h₂
  refine ⟨le_trans a₁ a₂, by omega, ?_⟩
  have hsub : c₃.touched \ c₁.touched ⊆ (c₃.touched \ c₂.touched) ∪ (c₂.touched \ c₁.touched) := by
    intro x hx; simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    by_cases h : x ∈ c₂.touched
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega

private theorem card_sdiff_le_of_subset {s t X : Finset Nat} (h : s ⊆ t ∪ X) :
    (s \ t).card ≤ X.card :=
  Finset.card_le_card fun x hx => by
    simp only [Finset.mem_sdiff] at hx
    exact (Finset.mem_union.mp (h hx.1)).resolve_left hx.2

private def StepAcc (c : RAMCfg r) : RAMStep r → Prop
  | .next c' | .halt _ c' => Acc c c'
  | .fault => True

section Step

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem acc_adv {X : Finset Nat} (c : RAMCfg r) (pc' : Nat)
    (x : _root_.MainSecurity.RAMData r) (t : Finset Nat) (ht : t ⊆ c.touched ∪ X)
    (hX : X.card ≤ 1) :
    Acc c { c with pc := pc', data := x, time := c.time + 1, touched := t } := by
  have := card_sdiff_le_of_subset ht; refine ⟨by simp, by simp, ?_⟩; simp only; omega

private theorem acc_io (c : RAMCfg r) (pc' : Nat) (x : _root_.MainSecurity.RAMData r)
    (a nw o L t' q' : Nat) (ht : c.time + 1 + nw + L ≤ t') (hq : q' ≤ c.queries + 1) :
    Acc c { pc := pc', data := x, time := t', queries := q',
            touched := c.touched ∪ (Finset.Ico a (a + nw) ∪ Finset.Ico o (o + L)) } := by
  have h := card_sdiff_le_of_subset (s := c.touched ∪ (Finset.Ico a (a + nw) ∪ Finset.Ico o (o + L)))
    (t := c.touched) (X := Finset.Ico a (a + nw) ∪ Finset.Ico o (o + L)) le_rfl
  have h2 := Finset.card_union_le (Finset.Ico a (a + nw)) (Finset.Ico o (o + L))
  simp only [Nat.card_Ico] at h2
  refine ⟨by simp only; omega, by simp only; omega, ?_⟩; simp only; omega

private theorem ramStep_acc (w : Nat) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r) :
    ∀ s ∈ support (ramStep (spec := spec) w M p c), StepAcc c s := by
  intro s hs; unfold ramStep at hs
  rcases hp : p[c.pc]? with _ | i <;> simp only [hp] at hs
  · simp at hs; subst hs; trivial
  · cases i with
    | const _ _ | bin _ _ _ _ =>
      simp only at hs; split_ifs at hs <;> simp at hs <;> subst hs
      · exact acc_adv (X := ∅) c _ _ _ (by simp) (by simp)
      · trivial
    | copy _ _ | jump _ | branch _ _ =>
      simp at hs; subst hs; exact acc_adv (X := ∅) c _ _ _ (by simp) (by simp)
    | load _ a | store a _ =>
      simp at hs; subst hs
      exact acc_adv (X := {c.data.regs a}) c _ _ _
        (by intro y hy; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hy ⊢; tauto)
        (by simp)
    | rand _ _ =>
      simp only [mem_support_bind_iff] at hs; obtain ⟨_, -, hv⟩ := hs
      split_ifs at hv <;> simp at hv <;> subst hv
      · exact acc_adv (X := ∅) c _ _ _ (by simp) (by simp)
      · trivial
    | query _ _ _ _ =>
      try simp only at hs
      split_ifs at hs with hfit
      · split at hs
        · simp at hs; subst hs; trivial
        · simp only [mem_support_bind_iff] at hs; obtain ⟨_, -, hans⟩ := hs
          split_ifs at hans <;> simp at hans <;> subst hans
          · exact acc_io c _ _ _ _ _ _ _ _ (by omega) (by omega)
          · trivial
      · simp at hs; subst hs; trivial
    | «macro» _ _ _ _ _ =>
      try simp only at hs
      split_ifs at hs with hfit
      · simp only [mem_support_bind_iff] at hs; obtain ⟨_, -, hres⟩ := hs
        split at hres
        · simp at hres; subst hres; trivial
        · split_ifs at hres <;> simp at hres <;> subst hres
          · exact acc_io c _ _ _ _ _ _ _ _ (by omega) (by omega)
          · trivial
      · simp at hs; subst hs; trivial
    | halt ptr len =>
      try simp only at hs
      split_ifs at hs <;> simp at hs <;> subst hs
      · have h := card_sdiff_le_of_subset (t := c.touched)
          (X := Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len))) le_rfl
        simp only [Nat.card_Ico] at h
        refine ⟨by simp only; omega, by simp only; omega, ?_⟩; simp only; omega
      · trivial

private theorem ramStepWithin_acc (w : Nat) (M : RAMMacros) (maxTime : Nat) (p : RAMProgram r)
    (c : RAMCfg r) :
    ∀ s ∈ support (ramStepWithin (spec := spec) w M maxTime p c),
      StepAcc c s ∧ (∀ c', s = .next c' → c'.time ≤ maxTime) ∧
        (∀ out c', s = .halt out c' → c'.time ≤ maxTime) := by
  intro s hs; unfold ramStepWithin at hs
  rcases hp : p[c.pc]? with _ | i <;> simp only [hp] at hs
  · simp at hs; subst hs; exact ⟨trivial, by simp, by simp⟩
  · split_ifs at hs
    · simp only [mem_support_bind_iff] at hs; obtain ⟨s0, hs0, hs1⟩ := hs
      have hacc := ramStep_acc (spec := spec) w M p c s0 hs0
      cases s0 with
      | next _ =>
        simp only at hs1; split_ifs at hs1 <;> simp at hs1 <;> subst hs1
        · exact ⟨hacc, by simp; omega, by simp⟩
        · exact ⟨trivial, by simp, by simp⟩
      | halt _ _ =>
        simp only at hs1; split_ifs at hs1 <;> simp at hs1 <;> subst hs1
        · exact ⟨hacc, by simp, by simp; omega⟩
        · exact ⟨trivial, by simp, by simp⟩
      | fault => simp at hs1; subst hs1; exact ⟨trivial, by simp, by simp⟩
    · simp at hs; subst hs; exact ⟨trivial, by simp, by simp⟩

private theorem ramRunWithin_acc (w : Nat) (M : RAMMacros) (p : RAMProgram r) (maxTime : Nat) :
    ∀ (F : Nat) (c : RAMCfg r) (out : List Bool) (c' : RAMCfg r),
      some (out, c') ∈ support (ramRunWithin (spec := spec) w M p maxTime F c) →
      Acc c c' ∧ c'.time ≤ maxTime
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | F + 1, c, out, c', h => by
    simp only [ramRunWithin, mem_support_bind_iff] at h; obtain ⟨s, hs, hk⟩ := h
    obtain ⟨hacc, _, hhalt⟩ := ramStepWithin_acc (spec := spec) w M maxTime p c s hs
    cases s with
    | next c₁ =>
      obtain ⟨h1, h2⟩ := ramRunWithin_acc w M p maxTime F c₁ out c' hk
      exact ⟨Acc.trans hacc h1, h2⟩
    | halt _ _ => simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨hacc, hhalt _ _ rfl⟩
    | fault => simp at hk

end Step

private theorem length_packBitsAux_le (w : Nat) : ∀ (fuel : Nat) (bs : List Bool),
    (packBitsAux w fuel bs).length ≤ fuel
  | 0, _ | _ + 1, [] => by simp [packBitsAux]
  | fuel + 1, b :: bs => by
    simp only [packBitsAux, List.length_cons]
    have := length_packBitsAux_le w fuel ((b :: bs).drop w); omega

/-- The input region of an `n`-bit input: at most `n` packed words. -/
theorem length_packBits_le (w : Nat) (bs : List Bool) : (packBits w bs).length ≤ bs.length := by
  refine (length_packBitsAux_le w _ bs).trans ?_
  unfold wordsFor; split_ifs with hw
  · exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos bs.length with h0 | hn
    · simp [h0]; omega
    · apply Nat.div_le_of_le_mul
      have h1 : 1 ≤ w := Nat.pos_of_ne_zero hw
      have h3 : bs.length + w ≤ w * bs.length + 1 := by nlinarith
      exact Nat.sub_le_iff_le_add.2 (by linarith)

/-- **Phase accounting.** Every halting outcome within fuel `T` uses `≤ T` steps, `≤ c.time`
queries, and touches only `snap.touched`, `[0, |packBits w bs|]`, and `≤ c.time` further cells. -/
theorem ramRunPhase_acc {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (T : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) (out : List Bool) (c : RAMCfg r)
    (h : some (out, c) ∈ support (ramRunPhase (spec := spec) w M p T snap bs)) :
    c.time ≤ T ∧ c.queries ≤ c.time ∧
      ∃ X : Finset Nat, c.touched ⊆ snap.touched ∪ Finset.range ((packBits w bs).length + 1) ∪ X ∧
        X.card ≤ c.time := by
  unfold ramRunPhase at h
  rcases hl : ramLoad w snap bs with _ | c₀
  · simp [hl] at h
  · simp only [hl] at h
    obtain ⟨⟨_, hq, hX⟩, hT⟩ := ramRunWithin_acc (spec := spec) w M p T T c₀ out c h
    unfold ramLoad at hl; dsimp only at hl; split_ifs at hl; cases hl
    refine ⟨hT, by simpa using hq, c.touched \ (snap.touched ∪ Finset.range ((packBits w bs).length + 1)),
      fun x hx => by
        by_cases h0 : x ∈ snap.touched ∪ Finset.range ((packBits w bs).length + 1)
        · exact Finset.mem_union_left _ h0
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h0⟩),
      by simpa using hX⟩

end Computational.Proofs.WordRAM.Form1.Accounting
