/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import
public import Mathlib.Data.Set.Finite.List

/-! # Finite guarded supports and word-length answer guards (`GsuppFiniteA`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.GsuppFiniteA

open _root_.ReductionDsl (Sig Ty Iface SigCodec)
open _root_.MainSecurity (BitCodec natToBits wordsFor wordBits)
open Interface (wireSpec AnsPred gsupp)
open GsuppFits (gsupp_pure_subset gsupp_bind_subset gsupp_query_inr_subset)
open DslWordCodecProofs (packBits_length le_wordsFor_mul flatMap_wordBits_length)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_natToBits bitsToNat_lt_two_pow)
open OracleComp OracleSpec

section Generic
variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def GsuppFiniteAll (I : Iface S T) (A : AnsPred I) : Prop :=
  ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α), (gsupp I A oa).Finite

theorem gsupp_finite_of_ansFinite (A : AnsPred I) (hA : ∀ g x, {y | A g x y}.Finite) :
    GsuppFiniteAll I A := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => exact (Set.finite_singleton a).subset (gsupp_pure_subset A a)
  | query_bind t oa ih =>
    refine Set.Finite.subset (Set.Finite.biUnion ?_ fun u _ => ih u) (gsupp_bind_subset A _ _)
    rcases t with n | ⟨g, x⟩
    · exact (Set.finite_univ (α := Fin (n + 1))).subset (Set.subset_univ _)
    · exact (hA g x).subset (gsupp_query_inr_subset A g x)
end Generic

section WordFinite
variable {S : Sig}

@[expose] def fsWordA [SigCodec S] {ι : Type} {T : OracleSpec ι} (w B_A : Nat) (I : Iface S T) : AnsPred I :=
  fun g _ y => (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ B_A

@[expose] def wne : Ty S → Prop
  | .base _ | .bool | .nat | .opt _ | .sum _ _ | .list _ => True
  | .unit | .tbl _ => False
  | .prod t u => wne t ∨ wne u

@[expose] def wfin : Ty S → Prop
  | .base _ | .unit | .bool | .nat => True
  | .opt t => wfin t
  | .prod t u | .sum t u => wfin t ∧ wfin u
  | .list t => wne t ∧ wfin t
  | .tbl _ => False

private theorem length_le_flatMap {α β : Type} (f : α → List β) (hf : ∀ a, 0 < (f a).length) :
    ∀ l : List α, l.length ≤ (l.flatMap f).length
  | [] => by simp
  | a :: l => by
    have := length_le_flatMap f hf l; have := hf a
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

private theorem mem_length_le_flatMap {α β : Type} (f : α → List β) :
    ∀ (l : List α) (a : α), a ∈ l → (f a).length ≤ (l.flatMap f).length
  | [], _, h => by simp at h
  | _ :: l, a, h => by
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_length_le_flatMap f l a h; omega

variable [SigCodec S]

theorem wne_pos (W : Nat) : ∀ (t : Ty S), wne t → ∀ v : t.denote, 0 < (Ty.wordEnc W t v).length
  | .base _, _, _ | .bool, _, _ | .nat, _, _ | .list _, _, _ => by simp [Ty.wordEnc]
  | .unit, h, _ | .tbl _, h, _ => h.elim
  | .opt _, _, v | .sum _ _, _, v => by cases v <;> simp [Ty.wordEnc]
  | .prod t u, h, v => by
    simp only [Ty.wordEnc, List.length_append]
    rcases h with h | h <;> [have := wne_pos W t h v.1; have := wne_pos W u h v.2] <;> omega

theorem wfin_finite (hS : DslBitCodecProofs.SigCodec.Lawful S) {W : Nat} (hW : 0 < W) :
    ∀ (t : Ty S), wfin t → ∀ N : Nat, {v : t.denote | (Ty.wordEnc W t v).length ≤ N}.Finite
  | .base b, _, N => by
    have hinj : Function.Injective (@BitCodec.encode _ (SigCodec.codec b)) := fun x y hxy => by
      have hx := hS b x []; rw [hxy, hS b y []] at hx; exact (Prod.mk.inj (Option.some.inj hx)).1.symm
    refine ((List.finite_length_le Bool (N * W)).preimage hinj.injOn).subset fun v hv => ?_
    simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons, packBits_length hW] at hv
    have := le_wordsFor_mul hW (@BitCodec.encode _ (SigCodec.codec b) v).length
    have := Nat.mul_le_mul_right W (show wordsFor W (@BitCodec.encode _ (SigCodec.codec b) v).length ≤ N by omega)
    show (@BitCodec.encode _ (SigCodec.codec b) v).length ≤ N * W; omega
  | .unit, _, _ | .bool, _, _ => Set.toFinite _
  | .nat, _, N => (Set.finite_Iio (2 ^ (N * W))).subset fun n hn => by
    simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons, packBits_length hW] at hn
    have := le_wordsFor_mul hW (natToBits n).length
    have := Nat.mul_le_mul_right W (show wordsFor W (natToBits n).length ≤ N by omega)
    have h3 := bitsToNat_lt_two_pow (natToBits n); rw [bitsToNat_natToBits] at h3
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega))
  | .opt t, ht, N => ((Set.finite_singleton none).union ((wfin_finite hS hW t ht N).image some)).subset <| by
    rintro (_ | a) ha
    · exact Or.inl rfl
    · refine Or.inr ⟨a, ?_, rfl⟩; simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons] at ha ⊢; omega
  | .prod t u, ht, N => ((wfin_finite hS hW t ht.1 N).prod (wfin_finite hS hW u ht.2 N)).subset <| by
    rintro ⟨a, b⟩ hab; simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_append] at hab
    exact ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩
  | .sum t u, ht, N =>
      (((wfin_finite hS hW t ht.1 N).image Sum.inl).union ((wfin_finite hS hW u ht.2 N).image Sum.inr)).subset <| by
    rintro (a | b) h <;> [refine Or.inl ⟨a, ?_, rfl⟩; refine Or.inr ⟨b, ?_, rfl⟩] <;>
      (simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons] at h ⊢; omega)
  | .list t, ht, N => by
    have hE := wfin_finite hS hW t ht.2 N
    set E := {v : t.denote | (Ty.wordEnc W t v).length ≤ N}
    have : Finite E := hE.to_subtype
    refine ((List.finite_length_le E N).image (List.map Subtype.val)).subset fun l hl => ?_
    simp only [Set.mem_ofPred_eq, Ty.wordEnc, List.length_cons] at hl
    have := length_le_flatMap (Ty.wordEnc W t) (wne_pos W t ht.1) l
    have hall : ∀ a ∈ l, a ∈ E := fun a ha => by
      have := mem_length_le_flatMap (Ty.wordEnc W t) l a ha; show (Ty.wordEnc W t a).length ≤ N; omega
    exact ⟨l.pmap Subtype.mk hall, by simp only [Set.mem_ofPred_eq, List.length_pmap]; omega, by simp [List.map_pmap]⟩
  | .tbl _, ht, _ => ht.elim

theorem fsWordA_ansFinite (hS : DslBitCodecProofs.SigCodec.Lawful S)
    {ι : Type} {T : OracleSpec ι} (w B_A : Nat) (I : Iface S T) (hI : ∀ g, wfin (I.cod g))
    (g : I.Tag) (x : (I.dom g).denote) : {y | fsWordA w B_A I g x y}.Finite :=
  (wfin_finite hS (W := max w 1) (by omega) (I.cod g) (hI g) B_A).subset fun y hy => by
    change (((I.cod g).wordEnc (max w 1) y).flatMap (wordBits (max w 1))).length ≤ B_A at hy
    rw [flatMap_wordBits_length] at hy
    have := Nat.le_mul_of_pos_right ((I.cod g).wordEnc (max w 1) y).length (show 0 < max w 1 by omega)
    show ((I.cod g).wordEnc (max w 1) y).length ≤ B_A; omega

@[expose] def wfit : Ty S → Prop
  | .base b => ∀ x : S.den b, S.sz b x ≤ (@BitCodec.encode _ (SigCodec.codec b) x).length
  | .unit | .bool | .nat => True
  | .opt t => wfit t
  | .prod t u | .sum t u => wfit t ∧ wfit u
  | .list t => wne t ∧ wfit t
  | .tbl _ => False

theorem wfin_of_wfit : ∀ (t : Ty S), wfit t → wfin t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => wfin_of_wfit t h
  | .prod t u, h | .sum t u, h => ⟨wfin_of_wfit t h.1, wfin_of_wfit u h.2⟩
  | .list t, h => ⟨h.1, wfin_of_wfit t h.2⟩
  | .tbl _, h => h.elim
end WordFinite

end Computational.Proofs.WordRAM.Compile.GsuppFiniteA
