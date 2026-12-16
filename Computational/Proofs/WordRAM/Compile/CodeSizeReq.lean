/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import

/-! # Frame windows and the `ramDesc` closed form (`CodeSizeReq`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeReq

open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface bits)
open Interface (compSize)
open CodeSize (exprNodes compNodes compNodes_le)
open ExprCompile (ExtCode exprReq)
open CompCompile (ExtCodeC compReq)
open OracleSpec

section Req
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

structure ExtR (C : Nat) (E : ExtCode O) : Prop where
  findB : ∀ K ra rb, E.findBReq K ra rb ≤ ra + rb + C
  anyB : ∀ K ra rb, E.anyBReq K ra rb ≤ ra + rb + C
  mapB : ∀ K ra rb, E.mapBReq K ra rb ≤ ra + rb + C
  foldrB : ∀ K ra rb rc, E.foldrBReq K ra rb rc ≤ ra + rb + rc + C
  op : ∀ o ra, E.opReq o ra ≤ ra + C

theorem exprReq_le_nodes {C : Nat} (E : ExtCode O) (hC : 4 ≤ C) (hR : ExtR C E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprReq E e ≤ C * exprNodes e := by
  intro Γ t e
  induction e with
  | findB K a b _ _ => have := hR.findB K (exprReq E a) (exprReq E b); simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | anyB K a b _ _ => have := hR.anyB K (exprReq E a) (exprReq E b); simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | mapB K a b _ _ => have := hR.mapB K (exprReq E a) (exprReq E b); simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | foldrB K a b c _ _ _ => have := hR.foldrB K (exprReq E a) (exprReq E b) (exprReq E c); simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | op o a _ => have := hR.op o (exprReq E a); simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | _ => simp only [exprReq, exprNodes, Nat.mul_add, Nat.mul_one] at *; omega

structure ExtRC (C : Nat) (EC : ExtCodeC O I) : Prop where
  ite : ∀ ra rb rc, EC.iteReq ra rb rc ≤ ra + rb + rc + C
  caseOpt : ∀ ra rb rc, EC.caseOptReq ra rb rc ≤ ra + rb + rc + C
  caseSum : ∀ ra rb rc, EC.caseSumReq ra rb rc ≤ ra + rb + rc + C
  sample : ∀ s ra, EC.sampleReq s ra ≤ ra + C
  query : ∀ g ra, EC.queryReq g ra ≤ ra + C
  iter : ∀ n ra rb, EC.iterReq n ra rb ≤ ra + rb + C
  findM : ∀ K ra rb, EC.findMReq K ra rb ≤ ra + rb + C
  anyM : ∀ K ra rb, EC.anyMReq K ra rb ≤ ra + rb + C
  mapM : ∀ K ra rb, EC.mapMReq K ra rb ≤ ra + rb + C
  consumeFirstM : ∀ K ra rb rc, EC.consumeFirstMReq K ra rb rc ≤ ra + rb + rc + C
  foldM : ∀ K ra rb rc, EC.foldMReq K ra rb rc ≤ ra + rb + rc + C

theorem compReq_le_nodes {C : Nat} (E : ExtCode O) (EC : ExtCodeC O I) (hC : 4 ≤ C)
    (hR : ExtR C E) (hRC : ExtRC C EC) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compReq E EC cm ≤ C * compNodes cm := by
  have hx := @exprReq_le_nodes S O C E hC hR
  induction cm with
  | ret e => have := hx e; simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | bind _ _ _ _ => simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | ite b c d _ _ =>
      have := hx b; have := hRC.ite (exprReq E b) (compReq E EC c) (compReq E EC d)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | caseOpt b c d _ _ =>
      have := hx b; have := hRC.caseOpt (exprReq E b) (compReq E EC c) (compReq E EC d)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | caseSum b c d _ _ =>
      have := hx b; have := hRC.caseSum (exprReq E b) (compReq E EC c) (compReq E EC d)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | sample s e =>
      have := hx e; have := hRC.sample s (exprReq E e)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | query g e =>
      have := hx e; have := hRC.query g (exprReq E e)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | iter n e b _ =>
      have := hx e; have := hRC.iter n (exprReq E e) (compReq E EC b)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | findM K e b _ =>
      have := hx e; have := hRC.findM K (exprReq E e) (compReq E EC b)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | anyM K e b _ =>
      have := hx e; have := hRC.anyM K (exprReq E e) (compReq E EC b)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | mapM K e b _ =>
      have := hx e; have := hRC.mapM K (exprReq E e) (compReq E EC b)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | consumeFirstM K l p mk _ =>
      have := hx l; have := hx mk; have := hRC.consumeFirstM K (exprReq E l) (compReq E EC p) (exprReq E mk)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega
  | foldM K l z f _ =>
      have := hx l; have := hx z; have := hRC.foldM K (exprReq E l) (exprReq E z) (compReq E EC f)
      simp only [compReq, compNodes, Nat.mul_add, Nat.mul_one]; omega

theorem compReq_le_compSize {C : Nat} (E : ExtCode O) (EC : ExtCodeC O I) (hC : 4 ≤ C)
    (hR : ExtR C E) (hRC : ExtRC C EC) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compReq E EC cm ≤ C * compSize cm :=
  (compReq_le_nodes E EC hC hR hRC cm).trans (Nat.mul_le_mul_left C (compNodes_le cm))
end Req

theorem bits_le_of_lt_two_pow {n m : Nat} (hm : 1 ≤ m) (h : n < 2 ^ m) : bits n ≤ m := by
  unfold bits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.log_zero_right]; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h; omega

theorem lt_two_pow_bits' (n : Nat) : n < 2 ^ bits n := Nat.lt_pow_succ_log_self (by norm_num) n

theorem bits_mul_le (a b : Nat) : bits (a * b) ≤ bits a + bits b :=
  bits_le_of_lt_two_pow (by unfold bits; omega) <| by
    rw [Nat.pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left a (lt_two_pow_bits' b).le)
      (Nat.mul_lt_mul_of_pos_right (lt_two_pow_bits' a) (Nat.two_pow_pos _))

@[expose] def ramDescH (s τ w : Nat) : Nat :=
  8192 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)

end Computational.Proofs.WordRAM.Compile.CodeSizeReq
