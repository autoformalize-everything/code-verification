/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompGen  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import

/-!
# Form-1: input-specialized (per-query) time of compiled computations

Untrusted. Provides `costAtS`, `GenOKCF`, `genCF_bind`, `ExtOKCAt`, `asmExtOKCAt`,
`DispatchesToS`, and `costAtS_le_arm_cost_of_dispatchesToS`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.GenOKCAt

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.left BlockAt.right BlockAt.singleton)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_ite CompOKG_caseOpt
  CompOKG_caseSum CompOKG_bind)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead_length sumHead_length
  payloadCopy_length caseOptArm caseSumArm)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeIte codeCaseOpt codeCaseSum
  codeLet blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC ExtCodeC)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode QueryCode CompMapCfmCode
  asmExtCodeC)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-! ## 1. The certified input-specialized cost -/

/-- Input-specialized cost certified by the compiler: `Comp.costAt` with static expression costs. -/
@[expose] def costAtS : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → Nat
  | _, _, .ret e, _ => e.cost + 1
  | _, _, .bind c k, ρ =>
    costAtS c ρ + (match c.pureEval? ρ with
      | Option.some x => costAtS k (.cons x ρ)
      | Option.none => k.cost) + 1
  | _, _, .ite b c d, ρ => b.cost + (if b.eval ρ then costAtS c ρ else costAtS d ρ) + 1
  | _, _, .caseOpt e n s, ρ =>
    e.cost + (match e.eval ρ with
      | Option.none => costAtS n ρ
      | Option.some x => costAtS s (.cons x ρ)) + 1
  | _, _, .caseSum e l r, ρ =>
    e.cost + (match e.eval ρ with
      | Sum.inl x => costAtS l (.cons x ρ)
      | Sum.inr y => costAtS r (.cons y ρ)) + 1
  | _, _, .sample s e, _ => (Comp.sample (I := I) s e).cost
  | _, _, .query g e, _ => (Comp.query (O := O) g e).cost
  | _, _, .iter n e body, _ => (Comp.iter n e body).cost
  | _, _, .findM K l p, _ => (Comp.findM K l p).cost
  | _, _, .anyM K l p, _ => (Comp.anyM K l p).cost
  | _, _, .mapM K l f, _ => (Comp.mapM K l f).cost
  | _, _, .consumeFirstM K l p mk, _ => (Comp.consumeFirstM K l p mk).cost
  | _, _, .foldM K l z f, _ => (Comp.foldM K l z f).cost

theorem costAtS_le_cost :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ), costAtS c ρ ≤ c.cost
  | _, _, .ret _, _ => le_rfl
  | _, _, .bind c k, ρ => by
    have hc := costAtS_le_cost c ρ; simp only [costAtS, Comp.cost]
    rcases c.pureEval? ρ with _ | x <;> dsimp only
    · omega
    · have hk := costAtS_le_cost k (.cons x ρ); omega
  | _, _, .ite _ c d, ρ => by
    have hc := costAtS_le_cost c ρ; have hd := costAtS_le_cost d ρ
    simp only [costAtS, Comp.cost]; split <;> omega
  | _, _, .caseOpt e n s, ρ => by
    have hn := costAtS_le_cost n ρ; simp only [costAtS, Comp.cost]
    rcases e.eval ρ with _ | x <;> dsimp only
    · omega
    · have hs := costAtS_le_cost s (.cons x ρ); omega
  | _, _, .caseSum e l r, ρ => by
    simp only [costAtS, Comp.cost]; rcases e.eval ρ with x | y <;> dsimp only
    · have hl := costAtS_le_cost l (.cons x ρ); omega
    · have hr := costAtS_le_cost r (.cons y ρ); omega
  | _, _, .sample _ _, _ | _, _, .query _ _, _ | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _
  | _, _, .anyM _ _ _, _ | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _
  | _, _, .foldM _ _ _ _, _ => le_rfl

/-- On a pure prefix the wire semantics is `pure`. -/
theorem wireEval_eq_pure_of_pureEval? :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) {x : t.denote},
      c.pureEval? ρ = some x → wireEval c ρ = pure x
  | _, _, .ret _, _, _, h => by simp only [Comp.pureEval?, Option.some.injEq] at h; subst h; rfl
  | _, _, .bind c k, ρ, _, h => by
    simp only [Comp.pureEval?, Option.bind_eq_some_iff] at h; obtain ⟨y, hc, hk⟩ := h
    simp only [wireEval, wireEval_eq_pure_of_pureEval? c ρ hc, pure_bind,
      wireEval_eq_pure_of_pureEval? k (.cons y ρ) hk]
  | _, _, .ite b c d, ρ, _, h => by
    simp only [Comp.pureEval?, wireEval] at h ⊢
    cases hb : b.eval ρ <;> simp only [hb] at h ⊢
    · exact wireEval_eq_pure_of_pureEval? d ρ h
    · exact wireEval_eq_pure_of_pureEval? c ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    simp only [Comp.pureEval?, wireEval] at h ⊢
    rcases he : e.eval ρ with _ | y <;> simp only [he] at h ⊢
    · exact wireEval_eq_pure_of_pureEval? n ρ h
    · exact wireEval_eq_pure_of_pureEval? s (.cons y ρ) h
  | _, _, .caseSum e l r, ρ, _, h => by
    simp only [Comp.pureEval?, wireEval] at h ⊢
    rcases he : e.eval ρ with y | y <;> simp only [he] at h ⊢
    · exact wireEval_eq_pure_of_pureEval? l (.cons y ρ) h
    · exact wireEval_eq_pure_of_pureEval? r (.cons y ρ) h
  | _, _, .sample _ _, _, _, h | _, _, .query _ _, _, _, h | _, _, .iter _ _ _, _, _, h
  | _, _, .findM _ _ _, _, _, h | _, _, .anyM _ _ _, _, _, h | _, _, .mapM _ _ _, _, _, h
  | _, _, .consumeFirstM _ _ _ _, _, _, h | _, _, .foldM _ _ _ _, _, _, h => by
    simp [Comp.pureEval?] at h

/-- The guarded support of a pure prefix is its value. -/
theorem eq_of_mem_gsupp_of_pureEval? (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    {c : Comp O I Γ t} {ρ : Env Γ} {x x' : t.denote} (hp : c.pureEval? ρ = some x)
    (hx : x' ∈ gsupp I A (wireEval c ρ)) : x' = x := by
  rw [wireEval_eq_pure_of_pureEval? c ρ hp] at hx; simpa [gsupp] using hx

/-! ## 2. Generators with arbitrary time bounds -/

section Correct

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Correct generator with time bound `F` (`GenOKC` with arbitrary `F ρ`). -/
@[expose] def GenOKCF (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (F : Env Γ → Nat)
    (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompOKG w M enc A p o len cm offs dst room time

variable {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {B : Nat}

theorem GenOKC.toF {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {X : Env Γ → Nat}
    {cm : Comp O I Γ t} (h : GenOKC w M enc A B g len req X cm) :
    GenOKCF w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm := h

theorem GenOKCF.mono {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat}
    {F F' : Env Γ → Nat} {cm : Comp O I Γ t} (h : GenOKCF w M enc A g len req F cm)
    (hF : ∀ ρ, F ρ ≤ F' ρ) : GenOKCF w M enc A g len req F' cm := by
  obtain ⟨hl, time, hb, ok⟩ := h; exact ⟨hl, time, fun ρ => (hb ρ).trans (hF ρ), ok⟩

/-- `bind` generator with time bounds: `Fc ρ + Y ρ + 6`. -/
theorem genCF_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    {gc gk : Gen} {lc lk rc rk : Nat} {Fc : Env Γ → Nat} {Fk : Env (t :: Γ) → Nat}
    (Y : Env Γ → Nat) (hC : GenOKCF w M enc A gc lc rc Fc c)
    (hK : GenOKCF w M enc A gk lk rk Fk k)
    (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ) :
    GenOKCF w M enc A (codeLet gc gk lc lk) (lc + lk + 6) (max 3 (max (rc + 1) (rk + 2)))
      (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC; obtain ⟨hlK, tk, hbK, okK⟩ := hK
  refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; try omega,
    fun ρ => tc ρ + Y ρ + 6, fun ρ => by have := hbC ρ; dsimp only; omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codeLet] at hblk
  exact CompOKG_bind c k offs dst room o lc lk tc tk Y (by omega)
    (fun ρ x hx => (hbK (.cons x ρ)).trans (hY ρ x hx))
    (okC p offs (dst + 1) (room - 1) o (by omega) hblk.left.left)
    (okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega)
      (blockAt_cast (o + lc) hblk.left.right (by rw [hlC])))
    (blockAt_cast (o + lc + lk) hblk.right (by simp only [List.length_append, hlC, hlK]; omega))

private theorem genCF_ite {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb rb lc rc ld rd : Nat} {Xb : Env Γ → Nat} {Fc Fd : Env Γ → Nat}
    (hBc : GenOK w M enc B gb lb rb Xb b) (hC : GenOKCF w M enc A gc lc rc Fc c)
    (hD : GenOKCF w M enc A gd ld rd Fd d) (hB6 : 6 ≤ B) :
    GenOKCF w M enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => B * b.cost + Xb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc; obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; try omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeIte] at hblk
  have h1 := blockAt_cast (o + lb) hblk.left.left.left.left.right (by rw [hlB])
  have h2 := BlockAt.singleton (blockAt_cast (o + (lb + 4)) hblk.left.left.left.right
    (by simp only [List.length_append, hlB, iteHead_length]))
  have h3 := blockAt_cast (o + (lb + 4) + 1) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, iteHead_length]; omega)
  have h4 := BlockAt.singleton (blockAt_cast (o + (lb + 4) + 1 + ld) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD, iteHead_length]; omega))
  have h5 := blockAt_cast (o + (lb + 4) + ld + 2) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD, iteHead_length]; omega)
  exact CompOKG_ite b c d offs dst room o lb lc ld tB tC tD (by omega)
    (okB p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left) h1 h2
    (okD p offs dst room _ (by omega) h3) h4 (okC p offs dst room _ (by omega) h5)

private theorem genCF_caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) {ge gn gs : Gen} {le ln ls re rn rs : Nat} {Xe Fn : Env Γ → Nat}
    {Fs : Env (t :: Γ) → Nat}
    (hE : GenOK w M enc B ge le re Xe e) (hN : GenOKCF w M enc A gn ln rn Fn n)
    (hS : GenOKCF w M enc A gs ls rs Fs s) (hB21 : 21 ≤ B) :
    GenOKCF w M enc A (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => B * e.cost + Xe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
      (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by
      simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => ?_, fun p offs dst room o hr hblk => ?_⟩
  · have harm : caseOptArm e tN tS ρ ≤ Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
      unfold caseOptArm; cases e.eval ρ with
      | none => have := hbN ρ; simp only [Option.elim]; omega
      | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega
    have := hbE ρ; dsimp only; omega
  · simp only [codeCaseOpt] at hblk
    have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE])
    have hbr := BlockAt.singleton (blockAt_cast (o + (le + 4)) hblk.left.left.left.left.left.right
      (by simp only [List.length_append, hlE, iteHead_length]))
    have hN' := blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, iteHead_length]; omega)
    have hj := BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, iteHead_length]; omega))
    have hpc := blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, iteHead_length]; omega)
    have hS' := blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
        iteHead_length, payloadCopy_length]; omega)
    have hfin := blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS,
        iteHead_length, payloadCopy_length]; omega)
    exact CompOKG_caseOpt e n s offs dst room o le ln ls tE tN tS (by omega)
      (okE p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left.left.left) hH hbr
      (okN p offs dst room _ (by omega) hN') hj hpc
      (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS') hfin

private theorem genCF_caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) {ge gl gr : Gen}
    {le ll lr re rl rr : Nat} {Xe : Env Γ → Nat}
    {Fl : Env (t :: Γ) → Nat} {Fr : Env (u :: Γ) → Nat}
    (hE : GenOK w M enc B ge le re Xe e) (hL : GenOKCF w M enc A gl ll rl Fl l)
    (hR : GenOKCF w M enc A gr lr rr Fr r) (hB24 : 24 ≤ B) :
    GenOKCF w M enc A (codeCaseSum ge gl gr le ll lr) (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => B * e.cost + Xe ρ +
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by
      simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => ?_, fun p offs dst room o hr hblk => ?_⟩
  · have harm : caseSumArm e tL tR ρ ≤
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
      unfold caseSumArm; cases e.eval ρ with
      | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
      | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega
    have := hbE ρ; dsimp only; omega
  · simp only [codeCaseSum] at hblk
    have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE])
    have hbr := BlockAt.singleton (blockAt_cast (o + (le + 7)) hblk.left.left.left.left.left.left.left.right
      (by simp only [List.length_append, hlE, sumHead_length]))
    have hpcL := blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length]; omega)
    have hL' := blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length,
        payloadCopy_length]; omega)
    have hfinL := blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
        sumHead_length, payloadCopy_length]; omega)
    have hj := BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6)) hblk.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
        sumHead_length, payloadCopy_length, copyFin_length]; omega))
    have hpcR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
        sumHead_length, payloadCopy_length, copyFin_length]; omega)
    have hR' := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
        sumHead_length, payloadCopy_length, copyFin_length]; omega)
    have hfinR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR,
        sumHead_length, payloadCopy_length, copyFin_length]; omega)
    exact CompOKG_caseSum e l r offs dst room o le ll lr tE tL tR (by omega)
      (okE p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left.left.left.left.left)
      hH hbr hpcL (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL') hfinL hj hpcR
      (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR') hfinR

/-! ## 3. Branch holes with time bounds -/

/-- The branch holes of `EC` in time-bound form (taken arm, constant overhead `B`). -/
structure ExtOKCAt (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (EC : ExtCodeC O I) : Prop where
  ite_okF : ∀ {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t) (gb : Gen)
    (lb rb : Nat) (Xb : Env Γ → Nat) (gc : Gen) (lc rc : Nat) (Fc : Env Γ → Nat) (gd : Gen)
    (ld rd : Nat) (Fd : Env Γ → Nat),
    GenOK w M enc B gb lb rb Xb b → GenOKCF w M enc A gc lc rc Fc c →
    GenOKCF w M enc A gd ld rd Fd d →
    GenOKCF w M enc A (EC.ite gb lb gc lc gd ld) (EC.iteLen lb lc ld) (EC.iteReq rb rc rd)
      (fun ρ => B * b.cost + Xb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d)
  caseOpt_okF : ∀ {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (ge : Gen) (le re : Nat) (Xe : Env Γ → Nat) (gn : Gen)
    (ln rn : Nat) (Fn : Env Γ → Nat) (gs : Gen) (ls rs : Nat) (Fs : Env (t :: Γ) → Nat),
    GenOK w M enc B ge le re Xe e → GenOKCF w M enc A gn ln rn Fn n →
    GenOKCF w M enc A gs ls rs Fs s →
    GenOKCF w M enc A (EC.caseOpt ge le gn ln gs ls) (EC.caseOptLen le ln ls)
      (EC.caseOptReq re rn rs)
      (fun ρ => B * e.cost + Xe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
      (Comp.caseOpt e n s)
  caseSum_okF : ∀ {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (ge : Gen) (le re : Nat)
    (Xe : Env Γ → Nat) (gl : Gen) (ll rl : Nat) (Fl : Env (t :: Γ) → Nat) (gr : Gen)
    (lr rr : Nat) (Fr : Env (u :: Γ) → Nat),
    GenOK w M enc B ge le re Xe e → GenOKCF w M enc A gl ll rl Fl l →
    GenOKCF w M enc A gr lr rr Fr r →
    GenOKCF w M enc A (EC.caseSum ge le gl ll gr lr) (EC.caseSumLen le ll lr)
      (EC.caseSumReq re rl rr)
      (fun ρ => B * e.cost + Xe ρ +
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r)

/-- The branch holes of every assembled `asmExtCodeC` at `24 ≤ B`. -/
theorem asmExtOKCAt (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (hB : 24 ≤ B) :
    ExtOKCAt w M enc A B (asmExtCodeC (O := O) sc qc mc) where
  ite_okF b c d _ _ _ _ _ _ _ _ _ _ _ _ hb hc hd := genCF_ite b c d hb hc hd (by omega)
  caseOpt_okF e n s _ _ _ _ _ _ _ _ _ _ _ _ he hn hs := genCF_caseOpt e n s he hn hs (by omega)
  caseSum_okF e l r _ _ _ _ _ _ _ _ _ _ _ _ he hl hr := genCF_caseSum e l r he hl hr hB

end Correct

/-! ## 4. Pure dispatch with static scrutinee costs -/

/-- `KindedDispatch.DispatchesTo` with static `Expr.cost` scrutinees and `costAtS` prefixes. -/
inductive DispatchesToS :
    ∀ {Γ Δ : List (Ty S)} {u : Ty S},
      Comp O I Γ u → Env Γ → Nat → Comp O I Δ u → Env Δ → Prop where
  | refl {Γ : List (Ty S)} {u : Ty S} (arm : Comp O I Γ u) (ρ : Env Γ) :
      DispatchesToS arm ρ 0 arm ρ
  | caseSum_inl {Γ Δ : List (Ty S)} {t₁ t₂ u : Ty S}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {x : t₁.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = .inl x) (h : DispatchesToS l (.cons x ρ) d arm ρ') :
      DispatchesToS (.caseSum e l r) ρ (d + e.cost + 1) arm ρ'
  | caseSum_inr {Γ Δ : List (Ty S)} {t₁ t₂ u : Ty S}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {y : t₂.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = .inr y) (h : DispatchesToS r (.cons y ρ) d arm ρ') :
      DispatchesToS (.caseSum e l r) ρ (d + e.cost + 1) arm ρ'
  | ite_true {Γ Δ : List (Ty S)} {u : Ty S} {b : Expr O Γ .bool} {c₁ c₂ : Comp O I Γ u}
      {ρ : Env Γ} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (hb : b.eval ρ = true) (h : DispatchesToS c₁ ρ d arm ρ') :
      DispatchesToS (.ite b c₁ c₂) ρ (d + b.cost + 1) arm ρ'
  | ite_false {Γ Δ : List (Ty S)} {u : Ty S} {b : Expr O Γ .bool} {c₁ c₂ : Comp O I Γ u}
      {ρ : Env Γ} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (hb : b.eval ρ = false) (h : DispatchesToS c₂ ρ d arm ρ') :
      DispatchesToS (.ite b c₁ c₂) ρ (d + b.cost + 1) arm ρ'
  | caseOpt_none {Γ Δ : List (Ty S)} {t u : Ty S}
      {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = none) (h : DispatchesToS n ρ d arm ρ') :
      DispatchesToS (.caseOpt e n s) ρ (d + e.cost + 1) arm ρ'
  | caseOpt_some {Γ Δ : List (Ty S)} {t u : Ty S}
      {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {x : t.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = some x) (h : DispatchesToS s (.cons x ρ) d arm ρ') :
      DispatchesToS (.caseOpt e n s) ρ (d + e.cost + 1) arm ρ'
  | bind_pure {Γ Δ : List (Ty S)} {t u : Ty S} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {x : t.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (hc : c.pureEval? ρ = some x) (h : DispatchesToS k (.cons x ρ) d arm ρ') :
      DispatchesToS (.bind c k) ρ (d + costAtS c ρ + 1) arm ρ'

theorem costAtS_eq_of_dispatchesToS {Γ Δ : List (Ty S)} {u : Ty S}
    {c : Comp O I Γ u} {ρ : Env Γ} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
    (h : DispatchesToS c ρ d arm ρ') : costAtS c ρ = costAtS arm ρ' + d := by
  induction h with
  | refl => omega
  | caseSum_inl he _ ih | caseSum_inr he _ ih | caseOpt_none he _ ih | caseOpt_some he _ ih
  | bind_pure he _ ih => simp only [costAtS, he]; rw [ih]; omega
  | ite_true hb _ ih => simp only [costAtS, hb, ↓reduceIte]; rw [ih]; omega
  | ite_false hb _ ih => simp only [costAtS, hb, Bool.false_eq_true, ↓reduceIte]; rw [ih]; omega

theorem costAtS_le_arm_cost_of_dispatchesToS {Γ Δ : List (Ty S)} {u : Ty S}
    {c : Comp O I Γ u} {ρ : Env Γ} {d cDisp : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
    (h : DispatchesToS c ρ d arm ρ') (hd : d ≤ cDisp) : costAtS c ρ ≤ arm.cost + cDisp := by
  have hEq := costAtS_eq_of_dispatchesToS h; have hArm := costAtS_le_cost arm ρ'; omega

end Computational.Proofs.WordRAM.Form1.GenOKCAt
