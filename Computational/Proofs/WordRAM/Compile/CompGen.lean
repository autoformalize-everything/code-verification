/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-! # Computation-hole generators (`genC_{ite,caseOpt,caseSum,prim,sample,query}`). Untrusted. -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompGen

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open RamLib.Spec (BlockAt BlockAt.left BlockAt.right BlockAt.singleton)
open Interface (numRegs Slots wireSpec AnsPred wireEval wireEvalA gsupp EnvFitsW)
open Templates.Branch (iteHead iteHead_length sumHead_length payloadCopy_length caseOptArm caseSumArm)
open Templates.Scalar (copyFin copyFin_length)
open Templates.Comp (CompOKG_ite CompOKG_caseOpt CompOKG_caseSum CompOKG_bind)
open SpecG (CompOKG CompOKG_ret)
open Spec (compFitsW)
open Fits (exprFitsW_val)
open ExprCompile (Gen GenOK codeIte codeCaseOpt codeCaseSum blockAt_cast)
open CompCompile (GenOKC)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {B : Nat}

theorem genC_ite {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb rb lc rc ld rd : Nat} {Xb Xc Xd : Env Γ → Nat}
    (hBc : GenOK w M enc B gb lb rb Xb b) (hC : GenOKC w M enc A B gc lc rc Xc c)
    (hD : GenOKC w M enc A B gd ld rd Xd d) (hB6 : 6 ≤ B) :
    GenOKC w M enc A B (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd))) (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ)
      (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc; obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; try omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6, fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left c.cost d.cost)
      have := Nat.mul_le_mul_left B (le_max_right c.cost d.cost)
      have := hbB ρ; have := hbC ρ; have := hbD ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
      cases b.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeIte] at hblk
  exact CompOKG_ite b c d offs dst room o lb lc ld tB tC tD (by omega)
    (okB p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [iteHead_length])
    (okD p offs dst room _ (by omega) (by blk_get hblk [iteHead_length]))
    (by blk_get hblk [iteHead_length])
    (okC p offs dst room _ (by omega) (by blk_get hblk [iteHead_length]))

theorem genC_caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) {ge gn gs : Gen} {le ln ls re rn rs : Nat} {Xe Xn : Env Γ → Nat}
    {Xs : Env (t :: Γ) → Nat}
    (hE : GenOK w M enc B ge le re Xe e) (hN : GenOKC w M enc A B gn ln rn Xn n)
    (hS : GenOKC w M enc A B gs ls rs Xs s) (hB21 : 21 ≤ B) :
    GenOKC w M enc A B (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)))
      (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
      have := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
      have := hbE ρ; simp only [Comp.cost, caseOptArm, Nat.mul_add, Nat.mul_one]
      cases e.eval ρ with
      | none => have := hbN ρ; simp only [Option.elim]; omega
      | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeCaseOpt] at hblk
  exact CompOKG_caseOpt e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [iteHead_length])
    (okN p offs dst room _ (by omega) (by blk_get hblk [iteHead_length]))
    (by blk_get hblk [iteHead_length]) (by blk_get hblk [iteHead_length])
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) (by blk_get hblk [iteHead_length, payloadCopy_length]))
    (by blk_get hblk [iteHead_length, payloadCopy_length])

theorem genC_caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) {ge gl gr : Gen}
    {le ll lr re rl rr : Nat} {Xe : Env Γ → Nat}
    {Xl : Env (t :: Γ) → Nat} {Xr : Env (u :: Γ) → Nat}
    (hE : GenOK w M enc B ge le re Xe e) (hL : GenOKC w M enc A B gl ll rl Xl l)
    (hR : GenOKC w M enc A B gr lr rr Xr r) (hB24 : 24 ≤ B) :
    GenOKC w M enc A B (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
      have := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
      have := hbE ρ; simp only [Comp.cost, caseSumArm, Nat.mul_add, Nat.mul_one]
      cases e.eval ρ with
      | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
      | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeCaseSum] at hblk
  exact CompOKG_caseSum e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [sumHead_length]) (by blk_get hblk [sumHead_length])
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) (by blk_get hblk [sumHead_length, payloadCopy_length]))
    (by blk_get hblk [sumHead_length, payloadCopy_length])
    (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])
    (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length]))
    (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])

theorem CompOKG.congr {Γ : List (Ty S)} {t : Ty S} {p : RAMProgram numRegs} {o len : Nat}
    {cm cm' : Comp O I Γ t} {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : CompOKG w M enc A p o len cm offs dst room time)
    (hW : ∀ ρ, wireEval cm ρ = wireEval cm' ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm' ρ → compFitsW w enc A cm ρ) :
    CompOKG w M enc A p o len cm' offs dst room time := fun ρ hb =>
  let ⟨F, hF, hJ⟩ := h ρ hb
  ⟨F, fun c => by rw [hF c]; unfold wireEvalA; rw [hW],
    hJ.mono (fun _ hc => ⟨hc.1, hfit ρ hc.1.2.2.2.2.2.2 hc.2⟩)
      (fun _ _ _ _ hd => ⟨hd.1, by have := hd.2; unfold gsupp at this ⊢; rwa [← hW]⟩) le_rfl⟩

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem eq_of_mem_gsupp_ret {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ρ : Env Γ}
    {x : t.denote} (hx : x ∈ gsupp I A (wireEval (Comp.ret e : Comp O I Γ t) ρ)) :
    x = e.eval ρ := by simpa [gsupp, wireEval] using hx

@[expose] def PrimOKC (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (g : Gen) (len req : Nat) {d u : Ty S}
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → Nat) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompOKG w M enc A p o len (cmP Δ) offs dst room time

@[expose] def codePrim (gE : Gen) (lE : Nat) (gP : Gen) : Gen := fun offs dst o =>
  gE offs (dst + 1) o ++ gP ((dst + 1) :: offs) (dst + 2) (o + lE) ++ copyFin (dst + 2) dst

theorem genC_prim {Γ : List (Ty S)} {d u : Ty S} (e : Expr O Γ d)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u) {gE gP : Gen}
    {lE rE lP rP : Nat} {XE X : Env Γ → Nat} {Y : d.denote → Nat}
    (hE : GenOK w M enc B gE lE rE XE e) (hP : PrimOKC w M enc A gP lP rP cmP Y)
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm ρ →
      compFitsW w enc A (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
    (hX : ∀ ρ, B * e.cost + XE ρ + Y (e.eval ρ) + 6 ≤ B * cm.cost + X ρ) :
    GenOKC w M enc A B (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) X cm := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlP, hPΓ⟩ := hP; obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun offs dst o => by simp [codePrim, hlE, hlP, copyFin_length]; omega,
    fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6,
    fun ρ => by dsimp only; have := hbE ρ; have := hbP (e.eval ρ) ρ; have := hX ρ; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codePrim] at hblk
  exact CompOKG.congr (CompOKG_bind (Comp.ret e) (cmP Γ) offs dst room o lE lP tE tP
    (fun ρ => tP (.cons (e.eval ρ) ρ)) (by omega) (fun _ _ hx => by rw [eq_of_mem_gsupp_ret hx])
    (CompOKG_ret e (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)))
    (okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lE) (by omega) (by blk_get hblk))
    (by blk_get hblk)) hW hfit

@[expose] def SampOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (gS : I.smp.Samp → Gen) (lS rS : I.smp.Samp → Nat)
    (XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat) : Prop :=
  ∀ s, PrimOKC (O := O) w M enc A (gS s) (lS s) (rS s)
    (fun _ => Comp.sample s (.var .zero)) (fun x => B * I.smp.sCost s + XS s x)

theorem genC_sample {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) {ge : Gen}
    {le re : Nat} {Xe : Env Γ → Nat} {gS : I.smp.Samp → Gen} {lS rS : I.smp.Samp → Nat}
    {XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat}
    (hS : SampOK (O := O) w M enc A B gS lS rS XS) (hE : GenOK w M enc B ge le re Xe e) :
    GenOKC w M enc A B (codePrim ge le (gS s)) (le + lS s + 6) (max 3 (max (re + 1) (rS s + 2)))
      (fun ρ => Xe ρ + (XS s (e.eval ρ) + 6)) (Comp.sample s e) :=
  genC_prim e (fun _ => Comp.sample s (.var .zero)) _ hE (hS s)
    (fun _ => by simp [wireEval, Expr.eval, Env.get])
    (fun ρ he ⟨hx, hs⟩ => ⟨hx, fun _ hxs => by obtain rfl := eq_of_mem_gsupp_ret hxs; exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩⟩)
    (fun _ => by simp only [Comp.cost, Nat.mul_add]; omega)

@[expose] def QueryOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (gQ : I.Tag → Gen) (lQ rQ : I.Tag → Nat)
    (XQ : (g : I.Tag) → (I.dom g).denote → Nat) : Prop :=
  ∀ g, PrimOKC (O := O) w M enc A (gQ g) (lQ g) (rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + XQ g x)

theorem genC_query {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) {ge : Gen}
    {le re : Nat} {Xe : Env Γ → Nat} {gQ : I.Tag → Gen} {lQ rQ : I.Tag → Nat}
    {XQ : (g : I.Tag) → (I.dom g).denote → Nat}
    (hQ : QueryOK (O := O) w M enc A B gQ lQ rQ XQ) (hE : GenOK w M enc B ge le re Xe e) :
    GenOKC w M enc A B (codePrim ge le (gQ g)) (le + lQ g + 6) (max 3 (max (re + 1) (rQ g + 2)))
      (fun ρ => Xe ρ + (XQ g (e.eval ρ) + 6)) (Comp.query g e) :=
  genC_prim e (fun _ => Comp.query g (.var .zero)) _ hE (hQ g)
    (fun _ => by simp only [wireEval, Expr.eval]; rfl)
    (fun ρ he ⟨hx, hs⟩ => ⟨hx, fun _ hxs => by obtain rfl := eq_of_mem_gsupp_ret hxs; exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩⟩)
    (fun _ => by simp only [Comp.cost, Nat.mul_add]; omega)

end Computational.Proofs.WordRAM.Compile.CompGen
