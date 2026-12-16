/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import

/-!
# Scoped Declared-Width Answer Truncation for `KeyInd` `sig`/`gdh` (`CanonKiTrunc`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB exprOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampR)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange
  AuthSigDdhTagInRange CanonAuthSigDdhTag CanonWidths PBT canonAuthPTag canonAuthPTagQuery
  canonAuthSigDdhC canonAuthSigDdhC_pqMFOpB canonAuthSigDdhC_queries
  canonAuthSigDdhC_queriesIn canonAuthSigDdhQuery mapQueryComp mapQueryComp_compOpsB
  mapQueryComp_queries mapQueryComp_queriesIn mapQueryRed tightWidths widenSigDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe truncE
  truncE_eval_of_declLe truncE_exprOpsB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (TightKiAuthPTag
  TightKiAuthSigDdhTag cost_widenPBE_le_succ mapQueryComp_costAtS_le_mul
  mapQueryComp_cost_le_mul pqSigDdhToAuthC_costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface anyML consumeFirstML findML
  foldML handlerImpl iterM mapML pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open SignalPqxdh (PrimBaseSpec sigAndDdhSpec)
open SignalPqxdh.Costed (AuthPTag pqAuthSigAndDdhIface)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface anyML consumeFirstML
  findML foldML handlerImpl iterM mapML pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open _root_.SignalPqxdh (PrimBaseSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthSigAndDdhIface)

/-! ## 1. `EqOnInv` & `reSampR ∘ mapQueryRed` Agreement -/

section EqOnInv
variable {ι : Type} {T : OracleSpec ι} {σ : Type}
  (impl : QueryImpl T (StateT σ ProbComp)) (Inv : σ → Prop)

@[expose] def InvPres : Prop :=
  ∀ (q : T.Domain) (s : σ), Inv s → ∀ p ∈ support ((impl q).run s), Inv p.2
@[expose] def EqOnInv {α : Type} (a b : OracleComp T α) : Prop :=
  ∀ s, Inv s → (simulateQ impl a).run s = (simulateQ impl b).run s

variable {impl Inv}

theorem inv_of_mem_support_run (hP : InvPres impl Inv) {α : Type} (oa : OracleComp T α) :
    ∀ (s : σ), Inv s → ∀ p ∈ support ((simulateQ impl oa).run s), Inv p.2 := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro s hs p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    exact hp ▸ hs
  | query_bind t _ ih =>
    intro s hs p hp
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨q, hq, hp⟩ := hp
    exact ih q.1 q.2 (hP t s hs q hq) p hp

theorem EqOnInv.refl {α : Type} (a : OracleComp T α) : EqOnInv impl Inv a a := fun _ _ => rfl
theorem EqOnInv.of_eq {α : Type} {a b : OracleComp T α} (h : a = b) : EqOnInv impl Inv a b :=
  h ▸ EqOnInv.refl a

theorem EqOnInv.bind_pure_self {α : Type} (oa : OracleComp T α) (φ : α → α)
    (h : ∀ s, Inv s → ∀ p ∈ support ((simulateQ impl oa).run s), φ p.1 = p.1) :
    EqOnInv impl Inv (oa >>= fun x => pure (φ x)) oa := fun s hs => by
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  conv_rhs => rw [← bind_pure ((simulateQ impl oa).run s)]
  exact bind_congr_of_forall_mem_support _ fun p hp => by simp [h s hs p hp]

section Loops
variable (hP : InvPres impl Inv) {α : Type}
include hP

theorem EqOnInv.bind {β : Type} {a a' : OracleComp T α} {f f' : α → OracleComp T β}
    (ha : EqOnInv impl Inv a a') (hf : ∀ x, EqOnInv impl Inv (f x) (f' x)) :
    EqOnInv impl Inv (a >>= f) (a' >>= f') := fun s hs => by
  simp only [simulateQ_bind, StateT.run_bind, ha s hs]
  exact bind_congr_of_forall_mem_support _ fun p hp =>
    hf p.1 p.2 (inv_of_mem_support_run hP a' s hs p hp)

theorem EqOnInv.iterM {f f' : α → OracleComp T α} (hf : ∀ a, EqOnInv impl Inv (f a) (f' a)) :
    ∀ (n : ℕ) (a : α), EqOnInv impl Inv (iterM f n a) (iterM f' n a)
  | 0, _ => .refl _
  | n + 1, a => .bind hP (hf a) fun b => .iterM hf n b

theorem EqOnInv.findML {p p' : α → OracleComp T Bool} (hp : ∀ a, EqOnInv impl Inv (p a) (p' a)) :
    ∀ l : List α, EqOnInv impl Inv (findML p l) (findML p' l)
  | [] => .refl _
  | x :: xs => .bind hP (hp x) fun
      | false => .findML hp xs
      | true => .refl _

theorem EqOnInv.anyML {p p' : α → OracleComp T Bool} (hp : ∀ a, EqOnInv impl Inv (p a) (p' a)) :
    ∀ l : List α, EqOnInv impl Inv (anyML p l) (anyML p' l)
  | [] => .refl _
  | x :: xs => .bind hP (hp x) fun
      | false => .anyML hp xs
      | true => .refl _

theorem EqOnInv.mapML {β : Type} {f f' : α → OracleComp T β}
    (hf : ∀ a, EqOnInv impl Inv (f a) (f' a)) :
    ∀ l : List α, EqOnInv impl Inv (mapML f l) (mapML f' l)
  | [] => .refl _
  | x :: xs => .bind hP (hf x) fun _ => .bind hP (.mapML hf xs) fun _ => .refl _

theorem EqOnInv.consumeFirstML {p p' : α → OracleComp T Bool} (mark : α → α)
    (hp : ∀ a, EqOnInv impl Inv (p a) (p' a)) :
    ∀ l : List α, EqOnInv impl Inv (consumeFirstML p mark l) (consumeFirstML p' mark l)
  | [] => .refl _
  | x :: xs => .bind hP (hp x) fun
      | false => .bind hP (.consumeFirstML mark hp xs) fun _ => .refl _
      | true => .refl _

theorem EqOnInv.foldML {β : Type} {f f' : α → β → OracleComp T β}
    (hf : ∀ a b, EqOnInv impl Inv (f a b) (f' a b)) :
    ∀ (b : β) (l : List α), EqOnInv impl Inv (foldML f b l) (foldML f' b l)
  | _, [] => .refl _
  | b, x :: xs => .bind hP (hf x b) fun b' => .foldML hf b' xs
end Loops

theorem reSampC_mapQueryComp_eqOnInv {I : Iface pqAtomicSig T} (f : SampFn I)
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Rng : I.Tag → Prop} (hP : InvPres impl Inv)
    (hfQ : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      EqOnInv impl Inv ((reSampC f (fQ g e)).eval ρ) ((reSampC f (ReductionDsl.Comp.query g e)).eval ρ)) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), QueriesIn Rng c → ∀ (ρ : Env Γ),
      EqOnInv impl Inv ((reSampC f (mapQueryComp @fQ c)).eval ρ) ((reSampC f c).eval ρ) := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => exact fun _ _ => .refl _
  | query g e => exact fun hR ρ => hfQ g hR e ρ
  | bind _ _ ih1 ih2 => exact fun h ρ => .bind hP (ih1 h.1 ρ) fun x => ih2 h.2 (.cons x ρ)
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
    intro h ρ
    simp only [mapQueryComp, reSampC, ReductionDsl.Comp.eval]
    cases e.eval ρ <;> first | exact ih1 h.1 _ | exact ih2 h.2 _
  | iter n _ _ ih => exact fun h ρ => .iterM hP (fun a => ih h (.cons a ρ)) n _
  | findM _ _ _ ih => exact fun h ρ => .findML hP (fun x => ih h (.cons x ρ)) _
  | anyM _ _ _ ih => exact fun h ρ => .anyML hP (fun x => ih h (.cons x ρ)) _
  | mapM _ _ _ ih => exact fun h ρ => .mapML hP (fun x => ih h (.cons x ρ)) _
  | consumeFirstM _ _ _ _ ih =>
    exact fun h ρ => .consumeFirstML hP _ (fun x => ih h (.cons x ρ)) _
  | foldM _ _ _ _ ih =>
    exact fun h ρ => .foldML hP (fun x a => ih h (.cons x (.cons a ρ))) _ _

private theorem simulateQ_handlerImpl_eqOnInv {I' : Iface pqAtomicSig T} {κ : Type}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {σt}
    (h h' : Comp pqAtomicOps I' [σt, Cd.Q] (.prod Cd.R σt)) (hP : InvPres impl Inv)
    (hh : ∀ ρ, EqOnInv impl Inv (h.eval ρ) (h'.eval ρ)) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    ∀ s0 : σt.denote, EqOnInv impl Inv ((simulateQ (handlerImpl (C := Cd) h) oa).run s0)
      ((simulateQ (handlerImpl (C := Cd) h') oa).run s0) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact fun _ => .refl _
  | query_bind t _ ih =>
    intro s0
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind]
    refine .bind hP ?_ fun p => ih p.1 p.2
    rcases t with _ | _
    · exact .refl _
    · exact .bind hP (hh _) fun _ => .refl _

theorem reSampR_mapQueryRed_eqOnInv {I : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out} (f : SampFn I)
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Rng : I.Tag → Prop} (hP : InvPres impl Inv)
    (hfQ : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      EqOnInv impl Inv ((reSampC f (fQ g e)).eval ρ) ((reSampC f (ReductionDsl.Comp.query g e)).eval ρ))
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (hR : RedQueriesIn Rng R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    EqOnInv impl Inv ((reSampR f (mapQueryRed @fQ R)).eval Adv x) ((reSampR f R).eval Adv x) :=
  .bind hP (reSampC_mapQueryComp_eqOnInv f fQ hP hfQ R.init hR.init _) fun _ =>
    .bind hP (simulateQ_handlerImpl_eqOnInv _ _ hP
      (fun ρ => reSampC_mapQueryComp_eqOnInv f fQ hP hfQ R.handle hR.handle ρ) _ _) fun _ =>
      reSampC_mapQueryComp_eqOnInv f fQ hP hfQ R.finish hR.finish _

end EqOnInv

/-! ## 2. Scoped `KeyInd` Truncating Normalizer & `RunEqD` -/

@[expose] def KiTruncTag : pqAuthSigAndDdhIface.Tag → Prop
  | .inl (.inl _) | .inr (.inl _) => True
  | .inl (.inr _) | .inr (.inr _) => False

@[expose] def truncQ {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t :=
  .bind c (.ret (truncE t (.var .zero)))

@[expose] def canonKiTruncQuery (W : CanonWidths) {Γ} :
    (g : pqAuthSigAndDdhIface.Tag) → Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
      Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g)
  | .inl (.inl t), e => truncQ (canonAuthSigDdhQuery W (.inl (.inl t)) e)
  | .inl (.inr t), e => canonAuthSigDdhQuery W (.inl (.inr t)) e
  | .inr (.inl m), e => truncQ (canonAuthSigDdhQuery W (.inr (.inl m)) e)
  | .inr (.inr u), e => canonAuthSigDdhQuery W (.inr (.inr u)) e

@[expose] def canonKiTruncC (W : CanonWidths) {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t :=
  mapQueryComp (fun g e => canonKiTruncQuery W g e) c

@[expose] def canonKiTruncR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out :=
  mapQueryRed (fun g e => canonKiTruncQuery W g e) R

@[expose] def AnsDeclOn {σ : Type}
    (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp)) (Inv : σ → Prop) : Prop :=
  ∀ (g : pqAuthSigAndDdhIface.Tag), KiTruncTag g → ∀ (x : (pqAuthSigAndDdhIface.dom g).denote)
    (s : σ), Inv s → ∀ p ∈ support ((impl (pqAuthSigAndDdhIface.enc g x)).run s),
      DeclLe (pqAuthSigAndDdhIface.cod g) (pqAuthSigAndDdhIface.dec g x p.1)

@[expose] def DeclGood : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ impl s =>
  ∃ Inv, InvPres impl Inv ∧ AnsDeclOn impl Inv ∧ Inv s

theorem reSampC_canonKiTruncQuery_eqOnInv {σ : Type}
    {impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp)} {Inv : σ → Prop}
    (W : CanonWidths) (f : SampFn pqAuthSigAndDdhIface) (hA : AnsDeclOn impl Inv) {Γ}
    (g : pqAuthSigAndDdhIface.Tag) (hg : AuthSigDdhTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) :
    EqOnInv impl Inv ((reSampC f (canonKiTruncQuery W g e)).eval ρ)
      ((reSampC f (ReductionDsl.Comp.query g e)).eval ρ) := by
  have hc := CanonCompInst.reSampC_canonAuthSigDdhC_eval W f (ReductionDsl.Comp.query g e) hg ρ
  have hT : KiTruncTag g → EqOnInv impl Inv ((reSampC f (truncQ (canonAuthSigDdhQuery W g e))).eval ρ)
      ((reSampC f (ReductionDsl.Comp.query g e)).eval ρ) := fun hk => by
    dsimp only [truncQ, reSampC, ReductionDsl.Comp.eval]
    change EqOnInv impl Inv ((reSampC f (canonAuthSigDdhC W (.query g e))).eval ρ >>= fun x =>
      pure ((truncE _ (.var .zero)).eval (.cons x ρ))) _
    rw [hc]
    refine EqOnInv.bind_pure_self _ _ fun s hs p hp => truncE_eval_of_declLe _ _ _ ?_
    change p ∈ support ((simulateQ impl (pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
      liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec)
        (pqAuthSigAndDdhIface.enc g (e.eval ρ))))).run s) at hp
    rw [simulateQ_map, StateT.run_map, support_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hsq : simulateQ impl (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec)
        (pqAuthSigAndDdhIface.enc g (e.eval ρ)))) = impl (pqAuthSigAndDdhIface.enc g (e.eval ρ)) :=
      simulateQ_spec_query (impl := impl) _
    exact hA g hk _ s hs q (hsq ▸ hq)
  rcases g with (_ | _) | (_ | _) <;> first | exact hT trivial | exact EqOnInv.of_eq hc

theorem reSampR_canonKiTruncR_runEqD {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out} (W : CanonWidths)
    (f : SampFn pqAuthSigAndDdhIface)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    {Good : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    (hG : ∀ σ impl s, Good σ impl s → DeclGood σ impl s) :
    RunEqD Good ((reSampR f (canonKiTruncR W R)).eval Adv x) ((reSampR f R).eval Adv x) :=
  fun σ impl s hg => by
    obtain ⟨Inv, hP, hA, hs⟩ := hG σ impl s hg
    have hEq : EqOnInv impl Inv ((reSampR f (canonKiTruncR W R)).eval Adv x) ((reSampR f R).eval Adv x) :=
      reSampR_mapQueryRed_eqOnInv f (fun g e => canonKiTruncQuery W g e) hP
        (fun g hg e ρ => reSampC_canonKiTruncQuery_eqOnInv W f hA g hg e ρ) R hR Adv x
    rw [hEq s hs]

/-! ## 3. Cost (`K_ki = 58`) & Structural Preservation -/

set_option maxRecDepth 8192 in
private theorem truncE_cost_le_query {Γ} (g : pqAuthSigAndDdhIface.Tag)
    (hg : KiTruncTag g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero) :
      Expr pqAtomicOps (pqAuthSigAndDdhIface.cod g :: Γ) _).cost + 2 ≤ 3 * (ReductionDsl.Comp.query g e).cost := by
  rcases g with (t | _) | (m | _)
  · have : ∀ m : ℕ+, 1 ≤ m.val := fun m => m.pos
    cases t <;> simp [truncE, ReductionDsl.Expr.cost, ReductionDsl.Comp.cost, _root_.ReductionDsl.AtomicPureOp.cost,
      SignalPqxdh.Costed.AuthPTag.qCost, _root_.ReductionDsl.PTag.qCost] <;> omega
  · exact hg.elim
  · have := m.pos
    simp [truncE, ReductionDsl.Expr.cost, ReductionDsl.Comp.cost, _root_.ReductionDsl.AtomicPureOp.cost,
      _root_.SignalPqxdh.Costed.sigAndDdhOracle]
    omega
  · exact hg.elim

theorem cost_canonAuthPTagQuery_ki {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {Γ}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht : TightKiAuthPTag t) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 55 * (e.cost + t.qCost) := by
  have hTW : tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 := by decide
  rcases t with t | _
  · cases t with
    | sigSign m | sigVerify m =>
      dsimp only [TightKiAuthPTag, AuthPTagInRange, SignalPqxdh.Costed.AuthPTag.dom, _root_.ReductionDsl.PTag.dom,
        canonAuthPTagQuery] at ht e ⊢
      rw [hinj]
      by_cases h : m = tightWidths.sig
      · subst h; simp only [widenSigDom, ↓reduceDIte]; omega
      · have hw := cost_widenPBE_le_succ ht (.fst (.snd (.var .zero)) :
          Expr pqAtomicOps ((.prod (PBT 32) (.prod (PBT m) (PBT 64))) :: Γ) (PBT m))
        have := m.pos
        simp only [widenSigDom, h, ↓reduceDIte, ReductionDsl.Expr.cost, SignalPqxdh.Costed.AuthPTag.qCost, _root_.ReductionDsl.PTag.qCost] at hw ⊢
        omega
    | hkdfDerive96 m =>
      dsimp only [TightKiAuthPTag, AuthPTagInRange, SignalPqxdh.Costed.AuthPTag.dom, _root_.ReductionDsl.PTag.dom,
        canonAuthPTagQuery] at ht e ⊢
      rw [hinj]; have hw := cost_widenPBE_le_succ ht e; have := m.pos
      simp only [SignalPqxdh.Costed.AuthPTag.qCost, _root_.ReductionDsl.PTag.qCost] at hw ⊢; omega
    | _ => simp only [canonAuthPTagQuery, hinj]; exact Nat.le_mul_of_pos_left _ (by decide)
  · exact ht.elim

theorem cost_canonAuthSigDdhQuery_ki {Γ} (g : pqAuthSigAndDdhIface.Tag)
    (hg : TightKiAuthSigDdhTag g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonAuthSigDdhQuery tightWidths g e).cost ≤ 55 * (ReductionDsl.Comp.query g e).cost := by
  rcases g with t0 | (m | ⟨⟩)
  · exact cost_canonAuthPTagQuery_ki
      (fun t' e' => ReductionDsl.Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e') (fun _ _ => rfl) t0 hg e
  · have hSig : tightWidths.sig.val = 1569 := rfl
    dsimp only [TightKiAuthSigDdhTag, AuthSigDdhTagInRange] at hg
    dsimp only [canonAuthSigDdhQuery, ReductionDsl.Comp.cost, _root_.SignalPqxdh.Costed.pqAuthChalIface,
      _root_.SignalPqxdh.Costed.sigAndDdhOracle] at e ⊢
    have := cost_widenPBE_le_succ hg e
    have := m.pos
    omega
  · exact Nat.le_mul_of_pos_left _ (by decide)

theorem cost_canonKiTruncQuery_ki {Γ} (g : pqAuthSigAndDdhIface.Tag)
    (hg : TightKiAuthSigDdhTag g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonKiTruncQuery tightWidths g e).cost ≤ 58 * (ReductionDsl.Comp.query g e).cost := by
  have h55 := cost_canonAuthSigDdhQuery_ki g hg e
  have hT : KiTruncTag g → (truncQ (canonAuthSigDdhQuery tightWidths g e)).cost ≤
      58 * (ReductionDsl.Comp.query g e).cost := fun hk => by
    have h3 := truncE_cost_le_query g hk e
    change (canonAuthSigDdhQuery tightWidths g e).cost +
      ((truncE _ (.var .zero) : Expr pqAtomicOps (_ :: Γ) _).cost + 1) + 1 ≤ _
    omega
  rcases g with (_ | _) | (_ | _) <;>
    first | exact hT trivial | exact hg.elim | exact h55.trans (Nat.mul_le_mul_right _ (by decide))

theorem queriesIn_pqSigDdhToAuthC_ki {Γ t} {c : Comp pqAtomicOps pqSigAndDdhIface Γ t}
    (h : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c)) :
    QueriesIn TightKiAuthSigDdhTag (pqSigDdhToAuthC c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => rcases g with _ | (_ | ⟨⟩) <;> exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem canonKiTruncC_cost_le {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c)) :
    (canonKiTruncC tightWidths (pqSigDdhToAuthC c)).cost ≤ 58 * c.cost := by
  simpa [canonKiTruncC] using mapQueryComp_cost_le_mul (K := 58) (by decide)
    (fun g e => canonKiTruncQuery tightWidths g e)
    (fun g hg e => cost_canonKiTruncQuery_ki g hg e)
    (pqSigDdhToAuthC c) (queriesIn_pqSigDdhToAuthC_ki hc)

theorem pureEval?_canonAuthPTagQuery {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) {Γ}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e ρ, (inj t e).pureEval? ρ = none)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    (canonAuthPTagQuery W inj t e).pureEval? ρ = none := by
  rcases t with t | t
  · cases t <;> exact hinj _ _ ρ
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact hinj _ _ ρ
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
      dsimp only [canonAuthPTagQuery]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact hinj _ _ ρ
      · simp only [ReductionDsl.Comp.pureEval?, hinj, Option.bind]

section StructPres
variable (W : CanonWidths)

theorem pureEval?_canonAuthSigDdhQuery {Γ} :
    (g : pqAuthSigAndDdhIface.Tag) → (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) →
    (ρ : Env Γ) → (canonAuthSigDdhQuery W g e).pureEval? ρ = none
  | .inl t0, e, ρ => pureEval?_canonAuthPTagQuery W
      (fun t' e' => ReductionDsl.Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e') (fun _ _ _ => rfl) t0 e ρ
  | .inr (.inl _), _, _ | .inr (.inr ()), _, _ => rfl

theorem pureEval?_canonKiTruncQuery {Γ} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) :
    (canonKiTruncQuery W g e).pureEval? ρ = none := by
  have h := pureEval?_canonAuthSigDdhQuery W g e ρ
  rcases g with (_ | _) | (_ | _) <;>
    first | exact h | simp only [canonKiTruncQuery, truncQ, ReductionDsl.Comp.pureEval?, h, Option.bind]

theorem canonKiTruncC_queriesIn {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    QueriesIn (CanonAuthSigDdhTag W) (canonKiTruncC W c) :=
  mapQueryComp_queriesIn _ (fun g e => by
    have h := canonAuthSigDdhC_queriesIn W (ReductionDsl.Comp.query g e)
    rcases g with (_ | _) | (_ | _) <;> first | exact ⟨h, trivial⟩ | exact h) c

theorem canonKiTruncC_opsB (p : _root_.ReductionDsl.AtomicPureOp → Bool)
    (hp : ∀ k, p (.pbytesTakeK k k) = true)
    (hbase : ∀ {Γ} (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)),
      compOpsB p (canonAuthSigDdhQuery W g e) = exprOpsB p e)
    {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB p (canonKiTruncC W c) = compOpsB p c :=
  mapQueryComp_compOpsB _ (fun g e => by
    have h := hbase g e
    rcases g with (_ | _) | (_ | _) <;>
      first
      | exact h
      | simp only [canonKiTruncQuery, truncQ, compOpsB, truncE_exprOpsB p hp, h, exprOpsB, Bool.and_true]) c

theorem canonKiTruncC_pqMFOpB {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB pqMFOpB (canonKiTruncC W c) = compOpsB pqMFOpB c :=
  canonKiTruncC_opsB W pqMFOpB (fun _ => rfl) (fun g e => canonAuthSigDdhC_pqMFOpB W (ReductionDsl.Comp.query g e)) c

theorem canonKiTruncC_queries {wt : pqAuthSigAndDdhIface.Tag → Nat}
    {ws : pqAuthSigAndDdhIface.smp.Samp → Nat}
    (hwtL : ∀ t, wt (.inl (canonAuthPTag W t)) = wt (.inl t))
    (hwtR : ∀ m, wt (.inr (.inl W.sig)) = wt (.inr (.inl m)))
    {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    (canonKiTruncC W c).queries wt ws = c.queries wt ws :=
  mapQueryComp_queries _ (fun g e => by
    have h : (canonAuthSigDdhQuery W g e).queries wt ws = wt g :=
      canonAuthSigDdhC_queries W (ws := ws) hwtL hwtR (ReductionDsl.Comp.query g e)
    rcases g with (_ | _) | (_ | _) <;> exact h) c
end StructPres

theorem canonKiTruncC_costAtS_le {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c)) (ρ : Env Γ) :
    costAtS (canonKiTruncC tightWidths (pqSigDdhToAuthC c)) ρ ≤ 58 * costAtS c ρ := by
  simpa [canonKiTruncC, pqSigDdhToAuthC_costAtS] using mapQueryComp_costAtS_le_mul (K := 58)
    (by decide) (fun g e => canonKiTruncQuery tightWidths g e)
    (fun g e ρ' => pureEval?_canonKiTruncQuery tightWidths g e ρ')
    (fun g hg e => cost_canonKiTruncQuery_ki g hg e)
    (pqSigDdhToAuthC c) (queriesIn_pqSigDdhToAuthC_ki hc) ρ

@[simp] theorem redOpsB_canonKiTruncR {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    redOpsB pqMFOpB (canonKiTruncR W R) = redOpsB pqMFOpB R :=
  congrArg₂ (· && ·) (canonKiTruncC_pqMFOpB W R.init)
    (congrArg₂ (· && ·) (canonKiTruncC_pqMFOpB W R.handle) (canonKiTruncC_pqMFOpB W R.finish))

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
