/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
public import Computational.Proofs.GameHop.ReductionDsl.SupportWP -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Potential

/-!
# Shared Potential-Method Lemmas for `SM.Engine` Costed Reductions

Unifies `PotOKInv`, `SM.Engine` expression state-preservation lemmas, `simulateQ (handlerImpl ...)`
induction, hook-to-`vSendC`/`vRecvC` lifting, and a single combined hook+VP potential engine
(`EngineCombSpec`) serving FS-AEAD, multi-session FS-AEAD, CKA, and PRF-PRNG reductions.
-/

namespace Computational.Proofs.ReductionDsl.SM.PotOKEngine

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl
  (Sig Ty Ops Iface Env Expr Comp GameCodec CostedReduction handlerImpl isGameQuery)
open _root_.Computational.Proofs.GameHop.ReductionDsl.SupportWP (PotOK)
open _root_.CryptoGames.CKA (ckaSig ckaSMQ ckaHdrTy ckaHdrCtTy)
open _root_.CryptoGames.SM
  (posTy partyDec sendsInE otherE pGet pSet isSomeE
   letE_eval pair_eval ite_eval some_eval orE_eval sendsInE_eval)
open _root_.CryptoGames.SM.Engine
  (HooksC ConfigEC Policy cRecTy cGsTy esTy vpTblTy
   esG esH esAbort esMk esSetG esSetH esSetAbort
   cGsSt cGsMk cGsSetStP cGsSetWin cRecPos
   cLeakE cEpMgmtE cDeleteE cAcceptE cRecordE cAfterCorrE
   vpMk vpId vpTcur vpTcurNat vpΓ vpRoot vpVS vpVR vpSetVS vpSetVR
   vSendStep1C vSendC vRecvStep1C vRecvC commitEC
   transmitEC challEC deliverEC injectEC corrEC implEC
   eval_bind eval_bind_ret)

/-! ### 1. Generic `IsQueryBoundP` and `PotOKInv` Combinators -/

theorem isQueryBoundP_min {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {α : Type}
    {P : ι' → Prop} [DecidablePred P] {oa : OracleComp spec' α} {a b : ℕ}
    (ha : oa.IsQueryBoundP P a) (hb : oa.IsQueryBoundP P b) :
    oa.IsQueryBoundP P (min a b) := by
  rcases Nat.le_total a b with h | h <;> [rwa [Nat.min_eq_left h]; rwa [Nat.min_eq_right h]]

theorem fwdU_inl_zero {ι : Type} {G : OracleSpec.{0, 0} ι}
    {P : (unifSpec + G).Domain → Prop} [DecidablePred P]
    (hP : ∀ n, ¬ P (.inl n)) (n : ℕ) :
    (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) :
      OracleComp (unifSpec + G) (Fin (n + 1))).IsQueryBoundP P 0 := by
  rw [← bind_pure (liftM _), isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (hP n), fun _ => by simp⟩

theorem ite_fst_eq {α β : Type} {c : Prop} [Decidable c]
    {g1 g2 : α × β} {x : α} (h1 : g1.1 = x) (h2 : g2.1 = x) :
    (if c then g1 else g2).1 = x := by
  by_cases hc : c <;> simp [hc, h1, h2]

/-- Invariant-carrying potential predicate for `IsQueryBoundP`. -/
structure PotOKInv {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {α : Type}
    (P : ι' → Prop) [DecidablePred P] (Inv : α → Prop) (B : α → ℕ)
    (oa : OracleComp T' α) (n : ℕ) : Prop where
  run : ∀ {β : Type} (k : α → OracleComp T' β),
    (∀ a, Inv a → (k a).IsQueryBoundP P (B a)) → (oa >>= k).IsQueryBoundP P n

section PotOKInvOps

variable {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {P : ι' → Prop} [DecidablePred P]

theorem PotOKInv.ofPotOK {α : Type} {B : α → ℕ} {oa : OracleComp T' α} {n : ℕ}
    (h : PotOK P B oa n) : PotOKInv P (fun _ => True) B oa n :=
  ⟨fun k hk => h k (fun a => hk a trivial)⟩

theorem PotOKInv.toPotOK {α : Type} {B : α → ℕ} {oa : OracleComp T' α} {n : ℕ}
    (h : PotOKInv P (fun _ => True) B oa n) : PotOK P B oa n :=
  fun k hk => h.run k (fun a _ => hk a)

theorem PotOKInv.mono {α : Type} {Inv : α → Prop} {B : α → ℕ}
    {oa : OracleComp T' α} {n m : ℕ} (h : PotOKInv P Inv B oa n) (hnm : n ≤ m) :
    PotOKInv P Inv B oa m :=
  ⟨fun k hk => (h.run k hk).mono hnm⟩

theorem PotOKInv.imp {α : Type} {Inv₁ Inv₂ : α → Prop} {B₁ B₂ : α → ℕ}
    {oa : OracleComp T' α} {n : ℕ} (h : PotOKInv P Inv₁ B₁ oa n)
    (hInv : ∀ a, Inv₁ a → Inv₂ a) (hB : ∀ a, Inv₁ a → B₂ a ≤ B₁ a) :
    PotOKInv P Inv₂ B₂ oa n :=
  ⟨fun k hk => h.run k (fun a ha => (hk a (hInv a ha)).mono (hB a ha))⟩

theorem PotOKInv.bindPot {α γ : Type} {Inv₁ : α → Prop} {B₁ : α → ℕ}
    {Inv₂ : γ → Prop} {B₂ : γ → ℕ} {oa : OracleComp T' α} {f : α → OracleComp T' γ} {n : ℕ}
    (h1 : PotOKInv P Inv₁ B₁ oa n)
    (h2 : ∀ a, Inv₁ a → PotOKInv P Inv₂ B₂ (f a) (B₁ a)) :
    PotOKInv P Inv₂ B₂ (oa >>= f) n :=
  ⟨fun k hk => by rw [bind_assoc]; exact h1.run _ (fun a ha => (h2 a ha).run k hk)⟩

theorem PotOKInv.bindSupp {α γ : Type} {Inv : γ → Prop} {B : γ → ℕ}
    {oa : OracleComp T' α} {f : α → OracleComp T' γ} {m r n : ℕ}
    (hoa : oa.IsQueryBoundP P m)
    (hf : ∀ a ∈ support oa, PotOKInv P Inv B (f a) r) (hmn : m + r ≤ n) :
    PotOKInv P Inv B (oa >>= f) n :=
  ⟨fun k hk => by rw [bind_assoc]; exact (isQueryBoundP_bind hoa (fun a ha => (hf a ha).run k hk)).mono hmn⟩

theorem PotOKInv.bind' {α γ : Type} {Inv : γ → Prop} {B : γ → ℕ}
    {oa : OracleComp T' α} {f : α → OracleComp T' γ} {m n r : ℕ}
    (hoa : oa.IsQueryBoundP P m) (hf : ∀ a, PotOKInv P Inv B (f a) r) (hmn : m + r ≤ n) :
    PotOKInv P Inv B (oa >>= f) n :=
  PotOKInv.bindSupp hoa (fun a _ => hf a) hmn

variable {S' : Sig} {O' : Ops S'} {I' : Iface S' T'} {Γ' : List (Ty S')} {τ : Ty S'}

theorem potInv_ret {Inv : τ.denote → Prop} {B : τ.denote → ℕ}
    {e : Expr O' Γ' τ} {ρ : Env Γ'} {n : ℕ}
    (hInv : Inv (e.eval ρ)) (hB : B (e.eval ρ) ≤ n) :
    PotOKInv P Inv B ((Comp.ret (I := I') e).eval ρ) n :=
  ⟨fun k hk => by rw [Comp.eval, pure_bind]; exact (hk _ hInv).mono hB⟩

theorem potInv_ite {Inv : τ.denote → Prop} {B : τ.denote → ℕ}
    {cond : Expr O' Γ' .bool} {t f : Comp O' I' Γ' τ} {ρ : Env Γ'} {n : ℕ}
    (ht : cond.eval ρ = true → PotOKInv P Inv B (t.eval ρ) n)
    (hf : cond.eval ρ = false → PotOKInv P Inv B (f.eval ρ) n) :
    PotOKInv P Inv B ((Comp.ite cond t f).eval ρ) n := by
  simp only [Comp.eval]; cases hc : (cond.eval ρ : Bool) <;> [simpa using hf hc; simpa using ht hc]

theorem potInv_caseOpt {α : Ty S'} {Inv : τ.denote → Prop} {B : τ.denote → ℕ}
    {scrut : Expr O' Γ' (.opt α)} {onNone : Comp O' I' Γ' τ}
    {onSome : Comp O' I' (α :: Γ') τ} {ρ : Env Γ'} {n : ℕ}
    (hNone : scrut.eval ρ = none → PotOKInv P Inv B (onNone.eval ρ) n)
    (hSome : ∀ v, scrut.eval ρ = some v → PotOKInv P Inv B (onSome.eval (.cons v ρ)) n) :
    PotOKInv P Inv B ((Comp.caseOpt scrut onNone onSome).eval ρ) n := by
  simp only [Comp.eval]; cases hs : scrut.eval ρ with
  | none => exact hNone hs
  | some v => exact hSome v hs

theorem potInv_caseSum {α β : Ty S'} {Inv : τ.denote → Prop} {B : τ.denote → ℕ}
    {scrut : Expr O' Γ' (.sum α β)} {onInl : Comp O' I' (α :: Γ') τ}
    {onInr : Comp O' I' (β :: Γ') τ} {ρ : Env Γ'} {n : ℕ}
    (hInl : ∀ v, scrut.eval ρ = .inl v → PotOKInv P Inv B (onInl.eval (.cons v ρ)) n)
    (hInr : ∀ v, scrut.eval ρ = .inr v → PotOKInv P Inv B (onInr.eval (.cons v ρ)) n) :
    PotOKInv P Inv B ((Comp.caseSum scrut onInl onInr).eval ρ) n := by
  simp only [Comp.eval]; cases hs : scrut.eval ρ with
  | inl v => exact hInl v hs
  | inr v => exact hInr v hs

theorem potInv_comp_const (hU : ∀ n, (I'.fwdU n).IsQueryBoundP P 0)
    (c : Comp O' I' Γ' τ) (ρ : Env Γ') {B : τ.denote → ℕ} (r n : ℕ)
    (hB : ∀ a, B a ≤ r) (hq : c.queries (fun _ => 1) (fun _ => 0) + r ≤ n) :
    PotOKInv P (fun _ => True) B (c.eval ρ) n :=
  ⟨fun _ hk =>
    (isQueryBoundP_bind
      (Comp.queryBound_eval P (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hU c ρ)
      (fun a _ => (hk a trivial).mono (hB a))).mono hq⟩

private theorem potInv_simulateQ_handlerImpl_gen
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec S' G} {σ : Ty S'} {α : Type}
    (cStep : ℕ) (Inv : σ.denote → Prop) (B : σ.denote → ℕ)
    (hU : ∀ n, (I'.fwdU n).IsQueryBoundP P 0) (h : Comp O' I' [σ, C.Q] (.prod C.R σ))
    (hStep : ∀ (m : ℕ) q s, Inv s →
      PotOKInv P (fun x : C.R.denote × σ.denote => Inv x.2) (fun x => cStep * m + B x.2)
        (h.eval (.cons s (.cons q .nil))) (cStep + cStep * m + B s))
    {mx : OracleComp (unifSpec + G) α} {qAdv : ℕ}
    (hq : cStep = 0 ∨ mx.IsQueryBoundP (isGameQuery (G := G)) qAdv) (st : σ.denote) (hst : Inv st) :
    PotOKInv P (fun x : α × σ.denote => Inv x.2) (fun _ : α × σ.denote => 0)
      ((simulateQ (handlerImpl (C := C) h) mx).run st) (cStep * qAdv + B st) := by
  induction mx using OracleComp.inductionOn generalizing qAdv st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact ⟨fun k hk => by simpa using (hk (a, st) hst).mono (Nat.zero_le _)⟩
  | query_bind q k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]; rcases q with uq | gq
    · change PotOKInv P _ _ ((do let u ← I'.fwdU uq; return (u, st)) >>=
        fun x => (simulateQ (handlerImpl (C := C) h) (k x.1)).run x.2) _
      rw [bind_assoc]
      refine PotOKInv.bind' (m := 0) (hU uq) (fun u => ?_) (Nat.zero_add _).le
      rw [pure_bind]
      exact ih u (hq.imp_right fun hq' => by rw [isQueryBoundP_query_bind_iff] at hq'; simpa [isGameQuery] using hq'.2 u) st hst
    · rcases hq with rfl | hq'
      · change PotOKInv P _ _ ((do let p ← h.eval (.cons st (.cons (C.qenc gq) .nil)); return (C.rdec gq p.1, p.2)) >>=
          fun x => (simulateQ (handlerImpl (C := C) h) (k x.1)).run x.2) _
        rw [bind_assoc]
        refine PotOKInv.bindPot ((hStep 0 (C.qenc gq) st hst).mono (by simp)) fun p hp => ?_
        rw [pure_bind]; exact (ih (C.rdec gq p.1) (qAdv := 0) (Or.inl rfl) p.2 hp).mono (by simp)
      · rw [isQueryBoundP_query_bind_iff] at hq'
        have hpos : 0 < qAdv := hq'.1.resolve_left (by simp [isGameQuery])
        obtain ⟨m, rfl⟩ : ∃ m, qAdv = m + 1 := ⟨qAdv - 1, by omega⟩
        change PotOKInv P _ _ ((do let p ← h.eval (.cons st (.cons (C.qenc gq) .nil)); return (C.rdec gq p.1, p.2)) >>=
          fun x => (simulateQ (handlerImpl (C := C) h) (k x.1)).run x.2) _
        rw [bind_assoc, show cStep * (m + 1) + B st = cStep + cStep * m + B st by rw [Nat.mul_add, Nat.mul_one]; omega]
        refine PotOKInv.bindPot (hStep m (C.qenc gq) st hst) fun p hp => ?_
        rw [pure_bind]
        exact ih (C.rdec gq p.1) (Or.inr (by simpa [isGameQuery] using hq'.2 _)) p.2 hp

theorem potInv_simulateQ_handlerImpl_step1
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec S' G} {σ : Ty S'} {α : Type}
    (Inv : σ.denote → Prop) (B : σ.denote → ℕ)
    (hU : ∀ n, (I'.fwdU n).IsQueryBoundP P 0) (h : Comp O' I' [σ, C.Q] (.prod C.R σ))
    (hStep : ∀ (m : ℕ) q s, Inv s →
      PotOKInv P (fun x : C.R.denote × σ.denote => Inv x.2)
        (fun x : C.R.denote × σ.denote => m + B x.2)
        (h.eval (.cons s (.cons q .nil))) (1 + m + B s))
    {mx : OracleComp (unifSpec + G) α} {qAdv : ℕ}
    (hq : mx.IsQueryBoundP (isGameQuery (G := G)) qAdv) (st : σ.denote) (hst : Inv st) :
    PotOKInv P (fun x : α × σ.denote => Inv x.2) (fun _ : α × σ.denote => 0)
      ((simulateQ (handlerImpl (C := C) h) mx).run st) (qAdv + B st) := by
  simpa using potInv_simulateQ_handlerImpl_gen 1 Inv B hU h (fun m q s hs => by simpa using hStep m q s hs)
    (Or.inr hq) st hst

theorem potInv_simulateQ_handlerImpl_c0
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec S' G} {σ : Ty S'} {α : Type}
    (Inv : σ.denote → Prop) (B : σ.denote → ℕ)
    (hU : ∀ n, (I'.fwdU n).IsQueryBoundP P 0) (h : Comp O' I' [σ, C.Q] (.prod C.R σ))
    (hStep : ∀ q s, Inv s →
      PotOKInv P (fun x : C.R.denote × σ.denote => Inv x.2) (fun x => B x.2)
        (h.eval (.cons s (.cons q .nil))) (B s))
    (mx : OracleComp (unifSpec + G) α) {st : σ.denote} (hst : Inv st) :
    PotOKInv P (fun x : α × σ.denote => Inv x.2) (fun _ : α × σ.denote => 0)
      ((simulateQ (handlerImpl (C := C) h) mx).run st) (B st) := by
  simpa using potInv_simulateQ_handlerImpl_gen 0 Inv B hU h (fun _ q s hs => by simpa using hStep q s hs)
    (qAdv := 0) (Or.inl rfl) st hst

theorem costedReduction_potOKInv_isQueryBoundP
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec S' G}
    (hU : ∀ n, (I'.fwdU n).IsQueryBoundP P 0)
    (R : CostedReduction O' I' G C .unit .unit .bool .bool)
    (Inv : R.σ.denote → Prop) (pot : R.σ.denote → ℕ) (q cInit : ℕ)
    (A : OracleComp (unifSpec + G) Bool)
    (hA' : A.IsQueryBoundP (isGameQuery (G := G)) q)
    (hInit : PotOKInv P (fun as : (Ty.prod .unit R.σ : Ty S').denote => Inv as.2)
      (fun as : (Ty.prod .unit R.σ : Ty S').denote => q + pot as.2)
      (R.init.eval (Env.cons (t := .unit) () .nil)) (q + cInit))
    (hStep : ∀ (m : ℕ) qv sv, Inv sv →
      PotOKInv P (fun x => Inv x.2) (fun x => m + pot x.2)
        (R.handle.eval (.cons sv (.cons qv .nil))) (1 + m + pot sv))
    (hFin : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (R.eval (fun _ => A) ()).IsQueryBoundP P (q + cInit) := by
  unfold CostedReduction.eval CostedReduction.impl
  refine hInit.run _ fun ⟨_, s0⟩ hs0 =>
    (potInv_simulateQ_handlerImpl_step1 Inv pot hU R.handle hStep hA' s0 hs0).run _ fun ⟨bOut, sOut⟩ _ =>
      (Comp.queryBound_eval P (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hU
        R.finish (.cons sOut (.cons bOut .nil))).mono (by simp [hFin])

end PotOKInvOps

/-! ### 2. `SM.Engine` Expression State-Preservation Lemmas -/

section EngineExprState

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "S_cka" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E

theorem pGet_eval_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (st : Expr O' Γ' (.prod vpT vpT)) (p : Expr O' Γ' .bool) (ρ : Env Γ') :
    (pGet st p).eval ρ = if p.eval ρ then (st.eval ρ).2 else (st.eval ρ).1 := by
  cases hp : (p.eval ρ : Bool) <;> simp [pGet, Expr.eval, Expr.v0, hp]

theorem pSet_eval_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (st : Expr O' Γ' (.prod vpT vpT)) (p : Expr O' Γ' .bool) (v : Expr O' Γ' vpT) (ρ : Env Γ') :
    (pSet st p v).eval ρ =
      if p.eval ρ then ((st.eval ρ).1, v.eval ρ) else (v.eval ρ, (st.eval ρ).2) := by
  cases hp : (p.eval ρ : Bool) <;> simp [pSet, Expr.eval, Expr.v0, hp]

theorem cLeakE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (s : Expr O' Γ' (cGsTy vpT)) (l : Expr O' Γ' .nat) (ρ : Env Γ') :
    ((cLeakE s l).eval ρ).1 = (s.eval ρ).1 := by simp [cLeakE, cGsMk, cGsSt, Expr.eval, Expr.v0]

theorem cEpMgmtE_some_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (Δ qep : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (p bad : Expr O' Γ' .bool) (ρ : Env Γ')
    {s₁ : (cGsTy vpT).denote} (h : (cEpMgmtE Δ qep s p bad).eval ρ = some s₁) :
    s₁.1 = (s.eval ρ).1 := by
  simp only [cEpMgmtE, letE_eval, pair_eval, ite_eval] at h
  set v0 : (Ty.prod (cGsTy vpT) (.prod .bool .bool)).denote := (s.eval ρ, p.eval ρ, bad.eval ρ)
  change (if (sendsInE _ _).eval (Env.cons (t := .prod (cGsTy vpT) (.prod .bool .bool)) v0 ρ) then _ else _) = some s₁ at h
  split_ifs at h
  · cases h
  · simp only [some_eval, Option.some.injEq] at h; subst h
    simp only [cGsMk, cGsSt, Expr.eval, Expr.v0, Env.get_cons_zero]; exact cLeakE_st _ _ _
  · simp only [some_eval, Option.some.injEq] at h; subst h; rfl
  · cases h
  · simp only [some_eval, Option.some.injEq] at h; subst h; rfl

theorem cDeleteE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (L : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (pos : Expr O' Γ' posTy) (ρ : Env Γ') :
    ((cDeleteE L s pos).eval ρ).1 = (s.eval ρ).1 := by simp [cDeleteE, cGsMk, cGsSt, Expr.eval, Expr.v0]

theorem cAcceptE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (L : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool)
    (st' : Expr O' Γ' vpT) (pos : Expr O' Γ' posTy) (ρ : Env Γ') :
    ((cAcceptE L s p st' pos).eval ρ).1 =
      if p.eval ρ then ((s.eval ρ).1.1, st'.eval ρ) else (st'.eval ρ, (s.eval ρ).1.2) := by
  cases hp : (p.eval ρ : Bool) <;> simp [cAcceptE, cGsMk, cGsSt, pSet_eval_st, cDeleteE_st, Expr.eval, Expr.v0, hp]

theorem cGsSetStP_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) (st' : Expr O' Γ' vpT) (ρ : Env Γ') :
    ((cGsSetStP s p st').eval ρ).1 =
      if p.eval ρ then ((s.eval ρ).1.1, st'.eval ρ) else (st'.eval ρ, (s.eval ρ).1.2) := by
  cases hp : (p.eval ρ : Bool) <;> simp [cGsSetStP, cGsMk, cGsSt, pSet_eval_st, Expr.eval, Expr.v0, hp]

theorem cGsSetWin_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (s : Expr O' Γ' (cGsTy vpT)) (w : Expr O' Γ' .bool) (ρ : Env Γ') :
    ((cGsSetWin s w).eval ρ).1 = (s.eval ρ).1 := by simp [cGsSetWin, cGsMk, cGsSt, Expr.eval, Expr.v0]

theorem cRecordE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (L Δ : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool)
    (st' : Expr O' Γ' vpT) (r : Expr O' Γ' cRecTy) (isChall : Expr O' Γ' .bool) (ρ : Env Γ') :
    ((cRecordE L Δ s p st' r isChall).eval ρ).1 =
      if p.eval ρ then ((s.eval ρ).1.1, st'.eval ρ) else (st'.eval ρ, (s.eval ρ).1.2) := by
  cases hp : (p.eval ρ : Bool) <;> simp [cRecordE, cGsMk, cGsSt, pSet_eval_st, Expr.eval, Expr.v0, hp]

theorem cAfterCorrE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (L : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) (ρ : Env Γ') :
    ((cAfterCorrE L s p).eval ρ).1 = (s.eval ρ).1 := by
  simp [cAfterCorrE, cGsMk, cGsSt, cLeakE_st, Expr.eval, Expr.v0]

end EngineExprState

/-! ### 3. Unified Hook + VP Potential `SM.Engine` Definitions -/

section EngineComb

variable
  {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → M → SS × E}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}

local notation "S_cka" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "vpTbl" => @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT

@[expose] def esHPot {vpT hsT : Ty S_cka} (hPot : hsT.denote → ℕ)
    (es : (esTy vpT hsT).denote) : ℕ := hPot es.2.1

@[expose] def esPairInv {vpT hsT : Ty S_cka} (vpInv : vpT.denote → Prop)
    (es : (esTy vpT hsT).denote) : Prop := vpInv es.1.1.1 ∧ vpInv es.1.1.2

@[expose] def esVpPot {vpT hsT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    (es : (esTy vpT hsT).denote) : ℕ :=
  if es.2.2 then 0 else vpPot es.1.1.1 + vpPot es.1.1.2

@[expose] def otherVpPot {vpT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    (stAB : vpT.denote × vpT.denote) (p : Bool) : ℕ :=
  if p then vpPot stAB.1 else vpPot stAB.2

@[expose] def combPot {vpT hsT : Ty S_cka} (hPot : hsT.denote → ℕ) (vpPot : vpT.denote → ℕ)
    (es : (esTy vpT hsT).denote) : ℕ :=
  hPot es.2.1 + if es.2.2 then 0 else vpPot es.1.1.1 + vpPot es.1.1.2

theorem vpInv_pGet {vpT : Ty S_cka} {vpInv : vpT.denote → Prop}
    (stAB : vpT.denote × vpT.denote) (p : Bool) (hAB : vpInv stAB.1 ∧ vpInv stAB.2) :
    vpInv (if p then stAB.2 else stAB.1) := by cases p <;> simp [hAB.1, hAB.2]

theorem vpInv_pSet {vpT : Ty S_cka} {vpInv : vpT.denote → Prop}
    (stAB : vpT.denote × vpT.denote) (p : Bool) (vp' : vpT.denote)
    (hAB : vpInv stAB.1 ∧ vpInv stAB.2) (hvp' : vpInv vp') :
    let st' := if p then (stAB.1, vp') else (vp', stAB.2)
    vpInv st'.1 ∧ vpInv st'.2 := by cases p <;> simp [hAB.1, hAB.2, hvp']

theorem esPairInv_ite_win {vpT hsT : Ty S_cka} {vpInv : vpT.denote → Prop}
    {c : Prop} [Decidable c] {g1 g2 : (cGsTy vpT).denote} {h : hsT.denote} {ab : Bool}
    {x : vpT.denote × vpT.denote} (h1 : g1.1 = x) (h2 : g2.1 = x) (hx : vpInv x.1 ∧ vpInv x.2) :
    esPairInv vpInv ((if c then g1 else g2), h, ab) := by
  unfold esPairInv; dsimp only; rw [ite_fst_eq h1 h2]; exact hx

theorem otherVpPot_add_pGet {vpT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    (stAB : vpT.denote × vpT.denote) (p : Bool) :
    otherVpPot vpPot stAB p + vpPot (if p then stAB.2 else stAB.1) =
      vpPot stAB.1 + vpPot stAB.2 := by cases p <;> simp [otherVpPot, Nat.add_comm]

theorem esVpPot_pSet_eq {vpT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    (stAB : vpT.denote × vpT.denote) (p : Bool) (vp' : vpT.denote) :
    (let st' := if p then (stAB.1, vp') else (vp', stAB.2)
     vpPot st'.1 + vpPot st'.2) = otherVpPot vpPot stAB p + vpPot vp' := by
  cases p <;> simp [otherVpPot, Nat.add_comm]

theorem esVpPot_mk_eq {vpT hsT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    {g1 g2 : (cGsTy vpT).denote} {h1 h2 : hsT.denote} {ab : Bool} (hst : g1.1 = g2.1) :
    esVpPot vpPot (g1, h1, ab) = esVpPot vpPot (g2, h2, ab) := by simp only [esVpPot, hst]

theorem combPot_mk_eq {vpT hsT : Ty S_cka} (hPot : hsT.denote → ℕ) (vpPot : vpT.denote → ℕ)
    {g1 g2 : (cGsTy vpT).denote} {h : hsT.denote} {ab : Bool} (hst : g1.1 = g2.1) :
    combPot hPot vpPot (g1, h, ab) = combPot hPot vpPot (g2, h, ab) := by simp only [combPot, hst]

theorem esPairInv_mk_eq {vpT hsT : Ty S_cka} {vpInv : vpT.denote → Prop}
    {g1 g2 : (cGsTy vpT).denote} {h : hsT.denote} {ab : Bool}
    (hst : g1.1 = g2.1) (h2 : vpInv g2.1.1 ∧ vpInv g2.1.2) :
    esPairInv vpInv (g1, h, ab) := by unfold esPairInv; dsimp only; rw [hst]; exact h2

@[expose] def combVSendPost {vpT hsT : Ty S_cka} (hPot : hsT.denote → ℕ) (vpPot : vpT.denote → ℕ)
    (m m_other : ℕ) (res : (Ty.prod (.opt (.prod vpT hdrCtTy)) hsT : Ty S_cka).denote) : ℕ :=
  match res.1 with
  | none => m + hPot res.2
  | some (vp', _) => m + hPot res.2 + m_other + vpPot vp'

@[expose] def combVRecvPost {vpT hsT : Ty S_cka} (hPot : hsT.denote → ℕ) (vpPot : vpT.denote → ℕ)
    (commitNeed : vpT.denote → vpT.denote → ℕ) (m m_other : ℕ) (s0 : vpT.denote)
    (res : (Ty.prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg))))))
      hsT : Ty S_cka).denote) : ℕ :=
  match res.1 with
  | none => m + hPot res.2
  | some none => m + hPot res.2 + m_other + vpPot s0
  | some (some (st', _, _, _)) => m + hPot res.2 + m_other + max (vpPot s0) (commitNeed s0 st')

@[expose] def combCommitPost {vpT hsT : Ty S_cka} (hPot : hsT.denote → ℕ) (vpPot : vpT.denote → ℕ)
    (m : ℕ) (res : (Ty.prod (.opt (cGsTy vpT)) (esTy vpT hsT) : Ty S_cka).denote) : ℕ :=
  match res.1 with
  | none => m + combPot hPot vpPot res.2
  | some s_acc => m + combPot hPot vpPot (s_acc, res.2.2.1, res.2.2.2)

theorem hPot_of_comb {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {P : ι' → Prop} [DecidablePred P]
    {α : Type} {vpT hsT : Ty S_cka} {vpInv : vpT.denote → Prop} {hPot : hsT.denote → ℕ}
    {oa : OracleComp T' (α × (esTy vpT hsT).denote)} {m : ℕ} {es0 : (esTy vpT hsT).denote}
    (h : PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot (fun _ => 0) x.2)
      oa (1 + m + combPot hPot (fun _ => 0) es0)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + esHPot hPot x.2)
      oa (1 + m + esHPot hPot es0) :=
  (h.imp (fun _ hx => hx) (fun _ _ => by simp [combPot, esHPot])).mono (by simp [combPot, esHPot])

theorem vpPot_of_comb {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {P : ι' → Prop} [DecidablePred P]
    {α : Type} {vpT hsT : Ty S_cka} {vpPot : vpT.denote → ℕ}
    {oa : OracleComp T' (α × (esTy vpT hsT).denote)} {m : ℕ} {es0 : (esTy vpT hsT).denote}
    (h : PotOKInv P (fun x => esPairInv (fun _ => True) x.2) (fun x => m + combPot (fun _ => 0) vpPot x.2)
      oa (1 + m + combPot (fun _ => 0) vpPot es0)) :
    PotOKInv P (fun _ => True) (fun x => m + esVpPot vpPot x.2)
      oa (1 + m + esVpPot vpPot es0) :=
  (h.imp (fun _ _ => trivial) (fun _ _ => by simp [combPot, esVpPot])).mono (by simp [combPot, esVpPot])

/-- Combined hook + VP potential interface for `SM.Engine`. -/
structure EngineCombSpec (P : (unifSpec + TSpec).Domain → Prop) [DecidablePred P]
    (H : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (vpInv : (vpTbl).denote → Prop)
    (hPot : hsT.denote → ℕ) (vpPot : (vpTbl).denote → ℕ)
    (commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ) : Prop where
  vSendC_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' vpTbl) (mE : Expr OO_cka Γ' (.base .msg))
    (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m m_other : ℕ),
    vpInv (sE.eval ρ) →
    PotOKInv P (fun res => ∀ stCt, res.1 = some stCt → vpInv stCt.1)
      (combVSendPost hPot vpPot m m_other)
      ((vSendC H hE ctxE pE sE mE pairE rE).eval ρ)
      (1 + m + hPot (hE.eval ρ) + m_other + vpPot (sE.eval ρ))
  vRecvC_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' vpTbl) (cE : Expr OO_cka Γ' hdrCtTy)
    (recE : Expr OO_cka Γ' (.opt cRecTy)) (ρ : Env Γ') (m m_other : ℕ),
    vpInv (sE.eval ρ) →
    PotOKInv P (fun res => ∀ tup, res.1 = some (some tup) → vpInv tup.1)
      (combVRecvPost hPot vpPot commitNeed m m_other (sE.eval ρ))
      ((vRecvC H hE ctxE pE sE cE recE).eval ρ)
      (1 + m + hPot (hE.eval ρ) + m_other + vpPot (sE.eval ρ))
  commitEC_pot : ∀ (L : ℕ) {Γ' : List (Ty S_cka)} (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (sE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool)
    (oldE newE : Expr OO_cka Γ' vpTbl) (posE : Expr OO_cka Γ' posTy) (ρ : Env Γ') (m : ℕ),
    (esE.eval ρ).2.2 = false → oldE.eval ρ = (pGet (cGsSt sE) pE).eval ρ →
    esPairInv vpInv (esE.eval ρ) →
    (vpInv (sE.eval ρ).1.1 ∧ vpInv (sE.eval ρ).1.2) → vpInv (newE.eval ρ) →
    PotOKInv P
      (fun res => esPairInv vpInv res.2 ∧
        ∀ s_acc, res.1 = some s_acc → vpInv s_acc.1.1 ∧ vpInv s_acc.1.2)
      (combCommitPost hPot vpPot m)
      ((commitEC H L esE sE pE oldE newE posE).eval ρ)
      (m + hPot (esE.eval ρ).2.1 + otherVpPot vpPot (sE.eval ρ).1 (pE.eval ρ) +
        commitNeed (oldE.eval ρ) (newE.eval ρ))
  reveal_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool)
    (vpE : Expr OO_cka Γ' vpTbl) (ρ : Env Γ') (r : ℕ), vpInv (vpE.eval ρ) →
    PotOKInv P (fun _ => True) (fun res => r + hPot res.2)
      ((H.reveal hE ctxE pE vpE).eval ρ) (1 + r + hPot (hE.eval ρ))

/-- Invariant-free 6-hook potential specification (multi-session FS-AEAD reductions). -/
structure HooksTrivHPotSpec (P : (unifSpec + TSpec).Domain → Prop) [DecidablePred P]
    (H : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (hPot : hsT.denote → ℕ) : Prop where
  startSend : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' γvT) (σE : Expr OO_cka Γ' svT)
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.startSend hE ctxE pE tE γE σE rE).eval ρ) (m + hPot (hE.eval ρ))
  startRecv : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' γvT) (σE : Expr OO_cka Γ' svT)
    (tnE : Expr OO_cka Γ' (.base .t)) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.startRecv hE ctxE pE tE γE σE tnE).eval ρ) (m + hPot (hE.eval ρ))
  fsSend : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (ssvE : Expr OO_cka Γ' ssvT) (hdrE : Expr OO_cka Γ' hdrTy) (mE : Expr OO_cka Γ' (.base .msg))
    (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.fsSend hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) (1 + m + hPot (hE.eval ρ))
  fsRecv : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsvE : Expr OO_cka Γ' rsvT) (hdrE : Expr OO_cka Γ' hdrTy) (eE : Expr OO_cka Γ' (.base .ct))
    (recE : Expr OO_cka Γ' (.opt cRecTy)) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.fsRecv hE ctxE pE tE rsvE hdrE eE recE).eval ρ) (1 + m + hPot (hE.eval ρ))
  commit : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool)
    (oldE newE : Expr OO_cka Γ' vpTbl) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.commit hE ctxE pE oldE newE).eval ρ) (m + hPot (hE.eval ρ))
  reveal : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool)
    (vpE : Expr OO_cka Γ' vpTbl) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.reveal hE ctxE pE vpE).eval ρ) (1 + m + hPot (hE.eval ρ))

/-! ### 4. Unified `SM.Engine` Step-Lifting Theorems -/

variable {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
  {H : HooksC (CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT}

local macro "ret_vac" v:term : tactic =>
  `(tactic| exact potInv_ret (fun _ h => by simp [Expr.eval] at h)
    (by simp only [Expr.eval, $v:term, Env.get_cons_zero, Env.get_cons_succ]; omega))

local macro "ret_keep" hInv:ident "," v:term : tactic =>
  `(tactic| exact potInv_ret (by simpa [Expr.eval, $v:term] using $hInv)
    (by simp only [Expr.eval, $v:term, Env.get_cons_zero, Env.get_cons_succ]; omega))

theorem vSendC_hPot_of_hooks {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    (hStartSend : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
      (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
      (γE : Expr OO_cka Γ' γvT) (σE : Expr OO_cka Γ' svT)
      (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ) (s0 : (vpTbl).denote),
      vpInv s0 → (partyDec s0.1).sendsIn (s0.2.2.2.2.2.2 + 1) = true →
      tE.eval ρ = s0.2.2.2.2.2.2 + 1 →
      PotOKInv P
        (fun res => ∀ tup, res.1 = some tup →
          vpInv (s0.1, tup.2.2.1, some tup.2.2.2, s0.2.2.2.1, tup.1, some tup.2.1, s0.2.2.2.2.2.2 + 1))
        (fun res => m + hPot res.2)
        ((H.startSend hE ctxE pE tE γE σE rE).eval ρ) (m + hPot (hE.eval ρ)))
    (hFsSend : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
      (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
      (ssvE : Expr OO_cka Γ' ssvT) (hdrE : Expr OO_cka Γ' hdrTy) (mE : Expr OO_cka Γ' (.base .msg))
      (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ') (m : ℕ)
      (s1 : (vpTbl).denote), vpInv s1 → s1.2.2.1 = some (ssvE.eval ρ) →
      PotOKInv P
        (fun res => ∀ vc, res.1 = some vc →
          vpInv (s1.1, s1.2.1, some vc.1, s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2))
        (fun res => m + hPot res.2)
        ((H.fsSend hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) (1 + m + hPot (hE.eval ρ)))
    {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT) (ctxE : Expr OO_cka Γ' (cGsTy vpTbl))
    (pE : Expr OO_cka Γ' .bool) (sE : Expr OO_cka Γ' vpTbl) (mE : Expr OO_cka Γ' (.base .msg))
    (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ) (hs0 : vpInv (sE.eval ρ)) :
    PotOKInv P (fun res => ∀ stCt, res.1 = some stCt → vpInv stCt.1) (fun res => m + hPot res.2)
      ((vSendC H hE ctxE pE sE mE pairE rE).eval ρ) (1 + m + hPot (hE.eval ρ)) := by
  unfold vSendC vSendStep1C; rw [eval_bind_ret, eval_bind]
  refine PotOKInv.bindPot (P := P)
    (Inv₁ := fun res : (Ty.prod (.opt vpTbl) hsT : Ty S_cka).denote => ∀ s1, res.1 = some s1 → vpInv s1)
    (B₁ := fun res => (1 + m) + hPot res.2) ?_ fun _ hStep1Inv => ?_
  · rw [eval_bind_ret]
    refine potInv_ite (P := P) (fun hs => ?_) (fun _ => potInv_ret
      (fun s1 hs1 => by simp only [Option.some.injEq, Expr.eval, Expr.v0, Env.get_cons_zero] at hs1; subst hs1; exact hs0)
      (by simp [Expr.eval, Expr.v0]))
    rw [sendsInE_eval _ _ _ (partyDec (sE.eval ρ).1) (by simp [vpId, Expr.eval, Expr.v0])] at hs
    simp only [vpTcurNat, Expr.eval, Expr.v0, Env.get_cons_zero] at hs; rw [eval_bind]
    exact PotOKInv.bindPot (P := P)
      (hStartSend _ _ _ _ _ _ _ _ (1 + m) (sE.eval ρ) hs0 hs (by simp [vpTcurNat, Expr.eval, Expr.v0]))
      fun _ hSSInv => potInv_caseOpt (fun _ => by ret_vac Expr.v0) fun tup htup => potInv_ret (fun s1 hs1 => by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at htup
        simp only [Option.some.injEq, vpMk, vpId, vpVR, vpTcurNat, Expr.eval, Expr.v0, Expr.v2,
          Env.get_cons_zero, Env.get_cons_succ] at hs1; subst hs1; exact hSSInv tup htup) (by simp [Expr.eval, Expr.v1])
  · refine potInv_caseOpt (fun _ => by ret_vac Expr.v0) fun s1 hs1 => by
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hs1; have hs1Inv := hStep1Inv s1 hs1
      refine potInv_caseOpt
        (fun _ => potInv_ret (fun stCt h => by simp only [Option.some.injEq, Expr.eval, Expr.v0, Env.get_cons_zero] at h; subst h; exact hs1Inv)
          (by simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega)) fun v hv => ?_
      simp only [vpVS, Expr.eval, Expr.v0, Env.get_cons_zero] at hv; rw [eval_bind]
      exact PotOKInv.bindPot
        (hFsSend _ _ _ _ _ _ _ _ _ m s1 hs1Inv (by simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hv))
        fun _ hFSInv => potInv_caseOpt (fun _ => by ret_vac Expr.v0) fun vc hvc => potInv_ret (fun stCt hstCt => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hvc
          simp only [Option.some.injEq, vpSetVS, letE_eval, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur,
            vpTcurNat, Expr.eval, Expr.v0, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] at hstCt
          subst hstCt; exact hFSInv vc hvc) (by simp [Expr.eval, Expr.v1])

theorem vRecvC_hPot_of_hooks {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    (hStartRecv : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
      (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
      (γE : Expr OO_cka Γ' γvT) (σE : Expr OO_cka Γ' svT) (tnE : Expr OO_cka Γ' (.base .t))
      (ρ : Env Γ') (m : ℕ) (s0 : (vpTbl).denote),
      vpInv s0 → (partyDec s0.1).sendsIn (tE.eval ρ) = false →
      PotOKInv P
        (fun res => ∀ tup, res.1 = some (some tup) →
          vpInv (s0.1, tup.2.1, s0.2.2.1,
            (fun j => if j = tE.eval ρ then some tup.2.2 else s0.2.2.2.1 j),
            tup.1, s0.2.2.2.2.2.1, tE.eval ρ))
        (fun res => m + hPot res.2)
        ((H.startRecv hE ctxE pE tE γE σE tnE).eval ρ) (m + hPot (hE.eval ρ)))
    (hFsRecv : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
      (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
      (rsvE : Expr OO_cka Γ' rsvT) (hdrE : Expr OO_cka Γ' hdrTy) (eE : Expr OO_cka Γ' (.base .ct))
      (recE : Expr OO_cka Γ' (.opt cRecTy)) (ρ : Env Γ') (m : ℕ) (s1 : (vpTbl).denote),
      vpInv s1 → (partyDec s1.1).sendsIn (tE.eval ρ) = false →
      PotOKInv P
        (fun res => ∀ r, res.1 = some (some r) →
          vpInv (s1.1, s1.2.1, s1.2.2.1,
            (fun j => if j = tE.eval ρ then some r.1 else s1.2.2.2.1 j),
            s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2))
        (fun res => m + hPot res.2)
        ((H.fsRecv hE ctxE pE tE rsvE hdrE eE recE).eval ρ) (1 + m + hPot (hE.eval ρ)))
    {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT) (ctxE : Expr OO_cka Γ' (cGsTy vpTbl))
    (pE : Expr OO_cka Γ' .bool) (sE : Expr OO_cka Γ' vpTbl) (cE : Expr OO_cka Γ' hdrCtTy)
    (recE : Expr OO_cka Γ' (.opt cRecTy)) (ρ : Env Γ') (m : ℕ) (hs0 : vpInv (sE.eval ρ)) :
    PotOKInv P (fun res => ∀ tup, res.1 = some (some tup) → vpInv tup.1) (fun res => m + hPot res.2)
      ((vRecvC H hE ctxE pE sE cE recE).eval ρ) (1 + m + hPot (hE.eval ρ)) := by
  unfold vRecvC vRecvStep1C; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_vac Expr.v0) fun hGuard => ?_
  have hNotSends : (partyDec (sE.eval ρ).1).sendsIn (cE.eval ρ).1.1 = false := by
    simp only [orE_eval, Bool.or_eq_false_iff] at hGuard
    have h1 := hGuard.1
    rw [sendsInE_eval _ _ _ (partyDec (sE.eval ρ).1) (by simp [vpId, Expr.eval, Expr.v0])] at h1
    simpa [Expr.eval, Expr.v0] using h1
  rw [eval_bind]
  refine PotOKInv.bindPot (P := P)
    (Inv₁ := fun res : (Ty.prod (.opt (.opt vpTbl)) hsT : Ty S_cka).denote =>
      ∀ s1, res.1 = some (some s1) → s1.1 = (sE.eval ρ).1 ∧ vpInv s1)
    (B₁ := fun res => (1 + m) + hPot res.2) ?_ fun _ hStep1Inv => ?_
  · rw [eval_bind_ret]
    refine potInv_ite (P := P) (fun _ => potInv_caseOpt (fun _ => by ret_vac Expr.v0) fun _ _ => ?_)
      (fun _ => potInv_ret
        (fun s1 hs1 => by simp only [Option.some.injEq, Expr.eval, Expr.v0, Env.get_cons_zero] at hs1; subst hs1; exact ⟨rfl, hs0⟩)
        (by simp [Expr.eval, Expr.v0]))
    rw [eval_bind]
    exact PotOKInv.bindPot (P := P)
      (hStartRecv _ _ _ _ _ _ _ _ (1 + m) (sE.eval ρ) hs0
        (by simpa [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] using hNotSends))
      fun _ hSRInv => potInv_caseOpt (fun _ => by ret_vac Expr.v0) fun _ hS =>
        potInv_caseOpt (fun _ => by ret_vac Expr.v1) fun tup hT => potInv_ret (fun s1 hs1 => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS hT
          simp only [Option.some.injEq, vpMk, vpId, vpVS, vpVR, vpTcur, Expr.eval, Expr.v0,
            Expr.v4, Env.get_cons_zero, Env.get_cons_succ] at hs1
          subst hs1; exact ⟨rfl, hSRInv tup (by rw [hS, hT])⟩) (by simp [Expr.eval, Expr.v2])
  · exact potInv_caseOpt (fun _ => by ret_vac Expr.v0) fun _ hS1 =>
      potInv_caseOpt (fun _ => by ret_vac Expr.v1) fun s1 hs1 =>
        potInv_caseOpt (fun _ => by ret_vac Expr.v2) fun _ _ => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS1 hs1
          obtain ⟨hs1Id, hs1Inv⟩ := hStep1Inv s1 (by rw [hS1, hs1]); rw [eval_bind]
          exact PotOKInv.bindPot
            (hFsRecv _ _ _ _ _ _ _ _ _ m s1 hs1Inv
              (by simpa [hs1Id, Expr.eval, Expr.v4, Env.get_cons_zero, Env.get_cons_succ] using hNotSends))
            fun _ hFRInv => potInv_caseOpt (fun _ => by ret_vac Expr.v0) fun _ hS =>
              potInv_caseOpt (fun _ => by ret_vac Expr.v1) fun r hR => potInv_ret (fun tup htup => by
                simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS hR
                simp only [Option.some.injEq, vpSetVR, letE_eval, vpMk, vpId, vpRoot, vpVS, vpVR,
                  vpΓ, vpTcur, vpTcurNat, Expr.eval, Expr.v0, Expr.v4, Expr.v7, Env.get_cons_zero,
                  Env.get_cons_succ] at htup; subst htup; exact hFRInv r (by rw [hS, hR]))
                (by simp [Expr.eval, Expr.v2])

theorem commitEC_hPot_of_hook {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    (hCommit : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
      (ctxE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool)
      (oldE newE : Expr OO_cka Γ' vpTbl) (ρ : Env Γ') (m : ℕ), vpInv (newE.eval ρ) →
      PotOKInv P (fun res => ∀ new', res.1 = some new' → vpInv new') (fun res => m + hPot res.2)
        ((H.commit hE ctxE pE oldE newE).eval ρ) (m + hPot (hE.eval ρ)))
    (L : ℕ) {Γ' : List (Ty S_cka)} (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (sE : Expr OO_cka Γ' (cGsTy vpTbl)) (pE : Expr OO_cka Γ' .bool)
    (oldE newE : Expr OO_cka Γ' vpTbl) (posE : Expr OO_cka Γ' posTy) (ρ : Env Γ') (m : ℕ)
    (hEs : esPairInv vpInv (esE.eval ρ))
    (hS : vpInv (sE.eval ρ).1.1 ∧ vpInv (sE.eval ρ).1.2) (hNew : vpInv (newE.eval ρ)) :
    PotOKInv P
      (fun res => esPairInv vpInv res.2 ∧
        ∀ s_acc, res.1 = some s_acc → vpInv s_acc.1.1 ∧ vpInv s_acc.1.2)
      (fun res => m + esHPot hPot res.2)
      ((commitEC H L esE sE pE oldE newE posE).eval ρ) (m + esHPot hPot (esE.eval ρ)) := by
  unfold commitEC; rw [eval_bind_ret, eval_bind]
  have hFC := hCommit (esH (.fst (Expr.v0 (O := OO_cka)))) (.fst (.snd .v0))
    (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
    (.cons ((esE.pair ((cAcceptE L sE pE newE posE).pair (pE.pair (oldE.pair newE)))).eval ρ) ρ) m
    (by simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hNew)
  change PotOKInv P _ _ _ (m + esHPot hPot (esE.eval ρ)) at hFC
  refine PotOKInv.bindPot hFC fun _ hcInv => potInv_caseOpt
    (fun _ => potInv_ret ⟨by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v1] using hEs,
        fun _ h => by simp [Expr.eval] at h⟩ (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
    fun new' hSome => potInv_ret ?_ (by simp [esHPot, esMk, Expr.eval, Expr.v1])
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
  refine ⟨by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v2] using hEs, fun s_acc hs => ?_⟩
  injection hs with hs; subst hs
  simp only [cGsSetStP_st, cAcceptE_st, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
  cases (pE.eval ρ : Bool) <;> simp [hS.1, hS.2, hcInv new' hSome]

theorem EngineCombSpec.ofHPot {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    (hSend : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT) (ctxE : Expr OO_cka Γ' (cGsTy vpTbl))
      (pE : Expr OO_cka Γ' .bool) (sE : Expr OO_cka Γ' vpTbl) (mE : Expr OO_cka Γ' (.base .msg))
      (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
      (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ), vpInv (sE.eval ρ) →
      PotOKInv P (fun res => ∀ stCt, res.1 = some stCt → vpInv stCt.1) (fun res => m + hPot res.2)
        ((vSendC H hE ctxE pE sE mE pairE rE).eval ρ) (1 + m + hPot (hE.eval ρ)))
    (hRecv : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT) (ctxE : Expr OO_cka Γ' (cGsTy vpTbl))
      (pE : Expr OO_cka Γ' .bool) (sE : Expr OO_cka Γ' vpTbl) (cE : Expr OO_cka Γ' hdrCtTy)
      (recE : Expr OO_cka Γ' (.opt cRecTy)) (ρ : Env Γ') (m : ℕ), vpInv (sE.eval ρ) →
      PotOKInv P (fun res => ∀ tup, res.1 = some (some tup) → vpInv tup.1) (fun res => m + hPot res.2)
        ((vRecvC H hE ctxE pE sE cE recE).eval ρ) (1 + m + hPot (hE.eval ρ)))
    (hCommit : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT) (ctxE : Expr OO_cka Γ' (cGsTy vpTbl))
      (pE : Expr OO_cka Γ' .bool) (oldE newE : Expr OO_cka Γ' vpTbl) (ρ : Env Γ') (m : ℕ),
      vpInv (newE.eval ρ) →
      PotOKInv P (fun res => ∀ new', res.1 = some new' → vpInv new') (fun res => m + hPot res.2)
        ((H.commit hE ctxE pE oldE newE).eval ρ) (m + hPot (hE.eval ρ)))
    (hReveal : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT) (ctxE : Expr OO_cka Γ' (cGsTy vpTbl))
      (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' vpTbl) (ρ : Env Γ') (m : ℕ),
      vpInv (vpE.eval ρ) →
      PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
        ((H.reveal hE ctxE pE vpE).eval ρ) (1 + m + hPot (hE.eval ρ))) :
    EngineCombSpec P H vpInv hPot (fun _ => 0) (fun _ _ => 0) where
  vSendC_pot hE ctxE pE sE mE pairE rE ρ m m_other hs :=
    ((hSend hE ctxE pE sE mE pairE rE ρ (m + m_other) hs).imp (fun _ h => h)
      (fun a _ => by rcases a with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [combVSendPost]; omega)).mono (by omega)
  vRecvC_pot hE ctxE pE sE cE recE ρ m m_other hs :=
    ((hRecv hE ctxE pE sE cE recE ρ (m + m_other) hs).imp (fun _ h => h)
      (fun a _ => by rcases a with ⟨_ | (_ | ⟨_, _, _, _⟩), _⟩ <;> simp [combVRecvPost] <;> omega)).mono (by omega)
  commitEC_pot L _ esE sE pE oldE newE posE ρ m _ _ hEs hS hNew :=
    ((commitEC_hPot_of_hook hCommit L esE sE pE oldE newE posE ρ m hEs hS hNew).imp (fun _ h => h)
      (fun a _ => by rcases a with ⟨_ | _, _⟩ <;> simp [combCommitPost, combPot, esHPot])).mono
      (by simp [otherVpPot, esHPot])
  reveal_pot := hReveal

local macro "solve_send_record_comb" hH:ident "," vpInv:ident "," hPot:ident "," vpPot:ident ","
    s1:ident "," hs1:ident "," esE:ident "," argE:ident "," ρ:ident "," m:ident "," hInv:ident ","
    hab:ident "," badE:term : tactic =>
  `(tactic| (
    have hs1_st : ($s1).1 = (($esE).eval $ρ).1.1 := by
      simpa [esG, Expr.eval, Expr.v0, Env.get_cons_zero] using
        cEpMgmtE_some_st _ _ (esG (.fst .v0)) (.fst (.snd .v0)) $badE (.cons (($esE).eval $ρ, ($argE).eval $ρ) $ρ) $hs1
    have hs1AB : $vpInv ($s1).1.1 ∧ $vpInv ($s1).1.2 := by rwa [hs1_st]
    rw [eval_bind]; set p0 := (($argE).eval $ρ).1; set m_other := otherVpPot $vpPot ($s1).1 p0
    refine (PotOKInv.bindPot (($hH).vSendC_pot (esH (.fst (Expr.v1 (O := _)))) .v0 (.fst (.snd .v1))
      (pGet (cGsSt .v0) (.fst (.snd .v1))) _ _ _ (.cons $s1 (.cons (($esE).eval $ρ, ($argE).eval $ρ) $ρ)) $m m_other
      (by simp only [pGet_eval_st, cGsSt, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; exact vpInv_pGet ($s1).1 p0 hs1AB))
      fun _ hSendInv => potInv_caseOpt
        (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                      exact potInv_ret (by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v2] using $hInv)
                        (by simp [combVSendPost, hN, combPot, esMk, Expr.eval, Expr.v0]))
        fun stCt hS => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
          refine potInv_ret
            (by simp only [esPairInv, esMk, cRecordE_st, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
                exact vpInv_pSet ($s1).1 p0 stCt.1 hs1AB (hSendInv stCt hS)) ?_
          simp only [combVSendPost, hS, combPot, esMk, esAbort, cRecordE_st, Expr.eval, Expr.v0, Expr.v1,
            Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, $hab:term, Bool.false_eq_true, ↓reduceIte]
          have hEq := esVpPot_pSet_eq $vpPot ($s1).1 p0 stCt.1; dsimp only at hEq
          change $m + ($hPot _ + (let st' := if p0 then (($s1).1.1, stCt.1) else (stCt.1, ($s1).1.2); $vpPot st'.1 + $vpPot st'.2)) ≤
            $m + $hPot _ + m_other + $vpPot stCt.1
          rw [hEq]; omega).mono ?_
    simp only [pGet_eval_st, cGsSt, esH, combPot, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, $hab:term,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [m_other, p0]; rw [hs1_st]
    rcases Bool.eq_false_or_eq_true (($argE).eval $ρ).1 with hb | hb <;>
      simp only [hb, otherVpPot, Bool.false_eq_true, ↓reduceIte] <;> omega))

local macro "solve_commit_opt_comb" hH:ident "," L:ident "," m:ident "," hgAcc:tactic : tactic =>
  `(tactic| (
    rw [eval_bind]
    refine (PotOKInv.bindPot (($hH).commitEC_pot $L _ _ _ _ _ _ _ $m ?_ rfl ?_ ?_ ?_)
      fun comOut hComInv => potInv_caseOpt
        (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                      exact potInv_ret (by simpa [Expr.eval, Expr.v0] using hComInv.1)
                        (by simp [combCommitPost, hN, Expr.eval, Expr.v0]))
        (fun s_acc hS => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
          exact potInv_ret
            (by simp only [esSetG, letE_eval, esMk, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
                exact esPairInv_mk_eq (g2 := s_acc) (by skip; $hgAcc) (hComInv.2 s_acc hS))
            (by simp only [combCommitPost, hS, esSetG, letE_eval, esMk, esH, esAbort, Expr.eval, Expr.v0, Expr.v1,
                  Env.get_cons_zero, Env.get_cons_succ]
                exact Nat.add_le_add_left (Nat.le_of_eq (combPot_mk_eq _ _ (g2 := s_acc) (by skip; $hgAcc))) $m))).mono ?_))

theorem transmitEC_comb_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    {vpPot : (vpTbl).denote → ℕ} {commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot vpPot commitNeed) (L Δ qep : ℕ) (π : Policy)
    {Γ' : List (Ty S_cka)} (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (argE : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
      ((transmitEC H L Δ qep π esE argE).eval ρ) (1 + m + combPot hPot vpPot (esE.eval ρ)) := by
  unfold transmitEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  exact potInv_caseOpt (fun _ => by ret_keep hInv, Expr.v0) fun s1 hs1 => potInv_ite
    (fun _ => potInv_ret (by simpa [esPairInv, esSetAbort, esMk, esG, Expr.eval, Expr.v0, Expr.v1] using hInv)
      (by simp only [combPot, esSetAbort, letE_eval, esMk, esH, Expr.eval, Expr.v0, Expr.v1,
            Env.get_cons_zero, Env.get_cons_succ, ↓reduceIte]; omega))
    fun _ => by solve_send_record_comb hH, vpInv, hPot, vpPot, s1, hs1, esE, argE, ρ, m, hInv, hab, (isSomeE (.snd (.snd (.snd .v0))))

theorem challEC_comb_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    {vpPot : (vpTbl).denote → ℕ} {commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot vpPot commitNeed) (L Δ qep : ℕ)
    (cfg : ConfigEC OO_cka) (π : Policy) {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (argE : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
      ((challEC H L Δ qep cfg π esE argE).eval ρ) (1 + m + combPot hPot vpPot (esE.eval ρ)) := by
  unfold challEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  exact potInv_caseOpt (fun _ => by ret_keep hInv, Expr.v0) fun s1 hs1 => potInv_ite
    (fun _ => by ret_keep hInv, Expr.v1) fun _ => potInv_ite
      (fun _ => potInv_ret (by simpa [esPairInv, esSetAbort, esMk, esG, Expr.eval, Expr.v0, Expr.v1] using hInv)
        (by simp only [combPot, esSetAbort, letE_eval, esMk, esH, Expr.eval, Expr.v0, Expr.v1,
              Env.get_cons_zero, Env.get_cons_succ, ↓reduceIte]; omega))
      fun _ => by solve_send_record_comb hH, vpInv, hPot, vpPot, s1, hs1, esE, argE, ρ, m, hInv, hab, (isSomeE (.snd (.snd (.snd (.snd .v0)))))

theorem deliverEC_comb_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    {vpPot : (vpTbl).denote → ℕ} {commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot vpPot commitNeed) (L maxSkip : ℕ) (cfg : ConfigEC OO_cka)
    {Γ' : List (Ty S_cka)} (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (argE : Expr OO_cka Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (m : ℕ)
    (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
      ((deliverEC H L maxSkip cfg esE argE).eval ρ) (1 + m + combPot hPot vpPot (esE.eval ρ)) := by
  unfold deliverEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  refine potInv_caseOpt (fun _ => by ret_keep hInv, Expr.v0) fun r1 _ => ?_
  rw [eval_bind]; set m_other := otherVpPot vpPot (esE.eval ρ).1.1 (argE.eval ρ).1
  have hRecv := hH.vRecvC_pot (esH (.fst (Expr.v1 (O := OO_cka)))) (esG (.fst .v1)) (.fst (.snd .v1))
    (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd .v1)) (.some .v0)
    (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m m_other
    (by simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; exact vpInv_pGet _ _ hInv)
  simp only [pGet_eval_st, cGsSt, esG, esH, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hRecv
  have hSum := otherVpPot_add_pGet vpPot (esE.eval ρ).1.1 (argE.eval ρ).1
  rw [show 1 + m + combPot hPot vpPot (esE.eval ρ) = 1 + m + hPot (esE.eval ρ).2.1 + m_other +
      vpPot (if (argE.eval ρ).1 = true then (esE.eval ρ).1.1.2 else (esE.eval ρ).1.1.1) by
    simp only [combPot, hab, Bool.false_eq_true, ↓reduceIte]; omega]
  refine PotOKInv.bindPot hRecv fun recvOut hRecvInv => potInv_caseOpt
    (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                  exact potInv_ret (by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v2] using hInv)
                    (by simp [combVRecvPost, hN, combPot, esMk, Expr.eval, Expr.v0]))
    fun _ hS => by
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
      refine potInv_caseOpt
        (fun hN => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN; subst hN
          refine potInv_ret (by simp only [esMk, pair_eval, ite_eval]; exact esPairInv_ite_win (by rw [cGsSetWin_st]) rfl hInv) ?_
          simp only [combVRecvPost, hS, esMk, esAbort, pair_eval, ite_eval]
          rw [combPot_mk_eq hPot vpPot (g2 := (esG (.fst .v3)).eval _) (ite_fst_eq (cGsSetWin_st _ _ _) rfl)]
          simp only [combPot, esG, Expr.eval, Expr.v1, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab,
            Bool.false_eq_true, ↓reduceIte]
          dsimp only [m_other]
          rcases Bool.eq_false_or_eq_true (argE.eval ρ).1 with hb | hb <;>
            simp only [hb, otherVpPot, Bool.false_eq_true, ↓reduceIte] <;> omega)
        fun tup hT => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hT; subst hT
          solve_commit_opt_comb hH, L, m, (exact ite_fst_eq (by rw [cGsSetWin_st]; rfl) rfl)
          · simp [esSetH, letE_eval, esMk, esAbort, Expr.eval, Expr.v0, Expr.v4, hab]
          · simpa [esPairInv, esSetH, esMk, esG, Expr.eval, Expr.v0, Expr.v4] using hInv
          · simpa [esPairInv, esG, Expr.eval, Expr.v4] using hInv
          · simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hRecvInv tup hS
          · simp only [combVRecvPost, hS, pGet_eval_st, cGsSt, esG, esSetH, letE_eval, esMk, Expr.eval,
              Expr.v0, Expr.v2, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
            exact Nat.add_le_add_left (Nat.le_max_right _ _) _

/-- Shared `vRecvC ... none` -> `caseOpt` -> `ite` -> `commitEC` proof for `injectEC` and
`deliverForgeEC`. -/
theorem vRecvInjectTail_comb_potOKInv {outT : Ty S_cka} {vpInv : (vpTbl).denote → Prop}
    {hPot : hsT.denote → ℕ} {vpPot : (vpTbl).denote → ℕ}
    {commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot vpPot commitNeed) (L : ℕ) {Γ0 : List (Ty S_cka)}
    (es0E : Expr OO_cka Γ0 (esTy vpTbl hsT)) (p0E : Expr OO_cka Γ0 .bool)
    (c0E : Expr OO_cka Γ0 hdrCtTy)
    {es1E : Expr OO_cka (.prod (.opt (.opt (.prod vpTbl (.prod .nat (.prod .nat (.base .msg)))))) hsT :: Γ0)
      (esTy vpTbl hsT)}
    {es2E : Expr OO_cka (.opt (.prod vpTbl (.prod .nat (.prod .nat (.base .msg)))) ::
      .prod (.opt (.opt (.prod vpTbl (.prod .nat (.prod .nat (.base .msg)))))) hsT :: Γ0) (esTy vpTbl hsT)}
    {es3E : Expr OO_cka (.prod vpTbl (.prod .nat (.prod .nat (.base .msg))) ::
      .opt (.prod vpTbl (.prod .nat (.prod .nat (.base .msg)))) ::
      .prod (.opt (.opt (.prod vpTbl (.prod .nat (.prod .nat (.base .msg)))))) hsT :: Γ0) (esTy vpTbl hsT)}
    {p3E : Expr OO_cka _ .bool} {cond1E cond2E winCondE : Expr OO_cka _ .bool}
    {outN : Expr OO_cka _ outT} {outIN : Expr OO_cka _ outT}
    {outC1 outWin : Expr OO_cka _ outT} {outCN outCS : Expr OO_cka _ outT}
    (ρ0 : Env Γ0) (m : ℕ) (hInv : esPairInv vpInv (es0E.eval ρ0)) (hab : (es0E.eval ρ0).2.2 = false)
    (he1 : ∀ v, es1E.eval (.cons v ρ0) = es0E.eval ρ0)
    (he2 : ∀ v w, es2E.eval (.cons w (.cons v ρ0)) = es0E.eval ρ0)
    (he3 : ∀ v w t, es3E.eval (.cons t (.cons w (.cons v ρ0))) = es0E.eval ρ0)
    (hp3 : ∀ v w t, p3E.eval (.cons t (.cons w (.cons v ρ0))) = p0E.eval ρ0) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
      ((Comp.bind (vRecvC H (esH es0E) (esG es0E) p0E (pGet (cGsSt (esG es0E)) p0E) c0E .none)
        (Comp.caseOpt (.fst .v0)
          (Comp.ret (.pair outN (esMk (esG es1E) (.snd .v0) (.bool true))))
          (Comp.caseOpt .v0
            (Comp.ret (.pair outIN (esSetH es2E (.snd .v1))))
            (Comp.ite cond1E
              (Comp.ret (.pair outC1 (esSetH es3E (.snd .v2))))
              (Comp.ite cond2E
                (Comp.bind (commitEC H L (esSetH es3E (.snd .v2)) (esG es3E) p3E
                    (pGet (cGsSt (esG es3E)) p3E) (.fst .v0)
                    (.pair (otherE p3E) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                  (Comp.caseOpt (.fst .v0)
                    (Comp.ret (.pair outCN (.snd .v0)))
                    (Comp.ret (.pair outCS (esSetG (.snd .v1) .v0)))))
                (Comp.ret (.pair outWin (esSetG (esSetH es3E (.snd .v2))
                  (.ite winCondE (cGsSetWin (esG es3E) (.bool true)) (esG es3E)))))))))).eval ρ0)
      (1 + m + combPot hPot vpPot (es0E.eval ρ0)) := by
  rw [eval_bind]; set m_other := otherVpPot vpPot (es0E.eval ρ0).1.1 (p0E.eval ρ0)
  have hRecv := hH.vRecvC_pot (esH es0E) (esG es0E) p0E (pGet (cGsSt (esG es0E)) p0E) c0E .none ρ0 m m_other
    (by simp only [pGet_eval_st, cGsSt, esG, Expr.eval]; exact vpInv_pGet _ _ hInv)
  simp only [pGet_eval_st, cGsSt, esG, esH, Expr.eval] at hRecv
  have hSum := otherVpPot_add_pGet vpPot (es0E.eval ρ0).1.1 (p0E.eval ρ0)
  rw [show 1 + m + combPot hPot vpPot (es0E.eval ρ0) = 1 + m + hPot (es0E.eval ρ0).2.1 + m_other +
      vpPot (if p0E.eval ρ0 = true then (es0E.eval ρ0).1.1.2 else (es0E.eval ρ0).1.1.1) by
    simp only [combPot, hab, Bool.false_eq_true, ↓reduceIte]; omega]
  refine PotOKInv.bindPot hRecv fun recvOut hRecvInv => potInv_caseOpt
    (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                  exact potInv_ret (by simpa [esPairInv, esMk, esG, Expr.eval, he1] using hInv)
                    (by simp [combVRecvPost, hN, combPot, esMk, Expr.eval, Expr.v0]))
    fun _ hS => by
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
      refine potInv_caseOpt
        (fun hN => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN; subst hN
          exact potInv_ret (by simpa [esPairInv, esSetH, letE_eval, esMk, esG, Expr.eval, Expr.v0, he2] using hInv)
            (by simp only [combVRecvPost, hS, combPot, esSetH, letE_eval, esMk, esAbort, esG, Expr.eval,
                  Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, he2, hab, Bool.false_eq_true, ↓reduceIte]; omega))
        fun tup hT => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hT; subst hT
          refine potInv_ite
            (fun _ => potInv_ret (by simpa [esPairInv, esSetH, letE_eval, esMk, esG, Expr.eval, Expr.v0, he3] using hInv)
              (by simp only [combVRecvPost, hS, combPot, esSetH, letE_eval, esMk, esAbort, esG, Expr.eval,
                    Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, he3, hab, Bool.false_eq_true, ↓reduceIte]; omega))
            fun _ => potInv_ite (fun _ => ?_) fun _ => potInv_ret
              (by simp only [esSetG, esSetH, letE_eval, esMk, esG, Expr.eval, Expr.v0, he3]
                  exact esPairInv_ite_win (by rw [cGsSetWin_st]; simp [Expr.eval, he3]) rfl hInv)
              (by simp only [combVRecvPost, hS, esSetG, esSetH, letE_eval, esMk, esAbort, esG, esH,
                    Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, he3, hab]
                  rw [combPot_mk_eq hPot vpPot (g2 := (es0E.eval ρ0).1)
                    (ite_fst_eq (by rw [cGsSetWin_st]; simp [Expr.eval, he3]) rfl)]
                  simp only [combPot, Bool.false_eq_true, ↓reduceIte]; omega)
          solve_commit_opt_comb hH, L, m, rfl
          · simp [esSetH, letE_eval, esMk, esAbort, Expr.eval, Expr.v0, he3, hab]
          · simpa [esPairInv, esSetH, letE_eval, esMk, esG, Expr.eval, Expr.v0, he3] using hInv
          · simpa [esPairInv, esG, Expr.eval, he3] using hInv
          · simpa [Expr.eval, Expr.v0] using hRecvInv tup hS
          · simp only [combVRecvPost, hS, pGet_eval_st, cGsSt, esG, esSetH, letE_eval, esMk, Expr.eval,
              Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, he3, hp3]; omega

theorem injectEC_comb_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    {vpPot : (vpTbl).denote → ℕ} {commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot vpPot commitNeed) (L Δ qep : ℕ) (cfg : ConfigEC OO_cka)
    {Γ' : List (Ty S_cka)} (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (argE : Expr OO_cka Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (m : ℕ)
    (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
      ((injectEC H L Δ qep cfg esE argE).eval ρ) (1 + m + combPot hPot vpPot (esE.eval ρ)) := by
  unfold injectEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  exact vRecvInjectTail_comb_potOKInv hH L (.fst (Expr.v0 (O := OO_cka))) (.fst (.snd .v0)) (.snd (.snd .v0))
    (.cons (esE.eval ρ, argE.eval ρ) ρ) m (by simpa [Expr.eval, Expr.v0] using hInv)
    (by simpa [Expr.eval, Expr.v0] using hab) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem corrEC_comb_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    {vpPot : (vpTbl).denote → ℕ} {commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot vpPot commitNeed) (L : ℕ) (π : Policy)
    {Γ' : List (Ty S_cka)} (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (pE : Expr OO_cka Γ' .bool) (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
      ((corrEC H L π esE pE).eval ρ) (1 + m + combPot hPot vpPot (esE.eval ρ)) := by
  unfold corrEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  refine potInv_ite
    (fun _ => potInv_ret (by simpa [esPairInv, esSetAbort, esMk, esG, Expr.eval, Expr.v0] using hInv)
      (by simp only [combPot, esSetAbort, letE_eval, esMk, esH, Expr.eval, Expr.v0, Env.get_cons_zero, ↓reduceIte]; omega))
    fun _ => ?_
  rw [eval_bind]
  have hRev := hH.reveal_pot (esH (.fst (Expr.v0 (O := OO_cka)))) (esG (.fst .v0)) (.snd .v0)
    (pGet (cGsSt (esG (.fst .v0))) (.snd .v0)) (.cons (esE.eval ρ, pE.eval ρ) ρ)
    (m + (vpPot (esE.eval ρ).1.1.1 + vpPot (esE.eval ρ).1.1.2))
    (by simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v0, Env.get_cons_zero]; exact vpInv_pGet _ _ hInv)
  simp only [esH, Expr.eval, Expr.v0, Env.get_cons_zero] at hRev
  rw [show 1 + m + combPot hPot vpPot (esE.eval ρ) =
    1 + (m + (vpPot (esE.eval ρ).1.1.1 + vpPot (esE.eval ρ).1.1.2)) + hPot (esE.eval ρ).2.1 by
    simp only [combPot, hab, Bool.false_eq_true, ↓reduceIte]; omega]
  exact PotOKInv.bindPot hRev fun _ _ => potInv_caseOpt
    (fun _ => potInv_ret (by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v1] using hInv)
      (by simp only [combPot, esMk, Expr.eval, Expr.v0, Env.get_cons_zero, ↓reduceIte]; omega))
    fun _ _ => potInv_ret (by simpa [esPairInv, esMk, cAfterCorrE_st, esG, Expr.eval, Expr.v2] using hInv)
      (by simp only [combPot, esMk, esAbort, esG, cAfterCorrE_st, Expr.eval, Expr.v1, Expr.v2,
            Env.get_cons_zero, Env.get_cons_succ, hab, Bool.false_eq_true, ↓reduceIte]; omega)

theorem implEC_comb_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    {vpPot : (vpTbl).denote → ℕ} {commitNeed : (vpTbl).denote → (vpTbl).denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot vpPot commitNeed) (L Δ qep maxSkip : ℕ)
    (cfg : ConfigEC OO_cka) (π : Policy) {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (qE : Expr OO_cka Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
      ((implEC H L Δ qep maxSkip cfg π esE qE).eval ρ) (1 + m + combPot hPot vpPot (esE.eval ρ)) := by
  unfold implEC; rw [eval_bind_ret]
  have wrap : ∀ {Γ₁ : List (Ty S_cka)} {τ₁ τ₂ : Ty S_cka} {c : Comp OO_cka I' Γ₁ (.prod τ₁ (esTy vpTbl hsT))}
      {e : Expr OO_cka (.prod τ₁ (esTy vpTbl hsT) :: Γ₁) τ₂} {ρ₁ : Env Γ₁},
      PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2) (c.eval ρ₁)
        (1 + m + combPot hPot vpPot (esE.eval ρ)) →
      PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + combPot hPot vpPot x.2)
        ((Comp.bind c (Comp.ret (.pair e (.snd .v0)))).eval ρ₁) (1 + m + combPot hPot vpPot (esE.eval ρ)) :=
    fun h => (eval_bind _ _ _).symm ▸ PotOKInv.bindPot h fun _ h' =>
      potInv_ret (by simpa [Expr.eval, Expr.v0] using h') (by simp [Expr.eval, Expr.v0])
  exact potInv_caseSum (fun _ _ => potInv_caseSum (fun _ _ => potInv_caseSum (fun _ _ =>
    potInv_caseSum
      (fun _ _ => wrap (transmitEC_comb_potOKInv hH L Δ qep π (.fst (Expr.v4 (O := OO_cka))) .v0 _ m
        (by simpa [Expr.eval, Expr.v4] using hInv)))
      (fun _ _ => wrap (challEC_comb_potOKInv hH L Δ qep cfg π (.fst (Expr.v4 (O := OO_cka))) .v0 _ m
        (by simpa [Expr.eval, Expr.v4] using hInv))))
    (fun _ _ => wrap (deliverEC_comb_potOKInv hH L maxSkip cfg (.fst (Expr.v3 (O := OO_cka))) .v0 _ m
      (by simpa [Expr.eval, Expr.v3] using hInv))))
    (fun _ _ => wrap (injectEC_comb_potOKInv hH L Δ qep cfg (.fst (Expr.v2 (O := OO_cka))) .v0 _ m
      (by simpa [Expr.eval, Expr.v2] using hInv))))
    (fun _ _ => wrap (corrEC_comb_potOKInv hH L π (.fst (Expr.v1 (O := OO_cka))) .v0 _ m
      (by simpa [Expr.eval, Expr.v1] using hInv)))

/-! ### 5. Invariant-Free 6-Hook Lifting (`HooksTrivHPotSpec`) -/

theorem vSendC_triv_potOKInv {hPot : hsT.denote → ℕ} (hH : HooksTrivHPotSpec P H hPot)
    {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT) (ctxE : Expr OO_cka Γ' (cGsTy vpTbl))
    (pE : Expr OO_cka Γ' .bool) (sE : Expr OO_cka Γ' vpTbl) (mE : Expr OO_cka Γ' (.base .msg))
    (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((vSendC H hE ctxE pE sE mE pairE rE).eval ρ) (1 + m + hPot (hE.eval ρ)) :=
  (vSendC_hPot_of_hooks (vpInv := fun _ => True)
    (fun hE ctxE pE tE γE σE rE ρ m _ _ _ _ => (hH.startSend hE ctxE pE tE γE σE rE ρ m).imp (fun _ _ _ _ => trivial) (fun _ _ => le_rfl))
    (fun hE ctxE pE tE ssvE hdrE mE pairE ρ m _ _ _ => (hH.fsSend hE ctxE pE tE ssvE hdrE mE pairE ρ m).imp (fun _ _ _ _ => trivial) (fun _ _ => le_rfl))
    hE ctxE pE sE mE pairE rE ρ m trivial).imp (fun _ _ => trivial) (fun _ _ => le_rfl)

theorem HooksTrivHPotSpec.toEngine {hPot : hsT.denote → ℕ} (hH : HooksTrivHPotSpec P H hPot) :
    EngineCombSpec P H (fun _ => True) hPot (fun _ => 0) (fun _ _ => 0) :=
  EngineCombSpec.ofHPot
    (fun hE ctxE pE sE mE pairE rE ρ m _ => (vSendC_triv_potOKInv hH hE ctxE pE sE mE pairE rE ρ m).imp (fun _ _ _ _ => trivial) (fun _ _ => le_rfl))
    (fun hE ctxE pE sE cE recE ρ m _ => vRecvC_hPot_of_hooks (vpInv := fun _ => True)
      (fun hE ctxE pE tE γE σE tnE ρ m _ _ _ => (hH.startRecv hE ctxE pE tE γE σE tnE ρ m).imp (fun _ _ _ _ => trivial) (fun _ _ => le_rfl))
      (fun hE ctxE pE tE rsvE hdrE eE recE ρ m _ _ _ => (hH.fsRecv hE ctxE pE tE rsvE hdrE eE recE ρ m).imp (fun _ _ _ _ => trivial) (fun _ _ => le_rfl))
      hE ctxE pE sE cE recE ρ m trivial)
    (fun hE ctxE pE oldE newE ρ m _ => (hH.commit hE ctxE pE oldE newE ρ m).imp (fun _ _ _ _ => trivial) (fun _ _ => le_rfl))
    (fun hE ctxE pE vpE ρ m _ => hH.reveal hE ctxE pE vpE ρ m)

theorem deliverEC_hPot_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot (fun _ => 0) (fun _ _ => 0)) (L maxSkip : ℕ)
    (cfg : ConfigEC OO_cka) {Γ' : List (Ty S_cka)} (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (argE : Expr OO_cka Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (m : ℕ)
    (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + esHPot hPot x.2)
      ((deliverEC H L maxSkip cfg esE argE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) :=
  hPot_of_comb (deliverEC_comb_potOKInv hH L maxSkip cfg esE argE ρ m hInv)

theorem injectEC_hPot_potOKInv {vpInv : (vpTbl).denote → Prop} {hPot : hsT.denote → ℕ}
    (hH : EngineCombSpec P H vpInv hPot (fun _ => 0) (fun _ _ => 0)) (L Δ qep : ℕ)
    (cfg : ConfigEC OO_cka) {Γ' : List (Ty S_cka)} (esE : Expr OO_cka Γ' (esTy vpTbl hsT))
    (argE : Expr OO_cka Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (m : ℕ)
    (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + esHPot hPot x.2)
      ((injectEC H L Δ qep cfg esE argE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) :=
  hPot_of_comb (injectEC_comb_potOKInv hH L Δ qep cfg esE argE ρ m hInv)

end EngineComb

end

end Computational.Proofs.ReductionDsl.SM.PotOKEngine
