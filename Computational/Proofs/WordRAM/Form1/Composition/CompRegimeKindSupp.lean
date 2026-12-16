/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.Layout  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.SessAnsBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.SessLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD

/-!
# Unified Kind Support-Triple Combinators (`CompRegimeKindSupp`)

Untrusted, proofs only. Consolidates `HaltedKindKSupp`, `HaltedKindKSuppAns`,
`HaltedKindKSuppExpr`, `HaltedKindKSuppCong`, `HaltedKindKSuppRen`, and `HaltedKindKSuppLift`:
`CSuppNF`, `KSupp`, `KSuppNF`, `KESuppNF`, structural & qFree-agnostic congruences, answer-predicate
rules, and renaming/lifter transports.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicBaseSamplers atomicE2EOps
  atomicPureOps atomicSig e2eKeyIndTargetIface iterM keyIndRdec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftRen liftTy
  liftVar renComp renExpr wk1Comp wk1Ren)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy emptyTargetE2EIface
  liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpCod_adm
  e2eOpGuardCap shortAnsAt_kindWire_iff)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (compKindAnsPred_sat_op
  compOps_isPure_liftE_kind lowerKindC lowerKindC_bind lowerKindC_caseOpt_nq lowerKindC_caseOpt_pure
  lowerKindC_caseSum_pure lowerKindC_ite_nq lowerKindC_ite_pure lowerKindC_query_pure lowerKindC_ret
  lowerKindE lowerKindE_caseOpt_nq lowerKindE_ite_nq lowerKindE_letE_nq lowerKindE_pair_nq
  lowerKindE_pure lowerKindE_tabledOp pureifyComp pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (lowerKindC_renameM
  renComp_eq_renameM)

/-! ## §1. Generic `CSuppNF` Support-Triple Combinators -/

section GenericNF
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

@[expose] def CSuppNF (A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀} (P : Env Γ → Prop)
    (c : Comp O I Γ t) (R : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → ∀ y ∈ gsupp I A (wireEval c ρ), R ρ y

variable {A : AnsPred I}

theorem env_eta_cons {a : Ty S₀} {Γ : List (Ty S₀)} :
    ∀ ρ : Env (a :: Γ), ρ = .cons (envHd ρ) (envTl ρ)
  | .cons _ _ => rfl

theorem eval_v0_envHd {a : Ty S₀} {Γ : List (Ty S₀)} :
    ∀ ρ : Env (a :: Γ), (Expr.var (O := O) .zero : Expr O (a :: Γ) a).eval ρ = envHd ρ
  | .cons _ _ => rfl

theorem get_wk1Ren {a : Ty S₀} {Γ : List (Ty S₀)} (ρ' : Env (a :: Γ)) :
    ∀ ⦃u⦄ (v : Var [a] u), ρ'.get (wk1Ren v) = (Env.cons (envHd ρ') .nil : Env [a]).get v
  | _, .zero => by rw [env_eta_cons ρ']; rfl

theorem CSuppNF.conseq {Γ : List (Ty S₀)} {t : Ty S₀} {P P' : Env Γ → Prop} {c : Comp O I Γ t}
    {R R' : Env Γ → t.denote → Prop} (h : CSuppNF A P c R) (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) : CSuppNF A P' c R' :=
  fun ρ hp y hy => hR ρ y hp (h ρ (hP ρ hp) y hy)

theorem CSuppNF.and {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R₁ R₂ : Env Γ → t.denote → Prop} (h₁ : CSuppNF A P c R₁) (h₂ : CSuppNF A P c R₂) :
    CSuppNF A P c (fun ρ y => R₁ ρ y ∧ R₂ ρ y) :=
  fun ρ hp y hy => ⟨h₁ ρ hp y hy, h₂ ρ hp y hy⟩

theorem CSuppNF.ret {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} (e : Expr O Γ t)
    {R : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    CSuppNF A P (.ret e) R :=
  fun ρ hp _ hy => eq_of_mem_gsupp_retW A hy ▸ h ρ hp

theorem CSuppNF.bind {Γ : List (Ty S₀)} {a b : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) b} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : CSuppNF A P c Ra)
    (hk : CSuppNF A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A P (.bind c k) R := fun ρ hp y hy => by
  obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  exact hk (.cons x ρ) ⟨hp, hc ρ hp x hx⟩ y hy'

theorem CSuppNF.ite {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {b : Expr O Γ .bool}
    {c d : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    (hc : CSuppNF A (fun ρ => P ρ ∧ b.eval ρ = true) c R)
    (hd : CSuppNF A (fun ρ => P ρ ∧ b.eval ρ = false) d R) :
    CSuppNF A P (.ite b c d) R := fun ρ hp y hy => by
  simp only [wireEval] at hy
  cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
  · exact hd ρ ⟨hp, hb⟩ y hy
  · exact hc ρ ⟨hp, hb⟩ y hy

theorem CSuppNF.caseOpt {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hn : CSuppNF A (fun ρ => P ρ ∧ e.eval ρ = none) n R)
    (hs : CSuppNF A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) s
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A P (.caseOpt e n s) R := fun ρ hp y hy => by
  simp only [wireEval] at hy
  rcases hex : e.eval ρ with _ | x <;> simp only [hex] at hy
  · exact hn ρ ⟨hp, hex⟩ y hy
  · exact hs (.cons x ρ) ⟨hp, hex⟩ y hy

theorem CSuppNF.caseSum {Γ : List (Ty S₀)} {a b t : Ty S₀} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hl : CSuppNF A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => R (envTl ρ') y))
    (hr : CSuppNF A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A P (.caseSum e l r) R := fun ρ hp y hy => by
  simp only [wireEval] at hy
  rcases hex : e.eval ρ with x | x <;> simp only [hex] at hy
  · exact hl (.cons x ρ) ⟨hp, hex⟩ y hy
  · exact hr (.cons x ρ) ⟨hp, hex⟩ y hy

theorem CSuppNF.query {Γ : List (Ty S₀)} {P : Env Γ → Prop} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {R : Env Γ → (I.cod g).denote → Prop} (h : ∀ ρ, P ρ → ∀ y, A g (e.eval ρ) y → R ρ y) :
    CSuppNF A P (.query g e) R :=
  fun ρ hp y hy => h ρ hp y (gsupp_query_inr_subset A g (e.eval ρ) hy)

theorem CSuppNF.sample {Γ : List (Ty S₀)} {P : Env Γ → Prop} (s : I.smp.Samp)
    (e : Expr O Γ (I.smp.sDom s)) {R : Env Γ → (I.smp.sTy s).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y ∈ support (I.smp.samp s (e.eval ρ)), R ρ y) :
    CSuppNF A P (.sample s e) R :=
  fun ρ hp y hy => h ρ hp y (gsupp_coins_subset A _ hy)

theorem CSuppNF.iter_inv {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} (n : ℕ)
    {e : Expr O Γ t} {body : Comp O I (t :: Γ) t} (J : Env Γ → t.denote → Prop)
    (h0 : ∀ ρ, P ρ → J ρ (e.eval ρ))
    (hb : CSuppNF A (fun ρ' => P (envTl ρ') ∧ J (envTl ρ') (envHd ρ')) body
      (fun ρ' y => J (envTl ρ') y)) :
    CSuppNF A P (.iter n e body) J := fun ρ hp y hy => by
  simp only [wireEval] at hy
  have key : ∀ (m : ℕ) (a : t.denote), J ρ a →
      ∀ z ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) m a), J ρ z := by
    intro m; induction m with
    | zero => intro a ha z hz; exact mem_gsupp_pure hz ▸ ha
    | succ m ih =>
      intro a ha z hz; obtain ⟨u, hu, hz⟩ := mem_gsupp_bind hz
      exact ih u (hb (.cons a ρ) ⟨hp, ha⟩ u hu) z hz
  exact key n _ (h0 ρ hp) y hy

theorem CSuppNF.renameM_pull {Γ Δ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop}
    {P' : Env Δ → Prop} {c : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    {R' : Env Δ → t.denote → Prop} (h : CSuppNF A P c R) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (hpull : ∀ ρ', P' ρ' → ∃ ρ, P ρ ∧ (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
      ∀ y, R ρ y → R' ρ' y) :
    CSuppNF A P' (c.renameM ξ) R' := fun ρ' hp y hy => by
  obtain ⟨ρ, hρ, hξ, hR⟩ := hpull ρ' hp
  rw [wireEval_renameM c ξ ρ ρ' hξ] at hy; exact hR y (h ρ hρ y hy)

theorem CSuppNF.renameM {Γ Δ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R : Env Γ → t.denote → Prop} (h : CSuppNF A P c R) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (π : Env Δ → Env Γ) (hπ : ∀ (ρ' : Env Δ) ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (π ρ').get v) :
    CSuppNF A (fun ρ' => P (π ρ')) (c.renameM ξ) (fun ρ' y => R (π ρ') y) :=
  h.renameM_pull ξ fun ρ' hp => ⟨π ρ', hp, hπ ρ', fun _ hr => hr⟩

theorem CSuppNF.wk1 {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R : Env Γ → t.denote → Prop} (h : CSuppNF A P c R) :
    CSuppNF A (fun ρ' : Env (a :: Γ) => P (envTl ρ')) (Comp.wk1 (a := a) c)
      (fun ρ' y => R (envTl ρ') y) :=
  h.renameM (fun ⦃_⦄ v => .succ v) envTl fun ρ' _ _ => by rw [env_eta_cons ρ']; rfl

theorem CSuppNF.wkUnder {Γ : List (Ty S₀)} {a b t : Ty S₀} {P : Env (a :: Γ) → Prop}
    {c : Comp O I (a :: Γ) t} {R : Env (a :: Γ) → t.denote → Prop} (h : CSuppNF A P c R) :
    CSuppNF A (fun ρ' : Env (a :: b :: Γ) => P (.cons (envHd ρ') (envTl (envTl ρ'))))
      (c.renameM (_root_.ReductionDsl.liftRen (a := a)
        (fun ⦃_⦄ (v : Var Γ _) => (.succ v : Var (b :: Γ) _))))
      (fun ρ' y => R (.cons (envHd ρ') (envTl (envTl ρ'))) y) :=
  h.renameM _ (fun ρ' => .cons (envHd ρ') (envTl (envTl ρ'))) fun ρ' _ v => by
    rw [env_eta_cons ρ', env_eta_cons (envTl ρ')]; cases v <;> rfl

private theorem CSuppNF.wk1_v0 {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop}
    {Ra : Env Γ → a.denote → Prop} {v : a.denote} {c : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    (h : CSuppNF A (fun ρ => P ρ ∧ Ra ρ v) c R) :
    CSuppNF A (fun ρ' : Env (a :: Γ) => (P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) ∧
      (Expr.var (O := O) .zero).eval ρ' = v) (Comp.wk1 (a := a) c) (fun ρ' y => R (envTl ρ') y) :=
  h.wk1.conseq (fun _ hp => ⟨hp.1.1, (eval_v0_envHd _ ▸ hp.2) ▸ hp.1.2⟩) (fun _ _ _ h => h)

private theorem CSuppNF.wkUnder_v0 {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop}
    {Re : Env Γ → Option a.denote → Prop} {s : Comp O I (a :: Γ) t} {R : Env Γ → t.denote → Prop}
    (h : CSuppNF A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A (fun ρ'' : Env (a :: .opt a :: Γ) =>
      (P (envTl (envTl ρ'')) ∧ Re (envTl (envTl ρ'')) (envHd (envTl ρ''))) ∧
      (Expr.var (O := O) .zero).eval (envTl ρ'') = some (envHd ρ''))
      (s.renameM (_root_.ReductionDsl.liftRen (a := a)
        (fun ⦃_⦄ (v : Var Γ _) => (.succ v : Var (.opt a :: Γ) _))))
      (fun ρ'' y => R (envTl (envTl ρ'')) y) :=
  h.wkUnder.conseq (fun _ hp => ⟨hp.1.1, (eval_v0_envHd _ ▸ hp.2) ▸ hp.1.2⟩) (fun _ _ _ h => h)
end GenericNF

/-! ## §2. E2E Lifter Commutation with Renaming -/

section LiftRen
private theorem renExpr_castExprTy {S₀ : Sig} {O : Ops S₀} {Γ Δ : List (Ty S₀)} {t u : Ty S₀}
    (g : ∀ {v}, Var Γ v → Var Δ v) (h : t = u) (e : Expr O Γ t) :
    renExpr g (castExprTy h e) = castExprTy h (renExpr g e) := by cases h; rfl

variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem liftRen_agree {Γ₁ Γ₂ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    (g : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₁) u → Var (liftCtx (Pt := Pt) Γ₂) u)
    (hg : ∀ {u} (v : Var Γ₁ u), g (liftVar v) = liftVar (f v)) :
    ∀ {u} (v : Var (a :: Γ₁) u),
      liftRen (u := liftTy (Pt := Pt) a) g (liftVar v) = liftVar (liftRen f v)
  | _, .zero => rfl
  | _, .succ v => congrArg Var.succ (hg v)

theorem liftE2EExpr_renExpr :
    ∀ {Γ₁ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ₁ t) {Γ₂ : List (Ty (e2eSig ℓ))}
      (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₁) u → Var (liftCtx (Pt := Pt) Γ₂) u),
      (∀ {u} (v : Var Γ₁ u), g (liftVar v) = liftVar (f v)) →
      liftE2EExpr (Pt := Pt) (renExpr f e) = renExpr g (liftE2EExpr (Pt := Pt) e) := by
  intro Γ₁ t e; induction e with
  | var v => intro _ _ _ hg; exact congrArg Expr.var (hg v).symm
  | unit | bool _ | nat _ | none | nil => intro _ _ _ _; rfl
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    intro _ f g hg; simp only [renExpr, liftE2EExpr, iha f g hg]
  | op _ _ iha => intro _ f g hg; simp only [renExpr, liftE2EExpr, iha f g hg, renExpr_castExprTy]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => intro _ f g hg; simp only [renExpr, liftE2EExpr, iha f g hg, ihb f g hg]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    intro _ f g hg
    simp only [renExpr, liftE2EExpr, iha f g hg, ihb (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    intro _ f g hg; simp only [renExpr, liftE2EExpr, iha f g hg, ihb f g hg, ihc f g hg]
  | caseOpt _ _ _ iha ihb ihc =>
    intro _ f g hg
    simp only [renExpr, liftE2EExpr, iha f g hg, ihb f g hg,
      ihc (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | caseSum _ _ _ iha ihb ihc =>
    intro _ f g hg
    simp only [renExpr, liftE2EExpr, iha f g hg,
      ihb (liftRen f) (liftRen g) (liftRen_agree f g hg),
      ihc (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | foldrB _ _ _ _ iha ihb ihc =>
    intro _ f g hg
    simp only [renExpr, liftE2EExpr, iha f g hg, ihb f g hg,
      ihc (liftRen (liftRen f)) (liftRen (liftRen g))
        (liftRen_agree (liftRen f) (liftRen g) (liftRen_agree f g hg))]

theorem liftE2ECoinComp_renComp {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) :
    ∀ {Γ₁ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ₁ t)
      {Γ₂ : List (Ty (e2eSig ℓ))} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₁) u → Var (liftCtx (Pt := Pt) Γ₂) u),
      (∀ {u} (v : Var Γ₁ u), g (liftVar v) = liftVar (f v)) →
      liftE2ECoinComp I hsmp (renComp f c) = renComp g (liftE2ECoinComp I hsmp c) := by
  intro Γ₁ t c; induction c with
  | ret e => intro _ f g hg; simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr e f g hg]
  | bind _ _ ihc ihk =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, ihc f g hg, ihk (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | ite b _ _ ihc ihd =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr b f g hg, ihc f g hg, ihd f g hg]
  | caseOpt e _ _ ihn ihs =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr e f g hg, ihn f g hg,
      ihs (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | caseSum e _ _ ihl ihr =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr e f g hg,
      ihl (liftRen f) (liftRen g) (liftRen_agree f g hg),
      ihr (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | query q _ => exact Empty.elim q
  | sample s a =>
    intro _ f g hg; simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr a f g hg]
    rcases I with ⟨_, _, _, _, _, _, _, _, _⟩; dsimp only at hsmp; subst hsmp
    rcases s with _ | _ | (_ | _) <;> rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr e f g hg,
      ih (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | consumeFirstM _ l _ mk ih =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr l f g hg,
      liftE2EExpr_renExpr mk (liftRen f) (liftRen g) (liftRen_agree f g hg),
      ih (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | foldM _ l z _ ih =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr l f g hg,
      liftE2EExpr_renExpr z f g hg,
      ih (liftRen (liftRen f)) (liftRen (liftRen g))
        (liftRen_agree (liftRen f) (liftRen g) (liftRen_agree f g hg))]

theorem liftE2ECoinComp_wk1Comp {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    (c : Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b) :
    liftE2ECoinComp I hsmp (wk1Comp (Γ := Γ) c) =
      wk1Comp (Γ := liftCtx (Pt := Pt) Γ) (liftE2ECoinComp I hsmp c) :=
  liftE2ECoinComp_renComp I hsmp c wk1Ren wk1Ren fun | .zero => rfl | .succ v' => nomatch v'
end LiftRen

/-! ## §3. Kind Support Triples (`KSupp`, `KSuppNF`, `KESuppNF`) & All Combinators -/

section Kind
variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
set_option hygiene false in
local notation "AT" => Ty (atomicSig ℓ Pt)
set_option hygiene false in
local notation "KT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

@[expose] def KSupp (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
    ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ), R ρ y

@[expose] def KSuppNF (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ →
    ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ), R ρ y

@[expose] def KESuppNF (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  KSuppNF S ℓ MP w hw A P (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt) e) R

@[expose] def kOpTag (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) :
    (compKindIface S ℓ Pt MP w hw).Tag :=
  Sum.inl (Sum.inl (Subtype.mk o ho))

omit [BitCodec Pt] in
private theorem pureifyComp_eq_of_eq' {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ : List AT} {t : AT} {c₁ c₂ : Comp KO I Γ t}
    (hc : c₁ = c₂) (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by subst hc; rfl

private theorem lowerKindE_unary_nq (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hw : 0 < w) {Γ : List AT} {a b : AT} (ea : Expr KO Γ a) (e : Expr KO Γ b)
    (ef : Expr KO (a :: Γ) b)
    (hef : CompOps IsPureE2EOp (.ret ef : Comp _ (compKindIface S ℓ Pt MP w hw) (a :: Γ) b))
    (heq : Comp.inlR
        (Computational.Proofs.ReductionDsl.OpQuery.withOpQ
          (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _))
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (keyIndSpec S))
        (liftE _ _ _ _ e) = .bind (Comp.inlR _ _ (liftE _ _ _ _ ea)) (.ret ef)) :
    lowerKindE S ℓ MP w hw e = .bind (lowerKindE S ℓ MP w hw ea) (pureifyComp (.ret ef) hef) :=
  pureifyComp_eq_of_eq' heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea, hef⟩

theorem lowerKindE_some_nq (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List AT} {a : AT} (ea : Expr KO Γ a) (hq : qFree KT (.some ea) = false) :
    lowerKindE S ℓ MP w hw (.some ea) = .bind (lowerKindE S ℓ MP w hw ea) (.ret (.some (.var .zero))) := by
  simpa only [pureifyComp, compUnInl, exprUnInl] using
    lowerKindE_unary_nq S ℓ MP w hw ea (.some ea) (.some (.var .zero)) (by trivial)
      (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl)

theorem lowerKindE_fst_nq (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List AT} {a b : AT} (ea : Expr KO Γ (.prod a b)) (hq : qFree KT (.fst ea) = false) :
    lowerKindE S ℓ MP w hw (.fst ea) = .bind (lowerKindE S ℓ MP w hw ea) (.ret (.fst (.var .zero))) := by
  simpa only [pureifyComp, compUnInl, exprUnInl] using
    lowerKindE_unary_nq S ℓ MP w hw ea (.fst ea) (.fst (.var .zero)) (by trivial)
      (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl)

theorem lowerKindE_snd_nq (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List AT} {a b : AT} (ea : Expr KO Γ (.prod a b)) (hq : qFree KT (.snd ea) = false) :
    lowerKindE S ℓ MP w hw (.snd ea) = .bind (lowerKindE S ℓ MP w hw ea) (.ret (.snd (.var .zero))) := by
  simpa only [pureifyComp, compUnInl, exprUnInl] using
    lowerKindE_unary_nq S ℓ MP w hw ea (.snd ea) (.snd (.var .zero)) (by trivial)
      (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl)

variable {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
local notation "KS" => KSuppNF S ℓ MP w hw A
set_option hygiene false in
local notation "KES" => KESuppNF S ℓ MP w hw A

theorem kSuppNF_iff_cSuppNF {Γ : List AT} {t : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R : Env Γ → t.denote → Prop} : KS P c R ↔ CSuppNF A P (lowerKindC S ℓ MP w hw c) R := Iff.rfl

theorem kESuppNF_iff_cSuppNF {Γ : List AT} {t : AT} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} : KES P e R ↔ CSuppNF A P (lowerKindE S ℓ MP w hw e) R := Iff.rfl

theorem kSupp_of_nf {Γ : List AT} {t : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R : Env Γ → t.denote → Prop} (h : KS P c R) : KSupp S ℓ MP w hw A P c R :=
  fun ρ hp _ y hy => h ρ hp y hy

theorem KSupp.bind {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ a}
    {k : Comp KO KI (a :: Γ) b} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : KSupp S ℓ MP w hw A P c Ra)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ x ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ),
        ValFitsW w (aEnc ℓ Pt) a x)
    (hk : KSupp S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    KSupp S ℓ MP w hw A P (.bind c k) R := fun ρ hp hρ y hy => by
  rw [lowerKindC_bind] at hy; obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  exact hk (.cons x ρ) ⟨hp, hc ρ hp hρ x hx⟩ ⟨hfit ρ hp hρ x hx, hρ⟩ y hy'

theorem KSupp.ren {Γ Δ : List AT} {t : AT} (f : ∀ {u}, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {c : Comp KO KI Γ t}
    {R : Env Γ → t.denote → Prop} {R' : Env Δ → t.denote → Prop}
    (hc : KSupp S ℓ MP w hw A P c R)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧ (∀ y, R ρ y → R' ρ' y)) :
    KSupp S ℓ MP w hw A P' (renComp f c) R' := fun ρ' hP' hfit' y hy => by
  obtain ⟨ρ, hP, hfit, hget, hR⟩ := hpull ρ' hP' hfit'
  rw [renComp_eq_renameM, lowerKindC_renameM, wireEval_renameM _ _ ρ ρ' (fun _ v => hget v)] at hy
  exact hR y (hc ρ hP hfit y hy)

theorem KSupp.lift_wk1Comp {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {P1 : Env [liftTy (Pt := Pt) a] → Prop}
    {R1 : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {P : Env (liftCtx (Pt := Pt) (a :: Γ)) → Prop}
    {R : Env (liftCtx (Pt := Pt) (a :: Γ)) → (liftTy (Pt := Pt) b).denote → Prop}
    (hc : KSupp S ℓ MP w hw A P1 (liftE2ECoinComp KI rfl c) R1)
    (hpull : ∀ ρ', P ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      P1 (.cons (envHd ρ') .nil) ∧ ∀ y, R1 (.cons (envHd ρ') .nil) y → R ρ' y) :
    KSupp S ℓ MP w hw A P (liftE2ECoinComp KI rfl (wk1Comp (Γ := Γ) c)) R := by
  rw [liftE2ECoinComp_wk1Comp _ rfl c]
  refine KSupp.ren wk1Ren hc fun | .cons x ρ, hP, hfit' => ?_
  obtain ⟨hP1, hR⟩ := hpull (.cons x ρ) hP hfit'
  exact ⟨.cons x .nil, hP1, ⟨hfit'.1, trivial⟩,
    (fun | _, .zero => rfl | _, .succ v => nomatch v), hR⟩

theorem KSupp.appLiftC {a b : Ty (e2eSig ℓ)} {Γ : List AT} {P : Env Γ → Prop}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {argE : Expr KO Γ (liftTy (Pt := Pt) a)} {Ra : Env Γ → (liftTy (Pt := Pt) a).denote → Prop}
    {Rb : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {R : Env Γ → (liftTy (Pt := Pt) b).denote → Prop}
    (harg : KSupp S ℓ MP w hw A P (.ret argE) Ra)
    (hfit : ∀ ρ x, P ρ → Ra ρ x → ValFitsW w (aEnc ℓ Pt) (liftTy (Pt := Pt) a) x)
    (hc : KSupp S ℓ MP w hw A (fun ρ1 => ∃ ρ, P ρ ∧ Ra ρ (envHd ρ1))
      (liftE2ECoinComp KI rfl c) Rb)
    (hq : ∀ ρ x y, P ρ → Ra ρ x → Rb (.cons x .nil) y → R ρ y) :
    KSupp S ℓ MP w hw A P (appLiftC KI rfl c argE) R :=
  KSupp.bind harg (fun ρ hp hρ x hx => hfit ρ x hp (harg ρ hp hρ x hx))
    (KSupp.ren wk1Ren hc fun
      | .cons x ρ, ⟨hP, hRa⟩, hfit' =>
        ⟨.cons x .nil, ⟨ρ, hP, hRa⟩, ⟨hfit'.1, trivial⟩,
          (fun | _, .zero => rfl | _, .succ v => nomatch v), fun y hRb => hq ρ x y hP hRa hRb⟩)

theorem KSuppNF.conseq {Γ : List AT} {t : AT} {P P' : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R R' : Env Γ → t.denote → Prop} (h : KS P c R) (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) : KS P' c R' := CSuppNF.conseq h hP hR

theorem KSuppNF.and {Γ : List AT} {t : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R₁ R₂ : Env Γ → t.denote → Prop} (h₁ : KS P c R₁) (h₂ : KS P c R₂) :
    KS P c (fun ρ y => R₁ ρ y ∧ R₂ ρ y) := CSuppNF.and h₁ h₂

theorem KSuppNF.ret {Γ : List AT} {t : AT} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} (he : KES P e R) : KS P (Comp.ret (I := KI) e) R := he

theorem KSuppNF.ret_pure {Γ : List AT} {t : AT} {P : Env Γ → Prop} (e : Expr KO Γ t)
    (hpure : ExprOps IsPureE2EOp e) {R : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) : KS P (Comp.ret (I := KI) e) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw e hpure]
  exact CSuppNF.ret _ fun ρ hp => pureifyExpr_eval e hpure ρ ▸ h ρ hp

theorem KSuppNF.true_post {Γ : List AT} {t : AT} {P : Env Γ → Prop} (c : Comp KO KI Γ t) :
    KS P c (fun _ _ => True) := fun _ _ _ _ => trivial

theorem KESuppNF.true_post {Γ : List AT} {t : AT} {P : Env Γ → Prop} (e : Expr KO Γ t) :
    KES P e (fun _ _ => True) := fun _ _ _ _ => trivial

theorem KSuppNF.bind {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ a}
    {k : Comp KO KI (a :: Γ) b} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : KS P c Ra)
    (hk : KS (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k (fun ρ' y => R (envTl ρ') y)) :
    KS P (.bind c k) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_bind]; exact CSuppNF.bind hc hk

theorem KSuppNF.ite_pure {Γ : List AT} {t : AT} {P : Env Γ → Prop} (b : Expr KO Γ .bool)
    (hb : ExprOps IsPureE2EOp b) {c d : Comp KO KI Γ t} {R : Env Γ → t.denote → Prop}
    (hc : KS (fun ρ => P ρ ∧ b.eval ρ = true) c R)
    (hd : KS (fun ρ => P ρ ∧ b.eval ρ = false) d R) : KS P (.ite b c d) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_ite_pure S ℓ MP w hw b c d hb]
  exact CSuppNF.ite (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hc)
    (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hd)

theorem KSuppNF.caseOpt_pure {Γ : List AT} {a t : AT} {P : Env Γ → Prop} (e : Expr KO Γ (.opt a))
    (he : ExprOps IsPureE2EOp e) {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t}
    {R : Env Γ → t.denote → Prop} (hn : KS (fun ρ => P ρ ∧ e.eval ρ = none) n R)
    (hs : KS (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) s
      (fun ρ' y => R (envTl ρ') y)) : KS P (.caseOpt e n s) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_caseOpt_pure S ℓ MP w hw e n s he]
  exact CSuppNF.caseOpt (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hn)
    (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hs)

theorem KSuppNF.caseSum_pure {Γ : List AT} {a b t : AT} {P : Env Γ → Prop}
    (e : Expr KO Γ (.sum a b)) (he : ExprOps IsPureE2EOp e) {l : Comp KO KI (a :: Γ) t}
    {r : Comp KO KI (b :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hl : KS (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => R (envTl ρ') y))
    (hr : KS (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => R (envTl ρ') y)) : KS P (.caseSum e l r) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_caseSum_pure S ℓ MP w hw e l r he]
  exact CSuppNF.caseSum (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hl)
    (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hr)

theorem KSuppNF.query_pure {Γ : List AT} {P : Env Γ → Prop} (g : (KI).Tag)
    (e : Expr KO Γ ((KI).dom g)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).cod g).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y, A (.inl (.inr (.inr g))) (e.eval ρ) y → R ρ y) : KS P (.query g e) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_query_pure S ℓ MP w hw g e he]
  exact CSuppNF.query _ _ fun ρ hp y hy => h ρ hp y (pureifyExpr_eval e he ρ ▸ hy)

theorem KSuppNF.ite_nq {Γ : List AT} {t : AT} {P : Env Γ → Prop} (b : Expr KO Γ .bool)
    (hq : qFree KT b = false) {c d : Comp KO KI Γ t} {Rb : Env Γ → Bool → Prop}
    {R : Env Γ → t.denote → Prop} (hb : KES P b Rb)
    (hc : KS (fun ρ => P ρ ∧ Rb ρ true) c R) (hd : KS (fun ρ => P ρ ∧ Rb ρ false) d R) :
    KS P (.ite b c d) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_ite_nq S ℓ MP w hw b c d hq]
  exact CSuppNF.bind hb (CSuppNF.ite (CSuppNF.wk1_v0 hc) (CSuppNF.wk1_v0 hd))

theorem KSuppNF.caseOpt_nq {Γ : List AT} {a t : AT} {P : Env Γ → Prop} (e : Expr KO Γ (.opt a))
    (hq : qFree KT e = false) {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t}
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop} (he : KES P e Re)
    (hn : KS (fun ρ => P ρ ∧ Re ρ none) n R)
    (hs : KS (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) : KS P (.caseOpt e n s) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_caseOpt_nq S ℓ MP w hw e n s hq]
  exact CSuppNF.bind he (CSuppNF.caseOpt (CSuppNF.wk1_v0 hn) (CSuppNF.wkUnder_v0 hs))

theorem KESuppNF.conseq {Γ : List AT} {t : AT} {P P' : Env Γ → Prop} {e : Expr KO Γ t}
    {R R' : Env Γ → t.denote → Prop} (h : KES P e R) (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) : KES P' e R' := KSuppNF.conseq h hP hR

theorem KESuppNF.and {Γ : List AT} {t : AT} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R₁ R₂ : Env Γ → t.denote → Prop} (h₁ : KES P e R₁) (h₂ : KES P e R₂) :
    KES P e (fun ρ y => R₁ ρ y ∧ R₂ ρ y) := KSuppNF.and h₁ h₂

theorem KESuppNF.pure {Γ : List AT} {t : AT} {P : Env Γ → Prop} (e : Expr KO Γ t)
    (hpure : ExprOps IsPureE2EOp e) {R : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) : KES P e R := KSuppNF.ret_pure e hpure h

theorem KESuppNF.ite_nq {Γ : List AT} {t : AT} {P : Env Γ → Prop} (ec : Expr KO Γ .bool)
    (ea eb : Expr KO Γ t) (hq : qFree KT (.ite ec ea eb) = false)
    {Rc : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop} (hc : KES P ec Rc)
    (ha : KES (fun ρ => P ρ ∧ Rc ρ true) ea R) (hb : KES (fun ρ => P ρ ∧ Rc ρ false) eb R) :
    KES P (.ite ec ea eb) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_; rw [lowerKindE_ite_nq S ℓ MP w hw ec ea eb hq]
  exact CSuppNF.bind hc (CSuppNF.ite (CSuppNF.wk1_v0 ha) (CSuppNF.wk1_v0 hb))

theorem KESuppNF.caseOpt_nq {Γ : List AT} {a t : AT} {P : Env Γ → Prop} (ee : Expr KO Γ (.opt a))
    (en : Expr KO Γ t) (es : Expr KO (a :: Γ) t) (hq : qFree KT (.caseOpt ee en es) = false)
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop} (he : KES P ee Re)
    (hn : KES (fun ρ => P ρ ∧ Re ρ none) en R)
    (hs : KES (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) es
      (fun ρ' y => R (envTl ρ') y)) : KES P (.caseOpt ee en es) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_; rw [lowerKindE_caseOpt_nq S ℓ MP w hw ee en es hq]
  exact CSuppNF.bind he (CSuppNF.caseOpt (CSuppNF.wk1_v0 hn) (CSuppNF.wkUnder_v0 hs))

theorem KESuppNF.tabledOp {Γ : List AT} {P : Env Γ → Prop} (o : (KO).Op)
    (ho : (KT o).isSome = true) (a : Expr KO Γ ((KO).dom o))
    (hpost : ExprOps IsPureE2EOp (((KT o).get ho).postE Γ))
    {Ra : Env Γ → ((KO).dom o).denote → Prop} {R : Env Γ → ((KO).cod o).denote → Prop}
    (ha : KES P a Ra)
    (h : ∀ ρ x, P ρ → Ra ρ x → ∀ y, A (kOpTag S ℓ MP w hw o ho) x y →
      R ρ ((((KT o).get ho).postE Γ).eval (.cons y (.cons x ρ)))) :
    KES P (.op o a) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_; rw [lowerKindE_tabledOp S ℓ MP w hw o ho a hpost]
  refine CSuppNF.bind ha
    (CSuppNF.bind (Ra := fun ρ' y => A (kOpTag S ℓ MP w hw o ho) (envHd ρ') y)
      (CSuppNF.query _ _ fun ρ' _ y hy => eval_v0_envHd ρ' ▸ hy)
      (CSuppNF.ret _ fun
        | .cons y (.cons x ρ), hp =>
          (congrArg (R ρ) (pureifyExpr_eval _ hpost _)).mpr (h ρ x hp.1.1 hp.1.2 y hp.2)))

theorem mem_supp_of_qFree {Γ : List AT} {t : AT} {e : Expr KO Γ t} (hq : qFree KT e = true)
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ)) :
    y = e.eval ρ := by
  rw [lowerKindE_pure S ℓ MP w hw e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)] at hy
  rw [eq_of_mem_gsupp_retW A hy, pureifyExpr_eval]

theorem eval_mem_supp_of_qFree {Γ : List AT} {t : AT} {e : Expr KO Γ t} (hq : qFree KT e = true)
    (ρ : Env Γ) :
    e.eval ρ ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ) := by
  rw [lowerKindE_pure S ℓ MP w hw e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)]
  simp [wireEval, gsupp, pureifyExpr_eval]

theorem KESuppNF.of_qFree {Γ : List AT} {t : AT} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} (hq : qFree KT e = true) (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    KES P e R := fun ρ hP _ hy => mem_supp_of_qFree hq hy ▸ h ρ hP

theorem KESuppNF.none {Γ : List AT} {a : AT} {P : Env Γ → Prop}
    {R : Env Γ → (Ty.opt a).denote → Prop} (h : ∀ ρ, P ρ → R ρ Option.none) :
    KES P (.none : Expr _ Γ (.opt a)) R := KESuppNF.of_qFree rfl h

theorem KESuppNF.mem {Γ : List AT} {t : AT} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} (h : KES P e R) {ρ : Env Γ} (hP : P ρ) {y : t.denote}
    (hy : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ)) :
    R ρ y := h ρ hP y hy

private theorem kesupp_unary {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a}
    {e : Expr KO Γ b} {f : a.denote → b.denote} {ef : Expr (atomicPureOps ℓ Pt) (a :: Γ) b}
    {R : Env Γ → b.denote → Prop} (hEval : ∀ ρ, e.eval ρ = f (ea.eval ρ))
    (hEf : ∀ x ρ, ef.eval (.cons x ρ) = f x) (hQF : qFree KT e = qFree KT ea)
    (hNQ : qFree KT e = false → lowerKindE S ℓ MP w hw e = .bind (lowerKindE S ℓ MP w hw ea) (.ret ef))
    (ha : KES P ea (fun ρ x => R ρ (f x))) : KES P e R := by
  by_cases hq : qFree KT e = true
  · intro ρ hP y hy
    rw [mem_supp_of_qFree (A := A) hq hy, hEval]
    exact ha ρ hP _ (eval_mem_supp_of_qFree (hQF ▸ hq) ρ)
  · intro ρ hP y hy
    change y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ) at hy
    rw [hNQ (Bool.eq_false_iff.2 hq)] at hy
    obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy
    rw [eq_of_mem_gsupp_retW A hyx, hEf]; exact ha ρ hP x hx

theorem KESuppNF.some {Γ : List AT} {a : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a}
    {R : Env Γ → (Ty.opt a).denote → Prop} (ha : KES P ea (fun ρ x => R ρ (Option.some x))) :
    KES P (.some ea) R :=
  kesupp_unary (fun _ => rfl) (fun _ _ => rfl) rfl (lowerKindE_some_nq S ℓ MP w hw ea) ha

theorem KESuppNF.fst {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ (.prod a b)}
    {R : Env Γ → a.denote → Prop} (ha : KES P ea (fun ρ x => R ρ x.1)) : KES P (.fst ea) R :=
  kesupp_unary (fun _ => rfl) (fun _ _ => rfl) rfl (lowerKindE_fst_nq S ℓ MP w hw ea) ha

theorem KESuppNF.snd {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ (.prod a b)}
    {R : Env Γ → b.denote → Prop} (ha : KES P ea (fun ρ x => R ρ x.2)) : KES P (.snd ea) R :=
  kesupp_unary (fun _ => rfl) (fun _ _ => rfl) rfl (lowerKindE_snd_nq S ℓ MP w hw ea) ha

theorem KESuppNF.letE {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a}
    {eb : Expr KO (a :: Γ) b} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (ha : KES P ea Ra)
    (hb : KES (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) eb (fun ρ' y => R (envTl ρ') y)) :
    KES P (.letE ea eb) R := by
  by_cases hq : qFree KT (.letE ea eb) = true
  · intro ρ hP y hy; obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    rw [mem_supp_of_qFree (A := A) hq hy]
    exact KESuppNF.mem hb (ρ := .cons (ea.eval ρ) ρ)
      ⟨hP, KESuppNF.mem ha hP (eval_mem_supp_of_qFree hqa ρ)⟩ (eval_mem_supp_of_qFree hqb _)
  · intro ρ hP y hy
    change y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw (.letE ea eb)) ρ) at hy
    rw [lowerKindE_letE_nq S ℓ MP w hw ea eb (Bool.eq_false_iff.2 hq)] at hy
    obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy
    exact KESuppNF.mem hb (ρ := .cons x ρ) ⟨hP, KESuppNF.mem ha hP hx⟩ hyx

theorem KESuppNF.letE_qFreeBody {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a}
    {eb : Expr KO (a :: Γ) b} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (ha : KES P ea Ra) (hqb : qFree KT eb = true) (hb : ∀ ρ x, P ρ → Ra ρ x → R ρ (eb.eval (.cons x ρ))) :
    KES P (.letE ea eb) R :=
  KESuppNF.letE ha (KESuppNF.of_qFree hqb fun | .cons x ρ, ⟨hP, hRa⟩ => hb ρ x hP hRa)

theorem KESuppNF.pair {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a}
    {eb : Expr KO Γ b} {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop}
    {R : Env Γ → (Ty.prod a b).denote → Prop} (ha : KES P ea Ra) (hb : KES P eb Rb)
    (h : ∀ ρ x y, P ρ → Ra ρ x → Rb ρ y → R ρ (x, y)) : KES P (.pair ea eb) R := by
  by_cases hq : qFree KT (.pair ea eb) = true
  · intro ρ hP y hy; obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    rw [mem_supp_of_qFree hq hy]
    exact h ρ _ _ hP (ha ρ hP _ (eval_mem_supp_of_qFree hqa ρ))
      (hb ρ hP _ (eval_mem_supp_of_qFree hqb ρ))
  · refine kESuppNF_iff_cSuppNF.2 ?_; rw [lowerKindE_pair_nq S ℓ MP w hw ea eb (Bool.eq_false_iff.2 hq)]
    exact CSuppNF.bind (kESuppNF_iff_cSuppNF.1 ha)
      (CSuppNF.bind (Ra := fun ρ' y => Rb (envTl ρ') y)
        ((kESuppNF_iff_cSuppNF.1 hb).wk1.conseq (fun _ hp => hp.1) fun _ _ _ h => h)
        (CSuppNF.ret _ fun | .cons y (.cons x ρ), hp => h ρ x y hp.1.1 hp.1.2 hp.2))

theorem KESuppNF.ite {Γ : List AT} {t : AT} {P : Env Γ → Prop} {ec : Expr KO Γ .bool}
    {ea eb : Expr KO Γ t} {Rc : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop}
    (hc : KES P ec Rc) (ha : KES (fun ρ => P ρ ∧ Rc ρ true) ea R)
    (hb : KES (fun ρ => P ρ ∧ Rc ρ false) eb R) : KES P (.ite ec ea eb) R := by
  by_cases hq : qFree KT (.ite ec ea eb) = true
  · intro ρ hP y hy
    obtain ⟨⟨hqc, hqt⟩, hqe⟩ := (Bool.and_eq_true_iff.1 hq).imp Bool.and_eq_true_iff.1 id
    rw [mem_supp_of_qFree hq hy]
    have hRc := hc ρ hP _ (eval_mem_supp_of_qFree hqc ρ)
    cases hce : ec.eval ρ <;> rw [hce] at hRc
    · simpa only [Expr.eval, hce, Bool.false_eq_true, ↓reduceIte] using
        hb ρ ⟨hP, hRc⟩ _ (eval_mem_supp_of_qFree hqe ρ)
    · simpa only [Expr.eval, hce, ↓reduceIte] using
        ha ρ ⟨hP, hRc⟩ _ (eval_mem_supp_of_qFree hqt ρ)
  · exact KESuppNF.ite_nq ec ea eb (Bool.eq_false_iff.2 hq) hc ha hb

theorem KESuppNF.caseOpt {Γ : List AT} {a t : AT} {P : Env Γ → Prop} {ee : Expr KO Γ (.opt a)}
    {en : Expr KO Γ t} {es : Expr KO (a :: Γ) t} {Re : Env Γ → Option a.denote → Prop}
    {R : Env Γ → t.denote → Prop} (he : KES P ee Re) (hn : KES (fun ρ => P ρ ∧ Re ρ Option.none) en R)
    (hs : KES (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (Option.some (envHd ρ'))) es
      (fun ρ' y => R (envTl ρ') y)) : KES P (.caseOpt ee en es) R := by
  by_cases hq : qFree KT (.caseOpt ee en es) = true
  · intro ρ hP y hy
    obtain ⟨⟨hqe, hqn⟩, hqs⟩ := (Bool.and_eq_true_iff.1 hq).imp Bool.and_eq_true_iff.1 id
    rw [mem_supp_of_qFree hq hy]
    have hRe := he ρ hP _ (eval_mem_supp_of_qFree hqe ρ)
    rcases hee : ee.eval ρ with _ | x <;> rw [hee] at hRe
    · simpa only [Expr.eval, hee] using hn ρ ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqn ρ)
    · rw [show (Expr.caseOpt ee en es).eval ρ = es.eval (.cons x ρ) by simp only [Expr.eval, hee]]
      exact hs (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqs _)
  · exact KESuppNF.caseOpt_nq ee en es (Bool.eq_false_iff.2 hq) he hn hs

theorem KSuppNF.ite {Γ : List AT} {t : AT} {P : Env Γ → Prop} {b : Expr KO Γ .bool}
    {c d : Comp KO KI Γ t} {Rb : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop}
    (hb : KES P b Rb) (hc : KS (fun ρ => P ρ ∧ Rb ρ true) c R)
    (hd : KS (fun ρ => P ρ ∧ Rb ρ false) d R) : KS P (.ite b c d) R := by
  by_cases hq : qFree KT b = true
  · exact KSuppNF.ite_pure b (isPureE2EOp_of_qFree (keyIndSpec S) MP b hq)
      (hc.conseq (fun ρ hp => ⟨hp.1, hp.2 ▸ hb ρ hp.1 _ (eval_mem_supp_of_qFree hq ρ)⟩) fun _ _ _ h => h)
      (hd.conseq (fun ρ hp => ⟨hp.1, hp.2 ▸ hb ρ hp.1 _ (eval_mem_supp_of_qFree hq ρ)⟩) fun _ _ _ h => h)
  · exact KSuppNF.ite_nq b (Bool.eq_false_iff.2 hq) hb hc hd

theorem KSuppNF.caseOpt {Γ : List AT} {a t : AT} {P : Env Γ → Prop} {e : Expr KO Γ (.opt a)}
    {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t} {Re : Env Γ → Option a.denote → Prop}
    {R : Env Γ → t.denote → Prop} (he : KES P e Re) (hn : KS (fun ρ => P ρ ∧ Re ρ none) n R)
    (hs : KS (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) : KS P (.caseOpt e n s) R := by
  by_cases hq : qFree KT e = true
  · exact KSuppNF.caseOpt_pure e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)
      (hn.conseq (fun ρ hp => ⟨hp.1, hp.2 ▸ he ρ hp.1 _ (eval_mem_supp_of_qFree hq ρ)⟩) fun _ _ _ h => h)
      (hs.conseq (fun ρ' hp => ⟨hp.1, hp.2 ▸ he (envTl ρ') hp.1 _ (eval_mem_supp_of_qFree hq (envTl ρ'))⟩)
        fun _ _ _ h => h)
  · exact KSuppNF.caseOpt_nq e (Bool.eq_false_iff.2 hq) he hn hs

theorem KSuppNF.renComp {Γ Δ : List AT} {t : AT} (f : ∀ {u}, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {c : Comp KO KI Γ t}
    {R : Env Γ → t.denote → Prop} {R' : Env Δ → t.denote → Prop} (hc : KS P c R)
    (hpull : ∀ ρ', P' ρ' → ∃ ρ, P ρ ∧ (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧
      ∀ y, R ρ y → R' ρ' y) : KS P' (renComp f c) R' := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [renComp_eq_renameM, lowerKindC_renameM]
  exact CSuppNF.renameM_pull (kSuppNF_iff_cSuppNF.1 hc) (fun ⦃_⦄ v => f v) hpull

theorem KSuppNF.wk1Comp {a b : AT} {Γ : List AT} {P : Env [a] → Prop} {c : Comp KO KI [a] b}
    {R : Env [a] → b.denote → Prop} (hc : KS P c R) :
    KS (fun ρ' : Env (a :: Γ) => P (.cons (envHd ρ') .nil)) (wk1Comp c)
      (fun ρ' y => R (.cons (envHd ρ') .nil) y) :=
  KSuppNF.renComp wk1Ren hc fun ρ' hp => ⟨_, hp, get_wk1Ren ρ', fun _ h => h⟩

theorem KSuppNF.lift_wk1Comp {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {P1 : Env [liftTy (Pt := Pt) a] → Prop}
    {R1 : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    (hc : KS P1 (liftE2ECoinComp KI rfl c) R1) :
    KS (fun ρ' : Env (liftCtx (Pt := Pt) (a :: Γ)) => P1 (.cons (envHd ρ') .nil))
      (liftE2ECoinComp KI rfl (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp (Γ := Γ) c))
      (fun ρ' y => R1 (.cons (envHd ρ') .nil) y) := by
  rw [liftE2ECoinComp_wk1Comp _ rfl c]; exact KSuppNF.wk1Comp hc

theorem KSuppNF.appLiftC {a b : Ty (e2eSig ℓ)} {Γ : List AT} {P : Env Γ → Prop}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {argE : Expr KO Γ (liftTy (Pt := Pt) a)} {Ra : Env Γ → (liftTy (Pt := Pt) a).denote → Prop}
    {Rb : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {R : Env Γ → (liftTy (Pt := Pt) b).denote → Prop}
    (harg : KS P (.ret argE) Ra)
    (hc : KS (fun ρ1 => ∃ ρ, P ρ ∧ Ra ρ (envHd ρ1)) (liftE2ECoinComp KI rfl c) Rb)
    (hq : ∀ ρ x y, P ρ → Ra ρ x → Rb (.cons x .nil) y → R ρ y) :
    KS P (appLiftC KI rfl c argE) R :=
  KSuppNF.bind harg fun
    | .cons x ρ, hp, y, hy =>
      hq ρ x y hp.1 hp.2 (KSuppNF.wk1Comp (Γ := Γ) hc (.cons x ρ) ⟨ρ, hp.1, hp.2⟩ y hy)

theorem KESuppNF.tabledOp_ans [Inhabited Pt] [Zero Pt] {cap : ℕ} (hWin : RAMWordWindow w)
    {Γ : List AT} {P : Env Γ → Prop} (o : (KO).Op) (ho : (KT o).isSome = true)
    (a : Expr KO Γ ((KO).dom o)) (hpost : ExprOps IsPureE2EOp (((KT o).get ho).postE Γ))
    {Ra : Env Γ → ((KO).dom o).denote → Prop} {R : Env Γ → ((KO).cod o).denote → Prop}
    (ha : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P a Ra)
    (h : ∀ ρ x, P ρ → Ra ρ x → ∀ y,
      (isNonHmacE2EOp o = true →
        (layEnc (aEnc ℓ Pt)
            (sLay ℓ Pt ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
              (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y).length ≤ e2eOpGuardCap ℓ o ∧
        Sat (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
          (ofCapAndNat (e2eOpGuardCap ℓ o) 0
            ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))) y) →
      R ρ ((((KT o).get ho).postE Γ).eval (.cons y (.cons x ρ)))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P (.op o a) R :=
  KESuppNF.tabledOp (hw := hwPos hWin) o ho a hpost ha fun ρ x hP hRa y hA =>
    h ρ x hP hRa y fun hnh => compKindAnsPred_sat_op MP hWin o ho hnh x y hA

theorem KSuppNF.query_keyInd {cap : ℕ} {Γ : List AT} {P : Env Γ → Prop}
    (e : Expr KO Γ ((KI).dom .keyInd)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).cod .keyInd).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y, (BitCodec.encode (keyIndRdec y)).length ≤ cap → R ρ y) :
    KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) P
      (Comp.query (I := KI) .keyInd e) R :=
  KSuppNF.query_pure .keyInd e he fun ρ hp y hA => by
    dsimp only [compKindAnsPred] at hA
    exact h ρ hp y ((shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA)
end Kind

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
