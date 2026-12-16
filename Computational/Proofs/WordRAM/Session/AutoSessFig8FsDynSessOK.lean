/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.ReductionDsl.CostAlg.Work  -- proof-setup: allow-public-import exprWork appears in exported zero-work lemmas
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import GsuppFiniteAll appears in exported zero-work liftReE lemma
public import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE  -- proof-setup: allow-public-import liftReC, liftReE, SessOK appear in exported signatures and tactics
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Shared `SessOK` Pure-Expression & `PureAuxBundle` Proof Automation (`AutoSessFig8FsDynSessOK`)

**Not trusted.** Reusable shard-internal engine providing:
- §1. Structural `exprHasNoOps` and zero-work `SessOK` lemmas.
- §2. Shared deterministic `liftReE_*_eq` & `liftReE_v0..v5` combinators.
- §3. `cpaE` / `cpaC` monadic `SessOK` combinators & trivial-postcondition structural engine.
- §4. Zero-work `liftReE` exact evaluation (`sessOK_liftReE_zero_with_eval`).
- §5. Head-dispatched Lean 4 `elab` tactics for `compilePureAuxComp` / `compilePureAuxExpr`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig
  anyML consumeFirstML findML foldML iterM mapML)

namespace Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReC_caseOpt liftReC_caseSum
  liftReC_compilePureAuxComp_query liftReC_compilePureAuxComp_sample liftReC_ite liftReE_add
  liftReE_and liftReE_anyB liftReE_appendL liftReE_bool liftReE_caseOpt liftReE_caseSum
  liftReE_compilePureAuxExpr_op liftReE_cons liftReE_divK liftReE_eqN liftReE_findB liftReE_foldrB
  liftReE_fst liftReE_inl liftReE_inr liftReE_ite_u liftReE_len liftReE_letE liftReE_lt
  liftReE_modK liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_of_qFree liftReE_pair
  liftReE_snd liftReE_some liftReE_sub liftReE_take liftReE_tconst liftReE_tget liftReE_tset
  liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8Compile (ansOK_sessPt_simAdv dropSamplePtC_eval
  inlOpsE ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReE)

/-! ## §0. Small `Fits`, `Env`, & `SessOK` utility lemmas -/

theorem fits_zero {w : ℕ} : Fits w 0 := Nat.two_pow_pos w
theorem fits_one {w : ℕ} (hw0 : 0 < w) : Fits w 1 := Nat.one_lt_two_pow hw0.ne'
theorem fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb
theorem fits_small_of_hw64 {w k : ℕ} (hw : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hw)

@[simp] theorem get_auxVar_cons {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    (f : S₁.Base → Ty (atomicSig ℓ Pt)) (auxT : Ty (atomicSig ℓ Pt))
    {Γ : List (Ty S₁)} {t : Ty S₁} (ρ : Env (mapCtx f auxT (t :: Γ))) :
    ρ.get (auxVar f auxT (t :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by cases ρ; rfl

theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

theorem env_get_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

theorem env_get_auxVar_tl {S₁ S₂ : Sig} {f : S₁.Base → Ty S₂} {auxT : Ty S₂}
    {a : Ty S₁} {Γ : List (Ty S₁)} (ρ : Env (mapCtx f auxT (a :: Γ))) :
    (envTl ρ).get (auxVar f auxT Γ) = ρ.get (auxVar f auxT (a :: Γ)) := by
  rcases ρ with _ | ⟨_, _⟩; rfl

theorem sessOK_le {S : Sig} {O : Ops S} {ι : Type} {TSpec : OracleSpec ι}
    {I : Iface S TSpec} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (hB : B ≤ B') (h : SessOK w enc A Wd P cm Q B) : SessOK w enc A Wd P cm Q B' :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

/-! ## §1. Structural `exprHasNoOps` & Zero-Work Lemmas -/

/-- Decidable predicate: `e` contains **no** `.op` nodes. -/
@[expose] def exprHasNoOps {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprHasNoOps a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      exprHasNoOps a && exprHasNoOps b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => exprHasNoOps c && exprHasNoOps a && exprHasNoOps b

theorem loopX_zero {α : Type} (K : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs.take K, f x = 0) : loopX K xs f = 0 := by
  unfold loopX; generalize hxs : xs.take K = ys
  have hf' : ∀ x ∈ ys, f x = 0 := hxs ▸ hf
  clear hxs hf
  induction ys with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, hf' x List.mem_cons_self,
        ih fun y hy => hf' y (List.mem_cons_of_mem x hy)]

theorem foldrX_zero {α β : Type} (f : α → β → β) (g : α → β → ℕ)
    (hg : ∀ x acc, g x acc = 0) : ∀ (xs : List α) (z : β), foldrX f g xs z = 0
  | [], _ => rfl
  | x :: xs, z => by dsimp only [foldrX]; rw [hg, foldrX_zero f g hg xs z]

theorem exprWork_zero_of_hasNoOps {S : Sig} {O : Ops S}
    (opX : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (ρ : Env Γ) (h : exprHasNoOps e = true) : exprWork opX e ρ = 0 := by
  induction e with
  | caseOpt c _ _ ihc ihn ihs =>
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, ihc ρ h.1.1, Nat.zero_add]
      cases c.eval ρ with | none => exact ihn ρ h.1.2 | some x => exact ihs (.cons x ρ) h.2
  | caseSum c _ _ ihc ihl ihr =>
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, ihc ρ h.1.1, Nat.zero_add]
      cases c.eval ρ with | inl x => exact ihl (.cons x ρ) h.1.2 | inr y => exact ihr (.cons y ρ) h.2
  | findB K l _ ihl ihp | anyB K l _ ihl ihp | mapB K l _ ihl ihp =>
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, ihl ρ h.1, Nat.zero_add]
      exact loopX_zero K (l.eval ρ) fun x _ => ihp (.cons x ρ) h.2
  | foldrB K l z _ ihl ihz ihf =>
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, ihl ρ h.1.1, ihz ρ h.1.2, Nat.zero_add]
      exact foldrX_zero _ _ (fun x acc => ihf (.cons x (.cons acc ρ)) h.2) ((l.eval ρ).take K) (z.eval ρ)
  | _ => simp_all [exprHasNoOps, exprWork]

theorem compilePureAuxExpr_hasNoOps {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {W : OracleSpec ι} {I₁ : Iface S₁ W} {I₂ : Iface S₂ W} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)} {t : Ty S₁}
    (e : Expr O₁ Γ t) (h : exprHasNoOps e = true) : exprHasNoOps (compilePureAuxExpr M e) = true := by
  induction e <;> simp_all [exprHasNoOps, compilePureAuxExpr]

theorem liftQFree_of_hasNoOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (h : exprHasNoOps e = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam e := by
  induction e <;> simp_all [exprHasNoOps, LiftQFree, liftReX, inlOpsE, qFree]

/-! ## §2. Shared `liftReE` / `cpaC` / `cpaE` Combinators & Structural CPA Engine -/

section CpaDefs

variable {S₁ : Sig} {O₁ : Ops S₁} {ιW : Type} {W : OracleSpec ιW} {I₁ : Iface S₁ (unifSpec + W)}

/-- Tight syntactic dynamic-cost budget for `compilePureAuxExpr M e` (takes `max` across branches). -/
@[expose, reducible] def cpaExprBud (opB : O₁.Op → ℕ) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Expr O₁ Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .mulK _ a => cpaExprBud opB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => cpaExprBud opB a + cpaExprBud opB b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      cpaExprBud opB c + max (cpaExprBud opB a) (cpaExprBud opB b)
  | _, _, .tset m i a => cpaExprBud opB m + cpaExprBud opB i + cpaExprBud opB a
  | _, _, .op o a => cpaExprBud opB a + opB o
  | _, _, .findB Kc l p | _, _, .anyB Kc l p | _, _, .mapB Kc l p =>
      cpaExprBud opB l + Kc * cpaExprBud opB p
  | _, _, .foldrB Kc l z f => cpaExprBud opB l + cpaExprBud opB z + Kc * cpaExprBud opB f

/-- Syntactic `Fits w` and op-certificate side conditions for `cpaExpr_ok_triv`. -/
@[expose, reducible] def cpaExprSafe (w : ℕ) (opP : O₁.Op → Prop) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Expr O₁ Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => True
  | _, _, .nat n => Fits w n
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => cpaExprSafe w opP a
  | _, _, .divK k a | _, _, .modK k a => Fits w k ∧ cpaExprSafe w opP a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      cpaExprSafe w opP a ∧ cpaExprSafe w opP b
  | _, _, .appendL Kc a b => Fits w Kc ∧ cpaExprSafe w opP a ∧ cpaExprSafe w opP b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      cpaExprSafe w opP c ∧ cpaExprSafe w opP a ∧ cpaExprSafe w opP b
  | _, _, .op o a => opP o ∧ cpaExprSafe w opP a
  | _, _, .findB Kc l p | _, _, .anyB Kc l p => Fits w Kc ∧ cpaExprSafe w opP l ∧ cpaExprSafe w opP p
  | _, _, .foldrB Kc l z f =>
      Fits w Kc ∧ Fits w (Kc + 1) ∧ cpaExprSafe w opP l ∧ cpaExprSafe w opP z ∧ cpaExprSafe w opP f
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .mapB _ _ _ => False

/-- Tight syntactic dynamic-cost budget for `compilePureAuxComp M c` (takes `max` across branches). -/
@[expose, reducible] def cpaCompBud (opB : O₁.Op → ℕ) (qryB : I₁.Tag → ℕ) (smpB : I₁.smp.Samp → ℕ) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Comp O₁ I₁ Γ t → ℕ
  | _, _, .ret e => cpaExprBud opB e
  | _, _, .sample s e => cpaExprBud opB e + smpB s
  | _, _, .query g e => cpaExprBud opB e + qryB g
  | _, _, .bind c k => cpaCompBud opB qryB smpB c + cpaCompBud opB qryB smpB k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      cpaExprBud opB b + max (cpaCompBud opB qryB smpB c) (cpaCompBud opB qryB smpB d)
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => 0

/-- Syntactic `Fits w` and op/query/sample-certificate side conditions for `cpaComp_ok_triv`. -/
@[expose, reducible] def cpaCompSafe (w : ℕ) (opP : O₁.Op → Prop) (qryP : I₁.Tag → Prop)
    (smpP : I₁.smp.Samp → Prop) : {Γ : List (Ty S₁)} → {t : Ty S₁} → Comp O₁ I₁ Γ t → Prop
  | _, _, .ret e => cpaExprSafe w opP e
  | _, _, .sample s e => smpP s ∧ cpaExprSafe w opP e
  | _, _, .query g e => qryP g ∧ cpaExprSafe w opP e
  | _, _, .bind c k => cpaCompSafe w opP qryP smpP c ∧ cpaCompSafe w opP qryP smpP k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      cpaExprSafe w opP b ∧ cpaCompSafe w opP qryP smpP c ∧ cpaCompSafe w opP qryP smpP d
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => False

end CpaDefs

section LiftReEZeroCost

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "LRe" e:max => liftReE C K Dh encPt encT decT lam I hw0 e
local notation "LRc" c:max => liftReC C K Dh encPt encT decT lam I hw0 c
local notation "SOK" => SessOK w enc A Wd

theorem liftReE_of_hasNoOps {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} (e : Expr FOps Γ t) (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) : SOK P (LRe e) Q 0 :=
  liftReE_of_qFree e (liftQFree_of_hasNoOps C K Dh encPt encT decT lam e hno) hfits hpost
    (fun ρ _ _ => le_of_eq (exprWork_zero_of_hasNoOps _ e ρ hno))

theorem liftReE_cpa_noOp {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)}
    {auxT : Ty (atomicSig ℓ Pt)} (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ FOps I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (e : Expr O₁ Γ t) (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SOK P (LRe (compilePureAuxExpr M e)) Q 0 :=
  liftReE_of_hasNoOps (compilePureAuxExpr M e) (compilePureAuxExpr_hasNoOps M e hno) hfits hpost

/-! ### Deterministic `liftReE_*_eq` & `liftReE_v0..v5` combinators -/

theorem liftReE_fst_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t₁.denote × t₂.denote} {B : ℕ} {a : Expr FOps Γ (.prod t₁ t₂)}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) B) : SOK P (LRe (.fst a)) (fun ρ y => y = (f ρ).1) B :=
  (liftReE_fst ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_snd_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t₁.denote × t₂.denote} {B : ℕ} {a : Expr FOps Γ (.prod t₁ t₂)}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) B) : SOK P (LRe (.snd a)) (fun ρ y => y = (f ρ).2) B :=
  (liftReE_snd ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_some_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t.denote} {B : ℕ} {a : Expr FOps Γ t}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) B) : SOK P (LRe (.some a)) (fun ρ y => y = some (f ρ)) B :=
  (liftReE_some ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_not_eq {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {f : Env Γ → Bool}
    {B : ℕ} {a : Expr FOps Γ .bool} (ha : SOK P (LRe a) (fun ρ x => x = f ρ) B) :
    SOK P (LRe (.not a)) (fun ρ y => y = !(f ρ)) B :=
  (liftReE_not ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_tconst_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t.denote} {B : ℕ} {a : Expr FOps Γ t}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) B) :
    SOK P (LRe (.tconst a)) (fun ρ y => y = fun _ => f ρ) B :=
  (liftReE_tconst ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_pair_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t₁.denote} {g : Env Γ → t₂.denote} {Ba Bb : ℕ}
    {a : Expr FOps Γ t₁} {b : Expr FOps Γ t₂}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) Ba) (hb : SOK P (LRe b) (fun ρ y => y = g ρ) Bb) :
    SOK P (LRe (.pair a b)) (fun ρ z => z = (f ρ, g ρ)) (Ba + Bb) :=
  (liftReE_pair ha hb).conseq (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ => Prod.ext h1 h2) le_rfl

theorem liftReE_tget_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → (ℕ → t.denote)} {k : Env Γ → ℕ} {Bm Bi : ℕ}
    {m : Expr FOps Γ (.tbl t)} {i : Expr FOps Γ .nat}
    (hm : SOK P (LRe m) (fun ρ x => x = f ρ) Bm) (hi : SOK P (LRe i) (fun ρ x => x = k ρ) Bi) :
    SOK P (LRe (.tget m i)) (fun ρ y => y = f ρ (k ρ)) (Bm + Bi) :=
  (liftReE_tget hm hi).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_tset_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → (ℕ → t.denote)} {k : Env Γ → ℕ} {v : Env Γ → t.denote}
    {Bm Bi Ba : ℕ} {m : Expr FOps Γ (.tbl t)} {i : Expr FOps Γ .nat} {a : Expr FOps Γ t}
    (hm : SOK P (LRe m) (fun ρ x => x = f ρ) Bm) (hi : SOK P (LRe i) (fun ρ x => x = k ρ) Bi)
    (ha : SOK P (LRe a) (fun ρ x => x = v ρ) Ba) :
    SOK P (LRe (.tset m i a)) (fun ρ g => g = fun j => if j = k ρ then v ρ else f ρ j) (Bm + Bi + Ba) :=
  (liftReE_tset hm hi ha).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, _, h1, h2, h3, hy⟩ => by rw [hy, h1, h2, h3]) le_rfl

theorem liftReE_lt_eq {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {f g : Env Γ → ℕ}
    {Ba Bb : ℕ} {a b : Expr FOps Γ .nat}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) Ba) (hb : SOK P (LRe b) (fun ρ x => x = g ρ) Bb) :
    SOK P (LRe (.lt a b)) (fun ρ y => y = decide (f ρ < g ρ)) (Ba + Bb) :=
  (liftReE_lt ha hb).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_eqN_eq {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {f g : Env Γ → ℕ}
    {Ba Bb : ℕ} {a b : Expr FOps Γ .nat}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) Ba) (hb : SOK P (LRe b) (fun ρ x => x = g ρ) Bb) :
    SOK P (LRe (.eqN a b)) (fun ρ y => y = decide (f ρ = g ρ)) (Ba + Bb) :=
  (liftReE_eqN ha hb).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_and_eq {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {f g : Env Γ → Bool}
    {Ba Bb : ℕ} {a b : Expr FOps Γ .bool}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) Ba) (hb : SOK P (LRe b) (fun ρ x => x = g ρ) Bb) :
    SOK P (LRe (.and a b)) (fun ρ y => y = (f ρ && g ρ)) (Ba + Bb) :=
  (liftReE_and ha hb).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_add_eq {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {f g : Env Γ → ℕ}
    {Ba Bb : ℕ} {a b : Expr FOps Γ .nat}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) Ba) (hb : SOK P (LRe b) (fun ρ x => x = g ρ) Bb)
    (hfit : ∀ ρ, P ρ → Fits w (f ρ + g ρ)) :
    SOK P (LRe (.add a b)) (fun ρ y => y = f ρ + g ρ) (Ba + Bb) :=
  (liftReE_add ha hb (fun ρ _ _ hp h1 h2 => by rw [h1, h2]; exact hfit ρ hp)).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_sub_eq {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {f g : Env Γ → ℕ}
    {Ba Bb : ℕ} {a b : Expr FOps Γ .nat}
    (ha : SOK P (LRe a) (fun ρ x => x = f ρ) Ba) (hb : SOK P (LRe b) (fun ρ x => x = g ρ) Bb) :
    SOK P (LRe (.sub a b)) (fun ρ y => y = f ρ - g ρ) (Ba + Bb) :=
  (liftReE_sub ha hb).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_cons_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t.denote} {g : Env Γ → List t.denote} {Bx Bl : ℕ}
    {x : Expr FOps Γ t} {l : Expr FOps Γ (.list t)}
    (hx : SOK P (LRe x) (fun ρ a => a = f ρ) Bx) (hl : SOK P (LRe l) (fun ρ xs => xs = g ρ) Bl)
    (hfit : ∀ ρ, P ρ → Fits w ((g ρ).length + 1)) :
    SOK P (LRe (.cons x l)) (fun ρ ys => ys = f ρ :: g ρ) (Bx + Bl) :=
  (liftReE_cons hx hl (fun ρ ys hp hys => by rw [hys]; exact hfit ρ hp)).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_v0 {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env (t :: Γ) → Prop) : SOK P (LRe (.var .zero)) (fun ρ y => y = envHd ρ) 0 :=
  (liftReE_var P .zero).conseq (fun _ h => h) (fun ρ _ _ hy => by cases ρ; exact hy) le_rfl

theorem liftReE_v1 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: Γ) → Prop) :
    SOK P (LRe (.var (.succ .zero))) (fun ρ y => y = envHd (envTl ρ)) 0 :=
  (liftReE_var P (.succ .zero)).conseq (fun _ h => h)
    (fun ρ _ _ hy => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hy) le_rfl

theorem liftReE_v2 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: t₂ :: Γ) → Prop) :
    SOK P (LRe (.var (.succ (.succ .zero)))) (fun ρ y => y = envHd (envTl (envTl ρ))) 0 :=
  (liftReE_var P (.succ (.succ .zero))).conseq (fun _ h => h)
    (fun ρ _ _ hy => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hy) le_rfl

theorem liftReE_v3 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ t₂ t₃ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: t₂ :: t₃ :: Γ) → Prop) :
    SOK P (LRe (.var (.succ (.succ (.succ .zero)))))
      (fun ρ y => y = envHd (envTl (envTl (envTl ρ)))) 0 :=
  (liftReE_var P (.succ (.succ (.succ .zero)))).conseq (fun _ h => h)
    (fun ρ _ _ hy => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hy) le_rfl

theorem liftReE_v4 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ t₂ t₃ t₄ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: t₂ :: t₃ :: t₄ :: Γ) → Prop) :
    SOK P (LRe (.var (.succ (.succ (.succ (.succ .zero))))))
      (fun ρ y => y = envHd (envTl (envTl (envTl (envTl ρ))))) 0 :=
  (liftReE_var P (.succ (.succ (.succ (.succ .zero))))).conseq (fun _ h => h)
    (fun ρ _ _ hy => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hy) le_rfl

theorem liftReE_v5 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ t₂ t₃ t₄ t₅ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: t₂ :: t₃ :: t₄ :: t₅ :: Γ) → Prop) :
    SOK P (LRe (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (fun ρ y => y = envHd (envTl (envTl (envTl (envTl (envTl ρ)))))) 0 :=
  (liftReE_var P (.succ (.succ (.succ (.succ (.succ .zero)))))).conseq (fun _ h => h)
    (fun ρ _ _ hy => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩; exact hy) le_rfl

/-! ### `compilePureAuxComp` / `compilePureAuxExpr` combinators & CPA engine -/

section CpaCombinators

variable {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}

local notation "PAB" => PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ FOps I₁ (withAtomicSmp I) auxT

theorem cpaC_ret (M : PAB) {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {B : ℕ} {e : Expr O₁ Γ t}
    (he : SOK P (LRe (compilePureAuxExpr M e)) Q B) : SOK P (LRc (compilePureAuxComp M (.ret e))) Q B :=
  he

theorem cpaC_bind (M : PAB) {Γ : List (Ty S₁)} {a b : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Bc Bk : ℕ} {c : Comp O₁ I₁ Γ a} {k : Comp O₁ I₁ (a :: Γ) b}
    (hc : SOK P (LRc (compilePureAuxComp M c)) Qa Bc)
    (hk : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (LRc (compilePureAuxComp M k)) (fun ρ' y => Q (envTl ρ') y) Bk) :
    SOK P (LRc (compilePureAuxComp M (.bind c k))) Q (Bc + Bk) := by
  change SOK P (LRc (.bind (compilePureAuxComp M c) (compilePureAuxComp M k))) Q (Bc + Bk)
  rw [liftReC_bind]; exact SessOK.bind hc hk

theorem cpaC_ite (M : PAB) {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Bb Bbody : ℕ} {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t}
    (hb : SOK P (LRe (compilePureAuxExpr M b)) Qb Bb)
    (hc : SOK (fun ρ => P ρ ∧ Qb ρ true) (LRc (compilePureAuxComp M c)) Q Bbody)
    (hd : SOK (fun ρ => P ρ ∧ Qb ρ false) (LRc (compilePureAuxComp M d)) Q Bbody) :
    SOK P (LRc (compilePureAuxComp M (.ite b c d))) Q (Bb + Bbody) :=
  liftReC_ite hb hc hd

theorem cpaC_caseOpt (M : PAB) {Γ : List (Ty S₁)} {a t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort a).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bbody : ℕ} {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    (he : SOK P (LRe (compilePureAuxExpr M e)) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (LRc (compilePureAuxComp M n)) Q Bbody)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (LRc (compilePureAuxComp M s)) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOK P (LRc (compilePureAuxComp M (.caseOpt e n s))) Q (Be + Bbody) :=
  liftReC_caseOpt he hSome hn hs

theorem cpaC_caseSum (M : PAB) {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → ((mapTy M.fSort a).denote ⊕ (mapTy M.fSort b).denote) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bbody : ℕ} {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    (he : SOK P (LRe (compilePureAuxExpr M e)) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x) (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (LRc (compilePureAuxComp M l)) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (LRc (compilePureAuxComp M r)) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SOK P (LRc (compilePureAuxComp M (.caseSum e l r))) Q (Be + Bbody) :=
  liftReC_caseSum he hInl hInr hl hr

theorem cpaC_ite_max (M : PAB) {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} {Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Bb Bc Bd : ℕ} {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t}
    (hb : SOK P (LRe (compilePureAuxExpr M b)) Qb Bb)
    (hc : SOK (fun ρ => P ρ ∧ Qb ρ true) (LRc (compilePureAuxComp M c)) Q Bc)
    (hd : SOK (fun ρ => P ρ ∧ Qb ρ false) (LRc (compilePureAuxComp M d)) Q Bd) :
    SOK P (LRc (compilePureAuxComp M (.ite b c d))) Q (Bb + max Bc Bd) :=
  cpaC_ite M hb (sessOK_le (Nat.le_max_left _ _) hc) (sessOK_le (Nat.le_max_right _ _) hd)

theorem cpaC_caseOpt_max (M : PAB) {Γ : List (Ty S₁)} {a t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort a).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bn Bs : ℕ} {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    (he : SOK P (LRe (compilePureAuxExpr M e)) Qe Be) (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (LRc (compilePureAuxComp M n)) Q Bn)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (LRc (compilePureAuxComp M s)) (fun ρ' y => Q (envTl ρ') y) Bs) :
    SOK P (LRc (compilePureAuxComp M (.caseOpt e n s))) Q (Be + max Bn Bs) :=
  cpaC_caseOpt M he hSome (sessOK_le (Nat.le_max_left _ _) hn) (sessOK_le (Nat.le_max_right _ _) hs)

theorem cpaC_caseSum_max (M : PAB) {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → ((mapTy M.fSort a).denote ⊕ (mapTy M.fSort b).denote) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bl Br : ℕ} {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    (he : SOK P (LRe (compilePureAuxExpr M e)) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x) (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (LRc (compilePureAuxComp M l)) (fun ρ' z => Q (envTl ρ') z) Bl)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (LRc (compilePureAuxComp M r)) (fun ρ' z => Q (envTl ρ') z) Br) :
    SOK P (LRc (compilePureAuxComp M (.caseSum e l r))) Q (Be + max Bl Br) :=
  cpaC_caseSum M he hInl hInr (sessOK_le (Nat.le_max_left _ _) hl) (sessOK_le (Nat.le_max_right _ _) hr)

theorem cpaC_ite_u (M : PAB) {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Bb Bc Bd : ℕ} {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t}
    (hb : SOK P (LRe (compilePureAuxExpr M b)) (fun _ _ => True) Bb)
    (hc : SOK P (LRc (compilePureAuxComp M c)) Q Bc) (hd : SOK P (LRc (compilePureAuxComp M d)) Q Bd) :
    SOK P (LRc (compilePureAuxComp M (.ite b c d))) Q (Bb + max Bc Bd) :=
  cpaC_ite_max M hb (hc.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hd.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)

theorem cpaC_caseOpt_u (M : PAB) {Γ : List (Ty S₁)} {a t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bn Bs : ℕ} {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    (he : SOK P (LRe (compilePureAuxExpr M e)) (fun _ _ => True) Be)
    (hn : SOK P (LRc (compilePureAuxComp M n)) Q Bn)
    (hs : SOK (fun ρ' => P (envTl ρ')) (LRc (compilePureAuxComp M s)) (fun ρ' y => Q (envTl ρ') y) Bs) :
    SOK P (LRc (compilePureAuxComp M (.caseOpt e n s))) Q (Be + max Bn Bs) :=
  cpaC_caseOpt_max M (Qa := fun _ _ => True) he (fun _ _ _ _ => trivial)
    (hn.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hs.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)

theorem cpaE_letE (M : PAB) {Γ : List (Ty S₁)} {a b : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Ba Bb : ℕ} {e₁ : Expr O₁ Γ a} {e₂ : Expr O₁ (a :: Γ) b}
    (h₁ : SOK P (LRe (compilePureAuxExpr M e₁)) Qa Ba)
    (h₂ : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (LRe (compilePureAuxExpr M e₂)) (fun ρ' y => Q (envTl ρ') y) Bb) :
    SOK P (LRe (compilePureAuxExpr M (.letE e₁ e₂))) Q (Ba + Bb) := liftReE_letE h₁ h₂

theorem cpaE_pair (M : PAB) {Γ : List (Ty S₁)} {a b : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Ba Bb : ℕ} {e₁ : Expr O₁ Γ a} {e₂ : Expr O₁ Γ b}
    (h₁ : SOK P (LRe (compilePureAuxExpr M e₁)) Qa Ba)
    (h₂ : SOK P (LRe (compilePureAuxExpr M e₂)) Qb Bb) :
    SOK P (LRe (compilePureAuxExpr M (.pair e₁ e₂))) (fun ρ y => Qa ρ y.1 ∧ Qb ρ y.2) (Ba + Bb) :=
  liftReE_pair h₁ h₂

theorem cpaE_some (M : PAB) {Γ : List (Ty S₁)} {a : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop} {Ba : ℕ} {e : Expr O₁ Γ a}
    (h : SOK P (LRe (compilePureAuxExpr M e)) Qa Ba) :
    SOK P (LRe (compilePureAuxExpr M (.some e))) (fun ρ y => ∃ x, Qa ρ x ∧ y = some x) Ba :=
  liftReE_some h

theorem cpaE_ite_u (M : PAB) {Γ : List (Ty S₁)} {a : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Bc Bt Bf : ℕ} {c : Expr O₁ Γ .bool} {t f : Expr O₁ Γ a}
    (hc : SOK P (LRe (compilePureAuxExpr M c)) (fun _ _ => True) Bc)
    (ht : SOK P (LRe (compilePureAuxExpr M t)) Q Bt) (hf : SOK P (LRe (compilePureAuxExpr M f)) Q Bf) :
    SOK P (LRe (compilePureAuxExpr M (.ite c t f))) Q (Bc + max Bt Bf) :=
  liftReE_ite_u hc (sessOK_le (Nat.le_max_left _ _) ht) (sessOK_le (Nat.le_max_right _ _) hf)

theorem cpaC_query_triv (M : PAB) {Γ : List (Ty S₁)} (g : I₁.Tag) (e : Expr O₁ Γ (I₁.dom g))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.dom g)).denote → Prop} {Be Bq : ℕ}
    (hqry : SOK (fun _ => True) (LRc (M.queryMacro g)) (fun _ _ => True) Bq)
    (he : SOK P (LRe (compilePureAuxExpr M e)) Qe Be) :
    SOK P (LRc (compilePureAuxComp M (.query g e))) (fun _ _ => True) (Be + Bq) :=
  liftReC_compilePureAuxComp_query (QPre := fun _ _ => True) (QPost := fun _ _ _ => True)
    M g e he hqry (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)

theorem cpaC_sample_triv (M : PAB) {Γ : List (Ty S₁)} (s : I₁.smp.Samp) (e : Expr O₁ Γ (I₁.smp.sDom s))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sDom s)).denote → Prop} {Be Bs : ℕ}
    (hsmp : SOK (fun _ => True) (LRc (M.sampMacro s)) (fun _ _ => True) Bs)
    (he : SOK P (LRe (compilePureAuxExpr M e)) Qe Be) :
    SOK P (LRc (compilePureAuxComp M (.sample s e))) (fun _ _ => True) (Be + Bs) :=
  liftReC_compilePureAuxComp_sample (SPre := fun _ _ => True) (SPost := fun _ _ _ => True)
    M s e he hsmp (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)

private theorem toTriv {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SOK P cm Q B) : SOK P cm (fun _ _ => True) B :=
  h.conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) le_rfl

/-- Structural `SessOK` with trivial postcondition and aux-slot invariant `AuxP`. -/
theorem cpaExpr_ok_aux (M : PAB) (AuxP : auxT.denote → Prop) (opB : O₁.Op → ℕ) (opP : O₁.Op → Prop)
    (hop : ∀ o, opP o → SOK (fun ρ => AuxP (envHd (envTl ρ))) (LRe (M.opMacro o)) (fun _ _ => True) (opB o)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (P : Env (mapCtx M.fSort auxT Γ) → Prop),
      (∀ ρ, P ρ → AuxP (ρ.get (auxVar M.fSort auxT Γ))) → cpaExprSafe w opP e →
      SOK P (LRe (compilePureAuxExpr M e)) (fun _ _ => True) (cpaExprBud opB e) := by
  intro Γ t e
  induction e with
  | var _ => intro P _ _; exact toTriv (liftReE_var P _)
  | unit => intro P _ _; exact toTriv (liftReE_unit P)
  | bool b => intro P _ _; exact toTriv (liftReE_bool P b)
  | nat n => intro P _ hn; exact toTriv (liftReE_nat P n hn)
  | none => intro P _ _; exact toTriv (liftReE_none P)
  | nil => intro P _ _; exact toTriv (liftReE_nil P)
  | not _ ih => intro P haux h; exact toTriv (liftReE_not (ih P haux h))
  | fst _ ih => intro P haux h; exact toTriv (liftReE_fst (ih P haux h))
  | snd _ ih => intro P haux h; exact toTriv (liftReE_snd (ih P haux h))
  | inl _ ih => intro P haux h; exact toTriv (liftReE_inl (ih P haux h))
  | inr _ ih => intro P haux h; exact toTriv (liftReE_inr (ih P haux h))
  | some _ ih => intro P haux h; exact toTriv (liftReE_some (ih P haux h))
  | len _ ih => intro P haux h; exact toTriv (liftReE_len (ih P haux h))
  | tconst _ ih => intro P haux h; exact toTriv (liftReE_tconst (ih P haux h))
  | divK k _ ih => intro P haux h; exact toTriv (liftReE_divK k h.1 (ih P haux h.2))
  | modK k _ ih => intro P haux h; exact toTriv (liftReE_modK k h.1 (ih P haux h.2))
  | sub _ _ iha ihb => intro P haux h; exact toTriv (liftReE_sub (iha P haux h.1) (ihb P haux h.2))
  | lt _ _ iha ihb => intro P haux h; exact toTriv (liftReE_lt (iha P haux h.1) (ihb P haux h.2))
  | eqN _ _ iha ihb => intro P haux h; exact toTriv (liftReE_eqN (iha P haux h.1) (ihb P haux h.2))
  | and _ _ iha ihb => intro P haux h; exact toTriv (liftReE_and (iha P haux h.1) (ihb P haux h.2))
  | pair _ _ iha ihb => intro P haux h; exact toTriv (liftReE_pair (iha P haux h.1) (ihb P haux h.2))
  | take _ _ iha ihb => intro P haux h; exact toTriv (liftReE_take (iha P haux h.1) (ihb P haux h.2))
  | appendL Kc _ _ iha ihb =>
      intro P haux h; exact toTriv (liftReE_appendL Kc h.1 (iha P haux h.2.1) (ihb P haux h.2.2))
  | tget _ _ ihm ihi => intro P haux h; exact toTriv (liftReE_tget (ihm P haux h.1) (ihi P haux h.2))
  | tset _ _ _ ihm ihi iha =>
      intro P haux h; exact toTriv (liftReE_tset (ihm P haux h.1) (ihi P haux h.2.1) (iha P haux h.2.2))
  | letE _ _ iha ihb =>
      intro P haux h
      exact liftReE_letE (iha P haux h.1) (ihb _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2)
  | ite _ _ _ ihc iha ihb =>
      intro P haux h
      exact liftReE_ite_u (ihc P haux h.1)
        (sessOK_le (Nat.le_max_left _ _) (iha P haux h.2.1))
        (sessOK_le (Nat.le_max_right _ _) (ihb P haux h.2.2))
  | caseOpt _ _ _ ihe ihn ihs =>
      intro P haux h
      exact liftReE_caseOpt (Qa := fun _ _ => True) (ihe P haux h.1) (fun _ _ _ _ => trivial)
        (sessOK_le (Nat.le_max_left _ _) (ihn _ (fun ρ hP => haux ρ hP.1) h.2.1))
        (sessOK_le (Nat.le_max_right _ _) (ihs _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2))
  | caseSum _ _ _ ihe ihl ihr =>
      intro P haux h
      exact liftReE_caseSum (Qa := fun _ _ => True) (Qb := fun _ _ => True) (ihe P haux h.1)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
        (sessOK_le (Nat.le_max_left _ _) (ihl _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.1))
        (sessOK_le (Nat.le_max_right _ _) (ihr _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2))
  | op o a iha =>
      intro P haux h
      exact liftReE_compilePureAuxExpr_op (OpPre := fun _ aux => AuxP aux) (OpPost := fun _ _ _ => True)
        M o a (iha P haux h.2)
        ((hop o h.1).conseq (fun ρ hP => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact hP)
          (fun _ _ _ _ => trivial) le_rfl)
        (fun ρ _ hP _ => haux ρ hP) (fun _ _ _ _ _ _ => trivial)
  | findB Kc _ _ ihl ihp =>
      intro P haux h
      exact toTriv (liftReE_findB Kc Kc h.1 (ElemOK := fun _ _ => True)
        ((ihl P haux h.2.1).conseq (fun _ h => h) (fun _ _ _ _ => ⟨List.length_take_le _ _, fun _ _ => trivial⟩) le_rfl)
        (ihp _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2))
  | anyB Kc _ _ ihl ihp =>
      intro P haux h
      exact liftReE_anyB Kc Kc h.1 (ElemOK := fun _ _ => True)
        ((ihl P haux h.2.1).conseq (fun _ h => h) (fun _ _ _ _ => ⟨List.length_take_le _ _, fun _ _ => trivial⟩) le_rfl)
        (ihp _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2)
  | foldrB Kc _ _ _ ihl ihz ihf =>
      intro P haux h
      exact toTriv (liftReE_foldrB Kc h.1 h.2.1 (fun _ _ => True) (fun _ _ _ => True)
        ((ihl P haux h.2.2.1).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
        (ihz P haux h.2.2.2.1)
        (fun _ _ => ihf _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ env_get_auxVar_tl (envTl ρ') ▸
          haux (envTl (envTl ρ')) hP.1) h.2.2.2.2))
  | add _ _ | mulK _ _ | cons _ _ | mapB _ _ _ => intro _ _ h; exact False.elim h

/-- Structural `SessOK` with trivial postcondition and aux-slot invariant `AuxP` on `Comp`. -/
theorem cpaComp_ok_aux (M : PAB) (AuxP : auxT.denote → Prop)
    (opB : O₁.Op → ℕ) (qryB : I₁.Tag → ℕ) (smpB : I₁.smp.Samp → ℕ)
    (opP : O₁.Op → Prop) (qryP : I₁.Tag → Prop) (smpP : I₁.smp.Samp → Prop)
    (hop : ∀ o, opP o → SOK (fun ρ => AuxP (envHd (envTl ρ))) (LRe (M.opMacro o)) (fun _ _ => True) (opB o))
    (hqry : ∀ g, qryP g → SOK (fun ρ => AuxP (envHd (envTl ρ))) (LRc (M.queryMacro g)) (fun _ _ => True) (qryB g))
    (hsmp : ∀ s, smpP s → SOK (fun ρ => AuxP (envHd (envTl ρ))) (LRc (M.sampMacro s)) (fun _ _ => True) (smpB s)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (P : Env (mapCtx M.fSort auxT Γ) → Prop),
      (∀ ρ, P ρ → AuxP (ρ.get (auxVar M.fSort auxT Γ))) → cpaCompSafe w opP qryP smpP c →
      SOK P (LRc (compilePureAuxComp M c)) (fun _ _ => True) (cpaCompBud opB qryB smpB c) := by
  intro Γ t c
  induction c with
  | ret e => intro P haux he; exact cpaExpr_ok_aux M AuxP opB opP hop e P haux he
  | sample s e =>
      intro P haux h
      exact liftReC_compilePureAuxComp_sample (SPre := fun _ aux => AuxP aux) (SPost := fun _ _ _ => True)
        M s e (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.2)
        ((hsmp s h.1).conseq (fun ρ hP => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact hP)
          (fun _ _ _ _ => trivial) le_rfl)
        (fun ρ _ hP _ => haux ρ hP) (fun _ _ _ _ _ _ => trivial)
  | query g e =>
      intro P haux h
      exact liftReC_compilePureAuxComp_query (QPre := fun _ aux => AuxP aux) (QPost := fun _ _ _ => True)
        M g e (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.2)
        ((hqry g h.1).conseq (fun ρ hP => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact hP)
          (fun _ _ _ _ => trivial) le_rfl)
        (fun ρ _ hP _ => haux ρ hP) (fun _ _ _ _ _ _ => trivial)
  | bind _ _ ihc ihk =>
      intro P haux h
      exact cpaC_bind M (ihc P haux h.1) (ihk _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2)
  | ite b _ _ ihc ihd =>
      intro P haux h
      exact cpaC_ite_max M (cpaExpr_ok_aux M AuxP opB opP hop b P haux h.1)
        (ihc _ (fun ρ hP => haux ρ hP.1) h.2.1) (ihd _ (fun ρ hP => haux ρ hP.1) h.2.2)
  | caseOpt e _ _ ihn ihs =>
      intro P haux h
      exact cpaC_caseOpt_max M (Qa := fun _ _ => True) (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.1)
        (fun _ _ _ _ => trivial) (ihn _ (fun ρ hP => haux ρ hP.1) h.2.1)
        (ihs _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2)
  | caseSum e _ _ ihl ihr =>
      intro P haux h
      exact cpaC_caseSum_max M (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.1)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
        (ihl _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.1)
        (ihr _ (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2)
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      intro _ _ h; exact False.elim h

theorem cpaExpr_ok_triv (M : PAB) (opB : O₁.Op → ℕ) (opP : O₁.Op → Prop)
    (hop : ∀ o, opP o → SOK (fun _ => True) (LRe (M.opMacro o)) (fun _ _ => True) (opB o))
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (P : Env (mapCtx M.fSort auxT Γ) → Prop)
    (h : cpaExprSafe w opP e) : SOK P (LRe (compilePureAuxExpr M e)) (fun _ _ => True) (cpaExprBud opB e) :=
  cpaExpr_ok_aux M (fun _ => True) opB opP hop e P (fun _ _ => trivial) h

theorem cpaComp_ok_triv (M : PAB) (opB : O₁.Op → ℕ) (qryB : I₁.Tag → ℕ) (smpB : I₁.smp.Samp → ℕ)
    (opP : O₁.Op → Prop) (qryP : I₁.Tag → Prop) (smpP : I₁.smp.Samp → Prop)
    (hop : ∀ o, opP o → SOK (fun _ => True) (LRe (M.opMacro o)) (fun _ _ => True) (opB o))
    (hqry : ∀ g, qryP g → SOK (fun _ => True) (LRc (M.queryMacro g)) (fun _ _ => True) (qryB g))
    (hsmp : ∀ s, smpP s → SOK (fun _ => True) (LRc (M.sampMacro s)) (fun _ _ => True) (smpB s))
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (P : Env (mapCtx M.fSort auxT Γ) → Prop)
    (h : cpaCompSafe w opP qryP smpP c) :
    SOK P (LRc (compilePureAuxComp M c)) (fun _ _ => True) (cpaCompBud opB qryB smpB c) :=
  cpaComp_ok_aux M (fun _ => True) opB qryB smpB opP qryP smpP hop hqry hsmp c P (fun _ _ => trivial) h

end CpaCombinators

end LiftReEZeroCost

/-! ## §3. Zero-Work `liftReE` Exact Evaluation (`sessOK_liftReE_zero_with_eval`) -/

section ZeroWorkEval

private theorem iterM_succ_right {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (f : α → m α) : ∀ (k : ℕ) (a : α), iterM f (k + 1) a = iterM f k a >>= f
  | 0, _ => by simp [iterM]
  | k + 1, a => by simp only [iterM, bind_assoc]; exact bind_congr fun x => iterM_succ_right f k x

private theorem foldML_append_singleton {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : α → β → m β) : ∀ (xs : List α) (x : α) (b : β),
      foldML f b (xs ++ [x]) = foldML f b xs >>= f x
  | [], _, _ => by simp [foldML]
  | _ :: xs, x, _ => by simp [foldML, foldML_append_singleton f xs x]

private theorem list_sum_map_eq_zero {α : Type} {f : α → ℕ} :
    ∀ {xs : List α}, (xs.map f).sum = 0 → ∀ x ∈ xs, f x = 0
  | [], _, _, h => nomatch h
  | _ :: _, h, x, hx => by
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
      exact (List.mem_cons.mp hx).elim (fun r => r ▸ h.1) (list_sum_map_eq_zero h.2 x)

private theorem sSup_eq_zero_of_bdd {S0 : Set ℕ} (hbdd : BddAbove S0) (h0 : sSup S0 = 0)
    {v : ℕ} (hv : v ∈ S0) : v = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_csSup hbdd hv)

/-- If `dynX A W (reSampC f c) ρ = 0` under positive sampler/query weights, `reSampC f c` and `c`
both evaluate deterministically to `pure v` for the same `v`. -/
theorem wireEval_reSampC_eq_pure_of_dynX_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (A : AnsPred (reSampI I f)) (hfin : GsuppFiniteAll _ A)
    (W : SiteD O (reSampI I f)) (hsPos : ∀ s x, 0 < W.s s x) (hqPos : ∀ g x, 0 < W.q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      dynX A W (reSampC f c) ρ = 0 →
      ∃ v : t.denote, wireEval (reSampC f c) ρ = pure v ∧ c.eval ρ = pure v := by
  intro Γ t c
  induction c with
  | ret e => intro ρ _; exact ⟨e.eval ρ, rfl, rfl⟩
  | sample s e => intro ρ h0; have := hsPos s (e.eval ρ); change exprWork W.f e ρ + W.s s (e.eval ρ) = 0 at h0; omega
  | query g e => intro ρ h0; have := hqPos g (e.eval ρ); change exprWork W.f e ρ + W.q g (e.eval ρ) = 0 at h0; omega
  | bind c k ihc ihk =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0; obtain ⟨hc0, hkSup0⟩ := Nat.add_eq_zero_iff.mp h0
      obtain ⟨x, hxW, hxE⟩ := ihc ρ hc0
      have hxMem : x ∈ gsupp (reSampI I f) A (wireEval (reSampC f c) ρ) := by
        rw [hxW]; simp [gsupp, OptionT.run_pure]
      have hk0 := sSup_eq_zero_of_bdd ((hfin _).image _).bddAbove hkSup0 ⟨x, hxMem, rfl⟩
      obtain ⟨y, hyW, hyE⟩ := ihk (.cons x ρ) hk0
      exact ⟨y, by simp [reSampC, wireEval, hxW, hyW], by simp [Comp.eval, hxE, hyE]⟩
  | ite b _ _ ihc ihd =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0; have hbr := (Nat.add_eq_zero_iff.mp h0).2
      cases hb : b.eval ρ with
      | true => rw [hb] at hbr; obtain ⟨v, hvW, hvE⟩ := ihc ρ hbr; exact ⟨v, by simp [reSampC, wireEval, hb, hvW], by simp [Comp.eval, hb, hvE]⟩
      | false => rw [hb] at hbr; obtain ⟨v, hvW, hvE⟩ := ihd ρ hbr; exact ⟨v, by simp [reSampC, wireEval, hb, hvW], by simp [Comp.eval, hb, hvE]⟩
  | caseOpt e _ _ ihn ihs =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0; have hbr := (Nat.add_eq_zero_iff.mp h0).2
      cases he : e.eval ρ with
      | none => rw [he] at hbr; obtain ⟨v, hvW, hvE⟩ := ihn ρ hbr; exact ⟨v, by simp [reSampC, wireEval, he, hvW], by simp [Comp.eval, he, hvE]⟩
      | some x => rw [he] at hbr; obtain ⟨v, hvW, hvE⟩ := ihs (.cons x ρ) hbr; exact ⟨v, by simp [reSampC, wireEval, he, hvW], by simp [Comp.eval, he, hvE]⟩
  | caseSum e _ _ ihl ihr =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0; have hbr := (Nat.add_eq_zero_iff.mp h0).2
      cases he : e.eval ρ with
      | inl x => rw [he] at hbr; obtain ⟨v, hvW, hvE⟩ := ihl (.cons x ρ) hbr; exact ⟨v, by simp [reSampC, wireEval, he, hvW], by simp [Comp.eval, he, hvE]⟩
      | inr y => rw [he] at hbr; obtain ⟨v, hvW, hvE⟩ := ihr (.cons y ρ) hbr; exact ⟨v, by simp [reSampC, wireEval, he, hvW], by simp [Comp.eval, he, hvE]⟩
  | iter n e body ih =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0; obtain ⟨_, hmul⟩ := Nat.add_eq_zero_iff.mp h0
      cases n with
      | zero => exact ⟨e.eval ρ, rfl, rfl⟩
      | succ m =>
          have hsup0 : sSup {v | ∃ k < m + 1, ∃ a ∈ gsupp (reSampI I f) A
              (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)),
              v = dynX A W (reSampC f body) (.cons a ρ)} = 0 :=
            (Nat.mul_eq_zero.mp hmul).resolve_left (Nat.succ_ne_zero m)
          have hbdd : BddAbove {v | ∃ k < m + 1, ∃ a ∈ gsupp (reSampI I f) A
              (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)),
              v = dynX A W (reSampC f body) (.cons a ρ)} :=
            Set.Finite.bddAbove (Set.Finite.subset ((Set.finite_Iio (m + 1)).biUnion fun k _ =>
              (hfin _).image fun a => dynX A W (reSampC f body) (.cons a ρ))
              fun _ ⟨k, hk, a, ha, hv⟩ => Set.mem_biUnion (x := k) hk ⟨a, ha, hv.symm⟩)
          have hstep : ∀ k ≤ m + 1, ∃ v,
              iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ) = pure v ∧
              iterM (fun a => body.eval (.cons a ρ)) k (e.eval ρ) = pure v := by
            intro k; induction k with
            | zero => intro _; exact ⟨e.eval ρ, rfl, rfl⟩
            | succ k ihk =>
                intro hk; obtain ⟨a, haW, haE⟩ := ihk (Nat.le_of_succ_le hk)
                have haMem : a ∈ gsupp (reSampI I f) A
                    (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)) := by
                  rw [haW]; simp [gsupp, OptionT.run_pure]
                obtain ⟨v, hvW, hvE⟩ := ih (.cons a ρ) (sSup_eq_zero_of_bdd hbdd hsup0 ⟨k, hk, a, haMem, rfl⟩)
                exact ⟨v, by rw [iterM_succ_right, haW, pure_bind, hvW], by rw [iterM_succ_right, haE, pure_bind, hvE]⟩
          exact hstep (m + 1) le_rfl
  | findM _ _ p ih =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0
      have hall := list_sum_map_eq_zero (Nat.add_eq_zero_iff.mp h0).2
      suffices ∀ xs, (∀ x ∈ xs, dynX A W (reSampC f p) (.cons x ρ) = 0) →
          ∃ v, findML (fun x => wireEval (reSampC f p) (.cons x ρ)) xs = pure v ∧
            findML (fun x => p.eval (.cons x ρ)) xs = pure v from this _ hall
      intro xs; induction xs with
      | nil => intro _; exact ⟨none, rfl, rfl⟩
      | cons x xs ihxs =>
          intro hxs; obtain ⟨b, hbW, hbE⟩ := ih (.cons x ρ) (hxs x (by simp))
          cases b with
          | true => exact ⟨some x, by simp [findML, hbW], by simp [findML, hbE]⟩
          | false =>
              obtain ⟨v, hvW, hvE⟩ := ihxs fun y hy => hxs y (by simp [hy])
              exact ⟨v, by simp [findML, hbW, hvW], by simp [findML, hbE, hvE]⟩
  | anyM _ _ p ih =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0
      have hall := list_sum_map_eq_zero (Nat.add_eq_zero_iff.mp h0).2
      suffices ∀ xs, (∀ x ∈ xs, dynX A W (reSampC f p) (.cons x ρ) = 0) →
          ∃ v, anyML (fun x => wireEval (reSampC f p) (.cons x ρ)) xs = pure v ∧
            anyML (fun x => p.eval (.cons x ρ)) xs = pure v from this _ hall
      intro xs; induction xs with
      | nil => intro _; exact ⟨false, rfl, rfl⟩
      | cons x xs ihxs =>
          intro hxs; obtain ⟨b, hbW, hbE⟩ := ih (.cons x ρ) (hxs x (by simp))
          cases b with
          | true => exact ⟨true, by simp [anyML, hbW], by simp [anyML, hbE]⟩
          | false =>
              obtain ⟨v, hvW, hvE⟩ := ihxs fun y hy => hxs y (by simp [hy])
              exact ⟨v, by simp [anyML, hbW, hvW], by simp [anyML, hbE, hvE]⟩
  | mapM _ _ p ih =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0
      have hall := list_sum_map_eq_zero (Nat.add_eq_zero_iff.mp h0).2
      suffices ∀ xs, (∀ x ∈ xs, dynX A W (reSampC f p) (.cons x ρ) = 0) →
          ∃ v, mapML (fun x => wireEval (reSampC f p) (.cons x ρ)) xs = pure v ∧
            mapML (fun x => p.eval (.cons x ρ)) xs = pure v from this _ hall
      intro xs; induction xs with
      | nil => intro _; exact ⟨[], rfl, rfl⟩
      | cons x xs ihxs =>
          intro hxs; obtain ⟨y, hyW, hyE⟩ := ih (.cons x ρ) (hxs x (by simp))
          obtain ⟨ys, hysW, hysE⟩ := ihxs fun z hz => hxs z (by simp [hz])
          exact ⟨y :: ys, by simp [mapML, hyW, hysW], by simp [mapML, hyE, hysE]⟩
  | consumeFirstM _ _ p mk ih =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0
      have hall := list_sum_map_eq_zero (Nat.add_eq_zero_iff.mp h0).2
      suffices ∀ xs, (∀ x ∈ xs, dynX A W (reSampC f p) (.cons x ρ) = 0) →
          ∃ v, consumeFirstML (fun x => wireEval (reSampC f p) (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs = pure v ∧
            consumeFirstML (fun x => p.eval (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs = pure v from
        this _ fun x hx => (Nat.add_eq_zero_iff.mp (hall x hx)).1
      intro xs; induction xs with
      | nil => intro _; exact ⟨(false, []), rfl, rfl⟩
      | cons x xs ihxs =>
          intro hxs; obtain ⟨b, hbW, hbE⟩ := ih (.cons x ρ) (hxs x (by simp))
          cases b with
          | true => exact ⟨(true, mk.eval (.cons x ρ) :: xs), by simp [consumeFirstML, hbW], by simp [consumeFirstML, hbE]⟩
          | false =>
              obtain ⟨r, hrW, hrE⟩ := ihxs fun y hy => hxs y (by simp [hy])
              exact ⟨(r.1, x :: r.2), by simp [consumeFirstML, hbW, hrW], by simp [consumeFirstML, hbE, hrE]⟩
  | foldM K l z g ih =>
      intro ρ h0; dsimp only [reSampC, dynX] at h0; obtain ⟨_, hmul⟩ := Nat.add_eq_zero_iff.mp h0
      cases K with
      | zero => exact ⟨z.eval ρ, by simp [reSampC, wireEval, foldML], by simp [Comp.eval, foldML]⟩
      | succ M =>
          have hsup0 : sSup {v | ∃ k < M + 1, ∃ x ∈ (l.eval ρ).take (M + 1),
              ∃ acc ∈ gsupp (reSampI I f) A
                (foldML (fun x acc => wireEval (reSampC f g) (.cons x (.cons acc ρ)))
                  (z.eval ρ) ((l.eval ρ).take k)),
              v = dynX A W (reSampC f g) (.cons x (.cons acc ρ))} = 0 :=
            (Nat.mul_eq_zero.mp hmul).resolve_left (Nat.succ_ne_zero M)
          have hbdd : BddAbove {v | ∃ k < M + 1, ∃ x ∈ (l.eval ρ).take (M + 1),
              ∃ acc ∈ gsupp (reSampI I f) A
                (foldML (fun x acc => wireEval (reSampC f g) (.cons x (.cons acc ρ)))
                  (z.eval ρ) ((l.eval ρ).take k)),
              v = dynX A W (reSampC f g) (.cons x (.cons acc ρ))} :=
            Set.Finite.bddAbove (Set.Finite.subset ((Set.finite_Iio (M + 1)).biUnion fun k _ =>
              (List.finite_toSet ((l.eval ρ).take (M + 1))).biUnion fun x _ =>
                (hfin _).image fun acc => dynX A W (reSampC f g) (.cons x (.cons acc ρ)))
              fun _ ⟨k, hk, x, hx, acc, hacc, hv⟩ => Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, hv.symm⟩))
          have hstep : ∀ k ≤ M + 1, ∃ acc,
              foldML (fun x acc => wireEval (reSampC f g) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k) = pure acc ∧
              foldML (fun x acc => g.eval (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k) = pure acc := by
            intro k; induction k with
            | zero => intro _; exact ⟨z.eval ρ, rfl, rfl⟩
            | succ k ihk =>
                intro hk; obtain ⟨acc, haccW, haccE⟩ := ihk (Nat.le_of_succ_le hk)
                by_cases hlen : k < (l.eval ρ).length
                · have htake : (l.eval ρ).take (k + 1) = (l.eval ρ).take k ++ [(l.eval ρ)[k]] :=
                    List.take_succ_eq_append_getElem hlen
                  have hxMem : (l.eval ρ)[k] ∈ (l.eval ρ).take (M + 1) :=
                    List.mem_take_iff_getElem.mpr ⟨k, by omega, by simp⟩
                  have haccMem : acc ∈ gsupp (reSampI I f) A
                      (foldML (fun x acc => wireEval (reSampC f g) (.cons x (.cons acc ρ)))
                        (z.eval ρ) ((l.eval ρ).take k)) := by rw [haccW]; simp [gsupp, OptionT.run_pure]
                  obtain ⟨v, hvW, hvE⟩ := ih (.cons (l.eval ρ)[k] (.cons acc ρ))
                    (sSup_eq_zero_of_bdd hbdd hsup0 ⟨k, hk, (l.eval ρ)[k], hxMem, acc, haccMem, rfl⟩)
                  exact ⟨v, by rw [htake, foldML_append_singleton, haccW, pure_bind, hvW],
                    by rw [htake, foldML_append_singleton, haccE, pure_bind, hvE]⟩
                · have htake : (l.eval ρ).take (k + 1) = (l.eval ρ).take k := by
                    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
                  exact ⟨acc, by rw [htake]; exact haccW, by rw [htake]; exact haccE⟩
          exact hstep (M + 1) le_rfl

/-- Strengthens any cost-`0` `liftReE` `SessOK` certificate with `y = e.eval ρ`. -/
theorem sessOK_liftReE_zero_with_eval {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hw0 : 0 < w)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hfin : GsuppFiniteAll _ A) (hsPos : ∀ s x, 0 < Wd.s s x) (hqPos : ∀ g x, 0 < Wd.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {Q : Env Γ → t.denote → Prop}
    (h : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q 0) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e)
      (fun ρ y => Q ρ y ∧ y = e.eval ρ) 0 where
  fits := h.fits
  post ρ hp hρ y hy := by
    refine ⟨h.post ρ hp hρ y hy, ?_⟩
    obtain ⟨v, hvW, hvE⟩ := wireEval_reSampC_eq_pure_of_dynX_zero _ A hfin Wd hsPos hqPos _ ρ
      (Nat.eq_zero_of_le_zero (h.dyn ρ hp hρ))
    have hyV : y = v := by dsimp only [liftReE, LiftReC.liftReC] at hy; rw [hvW] at hy; exact mem_gsupp_pure hy
    have hvE' : (liftE (withAtomicSmp I) (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (liftReX C K Dh encPt encT decT lam e)).eval ρ = pure v :=
      (dropSamplePtC_eval _ _ ρ).symm.trans hvE
    let P_args : CryptoVerification.E2E.RAM.SessPrimArgs ℓ Pt :=
      { C := C, K := K, Dh := Dh, encPt := encPt, encT := encT, decT := decT, lam := lam }
    have hSim := Computational.Proofs.ReductionDsl.OpQuery.simulateQ_liftE_eval
      (ansOK_sessPt_simAdv P_args W I hIU) (liftReX C K Dh encPt encT decT lam e) ρ
    rw [hvE', simulateQ_pure] at hSim
    have hvEq : v = (liftReX C K Dh encPt encT decT lam e).eval ρ := by
      have hsup : v ∈ support (pure ((liftReX C K Dh encPt encT decT lam e).eval ρ) :
          OracleComp (unifSpec + W) t.denote) := by rw [← hSim]; simp
      simpa using hsup
    exact hyV.trans (hvEq.trans (liftReX_eval C K Dh encPt encT decT lam e ρ))
  dyn := h.dyn

end ZeroWorkEval

/-! ## §4. Head-Dispatched Lean 4 Tactics for `compilePureAuxComp` / `compilePureAuxExpr` -/

section CpaTactics

open Lean Meta Elab Tactic

/-- Extract `(I, M, Γ, ast)` from a `SessOK ... (liftReC/E ... I hw0 (compilePureAux* M ast))` goal. -/
meta def extractCpaGoalCtx : TacticM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  if tgt.getAppNumArgs < 4 then throwError "cpa tactic: expected SessOK goal, got {tgt}"
  let cm ← whnfR (tgt.getArg! (tgt.getAppNumArgs - 3))
  let cpaApp := cm.appArg!
  return (cm.appFn!.appFn!.appFn!.appFn!.appArg!,
    cpaApp.appFn!.appFn!.appFn!.appArg!, cpaApp.appFn!.appFn!.appArg!, cpaApp.appArg!)

/-- Extract `(I, M, ast)` from a `SessOK ... (liftReC/E ... I hw0 (compilePureAux* M ast))` goal. -/
meta def extractCpaGoal : TacticM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (iE, mE, _, ast) ← extractCpaGoalCtx; return (iE, mE, ast)

private meta def syn (e : Lean.Expr) : TacticM Term := Term.exprToSyntax e

elab "cpa_bind " qa:term : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| refine cpaC_bind (I := $(← syn iE)) $(← syn mE)
    (c := $(← syn ast.appFn!.appArg!)) (k := $(← syn ast.appArg!)) (Qa := $qa) ?_ ?_))

elab "cpa_ite " qb:term : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| refine cpaC_ite (I := $(← syn iE)) $(← syn mE)
    (b := $(← syn ast.appFn!.appFn!.appArg!)) (c := $(← syn ast.appFn!.appArg!))
    (d := $(← syn ast.appArg!)) (Qb := $qb) ?_ ?_ ?_))

elab "cpa_caseOpt " qe:term " , " qa:term " , " hsome:term : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| refine cpaC_caseOpt (I := $(← syn iE)) $(← syn mE)
    (e := $(← syn ast.appFn!.appFn!.appArg!)) (n := $(← syn ast.appFn!.appArg!))
    (s := $(← syn ast.appArg!)) (Qe := $qe) (Qa := $qa) ?_ $hsome ?_ ?_))

elab "cpa_caseSum " qe:term " , " qa:term " , " qb:term " , " hinl:term " , " hinr:term : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| refine cpaC_caseSum (I := $(← syn iE)) $(← syn mE)
    (e := $(← syn ast.appFn!.appFn!.appArg!)) (l := $(← syn ast.appFn!.appArg!))
    (r := $(← syn ast.appArg!)) (Qe := $qe) (Qa := $qa) (Qb := $qb) ?_ $hinl $hinr ?_ ?_))

elab "cpa_ret" : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaC_ret (I := $(← syn iE)) $(← syn mE) (e := $(← syn ast.appArg!))))

elab "name_P " id:ident : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  if tgt.getAppNumArgs < 4 then throwError "name_P: expected SessOK goal, got {tgt}"
  let pE := tgt.getArg! (tgt.getAppNumArgs - 4)
  let (_, mE, γE, _) ← extractCpaGoalCtx
  let auxE := (← whnf (← inferType mE)).appArg!
  let fSortE ← whnf (← mkProjection mE `fSort)
  evalTactic (← `(tactic| let $id : Env (mapCtx $(← syn fSortE) $(← syn auxE) $(← syn γE)) → Prop := $(← syn pE)))

elab "cpa_bind_a " qa:term : tactic => withMainContext do
  let (iE, mE, γE, ast) ← extractCpaGoalCtx
  evalTactic (← `(tactic| apply cpaC_bind (I := $(← syn iE)) $(← syn mE) (Γ := $(← syn γE))
    (a := $(← syn ast.appFn!.appFn!.appFn!.appArg!)) (c := $(← syn ast.appFn!.appArg!))
    (k := $(← syn ast.appArg!)) (Qa := $qa)))

elab "cpa_ite_a " qb:term : tactic => withMainContext do
  let (iE, mE, γE, ast) ← extractCpaGoalCtx
  evalTactic (← `(tactic| apply cpaC_ite_max (I := $(← syn iE)) $(← syn mE) (Γ := $(← syn γE))
    (b := $(← syn ast.appFn!.appFn!.appArg!)) (c := $(← syn ast.appFn!.appArg!))
    (d := $(← syn ast.appArg!)) (Qb := $qb)))

elab "cpa_caseOpt_a " qe:term " , " qa:term " , " hsome:term : tactic => withMainContext do
  let (iE, mE, γE, ast) ← extractCpaGoalCtx
  evalTactic (← `(tactic| apply cpaC_caseOpt_max (I := $(← syn iE)) $(← syn mE) (Γ := $(← syn γE))
    (a := $(← syn ast.appFn!.appFn!.appFn!.appFn!.appArg!)) (e := $(← syn ast.appFn!.appFn!.appArg!))
    (n := $(← syn ast.appFn!.appArg!)) (s := $(← syn ast.appArg!)) (Qe := $qe) (Qa := $qa) (hSome := $hsome)))

elab "cpa_caseSum_a " qe:term " , " qa:term " , " qb:term " , " hinl:term " , " hinr:term : tactic => withMainContext do
  let (iE, mE, γE, ast) ← extractCpaGoalCtx
  evalTactic (← `(tactic| apply cpaC_caseSum_max (I := $(← syn iE)) $(← syn mE) (Γ := $(← syn γE))
    (a := $(← syn ast.appFn!.appFn!.appFn!.appFn!.appFn!.appArg!))
    (b := $(← syn ast.appFn!.appFn!.appFn!.appFn!.appArg!)) (e := $(← syn ast.appFn!.appFn!.appArg!))
    (l := $(← syn ast.appFn!.appArg!)) (r := $(← syn ast.appArg!))
    (Qe := $qe) (Qa := $qa) (Qb := $qb) (hInl := $hinl) (hInr := $hinr)))

elab "cpa_bind_u" : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaC_bind (I := $(← syn iE)) $(← syn mE)
    (c := $(← syn ast.appFn!.appArg!)) (k := $(← syn ast.appArg!))))

elab "cpa_ite_u" : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaC_ite_u (I := $(← syn iE)) $(← syn mE)
    (b := $(← syn ast.appFn!.appFn!.appArg!)) (c := $(← syn ast.appFn!.appArg!)) (d := $(← syn ast.appArg!))))

elab "cpa_caseOpt_u" : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaC_caseOpt_u (I := $(← syn iE)) $(← syn mE)
    (e := $(← syn ast.appFn!.appFn!.appArg!)) (n := $(← syn ast.appFn!.appArg!)) (s := $(← syn ast.appArg!))))

elab "cpa_triv_expr " opB:term:max opP:term:max hop:term:max : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaExpr_ok_triv (I := $(← syn iE)) $(← syn mE) $opB $opP $hop $(← syn ast)))

elab "cpa_aux_expr " auxP:term:max opB:term:max opP:term:max hop:term:max : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaExpr_ok_aux (I := $(← syn iE)) $(← syn mE) $auxP $opB $opP $hop $(← syn ast)))

elab "cpa_triv_comp " opB:term:max qryB:term:max smpB:term:max opP:term:max qryP:term:max smpP:term:max hop:term:max hqry:term:max hsmp:term:max : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaComp_ok_triv (I := $(← syn iE)) $(← syn mE)
    $opB $qryB $smpB $opP $qryP $smpP $hop $hqry $hsmp $(← syn ast)))

elab "cpa_aux_comp " auxP:term:max opB:term:max qryB:term:max smpB:term:max opP:term:max qryP:term:max smpP:term:max hop:term:max hqry:term:max hsmp:term:max : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaComp_ok_aux (I := $(← syn iE)) $(← syn mE)
    $auxP $opB $qryB $smpB $opP $qryP $smpP $hop $hqry $hsmp $(← syn ast)))

elab "cpa_query_triv " hqry:term:max : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaC_query_triv (I := $(← syn iE)) $(← syn mE)
    $(← syn ast.appFn!.appArg!) $(← syn ast.appArg!) $hqry))

elab "cpa_sample_triv " hsmp:term:max : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaC_sample_triv (I := $(← syn iE)) $(← syn mE)
    $(← syn ast.appFn!.appArg!) $(← syn ast.appArg!) $hsmp))

elab "cpa_letE" : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaE_letE (I := $(← syn iE)) $(← syn mE)
    (e₁ := $(← syn ast.appFn!.appArg!)) (e₂ := $(← syn ast.appArg!))))

elab "cpa_pair" : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaE_pair (I := $(← syn iE)) $(← syn mE)
    (e₁ := $(← syn ast.appFn!.appArg!)) (e₂ := $(← syn ast.appArg!))))

elab "cpa_some" : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaE_some (I := $(← syn iE)) $(← syn mE) (e := $(← syn ast.appArg!))))

elab "cpa_iteE_u" : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply cpaE_ite_u (I := $(← syn iE)) $(← syn mE)
    (c := $(← syn ast.appFn!.appFn!.appArg!)) (t := $(← syn ast.appFn!.appArg!)) (f := $(← syn ast.appArg!))))

elab "cpa_noOp" : tactic => withMainContext do
  let (iE, mE, ast) ← extractCpaGoal
  evalTactic (← `(tactic| apply liftReE_cpa_noOp (I := $(← syn iE)) $(← syn mE) $(← syn ast) rfl))

end CpaTactics

end Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK
