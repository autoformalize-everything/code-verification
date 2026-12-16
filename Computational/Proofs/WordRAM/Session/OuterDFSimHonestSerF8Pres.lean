/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simFig8HaltedInitC, simFig8HaltedRawStepC, and simHaltedT appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe  -- proof-setup: allow-public-import HonestSerLeF8 appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC  -- proof-setup: allow-public-import liftSessReC appears in exported signatures
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase

/-!
# Type-directed `HonestSerLe` preservation engine & `#51` (`simFig8`) proofs

**Not trusted.** Inductive type-directed `G`/`OKE`/`OKC` invariant engine over `SuppE`/`SuppC` at
`H22 = list (B 32 × fig8CtT)` / `P22 = HonestSerLe` (shared by `#51` here and `#52` in
`OuterDFSimHonestSerLePresDF`), plus `#51` init/step preservation exports.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp B Comp Env Expr Iface Ops PlainT Sig Ty U32 Var
  atomicSessionOps atomicSig fig8CtT fig8SmIface smQT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedSendHookC simFig8HaltedStepSendC simHaltedStepDispatchC
  simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT simFullT simMirT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet eval_eLet eval_sOpPure scMk
  ssMk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrSomeOutE
  simFig8StepCorrBody simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C
  recvHookOfBranchesC recvNewOfFwdC recvNewSCAmbE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (onAcceptPureAtomicC
  onAnswerPureAtomicC recvSameBranchAtomicC semFwdAnswerAtomicC semFwdHookAtomicC
  semResyncAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLe HonestSerLeBase
  HonestSerLeF8 honestSerLe_cons honestSerLe_nil)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftSessReC_sub_suppC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC SuppE suppC_of_renameM
  suppE_eq_eval_of_qFree suppE_eval_of_qFree)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres

/-! ## §1. Inductive type-directed invariant engine (`G`, `OKE`, `OKC`) -/

section GInv

variable {S : Sig} (H : Ty S) (P : H.denote → Prop)

/-- `P` holds at `v` whenever `t` is the distinguished type `H`. -/
@[expose] def HAt (t : Ty S) (v : t.denote) : Prop :=
  ∀ h : t = H, P (cast (congrArg Ty.denote h) v)

/-- Every `H`-typed sub-value of `v` satisfies `P`. -/
@[expose] def G : (t : Ty S) → t.denote → Prop
  | .base b, v => HAt H P (.base b) v
  | .unit, v => HAt H P .unit v
  | .bool, v => HAt H P .bool v
  | .nat, v => HAt H P .nat v
  | .opt t, v => HAt H P (.opt t) v ∧ ∀ x, v = some x → G t x
  | .prod a b, v => HAt H P (.prod a b) v ∧ G a v.1 ∧ G b v.2
  | .sum a b, v => HAt H P (.sum a b) v ∧ match v with | .inl x => G a x | .inr y => G b y
  | .list t, v => HAt H P (.list t) v ∧ ∀ x ∈ v, G t x
  | .tbl t, v => HAt H P (.tbl t) v ∧ ∀ n, G t (v n)

/-- `G` on every entry of an environment. -/
@[expose] def GEnv : {Γ : List (Ty S)} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => G H P t x ∧ GEnv ρ

variable {H P}

theorem hAt_of_ne {t : Ty S} (v : t.denote) (h : t ≠ H) : HAt H P t v := fun h' => absurd h' h

theorem GEnv.cons {Γ t} {x : t.denote} {ρ : Env Γ} (hx : G H P t x) (hρ : GEnv H P ρ) :
    GEnv H P (.cons x ρ) := ⟨hx, hρ⟩

private theorem GEnv_get : ∀ {Γ t} (ρ : Env Γ) (x : Var Γ t), GEnv H P ρ → G H P t (ρ.get x)
  | _, _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ ρ, .succ x, h => GEnv_get ρ x h.2

variable {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

/-- Inductive type-directed checker for expressions with semantic escape (`sem`). -/
inductive OKE (H₀ : Ty S₀) (P₀ : H₀.denote → Prop) (tbl : OpQTbl O T') :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Prop where
  | sem {Γ t} {e : Expr O Γ t} :
      (∀ ρ v, GEnv H₀ P₀ ρ → SuppE tbl e ρ v → G H₀ P₀ t v) → OKE H₀ P₀ tbl e
  | var {Γ t} (x : Var Γ t) : OKE H₀ P₀ tbl (.var x)
  | pair {Γ t u} {a : Expr O Γ t} {b : Expr O Γ u} :
      Ty.prod t u ≠ H₀ → OKE H₀ P₀ tbl a → OKE H₀ P₀ tbl b → OKE H₀ P₀ tbl (.pair a b)
  | fst {Γ t u} {a : Expr O Γ (.prod t u)} : OKE H₀ P₀ tbl a → OKE H₀ P₀ tbl (.fst a)
  | snd {Γ t u} {a : Expr O Γ (.prod t u)} : OKE H₀ P₀ tbl a → OKE H₀ P₀ tbl (.snd a)
  | inl {Γ t u} {a : Expr O Γ t} :
      Ty.sum t u ≠ H₀ → OKE H₀ P₀ tbl a → OKE H₀ P₀ tbl (.inl (u := u) a)
  | inr {Γ t u} {a : Expr O Γ u} :
      Ty.sum t u ≠ H₀ → OKE H₀ P₀ tbl a → OKE H₀ P₀ tbl (.inr (t := t) a)
  | none {Γ t} : Ty.opt t ≠ H₀ → OKE H₀ P₀ tbl (.none (Γ := Γ) (t := t))
  | some {Γ t} {a : Expr O Γ t} :
      Ty.opt t ≠ H₀ → OKE H₀ P₀ tbl a → OKE H₀ P₀ tbl (.some a)
  | letE {Γ t u} {a : Expr O Γ t} {b : Expr O (t :: Γ) u} :
      OKE H₀ P₀ tbl a → OKE H₀ P₀ tbl b → OKE H₀ P₀ tbl (.letE a b)
  | ite {Γ t} {c : Expr O Γ .bool} {a b : Expr O Γ t} :
      OKE H₀ P₀ tbl a → OKE H₀ P₀ tbl b → OKE H₀ P₀ tbl (.ite c a b)
  | caseOpt {Γ t u} {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u} :
      OKE H₀ P₀ tbl e → OKE H₀ P₀ tbl n → OKE H₀ P₀ tbl s → OKE H₀ P₀ tbl (.caseOpt e n s)
  | caseSum {Γ t u v} {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v} :
      OKE H₀ P₀ tbl e → OKE H₀ P₀ tbl l → OKE H₀ P₀ tbl r → OKE H₀ P₀ tbl (.caseSum e l r)

theorem suppE_G (tbl : OpQTbl O T') {H₀ : Ty S₀} {P₀ : H₀.denote → Prop} {Γ t}
    {e : Expr O Γ t} (hok : OKE H₀ P₀ tbl e) :
    ∀ (ρ : Env Γ) (v : t.denote), GEnv H₀ P₀ ρ → SuppE tbl e ρ v → G H₀ P₀ t v := by
  induction hok with
  | sem h => exact h
  | var x => rintro ρ v hρ rfl; exact GEnv_get ρ x hρ
  | pair hne _ _ i1 i2 =>
      rintro ρ _ hρ ⟨_, _, h1, h2, rfl⟩; exact ⟨hAt_of_ne _ hne, i1 ρ _ hρ h1, i2 ρ _ hρ h2⟩
  | fst _ ih => rintro ρ _ hρ ⟨_, h, rfl⟩; exact (ih ρ _ hρ h).2.1
  | snd _ ih => rintro ρ _ hρ ⟨_, h, rfl⟩; exact (ih ρ _ hρ h).2.2
  | inl hne _ ih | inr hne _ ih =>
      rintro ρ _ hρ ⟨_, h, rfl⟩; exact ⟨hAt_of_ne _ hne, ih ρ _ hρ h⟩
  | none hne => rintro _ _ _ hv; cases hv; exact ⟨hAt_of_ne _ hne, fun _ hx => nomatch hx⟩
  | some hne _ ih =>
      rintro ρ _ hρ ⟨_, h, rfl⟩
      exact ⟨hAt_of_ne _ hne, fun _ hx => by cases hx; exact ih ρ _ hρ h⟩
  | letE _ _ i1 i2 => rintro ρ v hρ ⟨_, h1, h2⟩; exact i2 (.cons _ ρ) v (.cons (i1 ρ _ hρ h1) hρ) h2
  | ite _ _ i1 i2 =>
      rintro ρ v hρ ⟨vc, _, hbr⟩; cases vc <;> [exact i2 ρ v hρ hbr; exact i1 ρ v hρ hbr]
  | caseOpt _ _ _ ie i1 i2 =>
      rintro ρ v hρ ⟨ve, hve, hbr⟩; have hg := ie ρ ve hρ hve
      cases ve <;> [exact i1 ρ v hρ hbr; exact i2 _ v (.cons (hg.2 _ rfl) hρ) hbr]
  | caseSum _ _ _ ie i1 i2 =>
      rintro ρ v hρ ⟨ve, hve, hbr⟩; have hg := ie ρ ve hρ hve
      cases ve <;> [exact i1 _ v (.cons hg.2 hρ) hbr; exact i2 _ v (.cons hg.2 hρ) hbr]

/-- Inductive type-directed checker for computations with semantic escape (`sem`). -/
inductive OKC {I : Iface S₀ T} (H₀ : Ty S₀) (P₀ : H₀.denote → Prop) (tbl : OpQTbl O T') :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Prop where
  | sem {Γ t} {c : Comp O I Γ t} :
      (∀ ρ v, GEnv H₀ P₀ ρ → SuppC tbl c ρ v → G H₀ P₀ t v) → OKC H₀ P₀ tbl c
  | ret {Γ t} {e : Expr O Γ t} : OKE H₀ P₀ tbl e → OKC H₀ P₀ tbl (.ret (I := I) e)
  | bind {Γ t u} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} :
      OKC H₀ P₀ tbl c → OKC H₀ P₀ tbl k → OKC H₀ P₀ tbl (.bind c k)
  | ite {Γ t} {b : Expr O Γ .bool} {c d : Comp O I Γ t} :
      OKC H₀ P₀ tbl c → OKC H₀ P₀ tbl d → OKC H₀ P₀ tbl (.ite b c d)
  | caseOpt {Γ t u} {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u} :
      OKE H₀ P₀ tbl e → OKC H₀ P₀ tbl n → OKC H₀ P₀ tbl s → OKC H₀ P₀ tbl (.caseOpt e n s)
  | caseSum {Γ t u v} {e : Expr O Γ (.sum t u)} {l : Comp O I (t :: Γ) v} {r : Comp O I (u :: Γ) v} :
      OKE H₀ P₀ tbl e → OKC H₀ P₀ tbl l → OKC H₀ P₀ tbl r → OKC H₀ P₀ tbl (.caseSum e l r)

theorem suppC_G {I : Iface S₀ T} (tbl : OpQTbl O T') {H₀ : Ty S₀} {P₀ : H₀.denote → Prop}
    {Γ t} {c : Comp O I Γ t} (hok : OKC H₀ P₀ tbl c) :
    ∀ (ρ : Env Γ) (v : t.denote), GEnv H₀ P₀ ρ → SuppC tbl c ρ v → G H₀ P₀ t v := by
  induction hok with
  | sem h => exact h
  | ret he => exact suppE_G tbl he
  | bind _ _ i1 i2 => rintro ρ v hρ ⟨_, h1, h2⟩; exact i2 (.cons _ ρ) v (.cons (i1 ρ _ hρ h1) hρ) h2
  | ite _ _ i1 i2 =>
      rintro ρ v hρ ⟨vb, _, hbr⟩; cases vb <;> [exact i2 ρ v hρ hbr; exact i1 ρ v hρ hbr]
  | caseOpt he _ _ i1 i2 =>
      rintro ρ v hρ ⟨ve, hve, hbr⟩; have hg := suppE_G tbl he ρ ve hρ hve
      cases ve <;> [exact i1 ρ v hρ hbr; exact i2 _ v (.cons (hg.2 _ rfl) hρ) hbr]
  | caseSum he _ _ i1 i2 =>
      rintro ρ v hρ ⟨ve, hve, hbr⟩; have hg := suppE_G tbl he ρ ve hρ hve
      cases ve <;> [exact i1 _ v (.cons hg.2 hρ) hbr; exact i2 _ v (.cons hg.2 hρ) hbr]

/-- Pull an environment back along a variable renaming. -/
@[expose] def envPull {Δ : List (Ty S₀)} (ρ' : Env Δ) :
    ∀ {Γ' : List (Ty S₀)}, (∀ ⦃u⦄, Var Γ' u → Var Δ u) → Env Γ'
  | [], _ => .nil
  | _ :: _, ξ => .cons (ρ'.get (ξ .zero)) (envPull ρ' (fun _ v => ξ (.succ v)))

private theorem envPull_get {Δ : List (Ty S₀)} (ρ' : Env Δ) :
    ∀ {Γ' : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ' u → Var Δ u) ⦃u⦄ (v : Var Γ' u),
      ρ'.get (ξ v) = (envPull ρ' ξ).get v
  | _ :: _, _, _, .zero => rfl
  | _ :: _, ξ, _, .succ v => envPull_get ρ' (fun _ w => ξ (.succ w)) v

private theorem GEnv_envPull {H₀ : Ty S₀} {P₀ : H₀.denote → Prop} {Δ} (ρ' : Env Δ)
    (h : GEnv H₀ P₀ ρ') : ∀ {Γ'} (ξ : ∀ ⦃u⦄, Var Γ' u → Var Δ u), GEnv H₀ P₀ (envPull ρ' ξ)
  | [], _ => trivial
  | _ :: _, ξ => ⟨GEnv_get ρ' _ h, GEnv_envPull ρ' h (fun _ v => ξ (.succ v))⟩

theorem okc_renameM {I : Iface S₀ T} {tbl : OpQTbl O T'} {H₀ : Ty S₀} {P₀ : H₀.denote → Prop}
    {Γ Γ' t} (ξ : ∀ ⦃u⦄, Var Γ' u → Var Γ u) (c : Comp O I Γ' t) (hc : OKC H₀ P₀ tbl c) :
    OKC H₀ P₀ tbl (Comp.renameM ξ c) :=
  .sem fun ρ' v hρ' hv =>
    suppC_G tbl hc _ v (GEnv_envPull ρ' hρ' ξ)
      (suppC_of_renameM tbl c ξ (envPull ρ' ξ) ρ' (envPull_get ρ' ξ) hv)

end GInv

/-! ## §2. Boolean type checker & `gok` tactic -/

section TyB

variable {ℓ : ℕ} {Pt : Type}
local notation "sSig" => atomicSig ℓ Pt

/-- Boolean structural equality on `Ty (atomicSig ℓ Pt)`. -/
@[expose] def tyEqB : Ty sSig → Ty sSig → Bool
  | .base a, .base b => decide (a = b)
  | .unit, .unit | .bool, .bool | .nat, .nat => true
  | .opt a, .opt b | .list a, .list b | .tbl a, .tbl b => tyEqB a b
  | .prod a b, .prod c d | .sum a b, .sum c d => tyEqB a c && tyEqB b d
  | _, _ => false

private theorem tyEqB_refl : ∀ t : Ty sSig, tyEqB t t = true
  | .base _ => by simp [tyEqB]
  | .unit | .bool | .nat => rfl
  | .opt a | .list a | .tbl a => tyEqB_refl a
  | .prod a b | .sum a b => by simp [tyEqB, tyEqB_refl a, tyEqB_refl b]

theorem ne_of_tyEqB {a b : Ty sSig} (h : tyEqB a b = false) : a ≠ b := by
  rintro rfl; rw [tyEqB_refl] at h; exact Bool.noConfusion h

/-- Boolean check that `t` contains no occurrence of `H`. -/
@[expose] def noHB (H : Ty sSig) : Ty sSig → Bool
  | .opt t => !tyEqB (.opt t) H && noHB H t
  | .list t => !tyEqB (.list t) H && noHB H t
  | .tbl t => !tyEqB (.tbl t) H && noHB H t
  | .prod a b => !tyEqB (.prod a b) H && noHB H a && noHB H b
  | .sum a b => !tyEqB (.sum a b) H && noHB H a && noHB H b
  | t => !tyEqB t H

theorem G_of_noHB {H : Ty sSig} {P : H.denote → Prop} :
    ∀ {t : Ty sSig} (v : t.denote), noHB H t = true → G H P t v
  | .base _, v, h | .unit, v, h | .bool, v, h | .nat, v, h =>
      hAt_of_ne v (ne_of_tyEqB (by simpa [noHB] using h))
  | .opt t, v, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨hAt_of_ne v (ne_of_tyEqB h.1), fun x _ => G_of_noHB x h.2⟩
  | .list t, v, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨hAt_of_ne v (ne_of_tyEqB h.1), fun x _ => G_of_noHB x h.2⟩
  | .tbl t, v, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨hAt_of_ne v (ne_of_tyEqB h.1), fun n => G_of_noHB (v n) h.2⟩
  | .prod a b, v, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨hAt_of_ne v (ne_of_tyEqB h.1.1), G_of_noHB v.1 h.1.2, G_of_noHB v.2 h.2⟩
  | .sum a b, v, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine ⟨hAt_of_ne v (ne_of_tyEqB h.1.1), ?_⟩
      cases v <;> [exact G_of_noHB _ h.1.2; exact G_of_noHB _ h.2]

/-- Distinguished honest-list type shared by `#51` (`simFig8`) and `#52` (`simDeliverForge`). -/
abbrev H22 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))

/-- Honest-list predicate `HonestSerLe`. -/
@[expose] def P22 : (H22 ℓ Pt).denote → Prop := fun l => HonestSerLe l

theorem honest_of_G {l} (h : G (H22 ℓ Pt) P22 (H22 ℓ Pt) l) : HonestSerLe l := h.1 rfl

theorem G_simBase_of {b : (simBaseT ℓ Pt).denote} (h : HonestSerLeBase b) :
    G (H22 ℓ Pt) P22 (simBaseT ℓ Pt) b :=
  ⟨hAt_of_ne _ (ne_of_tyEqB rfl), G_of_noHB _ rfl, hAt_of_ne _ (ne_of_tyEqB rfl), G_of_noHB _ rfl,
    hAt_of_ne _ (ne_of_tyEqB rfl), G_of_noHB _ rfl, hAt_of_ne _ (ne_of_tyEqB rfl), G_of_noHB _ rfl,
    hAt_of_ne _ (ne_of_tyEqB rfl), ⟨fun _ => h, fun x _ => G_of_noHB x rfl⟩, G_of_noHB _ rfl⟩

theorem oke_of_noHB {O : Ops sSig} {ι' : Type} {T' : OracleSpec ι'} {tbl : OpQTbl O T'}
    {H₀ : Ty sSig} {P₀ : H₀.denote → Prop} {Γ t} (e : Expr O Γ t) (h : noHB H₀ t = true) :
    OKE H₀ P₀ tbl e := .sem fun _ v _ _ => G_of_noHB v h

theorem okc_of_noHB {O : Ops sSig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface sSig T} {tbl : OpQTbl O T'} {H₀ : Ty sSig} {P₀ : H₀.denote → Prop} {Γ t}
    (c : Comp O I Γ t) (h : noHB H₀ t = true) : OKC H₀ P₀ tbl c :=
  .sem fun _ v _ _ => G_of_noHB v h

theorem oke_nil_H22 {O : Ops sSig} {ι' : Type} {T' : OracleSpec ι'} {tbl : OpQTbl O T'} {Γ} :
    OKE (H22 ℓ Pt) P22 tbl (Expr.nil : Expr O Γ (H22 ℓ Pt)) :=
  .sem fun ρ _ _ hv => by
    rw [suppE_eq_eval_of_qFree tbl _ ρ rfl hv]
    exact ⟨fun _ => honestSerLe_nil, fun x _ => G_of_noHB x rfl⟩

end TyB

/-- One structural step for `OKE`/`OKC` goals. -/
syntax "gok_step" : tactic
/-- Structural descent for `OKE`/`OKC` goals; leaves goals needing a semantic escape. -/
syntax "gok" : tactic

macro_rules
  | `(tactic| gok) => `(tactic| repeat' gok_step)
  | `(tactic| gok_step) => `(tactic| first
      | (apply ne_of_tyEqB; rfl) | (apply oke_of_noHB; rfl) | (apply okc_of_noHB; rfl)
      | exact oke_nil_H22 | exact OKE.var _ | apply okc_renameM
      | apply OKC.ret | apply OKC.bind | apply OKC.ite | apply OKC.caseOpt | apply OKC.caseSum
      | apply OKE.fst | apply OKE.snd | apply OKE.pair | apply OKE.inl | apply OKE.inr
      | apply OKE.some | apply OKE.none | apply OKE.letE | apply OKE.ite
      | apply OKE.caseOpt | apply OKE.caseSum)

/-! ## §3. `#51` (`simFig8`) certificates & `HonestSerLeF8` preservation exports -/

section F8Cert

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "f8Ops" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "f8OKE" e:arg => OKE (H22 ℓ Pt) P22 (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e
local notation "f8OKC" c:arg => OKC (H22 ℓ Pt) P22 (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c
local notation:max "withP" f:arg =>
  f (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

omit [SampleableType Pt] in
private theorem oke_scPostSendAtomicE {Γ} (sCE : Expr f8Ops Γ (simFullT ℓ Pt))
    (s1E : Expr f8Ops Γ (simMirT ℓ Pt)) (qBE : Expr f8Ops Γ .bool) (m0E : Expr f8Ops Γ PlainT)
    (chBE : Expr f8Ops Γ .bool) (pq'E : Expr f8Ops Γ (B 32)) (pnE : Expr f8Ops Γ U32)
    (cVE : Expr f8Ops Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (htup : f8OKE (.pair sCE (.pair s1E (.pair qBE (.pair m0E (.pair chBE
      (.pair pq'E (.pair pnE cVE)))))))) :
    f8OKE ((withP scPostSendAtomicE) idA idB sCE s1E qBE m0E chBE pq'E pnE cVE) := by
  dsimp only [scPostSendAtomicE, eLet]
  refine .letE htup (.sem fun ρ1 v hρ1 hv => ?_)
  obtain ⟨va, ha, _, -, hb⟩ := hv
  have hva := suppE_eq_eval_of_qFree _ _ ρ1 rfl ha; subst hva
  obtain ⟨_, _, -, hS, rfl⟩ := hb; dsimp only [scMk] at hS
  obtain ⟨_, _, hB, -, rfl⟩ := hS; dsimp only [ssMk] at hB
  obtain ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, hH, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hB
  have hH' := suppE_eq_eval_of_qFree _ _ _ rfl hH; subst hH'
  refine ⟨hAt_of_ne _ (ne_of_tyEqB rfl), G_of_noHB _ rfl,
    hAt_of_ne _ (ne_of_tyEqB rfl), G_simBase_of ?_, G_of_noHB _ rfl⟩
  apply honestSerLe_cons
  · simp only [toWireAtomicE, eval_eLet, Expr.eval, eval_sOpPure, AtomicPureOp.eval,
      Expr.v0, Expr.v1, Env.get]
    exact (List.prefix_append _ _).length_le
  · refine honest_of_G (suppE_G (sessTblL ℓ Pt W C K Dh encPt encT decT lam) ?_ _ _
      (.cons (G_of_noHB _ rfl) (.cons (G_of_noHB _ rfl) hρ1)) (suppE_eval_of_qFree _ _ _ rfl))
    gok

local macro "gokf" : tactic =>
  `(tactic| repeat' (first | assumption | apply oke_scPostSendAtomicE | gok_step | (dsimp only)))

omit [SampleableType Pt] idA idB in
private theorem okc_callSub1C {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    {Γ a t} {c : Comp f8Ops I' [a] t} {argE : Expr f8Ops Γ a} (ha : f8OKE argE) (hc : f8OKC c) :
    f8OKC (callSub1C c argE) := .bind (.ret ha) (okc_renameM _ _ hc)

private theorem okc_semFwdHookAtomicC (L qep B_cap T Kc : ℕ) {Γ} {inpE} (hi : f8OKE inpE) :
    f8OKC ((withP semFwdHookAtomicC) idA idB L qep B_cap T Kc (Γ := Γ) inpE) := by
  have hAcc : ∀ {Γ'} {e} (_ : f8OKE e), f8OKC ((withP onAcceptPureAtomicC) L qep (Γ := Γ') e) :=
    fun _ => by unfold onAcceptPureAtomicC; gokf
  have hAns : ∀ {Γ'} {e} (_ : f8OKE e), f8OKC ((withP onAnswerPureAtomicC) L qep (Γ := Γ') e) :=
    fun _ => by unfold onAnswerPureAtomicC; repeat' (first | assumption | apply hAcc | gok_step)
  have hRes : ∀ {Γ'} {e} (_ : f8OKE e), f8OKC ((withP semResyncAtomicC) idA idB L qep T (Γ := Γ') e) :=
    fun _ => by unfold semResyncAtomicC; repeat' (first | assumption | apply hAcc | gok_step)
  have hFwdA : ∀ {Γ'} {e} (_ : f8OKE e), f8OKC ((withP semFwdAnswerAtomicC) idA idB L qep T (Γ := Γ') e) :=
    fun _ => by unfold semFwdAnswerAtomicC; repeat' (first | assumption | apply hAns | gok_step)
  unfold semFwdHookAtomicC
  repeat' (first | assumption | apply hFwdA | apply hRes | gok_step)

private theorem okc_simFig8HaltedRawStepC (qep q : ℕ) :
    f8OKC (simFig8HaltedRawStepC ℓ C K idA idB Dh encPt encT decT lam qep q) := by
  have hSend : f8OKC ((withP simFig8HaltedStepSendC) idA idB qep q) := by
    unfold simFig8HaltedStepSendC simFig8HaltedSendHookC; gokf
  have hCorr : f8OKC ((withP simFig8StepCorrC) idA idB q) := by
    unfold simFig8StepCorrC simFig8StepCorrBody corrSomeOutE; gokf
  have hFwd : f8OKC (simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp :=
    okc_semFwdHookAtomicC C K idA idB Dh encPt encT decT lam _ _ _ _ _ (.var _)
  have hSame : f8OKC (simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp := by
    dsimp only [simFig8RecvSameSpec]; unfold recvSameBranchAtomicC
    repeat' (first | apply okc_semFwdHookAtomicC | gok_step)
  have hNew : f8OKC ((withP recvNewOfFwdC)
      (simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp) := by
    unfold recvNewOfFwdC recvNewSCAmbE; repeat' (first | assumption | apply okc_callSub1C | gok_step)
  have hRecv : f8OKC ((withP recvHookOfBranchesC) idA idB q
      (simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp
      ((withP recvNewOfFwdC) (simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).comp)) := by
    unfold recvHookOfBranchesC; repeat' (first | exact hSame | exact hNew | apply okc_callSub1C | gok_step)
  unfold simFig8HaltedRawStepC simHaltedStepDispatchC
  dsimp only [simFig8RecvNewSpec_of_fwd]
  unfold Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.callSub2C
  repeat' (first | exact hSend | exact hCorr | exact hRecv | apply okc_callSub1C | gok_step)

end F8Cert

private theorem honestBase_of_G {ℓ : ℕ} {Pt : Type} {b : (simBaseT ℓ Pt).denote}
    (h : G (H22 ℓ Pt) P22 (simBaseT ℓ Pt) b) : HonestSerLeBase b :=
  honest_of_G h.2.2.2.2.2.2.2.2.2.1

private theorem honestF8_of_G {ℓ : ℕ} {Pt : Type} {s : (simHaltedT ℓ Pt).denote}
    (h : G (H22 ℓ Pt) P22 (simHaltedT ℓ Pt) s) : HonestSerLeF8 s :=
  honestBase_of_G h.2.1.2.1

private theorem G_simHalted_of {ℓ : ℕ} {Pt : Type} {s : (simHaltedT ℓ Pt).denote}
    (h : HonestSerLeF8 s) : G (H22 ℓ Pt) P22 (simHaltedT ℓ Pt) s :=
  ⟨hAt_of_ne _ (ne_of_tyEqB rfl),
    ⟨hAt_of_ne _ (ne_of_tyEqB rfl), G_simBase_of h, G_of_noHB _ rfl⟩,
    G_of_noHB _ rfl⟩

section Exports

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hw0 : 0 < w) (C : Crypto) (K : MlKem)

local notation "f8ReI" Dh:arg encPt:arg encT:arg decT:arg lam:arg =>
  reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)

/-- #51 init preserves `HonestSerLeF8`. -/
theorem simFig8HaltedInitC_honestSerLe (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (A : AnsPred (f8ReI Dh encPt encT decT lam)) (ρ : Env [.unit]) :
    ∀ y ∈ gsupp _ A (wireEval
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedInitC (ℓ := ℓ) C K Dh encPt encT decT lam)) ρ), HonestSerLeF8 y.2 := by
  intro y hy
  have hs := gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 A _ ρ hy
  have hρ : GEnv (H22 ℓ Pt) P22 ρ := match ρ with | .cons x .nil => ⟨G_of_noHB x rfl, trivial⟩
  have hok : OKC (H22 ℓ Pt) P22 (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
      (simFig8HaltedInitC (ℓ := ℓ) C K Dh encPt encT decT lam) := by
    unfold simFig8HaltedInitC; gok
  exact honestF8_of_G (suppC_G _ hok ρ y hρ hs).2.2

/-- #51 step preserves `HonestSerLeF8`. -/
theorem simFig8HaltedRawStepC_honestSerLe (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (A : AnsPred (f8ReI Dh encPt encT decT lam))
    (ρ : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) (hρ : HonestSerLeF8 (envHd ρ)) :
    ∀ y ∈ gsupp _ A (wireEval
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedRawStepC ℓ C K idA idB Dh encPt encT decT lam qep q)) ρ), HonestSerLeF8 y.2 := by
  intro y hy
  have hs := gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 A _ ρ hy
  have hG : GEnv (H22 ℓ Pt) P22 ρ := match ρ, hρ with
    | .cons _ (.cons m .nil), h => ⟨G_simHalted_of h, G_of_noHB m rfl, trivial⟩
  exact honestF8_of_G (suppC_G _ (okc_simFig8HaltedRawStepC C K idA idB Dh encPt encT decT lam qep q) ρ y hG hs).2.2

end Exports

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres
