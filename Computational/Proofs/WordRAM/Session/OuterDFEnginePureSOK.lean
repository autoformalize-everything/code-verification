/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK  -- proof-setup: allow-public-import pureAux_of_noOps, pureAux_op, and liftReE combinators appear in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import Engine, DeliverForge, and DeliverForgeShifted types/exprs appear in exported signatures
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# Shared `DeliverForge` pure-expression `exprFitsW` & `SessOK` kit (`OuterDFEnginePureSOK`)

**Not trusted.** Generic, fast-to-elaborate `PureAuxBundle`-parametric `exprFitsW` /
`ExprOps (fun _ => False)` / `GsOK` / `SessOK` kit for every `DeliverForge` engine expression
used across `#54`–`#59`:
* **§1. Generic op-free sugar & env helpers** (`Sugar`)
* **§2. `GsOK` invariant & `EngineWordFit`** (`EngineState`)
* **§3. Abstract `ExprOps` / `exprFitsW` / `GsOK` preservation** (`PureEngine`, `AbstractCompile`)
* **§4. Lifted `0`-work `authOutE` & `optTEqE`/`hdrEqE`/`hdrCtEqE`/`cInTransitE`** (`LiftedHelpers`)
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaOps ckaSig)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq healedByE isSomeE leN ltOptE maxAccGet maxAccSet maxN maxOptE
  minN optNatEqE orE otherE pGet pSet posEq posEpoch posIdx posSender posTy receiverOfE
  sendsInE validGuessE)
open CryptoGames.SM.Engine (Policy authOutE cAcceptE cAfterCorrShiftedE cAuthOKE cCanonE
  cChallContainsE cCompContainsE cCompDeleteE cCompInsertE cCompSetE cCorrAllowedPaperE
  cDeleteE cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk
  cGsSt cGsTL cGsTrans cGsWin cGsTy cInTransitE cLeakE cMustBeCorrectE cRecCt cRecPos cRecTy
  cRecordE cSafeChE cTrivialB1E cTrivialE corrDoomE esG esTy hdrCtEqE hdrEqE leakDoomE
  optNatLit optTEqE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_eqN liftReE_findB liftReE_fst liftReE_ite liftReE_letE liftReE_not
  liftReE_pair liftReE_snd liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps pureAux_op)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

/-! ## §1. Arithmetic, Env Projections & Sugar `exprFitsW` / `eval` Helpers -/

section Sugar

theorem eng_fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

theorem eng_ite_of_both {P Q R : Prop} [d : Decidable P] (hQ : Q) (hR : R) :
    if P then Q else R := by cases d <;> assumption

theorem eng_env_get_zero {S : Sig} {Γ : List (Ty S)} {a : Ty S} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl

theorem eng_env_get_succ {S : Sig} {Γ : List (Ty S)} {a b : Ty S} (v : Var Γ a)
    (ρ : Env (b :: Γ)) : ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl

theorem eng_env_get_one {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: Γ)) :
    ρ.get (.succ .zero) = envHd (envTl ρ) := by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

@[simp] theorem eng_envHd_cons {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : envHd (.cons x ρ) = x := rfl

@[simp] theorem eng_envTl_cons {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : envTl (.cons x ρ) = ρ := rfl

@[simp] theorem eng_mapVarAux_zero {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a : Ty S₁} {Γ : List (Ty S₁)} :
    mapVarAux f auxT (Var.zero : Var (a :: Γ) a) = .zero := rfl

@[simp] theorem eng_mapVarAux_succ {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a b : Ty S₁} {Γ : List (Ty S₁)} (v : Var Γ b) :
    mapVarAux f auxT (Var.succ v : Var (a :: Γ) b) = .succ (mapVarAux f auxT v) := rfl

theorem eng_get_auxVar_cons {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (a : Ty S₁) (Γ : List (Ty S₁)) (ρ : Env (mapCtx f auxT (a :: Γ))) :
    ρ.get (auxVar f auxT (a :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by cases ρ; rfl

theorem eng_get_mapVarAux_succ {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {Γ : List (Ty S₁)} {a b : Ty S₁} (v : Var Γ a) (ρ : Env (mapCtx f auxT (b :: Γ))) :
    ρ.get (mapVarAux f auxT (.succ v)) = (envTl ρ).get (mapVarAux f auxT v) := by
  cases ρ; rfl

variable {S : Sig} {O : Ops S} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}

theorem exprFitsW_orE {Γ} {a b : Expr O Γ .bool} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (orE a b) ρ :=
  ⟨ha, by cases a.eval ρ <;> [exact hb; exact trivial]⟩

theorem exprFitsW_boolEq {Γ} {a b : Expr O Γ .bool} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (boolEq a b) ρ :=
  ⟨ha, by cases a.eval ρ <;> exact hb⟩

theorem exprFitsW_leN {Γ} {a b : Expr O Γ .nat} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (leN a b) ρ :=
  ⟨hb, ha⟩

theorem exprFitsW_maxN {Γ} {a b : Expr O Γ .nat} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (maxN a b) ρ :=
  ⟨⟨ha, hb⟩, ⟨trivial, trivial⟩, by split_ifs <;> trivial⟩

theorem exprFitsW_minN {Γ} {a b : Expr O Γ .nat} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (minN a b) ρ :=
  ⟨⟨ha, hb⟩, ⟨trivial, trivial⟩, by split_ifs <;> trivial⟩

theorem exprFitsW_isSomeE {Γ t} {e : Expr O Γ (.opt t)} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) : exprFitsW w enc (isSomeE e) ρ :=
  ⟨he, by cases e.eval ρ <;> trivial⟩

theorem exprFitsW_otherE {Γ} {p : Expr O Γ .bool} {ρ : Env Γ}
    (hp : exprFitsW w enc p ρ) : exprFitsW w enc (otherE p) ρ := hp

theorem exprFitsW_sendsInE {Γ} {p : Expr O Γ .bool} {t : Expr O Γ .nat} {ρ : Env Γ}
    (h2 : Fits w 2) (hp : exprFitsW w enc p ρ) (ht : exprFitsW w enc t ρ) :
    exprFitsW w enc (sendsInE p t) ρ :=
  ⟨⟨hp, ht⟩, trivial, by split_ifs <;> exact ⟨⟨h2, trivial⟩, eng_fits_mono (by bound_solve) h2⟩⟩

theorem exprFitsW_pGet {Γ t} {m : Expr O Γ (.prod t t)} {p : Expr O Γ .bool} {ρ : Env Γ}
    (hm : exprFitsW w enc m ρ) (hp : exprFitsW w enc p ρ) : exprFitsW w enc (pGet m p) ρ :=
  ⟨⟨hm, hp⟩, trivial, by split_ifs <;> trivial⟩

theorem exprFitsW_pSet {Γ t} {m : Expr O Γ (.prod t t)} {p : Expr O Γ .bool}
    {v : Expr O Γ t} {ρ : Env Γ} (hm : exprFitsW w enc m ρ) (hp : exprFitsW w enc p ρ)
    (hv : exprFitsW w enc v ρ) : exprFitsW w enc (pSet m p v) ρ :=
  ⟨⟨hm, hp, hv⟩, trivial, by split_ifs <;> exact ⟨trivial, trivial⟩⟩

theorem exprFitsW_maxAccGet {Γ} {ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat))}
    {p : Expr O Γ .bool} {ep : Expr O Γ .nat} {ρ : Env Γ}
    (hma : exprFitsW w enc ma ρ) (hp : exprFitsW w enc p ρ) (hep : exprFitsW w enc ep ρ) :
    exprFitsW w enc (maxAccGet ma p ep) ρ :=
  ⟨exprFitsW_pGet hma hp, hep⟩

theorem exprFitsW_maxAccSet {Γ} {ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat))}
    {p : Expr O Γ .bool} {ep val : Expr O Γ .nat} {ρ : Env Γ}
    (hma : exprFitsW w enc ma ρ) (hp : exprFitsW w enc p ρ) (hep : exprFitsW w enc ep ρ)
    (hval : exprFitsW w enc val ρ) : exprFitsW w enc (maxAccSet ma p ep val) ρ :=
  ⟨⟨hma, hp, hep, hval⟩, exprFitsW_pSet trivial trivial ⟨exprFitsW_pGet trivial trivial, trivial, trivial⟩⟩

theorem exprFitsW_posEq {Γ} {p₁ p₂ : Expr O Γ posTy} {ρ : Env Γ}
    (h₁ : exprFitsW w enc p₁ ρ) (h₂ : exprFitsW w enc p₂ ρ) : exprFitsW w enc (posEq p₁ p₂) ρ :=
  ⟨⟨h₁, h₂⟩, exprFitsW_boolEq trivial trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

theorem exprFitsW_receiverOfE {Γ} {t : Expr O Γ .nat} {ρ : Env Γ} (h2 : Fits w 2)
    (ht : exprFitsW w enc t ρ) : exprFitsW w enc (receiverOfE t) ρ :=
  ⟨⟨h2, ht⟩, eng_fits_mono (by bound_solve) h2⟩

theorem exprFitsW_optNatLit {Γ} {o : Option ℕ} {ρ : Env Γ} (ho : ∀ x, o = some x → Fits w x) :
    exprFitsW w enc (optNatLit (O' := O) o) ρ := by
  cases o with | none => trivial | some x => exact ho x rfl

theorem exprFitsW_optNatEqE {Γ} {a b : Expr O Γ (.opt .nat)} {ρ : Env Γ}
    (ha : exprFitsW w enc a ρ) (hb : exprFitsW w enc b ρ) : exprFitsW w enc (optNatEqE a b) ρ := by
  refine ⟨⟨ha, hb⟩, trivial, ?_⟩
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  cases a.eval ρ with
  | none => exact ⟨trivial, by cases b.eval ρ <;> exact trivial⟩
  | some _ =>
      refine ⟨trivial, ?_⟩
      simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]
      cases b.eval ρ <;> [exact trivial; exact ⟨trivial, trivial⟩]

theorem exprFitsW_ltOptE {Γ} {tL : Expr O Γ (.opt .nat)} {t : Expr O Γ .nat} {ρ : Env Γ}
    (hL : exprFitsW w enc tL ρ) (ht : exprFitsW w enc t ρ) : exprFitsW w enc (ltOptE tL t) ρ := by
  refine ⟨⟨hL, ht⟩, trivial, ?_⟩
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  cases tL.eval ρ <;> [exact trivial; exact ⟨trivial, trivial⟩]

theorem exprFitsW_maxOptE {Γ} {tL : Expr O Γ (.opt .nat)} {t : Expr O Γ .nat} {ρ : Env Γ}
    (hL : exprFitsW w enc tL ρ) (ht : exprFitsW w enc t ρ) : exprFitsW w enc (maxOptE tL t) ρ := by
  refine ⟨⟨hL, ht⟩, trivial, ?_⟩
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  cases tL.eval ρ <;> [exact trivial; exact exprFitsW_maxN trivial trivial]

theorem exprFitsW_healedByE {Γ} {tL : Expr O Γ (.opt .nat)} {Δ : ℕ} {t : Expr O Γ .nat}
    {ρ : Env Γ} (hL : exprFitsW w enc tL ρ) (ht : exprFitsW w enc t ρ)
    (hfit : ∀ x, tL.eval ρ = some x → Fits w Δ ∧ Fits w (x + Δ)) :
    exprFitsW w enc (healedByE tL Δ t) ρ := by
  refine ⟨⟨hL, ht⟩, trivial, ?_⟩
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  cases h : tL.eval ρ with
  | none => exact trivial
  | some x => exact ⟨trivial, trivial, (hfit x h).1, (hfit x h).2⟩

theorem exprFitsW_validGuessE {Γ} {Δ : ℕ} {tL : Expr O Γ (.opt .nat)} {t : Expr O Γ .nat}
    {ρ : Env Γ} (hL : exprFitsW w enc tL ρ) (ht : exprFitsW w enc t ρ)
    (hfit : ∀ x, tL.eval ρ = some x → Fits w Δ ∧ Fits w (x + Δ)) :
    exprFitsW w enc (validGuessE Δ tL t) ρ :=
  exprFitsW_healedByE hL ht hfit

theorem foldr_filter_length_le {α : Type} (p : α → List α → Bool) :
    ∀ (xs : List α), (xs.foldr (fun x acc => if p x acc then x :: acc else acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: tl => by
      have := foldr_filter_length_le p tl
      dsimp only [List.foldr]; split_ifs <;> list_solve

theorem foldr_filter_mem {α : Type} (p : α → List α → Bool) : ∀ (xs : List α) {y : α},
    y ∈ xs.foldr (fun x acc => if p x acc then x :: acc else acc) [] → y ∈ xs
  | [], _, hy => hy
  | x :: tl, _, hy => by
      dsimp only [List.foldr] at hy; split_ifs at hy
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x (foldr_filter_mem p tl hy')
      · exact List.mem_cons_of_mem x (foldr_filter_mem p tl hy)

@[simp] theorem eval_orE {Γ} (a b : Expr O Γ .bool) (ρ : Env Γ) :
    (orE a b).eval ρ = (a.eval ρ || b.eval ρ) := by
  dsimp only [orE, Expr.eval]; cases a.eval ρ <;> rfl

@[simp] theorem eval_maxN {Γ} (a b : Expr O Γ .nat) (ρ : Env Γ) :
    (maxN a b).eval ρ = max (a.eval ρ) (b.eval ρ) := by
  have haux (x y : ℕ) : (if !decide (y < x) then y else x) = max x y := by
    split_ifs with h <;> simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h <;> omega
  exact haux (a.eval ρ) (b.eval ρ)

@[simp] theorem eval_pGet {Γ t} (m : Expr O Γ (.prod t t)) (p : Expr O Γ .bool) (ρ : Env Γ) :
    (pGet m p).eval ρ = if p.eval ρ then (m.eval ρ).2 else (m.eval ρ).1 := rfl

@[simp] theorem eval_pSet {Γ t} (m : Expr O Γ (.prod t t)) (p : Expr O Γ .bool)
    (v : Expr O Γ t) (ρ : Env Γ) : (pSet m p v).eval ρ =
      if p.eval ρ then ((m.eval ρ).1, v.eval ρ) else (v.eval ρ, (m.eval ρ).2) := rfl

@[simp] theorem eval_maxOptE {Γ} (tL : Expr O Γ (.opt .nat)) (t : Expr O Γ .nat) (ρ : Env Γ) :
    (maxOptE tL t).eval ρ =
      match tL.eval ρ with | none => t.eval ρ | some x => max x (t.eval ρ) := by
  dsimp only [maxOptE, Expr.eval, Expr.v0, Env.get_cons_zero]
  cases tL.eval ρ with | none => rfl | some _ => exact eval_maxN .v0 (.snd .v1) _

@[simp] theorem eval_maxAccGet {Γ} (ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O Γ .bool) (ep : Expr O Γ .nat) (ρ : Env Γ) : (maxAccGet ma p ep).eval ρ =
      (if p.eval ρ then (ma.eval ρ).2 else (ma.eval ρ).1) (ep.eval ρ) := rfl

theorem eval_maxAccSet_fst {Γ} (ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O Γ .bool) (ep val : Expr O Γ .nat) (ρ : Env Γ) (t : ℕ) :
    ((maxAccSet ma p ep val).eval ρ).1 t =
      if !p.eval ρ ∧ t = ep.eval ρ then val.eval ρ else (ma.eval ρ).1 t := by
  dsimp only [maxAccSet, pSet, pGet, Expr.eval, Expr.v0, Env.get_cons_zero]
  rcases Bool.eq_false_or_eq_true (p.eval ρ) with hp | hp <;> simp [hp]

theorem eval_maxAccSet_snd {Γ} (ma : Expr O Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O Γ .bool) (ep val : Expr O Γ .nat) (ρ : Env Γ) (t : ℕ) :
    ((maxAccSet ma p ep val).eval ρ).2 t =
      if p.eval ρ ∧ t = ep.eval ρ then val.eval ρ else (ma.eval ρ).2 t := by
  dsimp only [maxAccSet, pSet, pGet, Expr.eval, Expr.v0, Env.get_cons_zero]
  rcases Bool.eq_false_or_eq_true (p.eval ρ) with hp | hp <;> simp [hp]

end Sugar

/-! ## §2. `GsOK` Invariant on Mapped `cGsTy vpT` Tuples -/

section EngineState

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}

local notation "cRecTy'" =>
  cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR) (RSt := RSt)
    (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)
local notation "cGsTy'" =>
  cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR) (RSt := RSt)
    (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)

/-- Mapped `cGsTy` representation bounds: parametric in `fSort`, `VpOK`, `RecOK`,
the epoch/idx/maxAcc nat caps, and the list length cap `used`. -/
structure GsOK {S₂ : Sig} (fSort : CKASort → Ty S₂)
    {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)} (epCap idxCap maxAccCap used : ℕ)
    (VpOK : (mapTy fSort vpT).denote → Prop)
    (RecOK : (mapTy fSort cRecTy').denote → Prop)
    (s : (mapTy fSort (cGsTy' vpT)).denote) : Prop where
  vpA : VpOK s.1.1
  vpB : VpOK s.1.2
  epA : s.2.2.2.1.1 ≤ epCap
  epB : s.2.2.2.1.2 ≤ epCap
  idxA : s.2.2.2.2.1.1 ≤ idxCap
  idxB : s.2.2.2.2.1.2 ≤ idxCap
  tL_le : ∀ x, s.2.2.2.2.2.1 = some x → x ≤ epCap
  trans_len : s.2.2.2.2.2.2.1.length ≤ used
  trans_pos : ∀ r ∈ s.2.2.2.2.2.2.1, r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap
  trans_rec : ∀ r ∈ s.2.2.2.2.2.2.1, RecOK r
  chall_len : s.2.2.2.2.2.2.2.1.length ≤ used
  chall_pos : ∀ pos ∈ s.2.2.2.2.2.2.2.1, pos.2.1 ≤ epCap ∧ pos.2.2 ≤ maxAccCap
  maxAccA : ∀ t, s.2.2.2.2.2.2.2.2.2.1.1 t ≤ maxAccCap
  maxAccB : ∀ t, s.2.2.2.2.2.2.2.2.2.1.2 t ≤ maxAccCap
  leaks_len : s.2.2.2.2.2.2.2.2.2.2.1.length ≤ used
  leaks_le : ∀ lk ∈ s.2.2.2.2.2.2.2.2.2.2.1, lk ≤ epCap
  corrs_len : s.2.2.2.2.2.2.2.2.2.2.2.length ≤ used
  corrs_le : ∀ pe ∈ s.2.2.2.2.2.2.2.2.2.2.2, pe.2 ≤ epCap

section GsOKOps

variable {S₂ : Sig} {fSort : CKASort → Ty S₂}
  {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {epCap idxCap maxAccCap used : ℕ}
variable {VpOK : (mapTy fSort vpT).denote → Prop}
  {RecOK : (mapTy fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase)
    (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety))).denote → Prop}
  {s : (mapTy fSort (cGsTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase)
    (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety) vpT)).denote}

theorem GsOK.mono {epCap' idxCap' maxAccCap' used' : ℕ} {VpOK' : (mapTy fSort vpT).denote → Prop}
    (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s)
    (hep : epCap ≤ epCap') (hidx : idxCap ≤ idxCap') (hma : maxAccCap ≤ maxAccCap')
    (hu : used ≤ used') (hvp : ∀ v, VpOK v → VpOK' v) :
    GsOK fSort epCap' idxCap' maxAccCap' used' VpOK' RecOK s :=
  ⟨hvp _ hs.vpA, hvp _ hs.vpB, hs.epA.trans hep, hs.epB.trans hep, hs.idxA.trans hidx, hs.idxB.trans hidx,
    fun x hx => (hs.tL_le x hx).trans hep, hs.trans_len.trans hu,
    fun r hr => ⟨(hs.trans_pos r hr).1.trans hep, (hs.trans_pos r hr).2.trans hma⟩, hs.trans_rec,
    hs.chall_len.trans hu, fun p hp => ⟨(hs.chall_pos p hp).1.trans hep, (hs.chall_pos p hp).2.trans hma⟩,
    fun t => (hs.maxAccA t).trans hma, fun t => (hs.maxAccB t).trans hma,
    hs.leaks_len.trans hu, fun lk hlk => (hs.leaks_le lk hlk).trans hep,
    hs.corrs_len.trans hu, fun pe hpe => (hs.corrs_le pe hpe).trans hep⟩

theorem GsOK.epP (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s) (p : Bool) :
    (if p then s.2.2.2.1.2 else s.2.2.2.1.1) ≤ epCap := by cases p; exact hs.epA; exact hs.epB

theorem GsOK.idxP (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s) (p : Bool) :
    (if p then s.2.2.2.2.1.2 else s.2.2.2.2.1.1) ≤ idxCap := by cases p; exact hs.idxA; exact hs.idxB

theorem GsOK.vpP (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s) (p : Bool) :
    VpOK (if p then s.1.2 else s.1.1) := by cases p; exact hs.vpA; exact hs.vpB

theorem GsOK.setWin (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s) (win' : Bool) :
    GsOK fSort epCap idxCap maxAccCap used VpOK RecOK (s.1, s.2.1, win', s.2.2.2) :=
  ⟨hs.vpA, hs.vpB, hs.epA, hs.epB, hs.idxA, hs.idxB, hs.tL_le, hs.trans_len, hs.trans_pos, hs.trans_rec,
    hs.chall_len, hs.chall_pos, hs.maxAccA, hs.maxAccB, hs.leaks_len, hs.leaks_le, hs.corrs_len, hs.corrs_le⟩

theorem GsOK.setStP (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s)
    (p : Bool) (vp' : (mapTy fSort vpT).denote) (hvp' : VpOK vp') :
    GsOK fSort epCap idxCap maxAccCap used VpOK RecOK
      (if p then (s.1.1, vp') else (vp', s.1.2), s.2) := by
  cases p <;> exact
    ⟨by first | exact hvp' | exact hs.vpA, by first | exact hs.vpB | exact hvp',
      hs.epA, hs.epB, hs.idxA, hs.idxB, hs.tL_le, hs.trans_len, hs.trans_pos, hs.trans_rec,
      hs.chall_len, hs.chall_pos, hs.maxAccA, hs.maxAccB, hs.leaks_len, hs.leaks_le, hs.corrs_len, hs.corrs_le⟩

/-- Initial state `cGsInitE vA vB b` satisfies `GsOK` at `used = 0`. -/
theorem gsOK_init (vA vB : (mapTy fSort vpT).denote) (b : Bool) (hA : VpOK vA) (hB : VpOK vB) :
    GsOK fSort epCap idxCap maxAccCap 0 VpOK RecOK
      ((vA, vB), b, false, (0, 0), (0, 0), none, [], [],
        (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []) :=
  ⟨hA, hB, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, (fun _ h => nomatch h),
    le_rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), le_rfl, (fun _ h => nomatch h),
    (fun _ => Nat.zero_le _), (fun _ => Nat.zero_le _), le_rfl, (fun _ h => nomatch h), le_rfl, (fun _ h => nomatch h)⟩

/-- `ValFitsW` derivation for mapped `cGsTy` from `GsOK`. -/
theorem gs_valFitsW {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}
    (hs : GsOK fSort epCap idxCap maxAccCap used VpOK RecOK s)
    (hEp : Fits w epCap) (hIdx : Fits w idxCap) (hMa : Fits w maxAccCap) (hU : Fits w used)
    (hVpF : ∀ v, VpOK v → ValFitsW w enc (mapTy fSort vpT) v) (hRecF : ∀ r, RecOK r → ValFitsW w enc
      (mapTy fSort (.prod (.base CKASort.msg) (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))) r.2) :
    ValFitsW w enc (mapTy fSort (cGsTy vpT)) s := by
  refine ⟨⟨hVpF _ hs.vpA, hVpF _ hs.vpB⟩, trivial, trivial,
    ⟨eng_fits_mono hs.epA hEp, eng_fits_mono hs.epB hEp⟩,
    ⟨eng_fits_mono hs.idxA hIdx, eng_fits_mono hs.idxB hIdx⟩, ?_,
    ⟨eng_fits_mono hs.trans_len hU, fun r hr =>
      ⟨⟨trivial, eng_fits_mono (hs.trans_pos r hr).1 hEp, eng_fits_mono (hs.trans_pos r hr).2 hMa⟩,
        hRecF r (hs.trans_rec r hr)⟩⟩,
    ⟨eng_fits_mono hs.chall_len hU, fun p hp =>
      ⟨trivial, eng_fits_mono (hs.chall_pos p hp).1 hEp, eng_fits_mono (hs.chall_pos p hp).2 hMa⟩⟩,
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩,
    ⟨fun t _ => eng_fits_mono (hs.maxAccA t) hMa, fun t _ => eng_fits_mono (hs.maxAccB t) hMa⟩,
    ⟨eng_fits_mono hs.leaks_len hU, fun lk hlk => eng_fits_mono (hs.leaks_le lk hlk) hEp⟩,
    ⟨eng_fits_mono hs.corrs_len hU, fun pe hpe => ⟨trivial, eng_fits_mono (hs.corrs_le pe hpe) hEp⟩⟩⟩
  cases ht : s.2.2.2.2.2.1 with
  | none => trivial
  | some x => exact eng_fits_mono (hs.tL_le x ht) hEp

end GsOKOps

/-- Combined `Nat` arithmetic word-fit bundle for the `DeliverForge` engine expressions. -/
structure EngineWordFit (w L Δ qep maxSkip l tStar epCap idxCap maxAccCap usedCap : ℕ) : Prop where
  fit2 : Fits w 2
  fitL1 : Fits w (L + 1)
  fitEpDelta : Fits w (epCap + Δ + 2)
  fitQep1 : Fits w (qep + 2)
  fitMaxAccSkip : Fits w (maxAccCap + maxSkip + 2)
  fitIdx1 : Fits w (idxCap + 2)
  fitUsed1 : Fits w (usedCap + 2)
  fitLShift : Fits w (l + 2)
  fitTStar : Fits w (tStar + Δ + 2)

end EngineState

/-! ## §3. Abstract `O₂`-Polymorphic `ExprOps` / `exprFitsW` / `GsOK` Preservation -/

section PureEngine

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "cRecTy'" =>
  cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR) (RSt := RSt)
    (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)

local macro "gs_no_ops" : tactic =>
  `(tactic| simp [cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
    cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cRecPos, posSender, posEpoch, posIdx, posEq,
    pSet, pGet, maxAccSet, maxAccGet, maxN, leN, boolEq, otherE, orE, healedByE, ltOptE,
    optNatEqE, maxOptE, sendsInE, receiverOfE, validGuessE, ExprOps, Expr.v0, Expr.v1, Expr.v2, *])

variable {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))}

private theorem exprOps_false_optNatLit (o : Option ℕ) :
    ExprOps (fun _ => False) (optNatLit (O' := O₁) (Γ' := Γ) o) := by cases o <;> trivial

theorem exprOps_false_cAuthOKE (L Δ : ℕ) {tL : Expr O₁ Γ (.opt .nat)} {tStar : Expr O₁ Γ .nat}
    {s : Expr O₁ Γ (cGsTy vpT)} (hL : ExprOps (fun _ => False) tL)
    (ht : ExprOps (fun _ => False) tStar) (hs : ExprOps (fun _ => False) s) :
    ExprOps (fun _ => False) (cAuthOKE L Δ tL tStar s) := by dsimp only [cAuthOKE, cCanonE]; gs_no_ops

theorem exprOps_false_authOutE {hsT : Ty SrcS} (L Δ : ℕ) (π : Policy)
    {es : Expr O₁ Γ (esTy vpT hsT)} (hes : ExprOps (fun _ => False) es) :
    ExprOps (fun _ => False) (authOutE L Δ π es) :=
  ⟨hes, ⟨trivial, trivial⟩, exprOps_false_cAuthOKE L Δ (exprOps_false_optNatLit π.tL) trivial trivial⟩

theorem exprOps_false_cCompContainsE (L : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cCompContainsE L s pos) := by dsimp only [cCompContainsE]; gs_no_ops

theorem exprOps_false_cDeleteE (L : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cDeleteE L s pos) := by
  dsimp only [cDeleteE, cCompDeleteE, cCompSetE]; gs_no_ops

theorem exprOps_false_cAcceptE (L : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    {st' : Expr O₁ Γ vpT} {pos : Expr O₁ Γ posTy} (hs : ExprOps (fun _ => False) s)
    (hp : ExprOps (fun _ => False) p) (hst : ExprOps (fun _ => False) st')
    (hpos : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cAcceptE L s p st' pos) := by
  have hd := exprOps_false_cDeleteE L hs hpos; dsimp only [cAcceptE]; gs_no_ops

theorem exprOps_false_cEpMgmtE (Δ qep : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {p bad : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p)
    (hb : ExprOps (fun _ => False) bad) :
    ExprOps (fun _ => False) (cEpMgmtE Δ qep s p bad) := by
  dsimp only [cEpMgmtE, cSafeChE, cLeakE]; gs_no_ops

theorem exprOps_false_cRecordE (L Δ : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    {st' : Expr O₁ Γ vpT} {r : Expr O₁ Γ cRecTy} {isCh : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p)
    (hst : ExprOps (fun _ => False) st') (hr : ExprOps (fun _ => False) r)
    (hc : ExprOps (fun _ => False) isCh) :
    ExprOps (fun _ => False) (cRecordE L Δ s p st' r isCh) := by
  dsimp only [cRecordE, cSafeChE, cCompInsertE, cCompSetE]; gs_no_ops

theorem exprOps_false_cChallContainsE (L : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cChallContainsE L s pos) := by dsimp only [cChallContainsE]; gs_no_ops

theorem exprOps_false_cMustBeCorrectE (L maxSkip : ℕ) {s : Expr O₁ Γ (cGsTy vpT)}
    {p : Expr O₁ Γ .bool} {r : Expr O₁ Γ cRecTy} (hs : ExprOps (fun _ => False) s)
    (hp : ExprOps (fun _ => False) p) (hr : ExprOps (fun _ => False) r) :
    ExprOps (fun _ => False) (cMustBeCorrectE L maxSkip s p r) := by
  dsimp only [cMustBeCorrectE, cCompContainsE]; gs_no_ops

theorem exprOps_false_cTrivialE (L Δ : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cTrivialE L Δ s pos) := by
  dsimp only [cTrivialE, cCompContainsE]; gs_no_ops

theorem exprOps_false_cTrivialB1E (L tStar : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {pos : Expr O₁ Γ posTy}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) pos) :
    ExprOps (fun _ => False) (cTrivialB1E L tStar s pos) := by
  have ht := exprOps_false_cTrivialE L 2 hs hp; dsimp only [cTrivialB1E]; gs_no_ops

theorem exprOps_false_cCorrAllowedPaperE (L : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (cCorrAllowedPaperE L s p) := by dsimp only [cCorrAllowedPaperE]; gs_no_ops

theorem exprOps_false_cAfterCorrShiftedE (L l : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (cAfterCorrShiftedE L l s p) := by
  dsimp only [cAfterCorrShiftedE, cCompInsertE, cCompSetE, cLeakE]; gs_no_ops

theorem exprOps_false_leakDoomE (L : ℕ) (π : Policy) {g g' : Expr O₁ Γ (cGsTy vpT)}
    (hg : ExprOps (fun _ => False) g) (hg' : ExprOps (fun _ => False) g') :
    ExprOps (fun _ => False) (leakDoomE L π g g') := by
  cases h : π.tL <;> (dsimp only [leakDoomE, optNatLit, h]; gs_no_ops)

theorem exprOps_false_corrDoomE (π : Policy) {g : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    (hg : ExprOps (fun _ => False) g) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (corrDoomE π g p) := by
  cases ha : π.auth <;> cases ht : π.tL <;> (dsimp only [corrDoomE, ha, optNatLit, ht]; gs_no_ops)

end PureEngine

section AbstractCompile

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
  {S₂ : Sig} {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {O₂ : Ops S₂} {ι : Type} {Tspec : OracleSpec ι}
  {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) Tspec}
  {I₂ : Iface S₂ Tspec} {auxT : Ty S₂}
  {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "cRecTy'" =>
  cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR) (RSt := RSt)
    (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)
local notation "cE" => compilePureAuxExpr

variable (M : PureAuxBundle (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) S₂ O₁ O₂ I₁ I₂ auxT)
  {vpT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))}

theorem exprFitsW_cCanonE (L : ℕ) (hL : Fits w L)
    (tStar : Expr O₁ Γ .nat) (s : Expr O₁ Γ (cGsTy vpT)) (ρ : Env (mapCtx M.fSort auxT Γ))
    (ht : exprFitsW w enc (cE M tStar) ρ) (hs : exprFitsW w enc (cE M s) ρ) :
    exprFitsW w enc (cE M (cCanonE L tStar s)) ρ := by
  refine ⟨⟨ht, hs⟩, hL, trivial, trivial, fun _ _ _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
  split_ifs
  · refine ⟨trivial, ?_⟩
    cases _ : (cE M (Expr.v1 : Expr O₁ (.nat :: .opt .nat :: .prod .nat (cGsTy vpT) :: Γ) (.opt .nat))).eval _ with
    | none => exact trivial
    | some _ => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, by split_ifs <;> trivial⟩
  · exact trivial

theorem exprFitsW_cAuthOKE (L Δ : ℕ) (h2 : Fits w 2) (hL : Fits w L)
    (tL : Expr O₁ Γ (.opt .nat)) (tStar : Expr O₁ Γ .nat) (s : Expr O₁ Γ (cGsTy vpT))
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hLt : exprFitsW w enc (cE M tL) ρ)
    (ht : exprFitsW w enc (cE M tStar) ρ) (hs : exprFitsW w enc (cE M s) ρ)
    (hsum : ∀ x, (cE M tL).eval ρ = some x → Fits w Δ ∧ Fits w (x + Δ)) :
    exprFitsW w enc (cE M (cAuthOKE L Δ tL tStar s)) ρ :=
  ⟨⟨hLt, ht, hs⟩, ⟨⟨⟨exprFitsW_validGuessE trivial trivial hsum,
    exprFitsW_optNatEqE (exprFitsW_cCanonE M L hL (.fst (.snd .v0)) (.snd (.snd .v0)) _
      trivial trivial) trivial⟩,
    ⟨hL, trivial, fun _ _ => ⟨exprFitsW_ltOptE trivial trivial, trivial, trivial⟩⟩⟩,
    ⟨hL, trivial, fun _ _ => ⟨exprFitsW_boolEq trivial (exprFitsW_receiverOfE h2 trivial),
      exprFitsW_ltOptE trivial trivial⟩⟩⟩⟩

theorem exprFitsW_leakDoomE (L : ℕ) (π : Policy) (g g' : Expr O₁ Γ (cGsTy vpT))
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hL : Fits w L) (htStar : Fits w π.tStar)
    (htL : ∀ x, π.tL = some x → Fits w x) (hg : exprFitsW w enc (cE M g) ρ)
    (hg' : exprFitsW w enc (cE M g') ρ) : exprFitsW w enc (cE M (leakDoomE L π g g')) ρ :=
  ⟨⟨hg, hg'⟩, exprFitsW_orE ⟨hL, trivial, fun _ _ => ⟨exprFitsW_ltOptE
      (by cases h : π.tL with | none => exact trivial | some v => exact htL v h)
      trivial, trivial, htStar⟩⟩
    ⟨⟨hL, trivial, fun _ _ => exprFitsW_leN htStar trivial⟩, exprFitsW_pGet trivial trivial, htStar⟩⟩

theorem exprFitsW_corrDoomE (π : Policy) (g : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool)
    (ρ : Env (mapCtx M.fSort auxT Γ)) (htStar : Fits w π.tStar)
    (htL : ∀ x, π.tL = some x → Fits w x) (hg : exprFitsW w enc (cE M g) ρ)
    (hp : exprFitsW w enc (cE M p) ρ) : exprFitsW w enc (cE M (corrDoomE π g p)) ρ := by
  dsimp only [corrDoomE]; cases π.auth
  · exact ⟨⟨hg, hp⟩, exprFitsW_boolEq trivial trivial, ⟨⟨exprFitsW_pGet trivial trivial, htStar⟩,
      exprFitsW_leN htStar (exprFitsW_maxN trivial trivial)⟩⟩
  · exact ⟨⟨hg, hp⟩, exprFitsW_boolEq trivial trivial, exprFitsW_ltOptE
      (by cases hl : π.tL with | none => exact trivial | some v => exact htL v hl)
      (exprFitsW_pGet trivial trivial)⟩

theorem exprFitsW_cCompSetE (m : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (pos : Expr O₁ Γ posTy) (val : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hm : exprFitsW w enc (cE M m) ρ) (hp : exprFitsW w enc (cE M pos) ρ)
    (hv : exprFitsW w enc (cE M val) ρ) : exprFitsW w enc (cE M (cCompSetE m pos val)) ρ :=
  ⟨⟨hm, hp, hv⟩, exprFitsW_pSet trivial trivial ⟨exprFitsW_pGet trivial trivial, trivial,
    ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial, trivial⟩⟩

theorem exprFitsW_cCompContainsE (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy)
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hs : exprFitsW w enc (cE M s) ρ)
    (hp : exprFitsW w enc (cE M pos) ρ) : exprFitsW w enc (cE M (cCompContainsE L s pos)) ρ :=
  ⟨⟨hs, hp⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩

theorem exprFitsW_cChallContainsE (L : ℕ) (hL : Fits w L) (s : Expr O₁ Γ (cGsTy vpT))
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : exprFitsW w enc (cE M s) ρ) (hp : exprFitsW w enc (cE M pos) ρ) :
    exprFitsW w enc (cE M (cChallContainsE L s pos)) ρ :=
  ⟨⟨hs, hp⟩, hL, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩

theorem exprFitsW_cCorrAllowedPaperE (L : ℕ) (hL : Fits w L) (s : Expr O₁ Γ (cGsTy vpT))
    (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : exprFitsW w enc (cE M s) ρ) (hp : exprFitsW w enc (cE M p) ρ) :
    exprFitsW w enc (cE M (cCorrAllowedPaperE L s p)) ρ :=
  ⟨⟨hs, hp⟩, hL, trivial, fun _ _ => exprFitsW_boolEq trivial trivial⟩

theorem exprFitsW_cLeakE (s : Expr O₁ Γ (cGsTy vpT)) (l : Expr O₁ Γ .nat)
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hs : exprFitsW w enc (cE M s) ρ)
    (hl : exprFitsW w enc (cE M l) ρ)
    (hlen : Fits w (((cE M s).eval ρ).2.2.2.2.2.2.2.2.2.2.1.length + 1)) :
    exprFitsW w enc (cE M (cLeakE s l)) ρ :=
  ⟨⟨hs, hl⟩, trivial, trivial, trivial, trivial, trivial, exprFitsW_maxOptE trivial trivial,
    trivial, trivial, trivial, trivial, ⟨exprFitsW_maxOptE trivial trivial, trivial, hlen⟩, trivial⟩

theorem exprFitsW_cDeleteE (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1))
    (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : exprFitsW w enc (cE M s) ρ) (hp : exprFitsW w enc (cE M pos) ρ) :
    exprFitsW w enc (cE M (cDeleteE L s pos)) ρ := by
  have hfl : ∀ {α : Type} (p : α → List α → Bool) (xs : List α) (j : ℕ),
      Fits w ((List.foldr (fun x acc => if p x acc then x :: acc else acc) []
        (List.drop (j + 1) (xs.take L))).length + 1) :=
    fun p xs j => eng_fits_mono (Nat.succ_le_succ ((foldr_filter_length_le p _).trans (by list_solve))) hL1
  refine ⟨⟨hs, hp⟩, trivial, trivial, trivial, trivial, trivial, trivial,
    ⟨hL, trivial, trivial, fun j _ _ => ⟨exprFitsW_posEq trivial trivial,
      by split_ifs; exact ⟨trivial, trivial, hfl _ _ j⟩; exact trivial⟩⟩,
    ⟨hL, trivial, trivial, fun j _ _ => ⟨exprFitsW_posEq trivial trivial,
      by split_ifs; exact ⟨trivial, trivial, hfl _ _ j⟩; exact trivial⟩⟩,
    ⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial
      ⟨exprFitsW_pGet trivial trivial, trivial, ⟨exprFitsW_pGet trivial trivial, trivial⟩,
        trivial, trivial⟩⟩,
    trivial, trivial, trivial⟩

theorem exprFitsW_cAcceptE (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1))
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : exprFitsW w enc (cE M s) ρ) (hp : exprFitsW w enc (cE M p) ρ)
    (hst : exprFitsW w enc (cE M st') ρ) (hpos : exprFitsW w enc (cE M pos) ρ) :
    exprFitsW w enc (cE M (cAcceptE L s p st' pos)) ρ :=
  ⟨⟨exprFitsW_cDeleteE M L hL hL1 s pos ρ hs hpos, hp, hst, hpos⟩,
    exprFitsW_pSet trivial trivial trivial, trivial, trivial,
    exprFitsW_pSet trivial trivial (exprFitsW_maxN (exprFitsW_pGet trivial trivial) trivial),
    trivial, trivial, trivial, trivial, trivial,
    exprFitsW_maxAccSet trivial trivial trivial
      (exprFitsW_maxN (exprFitsW_maxAccGet trivial trivial trivial) trivial),
    trivial, trivial⟩

section GsCompile

variable {epCap idxCap maxAccCap used : ℕ}
  {VpOK : (mapTy M.fSort vpT).denote → Prop}
  {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase)
    (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety))).denote → Prop}

theorem exprFitsW_cMustBeCorrectE (L maxSkip : ℕ) (s : Expr O₁ Γ (cGsTy vpT))
    (p : Expr O₁ Γ .bool) (r : Expr O₁ Γ cRecTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hsF : exprFitsW w enc (cE M s) ρ) (hpF : exprFitsW w enc (cE M p) ρ)
    (hrF : exprFitsW w enc (cE M r) ρ) :
    exprFitsW w enc (cE M (cMustBeCorrectE L maxSkip s p r)) ρ := by
  have hma_le : (if (cE M p).eval ρ then ((cE M s).eval ρ).2.2.2.2.2.2.2.2.2.1.2
      else ((cE M s).eval ρ).2.2.2.2.2.2.2.2.2.1.1) ((cE M r).eval ρ).1.2.1 ≤ maxAccCap := by
    cases (cE M p).eval ρ; exact hs.maxAccA _; exact hs.maxAccB _
  exact ⟨⟨hsF, hpF, hrF⟩, ⟨⟨trivial, trivial⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩,
    exprFitsW_leN trivial ⟨⟨exprFitsW_maxAccGet trivial trivial trivial,
      eng_fits_mono (by bound_solve) hSkipFit,
      eng_fits_mono (Nat.le_succ_of_le (Nat.add_le_add_right hma_le maxSkip)) hSkipFit⟩,
      eng_fits_mono (by bound_solve) hSkipFit,
      eng_fits_mono (Nat.succ_le_succ (Nat.add_le_add_right hma_le maxSkip)) hSkipFit⟩⟩

theorem exprFitsW_cTrivialE (L Δ : ℕ) (hL : Fits w L) (hEpD : Fits w (epCap + Δ))
    (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hsF : exprFitsW w enc (cE M s) ρ) (hpF : exprFitsW w enc (cE M pos) ρ) :
    exprFitsW w enc (cE M (cTrivialE L Δ s pos)) ρ :=
  ⟨⟨hsF, hpF⟩, exprFitsW_orE ⟨⟨trivial, trivial⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩
    ⟨⟨hL, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩,
      exprFitsW_healedByE trivial trivial fun x hx =>
        ⟨eng_fits_mono (by bound_solve) hEpD,
          eng_fits_mono (Nat.add_le_add_right (hs.tL_le x hx) Δ) hEpD⟩⟩⟩

theorem exprFitsW_cTrivialB1E (L tStar : ℕ) (hL : Fits w L) (hEp2 : Fits w (epCap + 2))
    (htStar : Fits w tStar) (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy)
    (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hsF : exprFitsW w enc (cE M s) ρ) (hpF : exprFitsW w enc (cE M pos) ρ) :
    exprFitsW w enc (cE M (cTrivialB1E L tStar s pos)) ρ :=
  exprFitsW_orE (exprFitsW_cTrivialE M L 2 hL hEp2 s pos ρ hs hsF hpF)
    ⟨⟨hpF, htStar⟩, ⟨hpF, exprFitsW_leN hsF hsF, by split_ifs <;> exact hsF⟩⟩

theorem gsOK_cLeakE (s : Expr O₁ Γ (cGsTy vpT)) (l : Expr O₁ Γ .nat)
    (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hl : (cE M l).eval ρ ≤ epCap) :
    GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK ((cE M (cLeakE s l)).eval ρ) := by
  let sv := (cE M s).eval ρ; let lv := (cE M l).eval ρ
  let m : ℕ := (maxOptE (O' := O₂) (.fst (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero))))))))
      (.snd (.var .zero))).eval (Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .nat)) (sv, lv) ρ)
  have hm : m ≤ epCap := by
    dsimp only [m]; rw [eval_maxOptE]; dsimp only [Expr.eval, Env.get_cons_zero]
    cases ht : sv.2.2.2.2.2.1 with | none => exact hl | some x => exact max_le (hs.tL_le x ht) hl
  have hval : (cE M (cLeakE s l)).eval ρ =
      (sv.1, sv.2.1, sv.2.2.1, sv.2.2.2.1, sv.2.2.2.2.1, some m,
        sv.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.2.1,
        sv.2.2.2.2.2.2.2.2.2.1, m :: sv.2.2.2.2.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.2.2.2.2) := rfl
  rw [hval]
  exact ⟨hs.vpA, hs.vpB, hs.epA, hs.epB, hs.idxA, hs.idxB,
    (fun _ hx => by cases Option.some.inj hx; exact hm), Nat.le_succ_of_le hs.trans_len,
    hs.trans_pos, hs.trans_rec, Nat.le_succ_of_le hs.chall_len, hs.chall_pos, hs.maxAccA, hs.maxAccB,
    Nat.succ_le_succ hs.leaks_len,
    (fun lk hlk => by rcases List.mem_cons.1 hlk with rfl | hmem; exact hm; exact hs.leaks_le lk hmem),
    Nat.le_succ_of_le hs.corrs_len, hs.corrs_le⟩

theorem gsOK_cDeleteE (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (pos : Expr O₁ Γ posTy)
    (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ)) :
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M (cDeleteE L s pos)).eval ρ) := by
  dsimp only [cDeleteE, compilePureAuxExpr, Expr.eval]
  generalize (cE M s).eval ρ = sv at hs ⊢; generalize (cE M pos).eval ρ = pv
  exact ⟨hs.vpA, hs.vpB, hs.epA, hs.epB, hs.idxA, hs.idxB, hs.tL_le,
    (foldr_filter_length_le _ _).trans (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hs.trans_len),
    fun r hr => hs.trans_pos r (List.mem_of_mem_take (foldr_filter_mem _ _ hr)),
    fun r hr => hs.trans_rec r (List.mem_of_mem_take (foldr_filter_mem _ _ hr)),
    (foldr_filter_length_le _ _).trans (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hs.chall_len),
    fun p hp => hs.chall_pos p (List.mem_of_mem_take (foldr_filter_mem _ _ hp)),
    hs.maxAccA, hs.maxAccB, hs.leaks_len, hs.leaks_le, hs.corrs_len, hs.corrs_le⟩

private theorem gsOK_cAcceptE_body (sv : (mapTy M.fSort (cGsTy vpT)).denote) (pv : Bool)
    (stv : (mapTy M.fSort vpT).denote) (posv : Bool × ℕ × ℕ) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hd : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK sv)
    (hvp' : VpOK stv) (hposEp : posv.2.1 ≤ epCap) (hposIdx : posv.2.2 ≤ maxAccCap) :
    let Γ₁ : List (Ty SrcS) := .prod (cGsTy vpT) (.prod .bool (.prod vpT posTy)) :: Γ
    let ρ₁ : Env (mapCtx M.fSort auxT Γ₁) :=
      Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool (.prod vpT posTy)))) (sv, pv, stv, posv) ρ
    let s1 : Expr O₁ Γ₁ (cGsTy vpT) := .fst .v0; let p0 : Expr O₁ Γ₁ .bool := .fst (.snd .v0)
    let st0 : Expr O₁ Γ₁ vpT := .fst (.snd (.snd .v0)); let pos0 : Expr O₁ Γ₁ posTy := .snd (.snd (.snd .v0))
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      ((cE M (cGsMk (pSet (cGsSt s1) p0 st0) (cGsB s1) (cGsWin s1)
        (pSet (cGsEpoch s1) p0 (maxN (pGet (cGsEpoch s1) p0) (posEpoch pos0)))
        (cGsIdx s1) (cGsTL s1) (cGsTrans s1) (cGsChall s1) (cGsComp s1)
        (maxAccSet (cGsMaxAcc s1) p0 (posEpoch pos0)
          (maxN (maxAccGet (cGsMaxAcc s1) p0 (posEpoch pos0)) (posIdx pos0)))
        (cGsLeaks s1) (cGsCorrs s1))).eval ρ₁) := by
  intro Γ₁ ρ₁ s1 p0 st0 pos0
  let vpE := pSet (cGsSt s1) p0 st0
  let epE := pSet (cGsEpoch s1) p0 (maxN (pGet (cGsEpoch s1) p0) (posEpoch pos0))
  let maVal : Expr O₁ Γ₁ .nat := maxN (maxAccGet (cGsMaxAcc s1) p0 (posEpoch pos0)) (posIdx pos0)
  let maE := maxAccSet (cGsMaxAcc s1) p0 (posEpoch pos0) maVal
  have hvp : VpOK ((cE M vpE).eval ρ₁).1 ∧ VpOK ((cE M vpE).eval ρ₁).2 := by
    rw [show (cE M vpE).eval ρ₁ = _ from eval_pSet (cE M (cGsSt s1)) (cE M p0) (cE M st0) ρ₁]
    cases (cE M p0).eval ρ₁ <;> [exact ⟨hvp', hd.vpB⟩; exact ⟨hd.vpA, hvp'⟩]
  have hep : ((cE M epE).eval ρ₁).1 ≤ epCap ∧ ((cE M epE).eval ρ₁).2 ≤ epCap := by
    rw [show (cE M epE).eval ρ₁ = _ from eval_pSet (cE M (cGsEpoch s1)) (cE M p0) _ ρ₁,
      show (cE M (maxN (pGet (cGsEpoch s1) p0) (posEpoch pos0))).eval ρ₁ = _ from
        eval_maxN (cE M (pGet (cGsEpoch s1) p0)) (cE M (posEpoch pos0)) ρ₁,
      show (cE M (pGet (cGsEpoch s1) p0)).eval ρ₁ = _ from eval_pGet (cE M (cGsEpoch s1)) (cE M p0) ρ₁]
    cases (cE M p0).eval ρ₁ <;> [exact ⟨max_le hd.epA hposEp, hd.epB⟩; exact ⟨hd.epA, max_le hd.epB hposEp⟩]
  have hmaVal : (cE M maVal).eval ρ₁ ≤ maxAccCap := by
    rw [show (cE M maVal).eval ρ₁ = _ from
        eval_maxN (cE M (maxAccGet (cGsMaxAcc s1) p0 (posEpoch pos0))) (cE M (posIdx pos0)) ρ₁,
      show (cE M (maxAccGet (cGsMaxAcc s1) p0 (posEpoch pos0))).eval ρ₁ = _ from
        eval_maxAccGet (cE M (cGsMaxAcc s1)) (cE M p0) (cE M (posEpoch pos0)) ρ₁]
    exact max_le (by split_ifs <;> [exact hd.maxAccB _; exact hd.maxAccA _]) hposIdx
  have hma : (∀ t, ((cE M maE).eval ρ₁).1 t ≤ maxAccCap) ∧ (∀ t, ((cE M maE).eval ρ₁).2 t ≤ maxAccCap) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [show ((cE M maE).eval ρ₁).1 t = _ from
        eval_maxAccSet_fst (cE M (cGsMaxAcc s1)) (cE M p0) (cE M (posEpoch pos0)) (cE M maVal) ρ₁ t]
      split_ifs; exact hmaVal; exact hd.maxAccA t
    · rw [show ((cE M maE).eval ρ₁).2 t = _ from
        eval_maxAccSet_snd (cE M (cGsMaxAcc s1)) (cE M p0) (cE M (posEpoch pos0)) (cE M maVal) ρ₁ t]
      split_ifs; exact hmaVal; exact hd.maxAccB t
  have hval : (cE M (cGsMk vpE (cGsB s1) (cGsWin s1) epE (cGsIdx s1) (cGsTL s1) (cGsTrans s1)
        (cGsChall s1) (cGsComp s1) maE (cGsLeaks s1) (cGsCorrs s1))).eval ρ₁ =
      ((cE M vpE).eval ρ₁, sv.2.1, sv.2.2.1, (cE M epE).eval ρ₁, sv.2.2.2.2.1, sv.2.2.2.2.2.1,
        sv.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.2.1, (cE M maE).eval ρ₁,
        sv.2.2.2.2.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.2.2.2.2) := rfl
  rw [hval]
  exact ⟨hvp.1, hvp.2, hep.1, hep.2, hd.idxA, hd.idxB, hd.tL_le, hd.trans_len, hd.trans_pos, hd.trans_rec,
    hd.chall_len, hd.chall_pos, hma.1, hma.2, hd.leaks_len, hd.leaks_le, hd.corrs_len, hd.corrs_le⟩

theorem gsOK_cAcceptE (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool)
    (st' : Expr O₁ Γ vpT) (pos : Expr O₁ Γ posTy) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hvp' : VpOK ((cE M st').eval ρ)) (hposEp : ((cE M pos).eval ρ).2.1 ≤ epCap)
    (hposIdx : ((cE M pos).eval ρ).2.2 ≤ maxAccCap) :
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M (cAcceptE L s p st' pos)).eval ρ) :=
  gsOK_cAcceptE_body M ((cE M (cDeleteE L s pos)).eval ρ) ((cE M p).eval ρ) ((cE M st').eval ρ)
    ((cE M pos).eval ρ) ρ (gsOK_cDeleteE M L s pos ρ hs) hvp' hposEp hposIdx

private theorem exprFitsW_cEpMgmtE_body (Δ qep : ℕ) (sv : (mapTy M.fSort (cGsTy vpT)).denote)
    (pv bv : Bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK sv)
    (h2 : Fits w 2) (hQep : Fits w qep) (hEp1 : Fits w (epCap + 1))
    (hEpDelta : Fits w (epCap + Δ)) (hU1 : Fits w (used + 1)) :
    let Γ₁ : List (Ty SrcS) := .prod (cGsTy vpT) (.prod .bool .bool) :: Γ
    let ρ₁ : Env (mapCtx M.fSort auxT Γ₁) :=
      Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool .bool))) (sv, pv, bv) ρ
    exprFitsW w enc (cE M (
      let s0 : Expr O₁ Γ₁ (cGsTy vpT) := .fst .v0
      let p0 : Expr O₁ Γ₁ .bool := .fst (.snd .v0)
      let b0 : Expr O₁ Γ₁ .bool := .snd (.snd .v0)
      let epNext : Expr O₁ Γ₁ .nat := .add (pGet (cGsEpoch s0) p0) (.nat 1)
      .ite (sendsInE p0 epNext)
        (.ite (.lt (.nat qep) epNext) .none
          (.letE (.ite (.and b0 (.not (cSafeChE Δ s0 p0))) (cLeakE s0 epNext) s0)
            (.some (cGsMk (cGsSt .v0) (cGsB .v0) (cGsWin .v0)
              (pSet (cGsEpoch .v0) (.fst (.snd .v1)) (.add (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
              (pSet (cGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
              (cGsTL .v0) (cGsTrans .v0) (cGsChall .v0) (cGsComp .v0) (cGsMaxAcc .v0)
              (cGsLeaks .v0) (cGsCorrs .v0)))))
        (.ite (.lt (.nat qep) (pGet (cGsEpoch s0) p0)) .none (.some s0)))) ρ₁ := by
  intro Γ₁ ρ₁
  have h1 : Fits w 1 := eng_fits_mono (by bound_solve) h2
  have h0 : Fits w 0 := eng_fits_mono (by bound_solve) h2
  have hΔ : Fits w Δ := eng_fits_mono (by bound_solve) hEpDelta
  have hEpFit : Fits w ((if pv then sv.2.2.2.1.2 else sv.2.2.2.1.1) + 1) :=
    eng_fits_mono (Nat.succ_le_succ (hs.epP pv)) hEp1
  refine ⟨exprFitsW_sendsInE h2 trivial ⟨exprFitsW_pGet trivial trivial, h1, hEpFit⟩, ?_⟩
  split_ifs
  · refine ⟨⟨hQep, exprFitsW_pGet trivial trivial, h1, hEpFit⟩, ?_⟩
    split_ifs
    · exact trivial
    · refine ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
          fun x hx => ⟨hΔ, eng_fits_mono (Nat.add_le_add_right (hs.tL_le x hx) Δ) hEpDelta⟩⟩⟩, ?_⟩,
        trivial, trivial, trivial, exprFitsW_pSet trivial trivial ⟨exprFitsW_pGet trivial trivial, h1, ?_⟩,
        exprFitsW_pSet trivial trivial h0, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      · split_ifs
        · exact exprFitsW_cLeakE M (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
            ρ₁ trivial ⟨exprFitsW_pGet trivial trivial, h1, hEpFit⟩ (eng_fits_mono (Nat.succ_le_succ hs.leaks_len) hU1)
        · exact trivial
      · let condE : Expr O₁ Γ₁ .bool := .and (.snd (.snd .v0)) (.not (cSafeChE Δ (.fst .v0) (.fst (.snd .v0))))
        let leakE : Expr O₁ Γ₁ (cGsTy vpT) := cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
        have heqS1 : ((cE M (.ite condE leakE (.fst .v0))).eval ρ₁).2.2.2.1 = sv.2.2.2.1 := by
          change ((if (cE M condE).eval ρ₁ = true then (cE M leakE).eval ρ₁ else sv).2.2.2.1) = _
          split_ifs <;> rfl
        have hpEp : Fits w ((if pv then ((cE M (.ite condE leakE (.fst .v0))).eval ρ₁).2.2.2.1.2
            else ((cE M (.ite condE leakE (.fst .v0))).eval ρ₁).2.2.2.1.1) + 1) := by
          rw [heqS1]; exact hEpFit
        exact hpEp
  · exact ⟨⟨hQep, exprFitsW_pGet trivial trivial⟩, by split_ifs <;> exact trivial⟩

theorem exprFitsW_cEpMgmtE (Δ qep : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p bad : Expr O₁ Γ .bool)
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hsF : exprFitsW w enc (cE M s) ρ)
    (hpF : exprFitsW w enc (cE M p) ρ) (hbF : exprFitsW w enc (cE M bad) ρ)
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (h2 : Fits w 2) (hQep : Fits w qep) (hEp1 : Fits w (epCap + 1))
    (hEpDelta : Fits w (epCap + Δ)) (hU1 : Fits w (used + 1)) :
    exprFitsW w enc (cE M (cEpMgmtE Δ qep s p bad)) ρ :=
  ⟨⟨hsF, hpF, hbF⟩, exprFitsW_cEpMgmtE_body M Δ qep ((cE M s).eval ρ)
    ((cE M p).eval ρ) ((cE M bad).eval ρ) ρ hs h2 hQep hEp1 hEpDelta hU1⟩

theorem exprFitsW_cRecordE (L Δ : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool)
    (st' : Expr O₁ Γ vpT) (r : Expr O₁ Γ cRecTy) (isCh : Expr O₁ Γ .bool)
    (ρ : Env (mapCtx M.fSort auxT Γ)) (hsF : exprFitsW w enc (cE M s) ρ)
    (hpF : exprFitsW w enc (cE M p) ρ) (hstF : exprFitsW w enc (cE M st') ρ)
    (hrF : exprFitsW w enc (cE M r) ρ) (hcF : exprFitsW w enc (cE M isCh) ρ)
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hEpDelta : Fits w (epCap + Δ)) (hU1 : Fits w (used + 1)) :
    exprFitsW w enc (cE M (cRecordE L Δ s p st' r isCh)) ρ :=
  ⟨⟨hsF, hpF, hstF, hrF, hcF⟩, exprFitsW_pSet trivial trivial trivial, trivial, trivial, trivial,
    exprFitsW_pSet trivial trivial trivial, trivial,
    ⟨trivial, trivial, eng_fits_mono (Nat.succ_le_succ hs.trans_len) hU1⟩,
    ⟨trivial, by split_ifs; exact ⟨trivial, trivial, eng_fits_mono (Nat.succ_le_succ hs.chall_len) hU1⟩; exact trivial⟩,
    ⟨⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
      fun x hx => ⟨eng_fits_mono (by bound_solve) hEpDelta,
        eng_fits_mono (Nat.add_le_add_right (hs.tL_le x hx) Δ) hEpDelta⟩⟩,
      by split_ifs; exact trivial; exact ⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial
        ⟨exprFitsW_pGet trivial trivial, trivial, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial, trivial⟩⟩⟩,
    trivial, trivial, trivial⟩

/-- Shared `exprFitsW` backbone for `cAfterCorrE` and `cAfterCorrShiftedE`. -/
theorem exprFitsW_cAfterCorr_gen (L : ℕ) (hL : Fits w L) (hU1 : Fits w (used + 1))
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool)
    (lkExpr : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) .nat) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hsF : exprFitsW w enc (cE M s) ρ) (hpF : exprFitsW w enc (cE M p) ρ)
    (hlkF : exprFitsW w enc (cE M lkExpr)
      (.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .bool)) ((cE M s).eval ρ, (cE M p).eval ρ) ρ)) :
    let compE : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))) :=
      .foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
        (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1)
    let s1E := cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
      (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
      (cGsTrans (.fst .v0)) (cGsChall (.fst .v0)) compE
      (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0))
    let s2E := cLeakE s1E lkExpr
    exprFitsW w enc (cE M (.letE (.pair s p)
      (cGsMk (cGsSt s2E) (cGsB s2E) (cGsWin s2E) (cGsEpoch s2E) (cGsIdx s2E) (cGsTL s2E)
        (cGsTrans s2E) (cGsChall s2E) (cGsComp s2E) (cGsMaxAcc s2E) (cGsLeaks s2E)
        (.cons (.pair (.snd .v0) (pGet (cGsEpoch (.fst .v0)) (.snd .v0))) (cGsCorrs s2E))))) ρ := by
  intro compE s1E s2E
  have hcompF : exprFitsW w enc (cE M compE) (.cons ((cE M s).eval ρ, (cE M p).eval ρ) ρ) :=
    ⟨hL, trivial, trivial, fun _ _ _ => ⟨exprFitsW_boolEq trivial trivial, by
      split_ifs
      · exact ⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial
          ⟨exprFitsW_pGet trivial trivial, trivial, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial, trivial⟩⟩
      · exact trivial⟩⟩
  have hLeakL := exprFitsW_cLeakE M s1E lkExpr (.cons ((cE M s).eval ρ, (cE M p).eval ρ) ρ)
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hcompF, trivial, trivial, trivial⟩
    hlkF (eng_fits_mono (Nat.succ_le_succ hs.leaks_len) hU1)
  exact ⟨⟨hsF, hpF⟩, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL, hLeakL,
    hLeakL, hLeakL, ⟨⟨trivial, exprFitsW_pGet trivial trivial⟩, hLeakL,
      eng_fits_mono (Nat.succ_le_succ hs.corrs_len) hU1⟩⟩

theorem exprFitsW_cAfterCorrShiftedE (L l : ℕ) (hL : Fits w L) (hlFit : Fits w l)
    (hEp1 : Fits w (epCap + 1)) (hU1 : Fits w (used + 1))
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hsF : exprFitsW w enc (cE M s) ρ) (hpF : exprFitsW w enc (cE M p) ρ) :
    exprFitsW w enc (cE M (cAfterCorrShiftedE L l s p)) ρ := by
  dsimp only [cAfterCorrShiftedE]
  exact exprFitsW_cAfterCorr_gen M L hL hU1 s p
    (.ite (.and (.eqN (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))) (.nat l))
        (leN (.add (pGet (cGsEpoch (.fst .v0)) (.snd .v0)) (.nat 1)) (.nat l)))
      (.nat (l - 1)) (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))))
    ρ hs hsF hpF
    ⟨⟨⟨exprFitsW_maxN trivial trivial, hlFit⟩,
      exprFitsW_leN ⟨exprFitsW_pGet trivial trivial, eng_fits_mono (by bound_solve) hEp1,
        eng_fits_mono (Nat.succ_le_succ (hs.epP _)) hEp1⟩ hlFit⟩,
      by split_ifs; exact eng_fits_mono (by bound_solve) hlFit; exact exprFitsW_maxN trivial trivial⟩

end GsCompile

end AbstractCompile

/-! ## §4. Lifted `0`-Work `authOutE` & `optTEqE` / `hdrEqE` / `hdrCtEqE` / `cInTransitE` -/

section LiftedHelpers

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
  {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "cRecTy'" =>
  cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR) (RSt := RSt)
    (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)
local notation "ckaHdrCtT'" => ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "cE" => compilePureAuxExpr
local macro "SOk" P:term:arg c:term:arg Q:term:arg B:term:arg : term =>
  `(SessOK w enc A Wd $P $c $Q $B)
set_option quotPrecheck false in
local notation "Den" M:arg ty:arg => (mapTy (PureAuxBundle.fSort M) ty).denote
set_option quotPrecheck false in
local notation "MEnv" M:arg auxT:arg Γ:arg => Env (mapCtx (PureAuxBundle.fSort M) auxT Γ)

/-- **`authOutE` (`finish` of `#54`..`#59`) is `SessOK` with `0` dynamic work.** -/
theorem authOutE_sessOK {O₁ : Ops SrcS} {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig}
    (M : PureAuxBundle SrcS sSig O₁ aFig8Ops I₁ (withAtomicSmp I) auxT)
    {vpT hsT : Ty SrcS} {Γ : List (Ty SrcS)} (L Δ : ℕ) (π : Policy)
    (es : Expr O₁ Γ (esTy vpT hsT)) (P : MEnv M auxT Γ → Prop)
    (h2 : Fits w 2) (hL : Fits w L) (htStar : Fits w π.tStar)
    (htL : ∀ x, π.tL = some x → Fits w x ∧ Fits w Δ ∧ Fits w (x + Δ))
    (hesNo : ExprOps (fun _ => False) es)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (cE M es) ρ) :
    SOk P (lRE0 (cE M (authOutE L Δ π es))) (fun _ _ => True) 0 := by
  refine pureAux_of_noOps M (authOutE L Δ π es) (exprOps_false_authOutE L Δ π hesNo)
    (fun ρ hp hρ => ⟨hesFit ρ hp hρ, ⟨trivial, trivial⟩,
      exprFitsW_cAuthOKE M L Δ h2 hL (optNatLit π.tL) (.nat π.tStar) (esG .v0) _
        (by cases h : π.tL with | none => exact trivial | some x => exact (htL x h).1)
        htStar trivial fun x hx => ?_⟩) (fun _ _ _ => trivial)
  cases h : π.tL with
  | none => simp [optNatLit, compilePureAuxExpr, Expr.eval, h] at hx
  | some y =>
      rw [h] at hx
      exact (htL x (h.trans (congrArg some (Option.some.inj (by simpa [optNatLit, compilePureAuxExpr, Expr.eval] using hx))))).2

section InTransit

variable
  {ckaInitA : KC → Γt} {ckaInitB : KC → Γt} {ckaSend : Γt → CCoins → Γt × T × Ibase}
  {ckaReceive : Γt → T → Γt × Ibase} {prngInit : KR → RSt} {prngUp : RSt → Ibase → RSt × Kbase}
  {fsInitSender : Kbase → SS} {fsInitReceiver : Kbase → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → Mty → SS × Ety}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → Ety → Option (RS × ℕ × Mty)}
  {eqT : T → T → Bool} {eqI : Ibase → Ibase → Bool} {eqM : Mty → Mty → Bool}
  {eqE : Ety → Ety → Bool} {lamB : Ibase} {defaultE : Ety}

local notation "SrcOO" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamB defaultE

variable {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) (unifSpec + W)}
  {auxT : Ty (atomicSig ℓ Pt)}
  (M : PureAuxBundle (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) (atomicSig ℓ Pt)
    (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver
      fsSend fsReceive eqT eqI eqM eqE lamB defaultE)
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
  {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))}
variable {P : Env (mapCtx M.fSort auxT Γ) → Prop}
  {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}

/-- `SessOK` for `optTEqE a b`, parametric in a lifted `M.opMacro .eqT` cert (`B_eqT`). -/
theorem optTEqE_sessOK {a b : Expr SrcOO Γ (.opt (.base .t))}
    {Qa Qb : MEnv M auxT Γ → Option (Den M (.base .t)) → Prop} {Ba Bb B_eqT : ℕ}
    (ha : SOk P (lRE0 (cE M a)) Qa Ba) (hb : SOk P (lRE0 (cE M b)) Qb Bb)
    (hpre : ∀ ρ x y, P ρ → Qa ρ (some x) → Qb ρ (some y) → EqTPre x y (ρ.get (auxVar M.fSort auxT Γ)))
    (heqT : SOk (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (lRE0 (M.opMacro .eqT)) (fun _ _ => True) B_eqT) :
    SOk P (lRE0 (cE M (optTEqE a b))) (fun _ _ => True) ((Ba + Bb) + B_eqT) := by
  let tT := mapTy M.fSort (Ty.base CKASort.t)
  let Γ₁ : List (Ty sSig) := .prod (.opt tT) (.opt tT) :: mapCtx M.fSort auxT Γ
  let P₁ : Env Γ₁ → Prop := fun ρ' => P (envTl ρ') ∧ (Qa (envTl ρ') (envHd ρ').1 ∧ Qb (envTl ρ') (envHd ρ').2)
  have hNone : SOk (fun ρ' : Env Γ₁ => P₁ ρ' ∧ ∃ p, p = ρ'.get .zero ∧ none = p.1)
      (lRE0 (.caseOpt (.snd (.var .zero)) (.bool true) (.bool false))) (fun _ _ => True) B_eqT :=
    (liftReE_caseOpt (liftReE_snd (liftReE_var _ .zero)) (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_bool _ true) <~T le_rfl) ((liftReE_bool _ false) <~T le_rfl)) <~T (Nat.zero_le B_eqT)
  have hOp : SOk (fun ρ''' : Env (tT :: tT :: Γ₁) =>
        EqTPre (envHd (envTl ρ''')) (envHd ρ''') ((envTl (envTl (envTl ρ'''))).get (auxVar M.fSort auxT Γ)))
      (lRE0 (cE M (Expr.op (O := SrcOO) CKAOp.eqT (.pair .v1 .v0) :
        Expr SrcOO (.base .t :: .base .t :: .prod (.opt (.base .t)) (.opt (.base .t)) :: Γ) .bool)))
      (fun _ _ => True) B_eqT :=
    (pureAux_op M CKAOp.eqT (a := Expr.pair (O := SrcOO) (Γ := .base .t :: .base .t ::
        .prod (.opt (.base .t)) (.opt (.base .t)) :: Γ) .v1 .v0)
      (liftReE_pair (liftReE_var _ (.succ .zero)) (liftReE_var _ .zero))
      (fun ρ''' p h ⟨hp1, hp2⟩ => by
        rcases ρ''' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
        simp only [eng_envHd_cons, eng_envTl_cons, eng_get_auxVar_cons]; rw [hp1, hp2]; exact h)
      heqT) <~T (Nat.zero_add B_eqT).le
  have hSome : SOk (fun ρ'' : Env (tT :: Γ₁) => P₁ (envTl ρ'') ∧ Qa (envTl (envTl ρ'')) (some (envHd ρ'')))
      (lRE0 (.caseOpt (.snd (.var (.succ .zero))) (.bool false)
        (cE M (Expr.op (O := SrcOO) CKAOp.eqT (.pair .v1 .v0) :
          Expr SrcOO (.base .t :: .base .t :: .prod (.opt (.base .t)) (.opt (.base .t)) :: Γ) .bool))))
      (fun _ _ => True) B_eqT :=
    (liftReE_caseOpt (liftReE_snd (liftReE_var _ (.succ .zero)))
      (Qa := fun ρ'' y => EqTPre (envHd ρ'') y ((envTl (envTl ρ'')).get (auxVar M.fSort auxT Γ)))
      (fun ρ'' y h ⟨p, hp, hpy⟩ => by rw [eng_env_get_one] at hp; subst hp; exact hpre _ _ y h.1.1 h.2 (hpy ▸ h.1.2.2))
      ((liftReE_bool _ false) <~T (Nat.zero_le B_eqT))
      (hOp.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)) <~T (Nat.zero_add B_eqT).le
  exact liftReE_letE (liftReE_pair ha hb)
    ((liftReE_caseOpt (P := P₁) (liftReE_fst (liftReE_var _ .zero)) (Qa := fun ρ' x => Qa (envTl ρ') (some x))
      (fun ρ' x h ⟨p, hp, hpx⟩ => by rw [eng_env_get_zero] at hp; subst hp; exact hpx ▸ h.2.1)
      hNone hSome) <~T (Nat.zero_add B_eqT).le)

private theorem hdrEqBody_sessOK {Q₁ Q₂ : MEnv M auxT Γ → Den M ckaHdrCtT' → Prop} {B_eqT : ℕ}
    (hpre : ∀ ρ a b x y, P ρ → Q₁ ρ a → Q₂ ρ b → a.1.2 = some x → b.1.2 = some y →
      EqTPre x y (ρ.get (auxVar M.fSort auxT Γ)))
    (heqT : SOk (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (lRE0 (M.opMacro .eqT)) (fun _ _ => True) B_eqT) :
    let P₁ : MEnv M auxT (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) → Prop := fun ρ' =>
      P (envTl ρ') ∧ (Q₁ (envTl ρ') (envHd ρ').1 ∧ Q₂ (envTl ρ') (envHd ρ').2)
    SOk P₁ (lRE0 (cE M (.and (.eqN (.fst (.fst (.fst .v0))) (.fst (.fst (.snd .v0))))
        (optTEqE (.snd (.fst (.fst .v0))) (.snd (.fst (.snd .v0)))) :
        Expr SrcOO (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) .bool))) (fun _ _ => True) B_eqT := by
  intro P₁
  have hEq : SOk P₁ (lRE0 (cE M (.eqN (.fst (.fst (.fst .v0))) (.fst (.fst (.snd .v0))) :
      Expr SrcOO (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) .bool))) (fun _ _ => True) 0 :=
    pureAux_of_noOps M _ ⟨trivial, trivial⟩ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
  exact (liftReE_and hEq (optTEqE_sessOK M (P := P₁)
    (a := (.snd (.fst (.fst .v0)) : Expr SrcOO (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) (.opt (.base .t))))
    (b := (.snd (.fst (.snd .v0)) : Expr SrcOO (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) (.opt (.base .t))))
    (pureAux_of_noOps M
      (.snd (.fst (.fst .v0)) : Expr SrcOO (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) (.opt (.base .t)))
      trivial (fun _ _ _ => trivial)
      (Q := fun ρ' y => y = (envHd ρ').1.1.2) (fun ρ' _ _ => by cases ρ'; rfl))
    (pureAux_of_noOps M
      (.snd (.fst (.snd .v0)) : Expr SrcOO (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) (.opt (.base .t)))
      trivial (fun _ _ _ => trivial)
      (Q := fun ρ' y => y = (envHd ρ').2.1.2) (fun ρ' _ _ => by cases ρ'; rfl))
    (fun ρ' x y hp ha hb => by rcases ρ' with _ | ⟨⟨a, b⟩, ρ⟩; exact hpre ρ a b x y hp.1 hp.2.1 hp.2.2 ha.symm hb.symm)
    heqT)) <~T (by bound_solve)

/-- `SessOK` for `hdrEqE c₁ c₂` (`≤ B₁ + B₂ + B_eqT`). -/
theorem hdrEqE_sessOK {c₁ c₂ : Expr SrcOO Γ ckaHdrCtT'} {Q₁ Q₂ : MEnv M auxT Γ → Den M ckaHdrCtT' → Prop}
    {B₁ B₂ B_eqT : ℕ} (h₁ : SOk P (lRE0 (cE M c₁)) Q₁ B₁) (h₂ : SOk P (lRE0 (cE M c₂)) Q₂ B₂)
    (hpre : ∀ ρ a b x y, P ρ → Q₁ ρ a → Q₂ ρ b → a.1.2 = some x → b.1.2 = some y →
      EqTPre x y (ρ.get (auxVar M.fSort auxT Γ)))
    (heqT : SOk (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (lRE0 (M.opMacro .eqT)) (fun _ _ => True) B_eqT) :
    SOk P (lRE0 (cE M (hdrEqE c₁ c₂))) (fun _ _ => True) ((B₁ + B₂) + B_eqT) :=
  liftReE_letE (liftReE_pair h₁ h₂) (hdrEqBody_sessOK M hpre heqT)

/-- `SessOK` for `hdrCtEqE c₁ c₂` (`≤ B₁ + B₂ + (B_eqT + B_eqE)`). -/
theorem hdrCtEqE_sessOK {c₁ c₂ : Expr SrcOO Γ ckaHdrCtT'} {Q₁ Q₂ : MEnv M auxT Γ → Den M ckaHdrCtT' → Prop}
    {B₁ B₂ B_eqT B_eqE : ℕ} {EqEPre : Den M (.base .ct) → Den M (.base .ct) → auxT.denote → Prop}
    (h₁ : SOk P (lRE0 (cE M c₁)) Q₁ B₁) (h₂ : SOk P (lRE0 (cE M c₂)) Q₂ B₂)
    (hpreT : ∀ ρ a b x y, P ρ → Q₁ ρ a → Q₂ ρ b → a.1.2 = some x → b.1.2 = some y →
      EqTPre x y (ρ.get (auxVar M.fSort auxT Γ)))
    (hpreE : ∀ ρ a b, P ρ → Q₁ ρ a → Q₂ ρ b → EqEPre a.2 b.2 (ρ.get (auxVar M.fSort auxT Γ)))
    (heqT : SOk (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (lRE0 (M.opMacro .eqT)) (fun _ _ => True) B_eqT)
    (heqE : SOk (fun ρ : Env [.prod (mapTy M.fSort (.base .ct)) (mapTy M.fSort (.base .ct)), auxT] =>
        EqEPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (lRE0 (M.opMacro .eqE)) (fun _ _ => True) B_eqE) :
    SOk P (lRE0 (cE M (hdrCtEqE c₁ c₂))) (fun _ _ => True) ((B₁ + B₂) + (B_eqT + B_eqE)) := by
  let P₁ : MEnv M auxT (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) → Prop := fun ρ' =>
    P (envTl ρ') ∧ (Q₁ (envTl ρ') (envHd ρ').1 ∧ Q₂ (envTl ρ') (envHd ρ').2)
  have hE := pureAux_op M CKAOp.eqE (P := P₁)
    (a := (.pair (.snd (.fst .v0)) (.snd (.snd .v0)) :
      Expr SrcOO (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) (.prod (.base .ct) (.base .ct))))
    (pureAux_of_noOps M (.pair (.snd (.fst .v0)) (.snd (.snd .v0)) :
      Expr SrcOO (.prod ckaHdrCtT' ckaHdrCtT' :: Γ) (.prod (.base .ct) (.base .ct)))
      ⟨trivial, trivial⟩ (fun _ _ _ => ⟨trivial, trivial⟩)
      (Q := fun ρ' p => p = ((envHd ρ').1.2, (envHd ρ').2.2)) (fun ρ' _ _ => by cases ρ'; rfl))
    (fun ρ' p hp hpe => by rcases ρ' with _ | ⟨⟨a, b⟩, ρ⟩; rw [hpe]; exact hpreE ρ a b hp.1 hp.2.1 hp.2.2)
    heqE
  exact liftReE_letE (liftReE_pair h₁ h₂) ((liftReE_and (hdrEqBody_sessOK M hpreT heqT) hE) <~T (by bound_solve))

/-- **`cInTransitE` `SessOK` certificate**: scans at most `used` entries of `trans`, charging
`used * (B_eqT + B_eqE)` and returning `r` satisfying `RecOK r ∧ r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap`. -/
theorem cInTransitE_sessOK {vpT : Ty SrcS} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : Den M vpT → Prop} {RecOK : Den M cRecTy' → Prop} (L : ℕ) (hL : Fits w L)
    {s : Expr SrcOO Γ (cGsTy vpT)} {qp : Expr SrcOO Γ .bool} {c : Expr SrcOO Γ ckaHdrCtT'}
    {Qc : MEnv M auxT Γ → Den M ckaHdrCtT' → Prop} {Bs Bp Bc B_eqT B_eqE : ℕ}
    {EqEPre : Den M (.base .ct) → Den M (.base .ct) → auxT.denote → Prop}
    (hs : SOk P (lRE0 (cE M s)) (fun _ st => GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK st) Bs)
    (hp : SOk P (lRE0 (cE M qp)) (fun _ _ => True) Bp) (hc : SOk P (lRE0 (cE M c)) Qc Bc)
    (hpreT : ∀ ρ r cval x y, P ρ → RecOK r → Qc ρ cval →
      r.2.2.1.2 = some x → cval.1.2 = some y → EqTPre x y (ρ.get (auxVar M.fSort auxT Γ)))
    (hpreE : ∀ ρ r cval, P ρ → RecOK r → Qc ρ cval → EqEPre r.2.2.2 cval.2 (ρ.get (auxVar M.fSort auxT Γ)))
    (heqT : SOk (fun ρ : Env [.prod (mapTy M.fSort (.base .t)) (mapTy M.fSort (.base .t)), auxT] =>
        EqTPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (lRE0 (M.opMacro .eqT)) (fun _ _ => True) B_eqT)
    (heqE : SOk (fun ρ : Env [.prod (mapTy M.fSort (.base .ct)) (mapTy M.fSort (.base .ct)), auxT] =>
        EqEPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
      (lRE0 (M.opMacro .eqE)) (fun _ _ => True) B_eqE) :
    SOk P (lRE0 (cE M (cInTransitE L s qp c)))
      (fun _ y => ∀ r, y = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r)
      ((Bs + (Bp + Bc)) + used * (B_eqT + B_eqE)) := by
  let Γ₁ := mapCtx M.fSort auxT (.prod (cGsTy vpT) (.prod .bool ckaHdrCtT') :: Γ)
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧ (GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK (envHd ρ').1 ∧ (True ∧ Qc (envTl ρ') (envHd ρ').2.2))
  let Elem : Env Γ₁ → Den M cRecTy' → Prop := fun _ r => r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r
  have hTrans : SOk P₁ (lRE0 (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero))))))))))
      (fun ρ' l => (l.take L).length ≤ used ∧ ∀ r ∈ l.take L, Elem ρ' r) 0 :=
    pureAux_of_noOps M (cGsTrans (.fst .v0)) trivial (fun _ _ _ => trivial) fun ρ' h _ => by
      cases ρ'
      exact ⟨by rw [List.length_take]; exact (Nat.min_le_right _ _).trans h.2.1.trans_len,
        fun r hr => let hm := List.mem_of_mem_take hr; ⟨(h.2.1.trans_pos r hm).1, (h.2.1.trans_pos r hm).2, h.2.1.trans_rec r hm⟩⟩
  let Γ₂ : List (Ty SrcS) := cRecTy' :: .prod (cGsTy vpT) (.prod .bool ckaHdrCtT') :: Γ
  let P₂ : MEnv M auxT Γ₂ → Prop := fun ρ'' => P₁ (envTl ρ'') ∧ Elem (envTl ρ'') (envHd ρ'')
  have hBool : SOk P₂ (lRE0 (.ite (.fst (.fst (.var .zero))) (.fst (.snd (.var (.succ .zero))))
      (.not (.fst (.snd (.var (.succ .zero))))))) (fun _ _ => True) 0 :=
    pureAux_of_noOps M (boolEq (.fst (.fst .v0)) (.fst (.snd .v1))) ⟨trivial, trivial, trivial⟩
      (fun _ _ _ => exprFitsW_boolEq trivial trivial) (fun _ _ _ => trivial)
  have hCt := hdrCtEqE_sessOK M (Γ := Γ₂) (P := P₂)
    (c₁ := (cRecCt .v0 : Expr SrcOO Γ₂ ckaHdrCtT'))
    (c₂ := (.snd (.snd .v1) : Expr SrcOO Γ₂ ckaHdrCtT'))
    (pureAux_of_noOps M (cRecCt .v0 : Expr SrcOO Γ₂ ckaHdrCtT') trivial (fun _ _ _ => trivial)
      (Q := fun ρ'' y => y = (envHd ρ'').2.2) (fun ρ'' _ _ => by cases ρ''; rfl))
    (pureAux_of_noOps M (.snd (.snd .v1) : Expr SrcOO Γ₂ ckaHdrCtT') trivial (fun _ _ _ => trivial)
      (Q := fun ρ'' y => y = (envHd (envTl ρ'')).2.2) (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl))
    (fun ρ'' a b x y hp ha hb hax hby => by
      subst ha; subst hb; rcases ρ'' with _ | ⟨r, _ | ⟨⟨_, _, c0⟩, ρ⟩⟩; exact hpreT ρ r c0 x y hp.1.1 hp.2.2.2 hp.1.2.2.2 hax hby)
    (fun ρ'' a b hp ha hb => by
      subst ha; subst hb; rcases ρ'' with _ | ⟨r, _ | ⟨⟨_, _, c0⟩, ρ⟩⟩; exact hpreE ρ r c0 hp.1.1 hp.2.2.2 hp.1.2.2.2)
    heqT heqE
  exact liftReE_letE (liftReE_pair hs (liftReE_pair hp hc))
    ((liftReE_findB L used hL hTrans ((liftReE_and hBool hCt) <~T (by bound_solve))) <~ (Nat.zero_add _).le)

end InTransit

end LiftedHelpers

end Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
