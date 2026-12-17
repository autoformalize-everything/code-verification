/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK, EngineWordFit, and lifted Engine helpers appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim  -- proof-setup: allow-public-import injectECB1 and deliverForgeECB1 appear in exported signatures
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# Shared Receive-Side `DeliverForge` Engine `SessOK` Combinators (`OuterDFEngineRecvSOK`)

**Not trusted.** Hook-parametric `SessOK` combinators for the receive-side handlers of
`CryptoGames.SM.Engine` (`Engine.lean`, `DeliverForge.lean`, and `DeliverForgePaperTMinusSim.lean`),
reusable verbatim across all 6 `OuterDF` reduction families (`#54`–`#59`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaOps ckaRrTy ckaSig)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq healedByE isSomeE leN maxAccGet maxAccSet maxN minN orE otherE pGet
  pSet posEpoch posEq posIdx posSender posTy sendsInE)
open CryptoGames.SM.Engine (ConfigEC HooksC cAcceptE cChallContainsE cCompContainsE cDeleteE
  cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSetStP cGsSetWin
  cGsSt cGsTL cGsTrans cGsTy cGsWin cInTransitE cMustBeCorrectE cRecCt cRecMsg cRecPos cRecTy
  cSafeInjE cTrivialB1E cTrivialE commitEC deliverEC deliverForgeEC deliverForgeECB1 esAbort
  esG esH esMk esSetG esSetH esTy hdrCtEqE hdrEqE injectEC injectECB1 optTEqE vRecvC vRecvStep1C
  vpΓ vpId vpMk vpRoot vpSetVR vpTcur vpTcurNat vpTblTy vpTy vpVR vpVS)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK
  cInTransitE_sessOK eng_envHd_cons eng_envTl_cons eng_env_get_succ eng_env_get_zero
  eng_fits_mono eng_get_auxVar_cons eng_get_mapVarAux_succ eng_ite_of_both
  eng_mapVarAux_succ eng_mapVarAux_zero eval_orE eval_pGet exprFitsW_cAcceptE
  exprFitsW_cChallContainsE exprFitsW_cCompContainsE exprFitsW_cMustBeCorrectE
  exprFitsW_cTrivialB1E exprFitsW_cTrivialE exprFitsW_healedByE exprFitsW_isSomeE
  exprFitsW_leN exprFitsW_minN exprFitsW_orE exprFitsW_otherE exprFitsW_pGet exprFitsW_pSet
  exprFitsW_sendsInE exprOps_false_cAcceptE exprOps_false_cChallContainsE
  exprOps_false_cCompContainsE exprOps_false_cMustBeCorrectE exprOps_false_cTrivialB1E
  exprOps_false_cTrivialE gsOK_cAcceptE hdrEqE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_eqN liftReE_fst liftReE_ite liftReE_ite_notQFree liftReE_letE
  liftReE_not liftReE_of_qFree liftReE_pair liftReE_snd liftReE_var qFree_extract)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC
  pureAux_iteC pureAux_of_noOps pureAux_op pureAux_ret)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

open Lean.Parser.Tactic in
local macro "eval_env_proj" loc:(location)? : tactic =>
  `(tactic| simp only [esMk, esG, esH, esAbort, esSetH, vpId, vpRoot, vpVS, vpVR, vpΓ,
    vpTcur, vpTcurNat, cGsSt, cGsWin, cRecPos, posEpoch, posIdx, cRecMsg, pGet,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    compilePureAuxExpr, Expr.eval, eng_mapVarAux_zero, eng_mapVarAux_succ, eng_get_auxVar_cons,
    eng_get_mapVarAux_succ, eng_env_get_succ, eng_env_get_zero, eng_envHd_cons,
    eng_envTl_cons] $(loc)?)

local macro "no_ops" : tactic =>
  `(tactic| (dsimp [ExprOps, esMk, esG, esH, esAbort, esSetG, esSetH, vpMk, vpId, vpRoot,
    vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, vpSetVR, cGsSetStP, cGsMk, cGsSt, cGsB, cGsWin,
    cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
    cRecPos, cRecMsg, posEpoch, posIdx, pGet, pSet, orE, sendsInE]; repeat constructor))

local macro "triv_fit" : tactic =>
  `(tactic| (intro _ _ _; dsimp [compilePureAuxExpr, exprFitsW, esMk, esG, esH, esAbort, esSetG, esSetH, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, vpSetVR]; repeat constructor))

/-! ## §1. Pure `cSafeInjE` / `cGsSetWin` & Small `qFree`-Agnostic Combinators -/

section PureHelpers

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "cRecTy'" =>
  cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR) (RSt := RSt)
    (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)
local notation "cE" => compilePureAuxExpr

theorem exprOps_false_cSafeInjE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ : List (Ty SrcS)}
    (Δ : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} (hs : ExprOps (fun _ => False) s) :
    ExprOps (fun _ => False) (cSafeInjE Δ s) := by
  simp [cSafeInjE, healedByE, minN, leN, cGsTL, cGsEpoch, ExprOps, Expr.v0, Expr.v1, hs]

theorem exprOps_false_cGsSetWin {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ : List (Ty SrcS)}
    {s : Expr O₁ Γ (cGsTy vpT)} {win : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hw : ExprOps (fun _ => False) win) :
    ExprOps (fun _ => False) (cGsSetWin s win) :=
  ⟨⟨hs, hw⟩, by no_ops⟩

variable {S₂ : Sig} {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {O₂ : Ops S₂} {ι : Type} {TSpec : OracleSpec ι}
  {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) TSpec}
  {I₂ : Iface S₂ TSpec} {auxT : Ty S₂}

theorem exprFitsW_cSafeInjE {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}
    (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT) {vpT : Ty SrcS} {Γ : List (Ty SrcS)}
    {epCap idxCap maxAccCap used : ℕ} {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort cRecTy').denote → Prop} (Δ : ℕ) (hEpD : Fits w (epCap + Δ))
    (s : Expr O₁ Γ (cGsTy vpT)) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hsF : exprFitsW w enc (cE M s) ρ) :
    exprFitsW w enc (cE M (cSafeInjE Δ s)) ρ :=
  ⟨hsF, exprFitsW_healedByE trivial (exprFitsW_minN trivial trivial) fun x hx =>
    ⟨eng_fits_mono (by bound_solve) hEpD,
      eng_fits_mono (Nat.add_le_add_right (hs.tL_le x hx) Δ) hEpD⟩⟩

theorem exprFitsW_cGsSetWin {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}
    (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT) {vpT : Ty SrcS} {Γ : List (Ty SrcS)}
    {s : Expr O₁ Γ (cGsTy vpT)} {win : Expr O₁ Γ .bool} {ρ : Env (mapCtx M.fSort auxT Γ)}
    (hs : exprFitsW w enc (cE M s) ρ) (hw : exprFitsW w enc (cE M win) ρ) :
    exprFitsW w enc (cE M (cGsSetWin s win)) ρ :=
  ⟨⟨hs, hw⟩, by
    dsimp [compilePureAuxExpr, cGsMk, cGsSt, cGsB, cGsEpoch, cGsIdx, cGsTL,
      cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, exprFitsW]
    repeat constructor⟩

theorem gsOK_cGsSetWin (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT) {vpT : Ty SrcS}
    {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort cRecTy').denote → Prop}
    (s : Expr O₁ Γ (cGsTy vpT)) (win : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ)) :
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M (cGsSetWin s win)).eval ρ) := by
  simp only [cGsSetWin, cGsMk, cGsSt, cGsB, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
    cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, compilePureAuxExpr, Expr.v0, mapVarAux,
    Expr.eval, Env.get_cons_zero]
  rcases h : (cE M s).eval ρ with ⟨st, b, w0, ep, idx, tL, tr, ch, cp, ma, lk, cr⟩
  rw [h] at hs; exact hs.setWin _

end PureHelpers

section LiftedComb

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

local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "lRC0" => liftReC C K Dh encPt encT decT lam I hw0
local macro "SOk" P:term:arg c:term:arg Q:term:arg B:term:arg : term =>
  `(SessOK w enc A Wd $P $c $Q $B)
local notation "cE" => compilePureAuxExpr
local notation "cC" => compilePureAuxComp
local notation "PAB0" S₁:arg O₁:arg I₁:arg auxT:arg =>
  PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    I₁ (withAtomicSmp I) auxT

section GenericComb
variable {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    I₁ (withAtomicSmp I) auxT)
  {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}

/-- `qFree`-agnostic `orE a b` (`= .ite a (.bool true) b`) `SessOK` rule (`Q = True`). -/
theorem liftReE_orE_ok {a b : Expr O₁ Γ .bool}
    {Qa : Env (mapCtx M.fSort auxT Γ) → Bool → Prop} {Ba Bb : ℕ}
    (ha : SOk P (lRE0 (cE M a)) Qa Ba) (hb : SOk P (lRE0 (cE M b)) (fun _ _ => True) Bb) :
    SOk P (lRE0 (cE M (orE a b))) (fun _ _ => True) (Ba + Bb) := by
  change SOk P (lRE0 (.ite (cE M a) (.bool true) (cE M b))) _ _
  exact liftReE_ite ha ((liftReE_bool P true) <~T (Nat.zero_le Bb)) hb

private theorem liftReE_isSomeE_ok {t : Ty S₁} {e : Expr O₁ Γ (.opt t)}
    {Qe : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort t).denote → Prop} {Be : ℕ}
    (he : SOk P (lRE0 (cE M e)) Qe Be) :
    SOk P (lRE0 (cE M (isSomeE e)))
      (fun ρ y => (Qe ρ none ∧ y = false) ∨ (∃ x, Qe ρ (some x) ∧ y = true)) Be := by
  change SOk P (lRE0 (.caseOpt (cE M e) (.bool false) (.bool true))) _ _
  exact (liftReE_caseOpt he (Qa := fun ρ x => Qe ρ (some x)) (fun _ _ _ h => h)
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ h hy => Or.inl ⟨h.2, hy⟩) le_rfl)
    ((liftReE_bool _ true).conseq (fun _ h => h) (fun ρ' _ h hy => Or.inr ⟨envHd ρ', h.2, hy⟩)
      le_rfl)) <~ (Nat.add_zero Be).le

private theorem liftReE_orE_det {a b : Expr O₁ Γ .bool}
    {aVal : Env (mapCtx M.fSort auxT Γ) → Bool}
    {Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop} {Ba Bb : ℕ}
    (ha : SOk P (lRE0 (cE M a)) (fun ρ y => y = aVal ρ) Ba) (hb : SOk P (lRE0 (cE M b)) Qb Bb) :
    SOk P (lRE0 (cE M (orE a b)))
      (fun ρ y => y = false → aVal ρ = false ∧ Qb ρ false) (Ba + Bb) := by
  let ca := cE M a; let cb := cE M b
  change SOk P (lRE0 (.ite ca (.bool true) cb)) _ _
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.ite ca (.bool true) cb)
  · have hq3 : LiftQFree (W := W) C K Dh encPt encT decT lam ca ∧
        LiftQFree (W := W) C K Dh encPt encT decT lam cb := by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq; exact ⟨hq.1.1, hq.2⟩
    refine liftReE_of_qFree (.ite ca (.bool true) cb) hq
      (fun ρ hp hρ => ⟨(qFree_extract hq3.1 ha hp hρ).1, by
        split_ifs; exact trivial; exact (qFree_extract hq3.2 hb hp hρ).1⟩)
      (fun ρ hp hρ hy => by
        have rc := qFree_extract hq3.1 ha hp hρ; have rb := qFree_extract hq3.2 hb hp hρ
        change (if ca.eval ρ then true else cb.eval ρ) = false at hy
        cases hca : ca.eval ρ
        · rw [hca] at hy; exact ⟨rc.2.1.symm.trans hca, hy ▸ rb.2.1⟩
        · rw [hca] at hy; exact Bool.noConfusion hy)
      (fun ρ hp hρ => Nat.add_le_add (qFree_extract hq3.1 ha hp hρ).2.2
        (max_le (Nat.zero_le _) (qFree_extract hq3.2 hb hp hρ).2.2))
  · exact liftReE_ite_notQFree (Bool.eq_false_iff.mpr hq) ha
      ((liftReE_bool _ true).conseq (fun _ h => h)
        (fun _ _ _ hy hf => Bool.noConfusion (hy.symm.trans hf)) (Nat.zero_le Bb))
      (hb.conseq (fun _ h => h.1) (fun _ _ h hQb hf => ⟨h.2.symm, hf ▸ hQb⟩) le_rfl)

private theorem pureAux_ret_noOps {t : Ty S₁} {e : Expr O₁ Γ t}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {B : ℕ}
    (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (cE M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ ((cE M e).eval ρ)) :
    SOk P (lRC0 (cC M (.ret e))) Q B :=
  (pureAux_ret M (pureAux_of_noOps M e hno hfit hpost)) <~ (Nat.zero_le B)

private theorem pureAux_noOp0 {t : Ty S₁} {e : Expr O₁ Γ t}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ ((cE M e).eval ρ))
    (hno : ExprOps (fun _ => False) e := by trivial)
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (cE M e) ρ := by
      exact fun _ _ _ => trivial) :
    SOk P (lRE0 (cE M e)) Q 0 :=
  pureAux_of_noOps M e hno hfit hpost

private theorem pureAux_caseOpt_fst0 {a b t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT (.prod (.opt a) b :: Γ)) → Prop}
    {n : Comp O₁ I₁ (.prod (.opt a) b :: Γ) t}
    {s : Comp O₁ I₁ (a :: .prod (.opt a) b :: Γ) t}
    {Q : Env (mapCtx M.fSort auxT (.prod (.opt a) b :: Γ)) → (mapTy M.fSort t).denote → Prop}
    {B : ℕ}
    (hn : SOk (fun ρ => P ρ ∧ none = (envHd ρ).1) (lRC0 (cC M n)) Q B)
    (hs : SOk (fun ρ' => P (envTl ρ') ∧ (envHd (envTl ρ')).1 = some (envHd ρ'))
      (lRC0 (cC M s)) (fun ρ' y => Q (envTl ρ') y) B) :
    SOk P (lRC0 (cC M (.caseOpt (.fst .v0) n s))) Q B :=
  (pureAux_caseOptC M (Γ := .prod (.opt a) b :: Γ) (a := a) (Be := 0) (Bbody := B)
    (pureAux_noOp0 M (e := (.fst (.var .zero) : Expr O₁ (.prod (.opt a) b :: Γ) (.opt a)))
      (Q := fun ρ y => y = (envHd ρ).1) fun ρ _ _ => by cases ρ; rfl)
    (Qa := fun ρ x => (envHd ρ).1 = some x) (fun _ _ _ h => h.symm) hn hs)
    <~ (Nat.zero_add B).le

private theorem pureAux_caseOpt_v0 {a t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT (.opt a :: Γ)) → Prop}
    {n : Comp O₁ I₁ (.opt a :: Γ) t} {s : Comp O₁ I₁ (a :: .opt a :: Γ) t}
    {Q : Env (mapCtx M.fSort auxT (.opt a :: Γ)) → (mapTy M.fSort t).denote → Prop} {B : ℕ}
    (hn : SOk (fun ρ => P ρ ∧ none = envHd ρ) (lRC0 (cC M n)) Q B)
    (hs : SOk (fun ρ' => P (envTl ρ') ∧ envHd (envTl ρ') = some (envHd ρ'))
      (lRC0 (cC M s)) (fun ρ' y => Q (envTl ρ') y) B) :
    SOk P (lRC0 (cC M (.caseOpt .v0 n s))) Q B :=
  (pureAux_caseOptC M (Γ := .opt a :: Γ) (a := a) (Be := 0) (Bbody := B)
    (pureAux_noOp0 M (e := (.var .zero : Expr O₁ (.opt a :: Γ) (.opt a)))
      (Q := fun ρ y => y = envHd ρ) fun ρ _ _ => by cases ρ; rfl)
    (Qa := fun ρ x => envHd ρ = some x) (fun _ _ _ h => h.symm) hn hs)
    <~ (Nat.zero_add B).le

end GenericComb

private theorem esSetG_sessOK {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
    {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) (unifSpec + W)}
    {auxT : Ty (atomicSig ℓ Pt)}
    (M : PAB0 (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) O₁ I₁ auxT)
    {vpT hsT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
    {Γ : List (Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {es : Expr O₁ Γ (esTy vpT hsT)} {g : Expr O₁ Γ (cGsTy vpT)}
    {esVal : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (esTy vpT hsT)).denote}
    {Qg : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (cGsTy vpT)).denote → Prop} {Bes Bg : ℕ}
    (hes : SOk P (lRE0 (cE M es)) (fun ρ y => y = esVal ρ) Bes)
    (hg : SOk P (lRE0 (cE M g)) Qg Bg) :
    SOk P (lRE0 (cE M (esSetG es g))) (fun ρ y => Qg ρ y.1 ∧ y.2 = (esVal ρ).2) (Bes + Bg) := by
  dsimp only [esSetG, compilePureAuxExpr]
  refine (liftReE_letE (liftReE_pair hes hg) ?_) <~ (Nat.add_zero (Bes + Bg)).le
  exact pureAux_of_noOps M (esMk (.snd .v0) (esH (.fst .v0)) (esAbort (.fst .v0)) :
      Expr O₁ (.prod (esTy vpT hsT) (cGsTy vpT) :: Γ) (esTy vpT hsT))
    (by no_ops) (by triv_fit) fun ρ' hp _ => by
      rcases ρ' with _ | ⟨⟨esv, gv⟩, ρ⟩; eval_env_proj
      exact ⟨hp.2.2, Prod.ext (congrArg (fun x => x.2.1) hp.2.1)
        (congrArg (fun x => x.2.2) hp.2.1)⟩

end LiftedComb

open Lean Meta Elab Tactic in
local elab "paux_ret_noOps " m:term : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let cm := tgt.getArg! (tgt.getAppNumArgs - 3)
  let eStx ← Term.exprToSyntax cm.appArg!.appArg!.appArg!
  evalTactic (← `(tactic| refine pureAux_ret_noOps $m (e := $eStx) ?_ ?_ ?_))

local macro "paux_ret0 " hpost:term : tactic =>
  `(tactic| exact pureAux_ret_noOps _ (by dsimp [ExprOps]; repeat constructor)
      (fun _ _ _ => by dsimp [compilePureAuxExpr, exprFitsW]; trivial) $hpost)

local macro "paux_ret_triv " hpost:term : tactic =>
  `(tactic| exact pureAux_ret_noOps _ (by no_ops) (by triv_fit) $hpost)

/-! ## §2. Hook Bundles, Subroutines & Outer Receive-Oracle Handlers -/

section RecvEngine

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
  {ckaInitA : KC → Γt} {ckaInitB : KC → Γt}
  {ckaSend : Γt → CCoins → Γt × T × Ibase} {ckaReceive : Γt → T → Γt × Ibase}
  {prngInit : KR → RSt} {prngUp : RSt → Ibase → RSt × Kbase}
  {fsInitSender : Kbase → SS} {fsInitReceiver : Kbase → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → Mty → SS × Ety}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → Ety → Option (RS × ℕ × Mty)}
  {eqT : T → T → Bool} {eqI : Ibase → Ibase → Bool}
  {eqM : Mty → Mty → Bool} {eqE : Ety → Ety → Bool}
  {lamB : Ibase} {defaultE : Ety}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "SrcOO" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamB defaultE
local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "lRC0" => liftReC C K Dh encPt encT decT lam I hw0
local macro "SOk" P:term:arg c:term:arg Q:term:arg B:term:arg : term =>
  `(SessOK w enc A Wd $P $c $Q $B)
local notation "NO" => ExprOps (fun _ => False)
local notation "cE" => compilePureAuxExpr
local notation "cC" => compilePureAuxComp
local notation "PAB" I₁:arg auxT:arg =>
  PureAuxBundle SrcS sSig SrcOO aFig8Ops I₁ (withAtomicSmp I) auxT
local notation "vpT'" a:arg b:arg c:arg d:arg =>
  @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety a b c d
local notation "cRecTy'" =>
  cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR) (RSt := RSt)
    (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)
local notation "ckaHdrT'" => ckaHdrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "ckaHdrCtT'" => ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "ckaRrT'" => ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
set_option quotPrecheck false in
local notation "Den" M:arg ty:arg => (mapTy (PureAuxBundle.fSort M) ty).denote
set_option quotPrecheck false in
local notation "MEnv" M:arg auxT:arg Γ:arg => Env (mapCtx (PureAuxBundle.fSort M) auxT Γ)
local notation "EFit" M:arg e:arg ρ:arg => exprFitsW w enc (cE M e) ρ

set_option quotPrecheck false in
local notation "InjFullOK" M:arg auxT:arg AuxOK:arg qep:arg epCap:arg cfg:arg B_inj:arg =>
  ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : MEnv M auxT Γ' → Prop},
    (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar (PureAuxBundle.fSort M) auxT Γ'))) → NO tE →
    (∀ ρ, P' ρ → EnvFitsW w enc ρ → EFit M tE ρ ∧
      (cE M tE).eval ρ ≤ qep + 1 ∧ (cE M tE).eval ρ ≤ epCap) →
    SOk P' (lRE0 (cE M (ConfigEC.injectFullE cfg tE))) (fun _ _ => True) B_inj

abbrev StartRecvSpec {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (epCap idxCap maxAccCap used : ℕ) (AuxOK : auxT.denote → Prop)
    (VpPre VpMid : Den M (vpT' γvT svT ssvT rsvT) → Prop) (HsPre HsPost : Den M hsT → Prop)
    (RecOK : Den M cRecTy' → Prop) (HdrCtOK : Den M ckaHdrCtT' → Prop) (B_sr : ℕ) : Prop :=
  ∀ {Γ' : List (Ty SrcS)} (hE : Expr SrcOO Γ' hsT)
    (ctxE : Expr SrcOO Γ' (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr SrcOO Γ' .bool) (tE : Expr SrcOO Γ' .nat)
    (γE : Expr SrcOO Γ' γvT) (σE : Expr SrcOO Γ' svT) (tnE : Expr SrcOO Γ' (.base .t))
    {P : MEnv M auxT Γ' → Prop}
    {sVal : MEnv M auxT Γ' → Den M (vpT' γvT svT ssvT rsvT)}
    {cVal : MEnv M auxT Γ' → Den M ckaHdrCtT'},
    (∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
    SOk P (lRE0 (cE M hE)) (fun _ hv => HsPre hv) 0 →
    SOk P (lRE0 (cE M ctxE)) (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) 0 →
    SOk P (lRE0 (cE M pE)) (fun _ _ => True) 0 →
    SOk P (lRE0 (cE M tE)) (fun ρ tv => tv = (cVal ρ).1.1 ∧ tv = (sVal ρ).2.2.2.2.2.2 + 1) 0 →
    SOk P (lRE0 (cE M γE)) (fun ρ γv => γv = (sVal ρ).2.2.2.2.1) 0 →
    SOk P (lRE0 (cE M σE)) (fun ρ σv => σv = (sVal ρ).2.1) 0 →
    SOk P (lRE0 (cE M tnE)) (fun ρ tnv => (cVal ρ).1.2 = some tnv) 0 →
    (∀ ρ, P ρ → VpPre (sVal ρ) ∧ HdrCtOK (cVal ρ) ∧ (cVal ρ).1.1 = (sVal ρ).2.2.2.2.2.2 + 1) →
    SOk P (lRC0 (cC M (hk.startRecv hE ctxE pE tE γE σE tnE)))
      (fun ρ y => HsPost y.2 ∧ ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) →
        VpMid ((sVal ρ).1, σ', (sVal ρ).2.2.1,
          (fun k => if k = (cVal ρ).1.1 then some rs else (sVal ρ).2.2.2.1 k),
          γ', (sVal ρ).2.2.2.2.2.1, (cVal ρ).1.1)) B_sr

abbrev FsRecvSpec {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (epCap idxCap maxAccCap used : ℕ) (AuxOK : auxT.denote → Prop)
    (VpPre VpMid VpPost : Den M (vpT' γvT svT ssvT rsvT) → Prop) (HsPost : Den M hsT → Prop)
    (RecOK : Den M cRecTy' → Prop) (HdrCtOK : Den M ckaHdrCtT' → Prop)
    (OutMsgOK : ℕ → ℕ → Den M (.base .msg) → Prop) (B_fr : ℕ) : Prop :=
  ∀ {Γ' : List (Ty SrcS)} (hE : Expr SrcOO Γ' hsT)
    (ctxE : Expr SrcOO Γ' (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr SrcOO Γ' .bool) (tE : Expr SrcOO Γ' .nat) (vE : Expr SrcOO Γ' rsvT)
    (hdrE : Expr SrcOO Γ' ckaHdrT') (ctE : Expr SrcOO Γ' (.base .ct))
    (recE : Expr SrcOO Γ' (.opt cRecTy)) {P : MEnv M auxT Γ' → Prop}
    {s1Val : MEnv M auxT Γ' → Den M (vpT' γvT svT ssvT rsvT)}
    {cVal : MEnv M auxT Γ' → Den M ckaHdrCtT'},
    (∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
    SOk P (lRE0 (cE M hE)) (fun _ hv => HsPost hv) 0 →
    SOk P (lRE0 (cE M ctxE)) (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK gv) 0 →
    SOk P (lRE0 (cE M pE)) (fun _ _ => True) 0 →
    SOk P (lRE0 (cE M tE)) (fun ρ tv => tv = (cVal ρ).1.1 ∧ tv ≤ (s1Val ρ).2.2.2.2.2.2) 0 →
    SOk P (lRE0 (cE M vE)) (fun ρ vv => (s1Val ρ).2.2.2.1 (cVal ρ).1.1 = some vv) 0 →
    SOk P (lRE0 (cE M hdrE)) (fun ρ hv => hv = (cVal ρ).1) 0 →
    SOk P (lRE0 (cE M ctE)) (fun ρ cv => cv = (cVal ρ).2) 0 →
    SOk P (lRE0 (cE M recE))
      (fun _ rv => ∀ r, rv = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r) 0 →
    (∀ ρ, P ρ → VpMid (s1Val ρ) ∧ HdrCtOK (cVal ρ) ∧ (cVal ρ).1.1 ≤ (s1Val ρ).2.2.2.2.2.2) →
    SOk P (lRC0 (cC M (hk.fsRecv hE ctxE pE tE vE hdrE ctE recE)))
      (fun ρ y => HsPost y.2 ∧ ∀ v' idx mOut, y.1 = some (some (v', idx, mOut)) →
        idx ≤ maxAccCap ∧ OutMsgOK (cVal ρ).1.1 idx mOut ∧
        VpPost ((s1Val ρ).1, (s1Val ρ).2.1, (s1Val ρ).2.2.1,
          (fun k => if k = (cVal ρ).1.1 then some v' else (s1Val ρ).2.2.2.1 k),
          (s1Val ρ).2.2.2.2.1, (s1Val ρ).2.2.2.2.2.1, (s1Val ρ).2.2.2.2.2.2)) B_fr

abbrev CommitSpec {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (epCap idxCap maxAccCap used : ℕ) (AuxOK : auxT.denote → Prop)
    (VpPre VpPost : Den M (vpT' γvT svT ssvT rsvT) → Prop) (HsPost : Den M hsT → Prop)
    (RecOK : Den M cRecTy' → Prop) (B_cm : ℕ) : Prop :=
  ∀ {Γ' : List (Ty SrcS)} (hE : Expr SrcOO Γ' hsT)
    (s1E : Expr SrcOO Γ' (cGsTy (vpT' γvT svT ssvT rsvT))) (pE : Expr SrcOO Γ' .bool)
    (oldE newE : Expr SrcOO Γ' (vpT' γvT svT ssvT rsvT)) {P : MEnv M auxT Γ' → Prop},
    (∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
    SOk P (lRE0 (cE M hE)) (fun _ hv => HsPost hv) 0 →
    SOk P (lRE0 (cE M s1E)) (fun _ gv => GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK gv) 0 →
    SOk P (lRE0 (cE M pE)) (fun _ _ => True) 0 →
    SOk P (lRE0 (cE M oldE)) (fun _ ov => VpPre ov) 0 →
    SOk P (lRE0 (cE M newE)) (fun _ nv => VpPost nv) 0 →
    SOk P (lRC0 (cC M (hk.commit hE s1E pE oldE newE)))
      (fun _ y => HsPost y.2 ∧ ∀ new', y.1 = some new' → VpPost new') B_cm

/-- **Receive-side `HooksC` `SessOK` contract** (`VpPre → VpMid → VpPost`, single-point `HsOK`). -/
structure RecvHooksSOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (epCap idxCap maxAccCap used : ℕ) (AuxOK : auxT.denote → Prop)
    (VpPre VpMid VpPost : Den M (vpT' γvT svT ssvT rsvT) → Prop) (HsOK : Den M hsT → Prop)
    (RecOK : Den M cRecTy' → Prop) (HdrCtOK : Den M ckaHdrCtT' → Prop)
    (OutMsgOK : ℕ → ℕ → Den M (.base .msg) → Prop) (B_sr B_fr B_cm : ℕ) : Prop where
  vp_pre_mid : ∀ v, VpPre v → VpMid v
  vp_mid_post : ∀ v, VpMid v → VpPost v
  tcur_succ_le : ∀ v, VpPre v → v.2.2.2.2.2.2 + 1 ≤ epCap
  startRecv_ok : StartRecvSpec (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
    epCap idxCap maxAccCap used AuxOK VpPre VpMid HsOK HsOK RecOK HdrCtOK B_sr
  fsRecv_ok : FsRecvSpec (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
    epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK B_fr
  commit_ok : CommitSpec (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
    epCap idxCap maxAccCap used AuxOK VpPre VpPost HsOK RecOK B_cm

/-- Two-point (`HsPre → HsPost`) receive-hook contract. -/
structure RecvHooksStepSOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (epCap idxCap maxAccCap used : ℕ) (AuxOK : auxT.denote → Prop)
    (VpPre VpMid VpPost : Den M (vpT' γvT svT ssvT rsvT) → Prop)
    (HsPre HsPost : Den M hsT → Prop) (RecOK : Den M cRecTy' → Prop)
    (HdrCtOK : Den M ckaHdrCtT' → Prop)
    (OutMsgOK : ℕ → ℕ → Den M (.base .msg) → Prop) (B_sr B_fr B_cm : ℕ) : Prop where
  hs_mono : ∀ hv, HsPre hv → HsPost hv
  vp_pre_mid : ∀ v, VpPre v → VpMid v
  vp_mid_post : ∀ v, VpMid v → VpPost v
  tcur_succ_le : ∀ v, VpPre v → v.2.2.2.2.2.2 + 1 ≤ epCap
  startRecv_ok : StartRecvSpec (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
    epCap idxCap maxAccCap used AuxOK VpPre VpMid HsPre HsPost RecOK HdrCtOK B_sr
  fsRecv_ok : FsRecvSpec (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
    epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPost RecOK HdrCtOK OutMsgOK B_fr
  commit_ok : CommitSpec (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
    epCap idxCap maxAccCap used AuxOK VpPre VpPost HsPost RecOK B_cm

/-- Lift a 1-point `RecvHooksSOK` (`HsOK → HsOK`) to a 2-point `RecvHooksStepSOK`. -/
theorem RecvHooksSOK.toStep {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig}
    {M : PAB I₁ auxT} {γvT svT ssvT rsvT hsT : Ty SrcS}
    {hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT} {epCap idxCap maxAccCap used : ℕ}
    {AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK} {B_sr B_fr B_cm : ℕ}
    (h : RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm) :
    RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK HsOK RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm :=
  ⟨fun _ hh => hh, h.vp_pre_mid, h.vp_mid_post, h.tcur_succ_le,
    h.startRecv_ok, h.fsRecv_ok, h.commit_ok⟩

local macro "EqOpSOK" M:term:arg auxT:term:arg s:term:arg EqPre:term:arg op:term:arg B:term:arg : term =>
  `(SOk (fun ρ : Env [.prod (mapTy ($M).fSort (.base $s)) (mapTy ($M).fSort (.base $s)), $auxT] =>
      $EqPre (envHd ρ).1 (envHd ρ).2 (envHd (envTl ρ)))
    (lRE0 (($M).opMacro $op)) (fun _ _ => True) $B)

/-- **Receive-side pure-op (`eqT`, `eqE`, `eqM`) `SessOK` bundle** shared across all 5 outer
receive handlers. -/
structure RecvOpSOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    (epCap maxAccCap : ℕ) (AuxOK : auxT.denote → Prop) (RecOK : Den M cRecTy' → Prop)
    (HdrCtOK : Den M ckaHdrCtT' → Prop) (OutMsgOK : ℕ → ℕ → Den M (.base .msg) → Prop)
    (EqTPre : Den M (.base .t) → Den M (.base .t) → auxT.denote → Prop)
    (EqEPre : Den M (.base .ct) → Den M (.base .ct) → auxT.denote → Prop)
    (EqMPre : Den M (.base .msg) → Den M (.base .msg) → auxT.denote → Prop)
    (B_eqT B_eqE B_eqM : ℕ) : Prop where
  eqT_rec : ∀ r c x y aux, AuxOK aux → RecOK r → HdrCtOK c →
    r.2.2.1.2 = some x → c.1.2 = some y → EqTPre x y aux
  eqT_hdr : ∀ c₁ c₂ x y aux, AuxOK aux → HdrCtOK c₁ → HdrCtOK c₂ →
    c₁.1.2 = some x → c₂.1.2 = some y → EqTPre x y aux
  eqE_rec : ∀ r c aux, AuxOK aux → RecOK r → HdrCtOK c → EqEPre r.2.2.2 c.2 aux
  eqM_out : ∀ t' i' m' r aux, AuxOK aux → t' ≤ epCap → i' ≤ maxAccCap →
    OutMsgOK t' i' m' → RecOK r → EqMPre m' r.2.1 aux
  heqT : EqOpSOK M auxT .t EqTPre .eqT B_eqT
  heqE : EqOpSOK M auxT .ct EqEPre .eqE B_eqE
  heqM : EqOpSOK M auxT .msg EqMPre .eqM B_eqM

/-- **Standard postcondition on `(out, es')` for all 5 outer receive handlers**. -/
@[expose] def RecvOutPost {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (epCap idxCap maxAccCap used : ℕ)
    (VpPost : Den M (vpT' γvT svT ssvT rsvT) → Prop) (HsOK : Den M hsT → Prop)
    (RecOK : Den M cRecTy' → Prop) (OutMsgOK : ℕ → ℕ → Den M (.base .msg) → Prop)
    (es0 : Den M (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (res : Den M (.prod (.opt ckaRrT') (esTy (vpT' γvT svT ssvT rsvT) hsT))) : Prop :=
  GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK res.2.1 ∧
  HsOK res.2.2.1 ∧
  (es0.1.2.2.1 = true → res.2.1.2.2.1 = true) ∧
  (es0.2.2 = true → res.2.2.2 = true) ∧
  ((es0.2.2 = true ∨ es0.1.2.2.1 = true) → res.1 = none ∧ res.2 = es0) ∧
  (∀ t' i' mOut, res.1 = some (.inr (t', i', mOut)) →
    t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → OutMsgOK t' i' m')

local macro "esT'" a:term:arg b:term:arg c:term:arg d:term:arg e:term:arg : term =>
  `(esTy (vpT' $a $b $c $d) $e)
local macro "vrInnerT'" a:term:arg b:term:arg c:term:arg d:term:arg : term =>
  `(Ty.prod (vpT' $a $b $c $d) (.prod .nat (.prod .nat (.base .msg))))
local macro "vrResT'" a:term:arg b:term:arg c:term:arg d:term:arg e:term:arg : term =>
  `(Ty.prod (.opt (.opt (vrInnerT' $a $b $c $d))) $e)
local macro "RH" M:term:arg a1:term:arg a2:term:arg a3:term:arg a4:term:arg a5:term:arg
    a6:term:arg a7:term:arg a8:term:arg a9:term:arg a10:term:arg a11:term:arg
    a12:term:arg a13:term:arg a14:term:arg a15:term:arg a16:term:arg : term =>
  `(RecvHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) $M
    $a1 $a2 $a3 $a4 $a5 $a6 $a7 $a8 $a9 $a10 $a11 $a12 $a13 $a14 $a15 $a16)
local macro "RHStep" M:term:arg a1:term:arg a2:term:arg a3:term:arg a4:term:arg a5:term:arg
    a6:term:arg a7:term:arg a8:term:arg a9:term:arg a10:term:arg a11:term:arg
    a12:term:arg a13:term:arg a14:term:arg a15:term:arg a16:term:arg a17:term:arg : term =>
  `(RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) $M
    $a1 $a2 $a3 $a4 $a5 $a6 $a7 $a8 $a9 $a10 $a11 $a12 $a13 $a14 $a15 $a16 $a17)
local macro "ROp" M:term:arg a1:term:arg a2:term:arg a3:term:arg a4:term:arg a5:term:arg
    a6:term:arg a7:term:arg a8:term:arg a9:term:arg a10:term:arg a11:term:arg
    a12:term:arg : term =>
  `(RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) $M
    $a1 $a2 $a3 $a4 $a5 $a6 $a7 $a8 $a9 $a10 $a11 $a12)
local macro "ROut" M:term:arg a1:term:arg a2:term:arg a3:term:arg a4:term:arg a5:term:arg
    a6:term:arg a7:term:arg a8:term:arg a9:term:arg a10:term:arg : term =>
  `(RecvOutPost (I := I) $M $a1 $a2 $a3 $a4 $a5 $a6 $a7 $a8 $a9 $a10)
local macro "GsO" M:term:arg a1:term:arg a2:term:arg a3:term:arg a4:term:arg a5:term:arg
    a6:term:arg a7:term:arg : term =>
  `(GsOK ($M).fSort $a1 $a2 $a3 $a4 $a5 $a6 $a7)

section RecvImpl

variable {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) (unifSpec + W)}
  {auxT : Ty (atomicSig ℓ Pt)}
  (M : PureAuxBundle (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) (atomicSig ℓ Pt)
    (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver
      fsSend fsReceive eqT eqI eqM eqE lamB defaultE)
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}

local notation "VpT" => vpT' γvT svT ssvT rsvT
local notation "EsT" => esT' γvT svT ssvT rsvT hsT
local notation "GsT" => cGsTy VpT
set_option quotPrecheck false in
local notation "VrInT" => vrInnerT' γvT svT ssvT rsvT
set_option quotPrecheck false in
local notation "VrResT" => vrResT' γvT svT ssvT rsvT hsT
local notation "OutT" => Ty.prod (Ty.opt ckaRrT') EsT

section PrivRecv

variable {epCap idxCap maxAccCap used : ℕ}
  {AuxOK : auxT.denote → Prop}
  {VpPre VpMid VpPost : (mapTy M.fSort
    (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
  {HsPre HsPost : (mapTy M.fSort hsT).denote → Prop}
  {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase)
    (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety))).denote → Prop}
  {HdrCtOK : (mapTy M.fSort
    (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
  {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
  {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
  {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
  {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
  {B_sr B_fr B_cm B_eqT B_eqE B_eqM : ℕ}

local notation "GsPre" => GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK
local notation "GsPost" => GsOK M.fSort epCap idxCap maxAccCap used VpPost RecOK
local notation "ROutP" => RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK
local notation "ROpH" => RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
  epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM
local notation "RHStepH" hk:arg => RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc)
  (A := A) (Wd := Wd) M hk epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost
  RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm
set_option quotPrecheck false in
local notation "TrivFn" => ∀ {Γ'}, Expr SrcOO Γ' GsT → Expr SrcOO Γ' posTy → Expr SrcOO Γ' Ty.bool

private structure TrivFnOK (w : ℕ)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (epCap idxCap maxAccCap used : ℕ)
    (VpPre : (mapTy M.fSort VpT).denote → Prop)
    (RecOK : (mapTy M.fSort cRecTy').denote → Prop) (trivFn : TrivFn) : Prop where
  noOps : ∀ {Γ'} (sE : Expr SrcOO Γ' GsT) (posE : Expr SrcOO Γ' posTy),
    NO sE → NO posE → NO (trivFn sE posE)
  fits : ∀ {Γ'} (sE : Expr SrcOO Γ' GsT) (posE : Expr SrcOO Γ' posTy) (ρ : MEnv M auxT Γ'),
    GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((cE M sE).eval ρ) →
    exprFitsW w enc (cE M sE) ρ → exprFitsW w enc (cE M posE) ρ →
    exprFitsW w enc (cE M (trivFn sE posE)) ρ

local notation "TrivOK" f:arg => TrivFnOK M w enc epCap idxCap maxAccCap used VpPre RecOK f

omit [BitCodec Pt] in
private theorem recvOutPost_of_active {es0 : Den M EsT} {res : Den M OutT}
    (hab : es0.2.2 = false) (hwin : es0.1.2.2.1 = false)
    (hGs : GsPost res.2.1) (hHs : HsPost res.2.2.1)
    (hOut : ∀ t' i' mOut, res.1 = some (.inr (t', i', mOut)) →
      t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → OutMsgOK t' i' m') :
    ROutP es0 res :=
  ⟨hGs, hHs, fun h => Bool.noConfusion (hwin.symm.trans h),
    fun h => Bool.noConfusion (hab.symm.trans h),
    fun h => h.elim (fun h1 => Bool.noConfusion (hab.symm.trans h1))
      (fun h2 => Bool.noConfusion (hwin.symm.trans h2)), hOut⟩

omit [BitCodec Pt] in
private theorem recvOutPost_idle_step (hVp : ∀ v, VpPre v → VpPost v)
    {es0 : Den M EsT} (hGs : GsPre es0.1) (hHs : HsPost es0.2.1) :
    ROutP es0 (none, es0) :=
  ⟨hGs.mono le_rfl le_rfl le_rfl le_rfl hVp, hHs, id, id, fun _ => ⟨rfl, rfl⟩,
    fun _ _ _ h => nomatch h⟩

private theorem abWin_sessOK {X : Ty SrcS} {Γ : List (Ty SrcS)}
    {P : MEnv M auxT (.prod EsT X :: Γ) → Prop} {esVal : MEnv M auxT Γ → Den M EsT}
    (hes : ∀ ρ1, P ρ1 → (envHd ρ1).1 = esVal (envTl ρ1)) :
    SOk P (lRE0 (cE M (orE (esAbort (.fst .v0)) (cGsWin (esG (.fst .v0))) :
        Expr SrcOO (.prod EsT X :: Γ) .bool)))
      (fun ρ1 b => b = ((esVal (envTl ρ1)).2.2 || (esVal (envTl ρ1)).1.2.2.1)) 0 :=
  pureAux_noOp0 M (hno := by no_ops) (hfit := fun _ _ _ => exprFitsW_orE trivial trivial)
    fun ρ1 hp1 _ => by
      have h := hes ρ1 hp1; rcases ρ1 with _ | ⟨tup, ρ⟩
      simp only [eng_envHd_cons, eng_envTl_cons] at h ⊢
      change (if tup.1.2.2 = true then true else tup.1.1.2.2.1) = _
      rw [h]; cases (esVal ρ).2.2 <;> rfl

private theorem cInTransit_var_sessOK {X : Ty SrcS} (L : ℕ) (hLFit : Fits w L) (hOps : ROpH)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (vTup : Var Γ (.prod EsT (.prod .bool X))) (cE0 : Expr SrcOO Γ ckaHdrCtT')
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (hGs : ∀ ρ, P ρ → GsPre ((cE M (.fst (.var vTup))).eval ρ).1)
    (hcOK : ∀ ρ, P ρ → HdrCtOK ((cE M cE0).eval ρ))
    (hcNo : NO cE0 := by trivial)
    (hcFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M cE0 ρ := by exact fun _ _ _ => trivial) :
    SOk P (lRE0 (cE M (cInTransitE L (esG (.fst (.var vTup))) (otherE (.fst (.snd (.var vTup)))) cE0)))
      (fun _ o => ∀ r, o = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r)
      ((0 + (0 + 0)) + used * (B_eqT + B_eqE)) :=
  cInTransitE_sessOK M L hLFit (Qc := fun _ cv => HdrCtOK cv)
    (pureAux_noOp0 M fun ρ hp _ => hGs ρ hp) (pureAux_noOp0 M fun _ _ _ => trivial)
    (pureAux_noOp0 M (hno := hcNo) (hfit := hcFit) fun ρ hp _ => hcOK ρ hp)
    (fun ρ r cval x y hp hr hc hrx hcy => hOps.eqT_rec r cval x y _ (haux ρ hp) hr hc hrx hcy)
    (fun ρ r cval hp hr hc => hOps.eqE_rec r cval _ (haux ρ hp) hr hc) hOps.heqT hOps.heqE

private theorem retPairEsSetWin_sessOK {Bcond Bout : ℕ} {Γ : List (Ty SrcS)}
    {P : MEnv M auxT Γ → Prop} {esBase es'Val : MEnv M auxT Γ → Den M EsT}
    (lhsE : Expr SrcOO Γ (.opt ckaRrT')) (es'E : Expr SrcOO Γ EsT)
    (condE : Expr SrcOO Γ .bool) (s0E : Expr SrcOO Γ GsT)
    (hB : Bcond ≤ Bout) (hs0No : NO s0E) (hs0Fit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M s0E ρ)
    (hlhs : SOk P (lRE0 (cE M lhsE))
      (fun _ y => ∀ t' i' mOut, y = some (.inr (t', i', mOut)) →
        t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → OutMsgOK t' i' m') 0)
    (hes' : SOk P (lRE0 (cE M es'E)) (fun ρ y => y = es'Val ρ) 0)
    (hcond : SOk P (lRE0 (cE M condE)) (fun _ _ => True) Bcond)
    (hInv : ∀ ρ, P ρ → (esBase ρ).2.2 = false ∧ (esBase ρ).1.2.2.1 = false ∧
      GsPost ((cE M s0E).eval ρ) ∧ HsPost (es'Val ρ).2.1) :
    SOk P (lRC0 (cC M (.ret (.pair lhsE
      (esSetG es'E (.ite condE (cGsSetWin s0E (.bool true)) s0E))))))
      (fun ρ res => ROutP (esBase ρ) res) Bout := by
  have hg' : SOk P (lRE0 (cE M (.ite condE (cGsSetWin s0E (.bool true)) s0E)))
      (fun _ g => GsPost g) Bcond := by
    dsimp only [compilePureAuxExpr]
    exact (liftReE_ite hcond
      (pureAux_noOp0 M (e := cGsSetWin s0E (.bool true)) (hno := exprOps_false_cGsSetWin hs0No trivial)
        (hfit := fun ρ hp hρ => exprFitsW_cGsSetWin M (hs0Fit ρ hp hρ) trivial)
        fun ρ hp _ => gsOK_cGsSetWin M s0E (.bool true) ρ (hInv ρ hp).2.2.1)
      (pureAux_noOp0 M (e := s0E) (hno := hs0No) (hfit := hs0Fit)
        fun ρ hp _ => (hInv ρ hp).2.2.1)) <~ (Nat.add_zero Bcond).le
  refine (pureAux_ret M (liftReE_pair hlhs (esSetG_sessOK M hes' hg'))).conseq
    (fun _ h => h) (fun ρ res hp ⟨hOut, hGs, hEs2⟩ => ?_) (by bound_solve)
  obtain ⟨hab, hwin, _, hHs⟩ := hInv ρ hp
  exact recvOutPost_of_active M hab hwin hGs (congrArg Prod.fst hEs2 ▸ hHs) hOut

private theorem abWinInTransit_step_sessOK {X : Ty SrcS} (L : ℕ) (hLFit : Fits w L)
    {Brest Btot : ℕ} (hB : used * (B_eqT + B_eqE) + Brest ≤ Btot)
    (hVp : ∀ v, VpPre v → VpPost v) (hHs : ∀ h, HsPre h → HsPost h) (hOps : ROpH)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    {esVal : MEnv M auxT Γ → Den M EsT} {ArgOK : Den M (.prod .bool X) → Prop}
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ (.prod .bool X))
    (cE0 : Expr SrcOO (.prod EsT (.prod .bool X) :: Γ) ckaHdrCtT')
    (body : Comp SrcOO I₁ (cRecTy' :: .prod EsT (.prod .bool X) :: Γ) OutT)
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (hesNo : NO es) (hargNo : NO arg) (hcNo : NO cE0)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hcFit : ∀ ρ1, EFit M cE0 ρ1)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (cE M es).eval ρ = esVal ρ ∧
      GsPre (esVal ρ).1 ∧ HsPre (esVal ρ).2.1 ∧ ArgOK ((cE M arg).eval ρ))
    (hcOK : ∀ ρ1 : MEnv M auxT (.prod EsT (.prod .bool X) :: Γ),
      ArgOK (envHd ρ1).2 → HdrCtOK ((cE M cE0).eval ρ1))
    (hBody : SOk (fun ρ2 : MEnv M auxT (cRecTy' :: .prod EsT (.prod .bool X) :: Γ) =>
        ((P (envTl (envTl ρ2)) ∧ (envHd (envTl ρ2)).1 = esVal (envTl (envTl ρ2)) ∧
          GsPre (esVal (envTl (envTl ρ2))).1 ∧ HsPre (esVal (envTl (envTl ρ2))).2.1 ∧
          ArgOK (envHd (envTl ρ2)).2) ∧
          false = ((esVal (envTl (envTl ρ2))).2.2 || (esVal (envTl (envTl ρ2))).1.2.2.1)) ∧
        ((envHd ρ2).1.2.1 ≤ epCap ∧ (envHd ρ2).1.2.2 ≤ maxAccCap ∧ RecOK (envHd ρ2)))
      (lRC0 (cC M body)) (fun ρ2 res => ROutP (esVal (envTl (envTl ρ2))) res) Brest) :
    SOk P (lRC0 (cC M (.bind (.ret (.pair es arg))
      (.ite (orE (esAbort (.fst .v0)) (cGsWin (esG (.fst .v0)))) (.ret (.pair .none (.fst .v0)))
        (.caseOpt (cInTransitE L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) cE0)
          (.ret (.pair .none (.fst .v0))) body)))))
      (fun ρ res => ROutP (esVal ρ) res) Btot := by
  let tupT : Ty SrcS := .prod EsT (.prod .bool X)
  refine (pureAux_bind M (Bc := 0) (Bk := Btot)
    (Qa := fun ρ (tup : Den M tupT) => tup.1 = esVal ρ ∧ GsPre (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧ ArgOK tup.2)
    (pureAux_ret M (pureAux_of_noOps M (.pair es arg) ⟨hesNo, hargNo⟩
      (fun ρ hp hρ => ⟨hesFit ρ hp hρ, hargFit ρ hp hρ⟩) hPre)) ?_) <~ (Nat.zero_add Btot).le
  refine (pureAux_iteC M (Bb := 0) (Bbody := Btot) (abWin_sessOK M fun _ h => h.2.1) ?_ ?_)
    <~ (Nat.zero_add Btot).le
  · paux_ret0 fun ρ1 hp1 _ => by
      eval_env_proj; rw [hp1.1.2.1]
      exact recvOutPost_idle_step M hVp hp1.1.2.2.1 (hHs _ hp1.1.2.2.2.1)
  · refine (pureAux_caseOptC M (Γ := tupT :: Γ) (a := cRecTy')
      (Be := (0 + (0 + 0)) + used * (B_eqT + B_eqE)) (Bbody := Brest)
      (cInTransit_var_sessOK M L hLFit hOps .zero cE0
        (fun ρ1 hp1 => by eval_env_proj; exact haux _ hp1.1.1)
        (fun ρ1 hp1 => by eval_env_proj; exact hp1.1.2.1 ▸ hp1.1.2.2.1)
        (fun ρ1 hp1 => hcOK ρ1 hp1.1.2.2.2.2) hcNo (fun ρ1 _ _ => hcFit ρ1))
      (Qa := fun _ r1 => r1.1.2.1 ≤ epCap ∧ r1.1.2.2 ≤ maxAccCap ∧ RecOK r1)
      (fun _ r1 _ hr => hr r1 rfl) ?_ hBody) <~ (by bound_solve)
    paux_ret0 fun ρ1 hp1 _ => by
      eval_env_proj; rw [hp1.1.1.2.1]
      exact recvOutPost_idle_step M hVp hp1.1.1.2.2.1 (hHs _ hp1.1.1.2.2.2.1)

private theorem vRecvStep1C_step_sessOK (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (hHk : RHStepH hk) (h1Fit : Fits w 1) (hEpFit : Fits w epCap)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (h : Expr SrcOO Γ hsT) (ctx : Expr SrcOO Γ GsT) (p : Expr SrcOO Γ .bool)
    (s : Expr SrcOO Γ VpT) (c : Expr SrcOO Γ ckaHdrCtT')
    {sVal : MEnv M auxT Γ → Den M VpT} {cVal : MEnv M auxT Γ → Den M ckaHdrCtT'}
    {Bh Bctx Bp Bs Bc : ℕ}
    (hh : SOk P (lRE0 (cE M h)) (fun _ hv => HsPre hv) Bh)
    (hctx : SOk P (lRE0 (cE M ctx)) (fun _ gv => GsPre gv) Bctx)
    (hp : SOk P (lRE0 (cE M p)) (fun _ _ => True) Bp)
    (hs : SOk P (lRE0 (cE M s)) (fun ρ sv => sv = sVal ρ ∧ VpPre sv) Bs)
    (hc : SOk P (lRE0 (cE M c)) (fun ρ cv => cv = cVal ρ ∧ HdrCtOK cv) Bc) :
    SOk P (lRC0 (cC M (vRecvStep1C hk h ctx p s c)))
      (fun ρ res => HsPost res.2 ∧ ∀ s1, res.1 = some (some s1) →
        VpMid s1 ∧ ((cVal ρ).1.1 ≤ (sVal ρ).2.2.2.2.2.2 + 1 → (cVal ρ).1.1 ≤ s1.2.2.2.2.2.2))
      ((Bh + (Bctx + (Bp + (Bs + Bc)))) + B_sr) := by
  dsimp only [vRecvStep1C]
  refine pureAux_bind M (pureAux_ret M (liftReE_pair hh
    (liftReE_pair hctx (liftReE_pair hp (liftReE_pair hs hc))))) ?_
  let tupT : Ty SrcS := .prod hsT (.prod GsT (.prod .bool (.prod VpT ckaHdrCtT')))
  refine (pureAux_iteC M (Γ := tupT :: Γ) (Bb := 0) (Bbody := B_sr)
    (pureAux_noOp0 M
      (e := (.eqN (.fst (.fst (.snd (.snd (.snd (.snd .v0))))))
        (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1)) : Expr SrcOO (tupT :: Γ) .bool))
      (Q := fun ρ' b => b = decide ((cVal (envTl ρ')).1.1 = (sVal (envTl ρ')).2.2.2.2.2.2 + 1))
      (hno := by no_ops)
      (hfit := fun ρ' hp' _ => ⟨trivial, trivial, h1Fit,
        eng_fits_mono (hHk.tcur_succ_le _ (by eval_env_proj; exact hp'.2.2.2.2.1.2)) hEpFit⟩)
      fun ρ' hp' _ => by eval_env_proj; rw [hp'.2.2.2.2.2.1, hp'.2.2.2.2.1.1]) ?_ ?_) <~ (by bound_solve)
  · refine (pureAux_caseOptC M (Γ := tupT :: Γ) (Be := 0) (Bbody := B_sr)
      (pureAux_noOp0 M
        (e := (.snd (.fst (.snd (.snd (.snd (.snd .v0))))) : Expr SrcOO (tupT :: Γ) (.opt (.base .t))))
        (Q := fun ρ' y => y = (cVal (envTl ρ')).1.2) fun ρ' hp' _ => by
          eval_env_proj; rw [hp'.1.2.2.2.2.2.1])
      (Qa := fun ρ' tn => (cVal (envTl ρ')).1.2 = some tn) (fun _ _ _ h => h.symm) ?_ ?_)
      <~ (Nat.zero_add B_sr).le
    · paux_ret0 fun ρ' hp' _ => by eval_env_proj; exact ⟨hHk.hs_mono _ hp'.1.1.2.1, fun _ hs => nomatch hs⟩
    · refine (pureAux_bind M (Bc := B_sr) (Bk := 0) (hHk.startRecv_ok
        (.fst .v1) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))
        (.fst (.fst (.snd (.snd (.snd (.snd .v1))))))
        (vpΓ (.fst (.snd (.snd (.snd .v1))))) (vpRoot (.fst (.snd (.snd (.snd .v1))))) .v0
        (sVal := fun ρ'' => sVal (envTl (envTl ρ''))) (cVal := fun ρ'' => cVal (envTl (envTl ρ'')))
        (fun ρ'' hp'' => by eval_env_proj; exact haux _ hp''.1.1.1)
        (pureAux_noOp0 M fun ρ'' hp'' _ => by eval_env_proj; exact hp''.1.1.2.1)
        (pureAux_noOp0 M fun ρ'' hp'' _ => by eval_env_proj; exact hp''.1.1.2.2.1)
        (pureAux_noOp0 M fun _ _ _ => trivial)
        (pureAux_noOp0 M fun ρ'' hp'' _ => by
          eval_env_proj; have ht := of_decide_eq_true hp''.1.2.symm
          exact ⟨congrArg (fun x => x.1.1) hp''.1.1.2.2.2.2.2.1,
            (congrArg (fun x => x.1.1) hp''.1.1.2.2.2.2.2.1).trans ht⟩)
        (pureAux_noOp0 M fun ρ'' hp'' _ => by
          eval_env_proj; exact congrArg (fun x => x.2.2.2.2.1) hp''.1.1.2.2.2.2.1.1)
        (pureAux_noOp0 M fun ρ'' hp'' _ => by
          eval_env_proj; exact congrArg (fun x => x.2.1) hp''.1.1.2.2.2.2.1.1)
        (pureAux_noOp0 M fun ρ'' hp'' _ => by eval_env_proj; exact hp''.2)
        (fun ρ'' hp'' => ⟨hp''.1.1.2.2.2.2.1.1 ▸ hp''.1.1.2.2.2.2.1.2,
          hp''.1.1.2.2.2.2.2.1 ▸ hp''.1.1.2.2.2.2.2.2, of_decide_eq_true hp''.1.2.symm⟩)) ?_)
        <~ (Nat.add_zero B_sr).le
      refine pureAux_caseOpt_fst0 M ?_ ?_
      · paux_ret0 fun ρ3 hp3 _ => by eval_env_proj; exact ⟨hp3.1.2.1, fun _ hs => nomatch hs⟩
      · refine pureAux_caseOpt_v0 M ?_ ?_
        · paux_ret0 fun ρ4 hp4 _ => by eval_env_proj; exact ⟨hp4.1.1.2.1, fun _ hs => nomatch hs⟩
        · paux_ret_noOps M
          · no_ops
          · triv_fit
          · intro ρ5 hp5 _
            simp only [vpMk]; eval_env_proj; refine ⟨hp5.1.1.2.1, fun s1 hs1 => ?_⟩
            cases Option.some.inj (Option.some.inj hs1)
            rcases h0 : envHd ρ5 with ⟨γ', σ', rs⟩
            have hmid := hp5.1.1.2.2 γ' σ' rs
              (hp5.1.2.trans (congrArg some (hp5.2.trans (congrArg some h0))))
            simp only [hp5.1.1.1.1.1.2.2.2.2.1.1, hp5.1.1.1.1.1.2.2.2.2.2.1]
            exact ⟨hmid, fun _ => le_rfl⟩
  · paux_ret0 fun ρ' hp' _ => by
      eval_env_proj; refine ⟨hHk.hs_mono _ hp'.1.2.1, fun s1 hs1 => ?_⟩
      cases Option.some.inj (Option.some.inj hs1)
      have hne : (cVal (envTl ρ')).1.1 ≠ (sVal (envTl ρ')).2.2.2.2.2.2 + 1 := fun he =>
        Bool.noConfusion (hp'.2.trans (decide_eq_true he))
      refine ⟨hHk.vp_pre_mid _ hp'.1.2.2.2.2.1.2, fun hle => ?_⟩
      rw [hp'.1.2.2.2.2.1.1]; exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne)

private theorem vRecvC_step_sessOK (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (hHk : RHStepH hk) (h2Fit : Fits w 2) (hEpFit : Fits w epCap)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (h : Expr SrcOO Γ hsT) (ctx : Expr SrcOO Γ GsT) (p : Expr SrcOO Γ .bool)
    (s : Expr SrcOO Γ VpT) (c : Expr SrcOO Γ ckaHdrCtT') (rec_ : Expr SrcOO Γ (.opt cRecTy))
    {sVal : MEnv M auxT Γ → Den M VpT} {cVal : MEnv M auxT Γ → Den M ckaHdrCtT'}
    {Bh Bctx Bp Bs Bc Brec : ℕ}
    (hh : SOk P (lRE0 (cE M h)) (fun _ hv => HsPre hv) Bh)
    (hctx : SOk P (lRE0 (cE M ctx)) (fun _ gv => GsPre gv) Bctx)
    (hp : SOk P (lRE0 (cE M p)) (fun _ _ => True) Bp)
    (hs : SOk P (lRE0 (cE M s)) (fun ρ sv => sv = sVal ρ ∧ VpPre sv) Bs)
    (hc : SOk P (lRE0 (cE M c)) (fun ρ cv => cv = cVal ρ ∧ HdrCtOK cv) Bc)
    (hrec : SOk P (lRE0 (cE M rec_))
      (fun _ rv => ∀ r, rv = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r) Brec) :
    SOk P (lRC0 (cC M (vRecvC hk h ctx p s c rec_)))
      (fun ρ res => HsPost res.2 ∧ ∀ s2 t' i' m', res.1 = some (some (s2, t', i', m')) →
        t' = (cVal ρ).1.1 ∧ t' ≤ epCap ∧ i' ≤ maxAccCap ∧ VpPost s2 ∧ OutMsgOK t' i' m')
      ((Bh + (Bctx + (Bp + (Bs + (Bc + Brec))))) + (B_sr + B_fr)) := by
  have h1Fit : Fits w 1 := eng_fits_mono (by bound_solve) h2Fit
  dsimp only [vRecvC]
  refine pureAux_bind M (pureAux_ret M (liftReE_pair hh
    (liftReE_pair hctx (liftReE_pair hp (liftReE_pair hs (liftReE_pair hc hrec)))))) ?_
  let tupT : Ty SrcS := .prod hsT (.prod GsT (.prod .bool (.prod VpT (.prod ckaHdrCtT' (.opt cRecTy)))))
  refine (pureAux_iteC M (Γ := tupT :: Γ) (Bb := 0) (Bbody := B_sr + B_fr)
    (pureAux_noOp0 M
      (e := (orE (sendsInE (vpId (.fst (.snd (.snd (.snd .v0)))))
        (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v0))))))))
        (.lt (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
          (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v0)))))))) : Expr SrcOO (tupT :: Γ) .bool))
      (Q := fun ρ' b => b = false → (cVal (envTl ρ')).1.1 ≤ (sVal (envTl ρ')).2.2.2.2.2.2 + 1)
      (hno := by no_ops)
      (hfit := fun ρ' hp' _ => exprFitsW_orE (exprFitsW_sendsInE h2Fit trivial trivial)
        ⟨⟨trivial, h1Fit,
          eng_fits_mono (hHk.tcur_succ_le _ (by eval_env_proj; exact hp'.2.2.2.2.1.2)) hEpFit⟩, trivial⟩)
      fun ρ' hp' _ hb => by
        by_contra hlt
        have hlt' : (envHd ρ').2.2.2.1.2.2.2.2.2.2 + 1 < (envHd ρ').2.2.2.2.1.1.1 := by
          rw [hp'.2.2.2.2.1.1, hp'.2.2.2.2.2.1.1]; exact Nat.lt_of_not_ge hlt
        dsimp only [orE] at hb; eval_env_proj at hb
        rw [decide_eq_true hlt'] at hb; simp at hb) ?_ ?_) <~ (by bound_solve)
  · paux_ret0 fun ρ' hp' _ => by
      eval_env_proj; exact ⟨hHk.hs_mono _ hp'.1.2.1, fun _ _ _ _ hs => nomatch hs⟩
  · refine (pureAux_bind M (Bc := (0 + (0 + (0 + (0 + 0)))) + B_sr) (Bk := B_fr)
      (vRecvStep1C_step_sessOK M hk hHk h1Fit hEpFit (Γ := tupT :: Γ)
        (fun ρ' hp' => by eval_env_proj; exact haux _ hp'.1.1)
        (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
        (.fst (.snd (.snd (.snd (.snd .v0)))))
        (sVal := fun ρ' => sVal (envTl ρ')) (cVal := fun ρ' => cVal (envTl ρ'))
        (pureAux_noOp0 M fun ρ' hp' _ => by eval_env_proj; exact hp'.1.2.1)
        (pureAux_noOp0 M fun ρ' hp' _ => by eval_env_proj; exact hp'.1.2.2.1)
        (pureAux_noOp0 M fun _ _ _ => trivial)
        (pureAux_noOp0 M fun ρ' hp' _ => by eval_env_proj; exact hp'.1.2.2.2.2.1)
        (pureAux_noOp0 M fun ρ' hp' _ => by eval_env_proj; exact hp'.1.2.2.2.2.2.1))
      ?_) <~ (by bound_solve)
    refine pureAux_caseOpt_fst0 M ?_ ?_
    · paux_ret0 fun ρ2 hp2 _ => by eval_env_proj; exact ⟨hp2.1.2.1, fun _ _ _ _ hs => nomatch hs⟩
    · refine pureAux_caseOpt_v0 M ?_ ?_
      · paux_ret0 fun ρ3 hp3 _ => by eval_env_proj; exact ⟨hp3.1.1.2.1, fun _ _ _ _ hs => nomatch hs⟩
      · let Γ4 := VpT :: .opt VpT :: .prod (.opt (.opt VpT)) hsT :: tupT :: Γ
        refine (pureAux_caseOptC M (Γ := Γ4) (a := rsvT) (Be := 0) (Bbody := B_fr)
          (pureAux_noOp0 M
            (e := (.tget (vpVR .v0) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v3))))))) :
              Expr SrcOO Γ4 (.opt rsvT)))
            (Q := fun ρ4 y => y = (envHd ρ4).2.2.2.1 (cVal (envTl (envTl (envTl (envTl ρ4))))).1.1)
            (fun ρ4 hp4 _ => by eval_env_proj; rw [hp4.1.1.1.1.2.2.2.2.2.1.1])
            (by no_ops) (by triv_fit))
          (Qa := fun ρ4 v =>
            (envHd ρ4).2.2.2.1 (cVal (envTl (envTl (envTl (envTl ρ4))))).1.1 = some v)
          (fun _ _ _ h => h.symm) ?_ ?_) <~ (Nat.zero_add B_fr).le
        · paux_ret0 fun ρ4 hp4 _ => by
            eval_env_proj; exact ⟨hp4.1.1.1.2.1, fun _ _ _ _ hs => nomatch hs⟩
        · refine (pureAux_bind M (Bc := B_fr) (Bk := 0) (hHk.fsRecv_ok
            (.snd .v3) (.fst (.snd .v4)) (.fst (.snd (.snd .v4)))
            (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))) .v0
            (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))
            (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
            (.snd (.snd (.snd (.snd (.snd .v4)))))
            (s1Val := fun ρ5 => envHd (envTl ρ5))
            (cVal := fun ρ5 => cVal (envTl (envTl (envTl (envTl (envTl ρ5))))))
            (fun ρ5 hp5 => by eval_env_proj; exact haux _ hp5.1.1.1.1.1.1)
            (pureAux_noOp0 M fun ρ5 hp5 _ => by eval_env_proj; exact hp5.1.1.1.2.1)
            (pureAux_noOp0 M fun ρ5 hp5 _ => by eval_env_proj; exact hp5.1.1.1.1.1.2.2.1)
            (pureAux_noOp0 M fun _ _ _ => trivial)
            (pureAux_noOp0 M fun ρ5 hp5 _ => by
              eval_env_proj
              have hs1Ok := hp5.1.1.1.2.2 _ (hp5.1.1.2.trans (congrArg some hp5.1.2))
              exact ⟨congrArg (fun x => x.1.1) hp5.1.1.1.1.1.2.2.2.2.2.1.1,
                (congrArg (fun x => x.1.1) hp5.1.1.1.1.1.2.2.2.2.2.1.1).trans_le
                  (hs1Ok.2 (hp5.1.1.1.1.2 rfl))⟩)
            (pureAux_noOp0 M fun ρ5 hp5 _ => by eval_env_proj; exact hp5.2)
            (pureAux_noOp0 M fun ρ5 hp5 _ => by
              eval_env_proj; exact congrArg Prod.fst hp5.1.1.1.1.1.2.2.2.2.2.1.1)
            (pureAux_noOp0 M fun ρ5 hp5 _ => by
              eval_env_proj; exact congrArg Prod.snd hp5.1.1.1.1.1.2.2.2.2.2.1.1)
            (pureAux_noOp0 M fun ρ5 hp5 _ => by eval_env_proj; exact hp5.1.1.1.1.1.2.2.2.2.2.2)
            (fun ρ5 hp5 =>
              have hs1Ok := hp5.1.1.1.2.2 _ (hp5.1.1.2.trans (congrArg some hp5.1.2))
              ⟨hs1Ok.1, hp5.1.1.1.1.1.2.2.2.2.2.1.1 ▸ hp5.1.1.1.1.1.2.2.2.2.2.1.2,
                hs1Ok.2 (hp5.1.1.1.1.2 rfl)⟩)) ?_) <~ (Nat.add_zero B_fr).le
          refine pureAux_caseOpt_fst0 M ?_ ?_
          · paux_ret0 fun ρ6 hp6 _ => by eval_env_proj; exact ⟨hp6.1.2.1, fun _ _ _ _ hs => nomatch hs⟩
          · refine pureAux_caseOpt_v0 M ?_ ?_
            · paux_ret0 fun ρ7 hp7 _ => by
                eval_env_proj; exact ⟨hp7.1.1.2.1, fun _ _ _ _ hs => nomatch hs⟩
            · paux_ret_noOps M
              · no_ops
              · triv_fit
              · intro ρ8 hp8 _
                simp only [vpSetVR, vpMk]; eval_env_proj
                refine ⟨hp8.1.1.2.1, fun s2 t' i' m' hs2 => ?_⟩
                rcases Prod.mk.inj (Option.some.inj (Option.some.inj hs2)) with ⟨rfl, hrest⟩
                rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
                rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
                have htLe : _ ≤ epCap := (hp8.1.1.1.1.1.1.1.2 rfl).trans
                  (hp8.1.1.1.1.1.1.1.1.2.2.2.2.1.1 ▸
                    hHk.tcur_succ_le _ hp8.1.1.1.1.1.1.1.1.2.2.2.2.1.2)
                rcases h0 : envHd ρ8 with ⟨v', idx, mOut⟩
                have hfOut := hp8.1.1.2.2 v' idx mOut
                  (hp8.1.2.trans (congrArg some (hp8.2.trans (congrArg some h0))))
                simp only [hp8.1.1.1.1.1.1.1.1.2.2.2.2.2.1.1]
                exact ⟨trivial, htLe, hfOut.1, hfOut.2.2, hfOut.2.1⟩

private theorem commitEC_step_sessOK (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1)) (hHk : RHStepH hk)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (s : Expr SrcOO Γ GsT) (p : Expr SrcOO Γ .bool)
    (old new : Expr SrcOO Γ VpT) (pos : Expr SrcOO Γ posTy)
    {esVal : MEnv M auxT Γ → Den M EsT} {sVal : MEnv M auxT Γ → Den M GsT}
    (hesNo : NO es) (hsNo : NO s) (hpNo : NO p) (holdNo : NO old) (hnewNo : NO new) (hposNo : NO pos)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hsFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M s ρ)
    (hpFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M p ρ)
    (holdFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M old ρ)
    (hnewFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M new ρ)
    (hposFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M pos ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (cE M es).eval ρ = esVal ρ ∧
      (cE M s).eval ρ = sVal ρ ∧ HsPost (esVal ρ).2.1 ∧
      GsPre (esVal ρ).1 ∧ GsPre (sVal ρ) ∧
      VpPre ((cE M old).eval ρ) ∧ VpPost ((cE M new).eval ρ) ∧
      ((cE M pos).eval ρ).2.1 ≤ epCap ∧ ((cE M pos).eval ρ).2.2 ≤ maxAccCap) :
    SOk P (lRC0 (cC M (commitEC hk L es s p old new pos)))
      (fun ρ res => res.2.1 = (esVal ρ).1 ∧ HsPost res.2.2.1 ∧
        (res.1 = none ∧ res.2.2.2 = true ∨ ∃ s_acc, res.1 = some s_acc ∧
          res.2.2.2 = (esVal ρ).2.2 ∧ s_acc.2.2.1 = (sVal ρ).2.2.1 ∧ GsPost s_acc)) B_cm := by
  have hVpPrePost : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  let tupT : Ty SrcS := .prod EsT (.prod GsT (.prod .bool (.prod VpT VpT)))
  dsimp only [commitEC]
  refine (pureAux_bind M (Bc := 0) (Bk := B_cm)
    (Qa := fun ρ (tup : Den M tupT) => tup.1 = esVal ρ ∧ HsPost (esVal ρ).2.1 ∧
      GsPre (esVal ρ).1 ∧ GsPost tup.2.1 ∧ tup.2.1.2.2.1 = (sVal ρ).2.2.1 ∧
      VpPre tup.2.2.2.1 ∧ VpPost tup.2.2.2.2)
    (pureAux_ret M (pureAux_of_noOps M (.pair es (.pair (cAcceptE L s p new pos) (.pair p (.pair old new))))
      ⟨hesNo, exprOps_false_cAcceptE L hsNo hpNo hnewNo hposNo, hpNo, holdNo, hnewNo⟩
      (fun ρ hp hρ => ⟨hesFit ρ hp hρ, exprFitsW_cAcceptE M L hL hL1 s p new pos ρ
        (hsFit ρ hp hρ) (hpFit ρ hp hρ) (hnewFit ρ hp hρ) (hposFit ρ hp hρ),
        hpFit ρ hp hρ, holdFit ρ hp hρ, hnewFit ρ hp hρ⟩)
      fun ρ hp hρ => by
        obtain ⟨hesE, hsE, hHs, hGsEs, hGsS, hOld, hNew, hpEp, hpIdx⟩ := hPre ρ hp hρ
        exact ⟨hesE, hHs, hGsEs, gsOK_cAcceptE M L s p new pos ρ
          (hsE ▸ hGsS.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost) hNew hpEp hpIdx,
          congrArg (fun g => g.2.2.1) hsE, hOld, hNew⟩)) ?_) <~ (Nat.zero_add B_cm).le
  refine (pureAux_bind M (Bc := B_cm) (Bk := 0)
    (hHk.commit_ok (esH (.fst .v0)) (.fst (.snd .v0))
      (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
      (fun ρ' hp' => by eval_env_proj; exact haux _ hp'.1)
      (pureAux_noOp0 M fun ρ' hp' _ => by eval_env_proj; rw [hp'.2.1]; exact hp'.2.2.1)
      (pureAux_noOp0 M fun ρ' hp' _ => by eval_env_proj; exact hp'.2.2.2.2.1)
      (pureAux_noOp0 M fun _ _ _ => trivial)
      (pureAux_noOp0 M fun ρ' hp' _ => by eval_env_proj; exact hp'.2.2.2.2.2.2.1)
      (pureAux_noOp0 M fun ρ' hp' _ => by eval_env_proj; exact hp'.2.2.2.2.2.2.2))
    ?_) <~ (Nat.add_zero B_cm).le
  refine pureAux_caseOpt_fst0 M ?_ ?_
  · paux_ret_triv fun ρ2 hp2 _ => by
      eval_env_proj; exact ⟨congrArg Prod.fst hp2.1.1.2.1, hp2.1.2.1, Or.inl ⟨trivial, trivial⟩⟩
  · paux_ret_noOps M
    · no_ops
    · intro _ _ _
      exact ⟨⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial⟩, trivial, trivial, trivial⟩
    · intro ρ3 hp3 _
      have hGsSt := hp3.1.1.2.2.2.2.1.setStP (envHd (envTl (envTl ρ3))).2.2.1 (envHd ρ3)
        (hp3.1.2.2 (envHd ρ3) hp3.2)
      simp only [cGsSetStP, cGsMk, pSet, cGsB, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
        cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs]; eval_env_proj
      exact ⟨congrArg Prod.fst hp3.1.1.2.1, hp3.1.2.1,
        Or.inr ⟨_, rfl, congrArg (fun x => x.2.2) hp3.1.1.2.1, hp3.1.1.2.2.2.2.2.1, hGsSt⟩⟩

/-- Shared `bind (vRecvC ...) (caseOpt (.fst .v0) abortRet (caseOpt .v0 noneBody someBody))`
spine for `deliverEC`, `injectCoreC`, and `deliverForgeCoreC`. -/
private theorem esVRecvBind_step_sessOK (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    {X : Ty SrcS} (h2Fit : Fits w 2) (hEpFit : Fits w epCap) {Btail : ℕ} (hHk : RHStepH hk)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop} {esBase : MEnv M auxT Γ → Den M EsT}
    (vBase : Var Γ (.prod EsT (.prod .bool X)))
    (cE0 : Expr SrcOO Γ ckaHdrCtT') (recE : Expr SrcOO Γ (.opt cRecTy))
    (nBody : Comp SrcOO I₁ (.opt VrInT :: VrResT :: Γ) OutT)
    (sBody : Comp SrcOO I₁ (VrInT :: .opt VrInT :: VrResT :: Γ) OutT)
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (hcNo : NO cE0) (hrecNo : NO recE)
    (hBase : ∀ ρ, P ρ → (cE M (.fst (.var vBase))).eval ρ = esBase ρ ∧
      (esBase ρ).2.2 = false ∧ (esBase ρ).1.2.2.1 = false ∧
      GsPre (esBase ρ).1 ∧ HsPre (esBase ρ).2.1 ∧ HdrCtOK ((cE M cE0).eval ρ) ∧
      (∀ r, (cE M recE).eval ρ = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ RecOK r))
    (hN : SOk (fun ρ2 : MEnv M auxT (.opt VrInT :: VrResT :: Γ) =>
        (P (envTl (envTl ρ2)) ∧ HsPost (envHd (envTl ρ2)).2 ∧
          ∀ s2 t' i' m', (envHd (envTl ρ2)).1 = some (some (s2, t', i', m')) →
            t' = ((cE M cE0).eval (envTl (envTl ρ2))).1.1 ∧ t' ≤ epCap ∧ i' ≤ maxAccCap ∧
            VpPost s2 ∧ OutMsgOK t' i' m') ∧
        (envHd (envTl ρ2)).1 = some (envHd ρ2) ∧ none = envHd ρ2)
      (lRC0 (cC M nBody)) (fun ρ2 res => ROutP (esBase (envTl (envTl ρ2))) res) Btail)
    (hS : SOk (fun ρ3 : MEnv M auxT (VrInT :: .opt VrInT :: VrResT :: Γ) =>
        ((P (envTl (envTl (envTl ρ3))) ∧ HsPost (envHd (envTl (envTl ρ3))).2 ∧
          ∀ s2 t' i' m', (envHd (envTl (envTl ρ3))).1 = some (some (s2, t', i', m')) →
            t' = ((cE M cE0).eval (envTl (envTl (envTl ρ3)))).1.1 ∧ t' ≤ epCap ∧ i' ≤ maxAccCap ∧
            VpPost s2 ∧ OutMsgOK t' i' m') ∧
          (envHd (envTl (envTl ρ3))).1 = some (envHd (envTl ρ3))) ∧
        envHd (envTl ρ3) = some (envHd ρ3))
      (lRC0 (cC M sBody)) (fun ρ3 res => ROutP (esBase (envTl (envTl (envTl ρ3)))) res) Btail)
    (hcFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M cE0 ρ)
    (hrecFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M recE ρ) :
    SOk P (lRC0 (cC M (.bind
      (vRecvC hk (esH (.fst (.var vBase))) (esG (.fst (.var vBase))) (.fst (.snd (.var vBase)))
        (pGet (cGsSt (esG (.fst (.var vBase)))) (.fst (.snd (.var vBase)))) cE0 recE)
      (.caseOpt (.fst .v0)
        (.ret (.pair .none (esMk (esG (.fst (.var (.succ vBase)))) (.snd .v0) (.bool true))))
        (.caseOpt .v0 nBody sBody)))))
      (fun ρ res => ROutP (esBase ρ) res) ((B_sr + B_fr) + Btail) := by
  have hVpPrePost : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  have hVR := vRecvC_step_sessOK M hk hHk h2Fit hEpFit (Γ := Γ) (P := P) haux
    (esH (.fst (.var vBase))) (esG (.fst (.var vBase))) (.fst (.snd (.var vBase)))
    (pGet (cGsSt (esG (.fst (.var vBase)))) (.fst (.snd (.var vBase)))) cE0 recE
    (sVal := fun ρ => if ((cE M (.fst (.snd (.var vBase)))).eval ρ)
      then (esBase ρ).1.1.2 else (esBase ρ).1.1.1)
    (cVal := fun ρ => (cE M cE0).eval ρ)
    (pureAux_noOp0 M fun ρ hp _ => by
      change HsPre ((cE M (.fst (.var vBase))).eval ρ).2.1; rw [(hBase ρ hp).1]
      exact (hBase ρ hp).2.2.2.2.1)
    (pureAux_noOp0 M fun ρ hp _ => by
      change GsPre ((cE M (.fst (.var vBase))).eval ρ).1; rw [(hBase ρ hp).1]
      exact (hBase ρ hp).2.2.2.1)
    (pureAux_noOp0 M fun _ _ _ => trivial)
    (pureAux_noOp0 M (hno := by no_ops) (hfit := fun _ _ _ => exprFitsW_pGet trivial trivial)
      fun ρ hp _ => by
        obtain ⟨hes, _, _, hGs, _⟩ := hBase ρ hp
        change (if (cE M (.fst (.snd (.var vBase)))).eval ρ = true
          then ((cE M (.fst (.var vBase))).eval ρ).1.1.2
          else ((cE M (.fst (.var vBase))).eval ρ).1.1.1) = _ ∧
          VpPre (if (cE M (.fst (.snd (.var vBase)))).eval ρ = true
          then ((cE M (.fst (.var vBase))).eval ρ).1.1.2
          else ((cE M (.fst (.var vBase))).eval ρ).1.1.1)
        rw [hes]; exact ⟨rfl, hGs.vpP _⟩)
    (pureAux_noOp0 M (hno := hcNo) (hfit := hcFit) fun ρ hp _ => ⟨rfl, (hBase ρ hp).2.2.2.2.2.1⟩)
    (pureAux_noOp0 M (hno := hrecNo) (hfit := hrecFit) fun ρ hp _ => (hBase ρ hp).2.2.2.2.2.2)
  refine (pureAux_bind M (Bc := (0 + (0 + (0 + (0 + (0 + 0))))) + (B_sr + B_fr))
    (Bk := Btail) hVR ?_) <~ (by bound_solve)
  refine pureAux_caseOpt_fst0 M ?_ ?_
  · paux_ret_triv fun ρ1 hp1 _ => by
      eval_env_proj; obtain ⟨hes, hab, hwin, hGs, _⟩ := hBase (envTl ρ1) hp1.1.1
      refine recvOutPost_of_active M hab hwin ?_ hp1.1.2.1 (fun _ _ _ h => nomatch h)
      change GsPost ((cE M (.fst (.var vBase))).eval (envTl ρ1)).1
      rw [hes]; exact hGs.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost
  · exact pureAux_caseOpt_v0 M (hN.conseq (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ _ h => h) le_rfl) hS

/-- Shared `vRecvC` → `caseOpt` → `caseOpt` → `ite guardE` → `ite triv` (`commitEC` / `injectFullE`)
tail for `injectEC`, `injectECB1`, `deliverForgeEC`, and `deliverForgeECB1`. -/
private def vRecvThenPostTrivC (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) {X : Ty SrcS} (L : ℕ)
    (trivFn : TrivFn) (cfg : ConfigEC SrcOO) {ΓBase : List (Ty SrcS)}
    (vBase : Var ΓBase (.prod EsT (.prod .bool X))) (cE0 : Expr SrcOO ΓBase ckaHdrCtT')
    (guardE : Expr SrcOO (VrInT :: .opt VrInT :: VrResT :: ΓBase) .bool) :
    Comp SrcOO I₁ ΓBase OutT :=
  let s0 := esG (.fst (.var vBase)); let p0 := Expr.fst (.snd (.var vBase))
  .bind (vRecvC hk (esH (.fst (.var vBase))) s0 p0 (pGet (cGsSt s0) p0) cE0 .none)
    (.caseOpt (.fst .v0)
      (.ret (.pair .none (esMk (esG (.fst (.var (.succ vBase)))) (.snd .v0) (.bool true))))
      (.caseOpt .v0
        (.ret (.pair (.some (.inl .unit)) (esSetH (.fst (.var (.succ (.succ vBase)))) (.snd .v1))))
        (let es' := esSetH (.fst (.var (.succ (.succ (.succ vBase))))) (.snd .v2)
         let s0' := esG (.fst (.var (.succ (.succ (.succ vBase)))))
         let p0' := Expr.fst (.snd (.var (.succ (.succ (.succ vBase)))))
         let pos := Expr.pair (otherE p0') (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
         .ite guardE (.ret (.pair (.some (.inl .unit)) es'))
           (.ite (trivFn s0' pos)
             (.bind (commitEC hk L es' s0' p0' (pGet (cGsSt s0') p0') (.fst .v0) pos)
               (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
                 (.some (.inr (.pair (.fst (.snd .v2))
                   (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                 (esSetG (.snd .v1) .v0)))))
             (.ret (.pair (.some (.inl .unit))
               (esSetG es' (.ite (cfg.injectFullE (.fst (.snd .v0)))
                 (cGsSetWin s0' (.bool true)) s0'))))))))

private theorem vRecvThenPostTriv_step_sessOK (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    {X : Ty SrcS} (L qep : ℕ) (trivFn : TrivFn) (cfg : ConfigEC SrcOO)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hEpFit : Fits w epCap) {B_inj : ℕ}
    (hHk : RHStepH hk) (hTriv : TrivOK trivFn)
    (hInjFull : InjFullOK M auxT AuxOK qep epCap cfg B_inj) {ΓBase : List (Ty SrcS)}
    (vBase : Var ΓBase (.prod EsT (.prod .bool X))) (cE0 : Expr SrcOO ΓBase ckaHdrCtT')
    (guardE : Expr SrcOO (VrInT :: .opt VrInT :: VrResT :: ΓBase) .bool)
    {PBase : MEnv M auxT ΓBase → Prop} {esBase : MEnv M auxT ΓBase → Den M EsT}
    (haux : ∀ ρ, PBase ρ → AuxOK (ρ.get (auxVar M.fSort auxT ΓBase)))
    (hcNo : NO cE0) (hcFit : ∀ ρ, PBase ρ → EnvFitsW w enc ρ → EFit M cE0 ρ)
    (hGuardNo : NO guardE) (hGuardFit : ∀ ρ, EFit M guardE ρ)
    (hGuardFalse : ∀ ρ, (cE M guardE).eval ρ = false → (envHd ρ).2.1 ≤ qep + 1)
    (hBase : ∀ ρ, PBase ρ → (cE M (.fst (.var vBase))).eval ρ = esBase ρ ∧
      (esBase ρ).2.2 = false ∧ (esBase ρ).1.2.2.1 = false ∧
      GsPre (esBase ρ).1 ∧ HsPre (esBase ρ).2.1 ∧ HdrCtOK ((cE M cE0).eval ρ)) :
    SOk PBase (lRC0 (cC M (vRecvThenPostTrivC hk L trivFn cfg vBase cE0 guardE)))
      (fun ρ res => ROutP (esBase ρ) res) ((B_sr + B_fr) + max B_cm B_inj) := by
  have hLFit : Fits w L := eng_fits_mono (Nat.le_succ L) hL1Fit
  have hVpPrePost : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  dsimp only [vRecvThenPostTrivC]
  refine esVRecvBind_step_sessOK M hk h2Fit hEpFit hHk (esBase := esBase) vBase cE0 .none _ _
    haux hcNo trivial (fun ρ hp => let h := hBase ρ hp
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, fun _ hr => nomatch hr⟩) ?_ ?_
    hcFit (fun _ _ _ => trivial)
  · paux_ret_triv fun ρ2 hp2 _ => by
      eval_env_proj; obtain ⟨hes, hab, hwin, hGs, _⟩ := hBase _ hp2.1.1
      refine recvOutPost_of_active M hab hwin ?_ hp2.1.2.1 (fun _ _ _ h => nomatch h)
      change GsPost ((cE M (.fst (.var vBase))).eval _).1
      rw [hes]; exact hGs.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost
  · let Γ3 := VrInT :: .opt VrInT :: VrResT :: ΓBase
    refine (pureAux_iteC M (Γ := Γ3) (Bb := 0) (Bbody := max B_cm B_inj)
      (pureAux_noOp0 M (e := guardE) (Q := fun ρ3 b => b = false → (envHd ρ3).2.1 ≤ qep + 1)
        (hno := hGuardNo) (hfit := fun ρ3 _ _ => hGuardFit ρ3) fun ρ3 _ _ hb => hGuardFalse ρ3 hb)
      ?_ ?_) <~ (Nat.zero_add _).le
    · paux_ret_triv fun ρ3 hp3 _ => by
        eval_env_proj; obtain ⟨hes, hab, hwin, hGs, _⟩ := hBase _ hp3.1.1.1.1
        refine recvOutPost_of_active M hab hwin ?_ hp3.1.1.1.2.1 (fun _ _ _ h => nomatch h)
        change GsPost ((cE M (.fst (.var vBase))).eval _).1
        rw [hes]; exact hGs.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost
    · let es0E : Expr SrcOO Γ3 EsT := .fst (.var (.succ (.succ (.succ vBase))))
      let p0E : Expr SrcOO Γ3 .bool := .fst (.snd (.var (.succ (.succ (.succ vBase)))))
      let es'E : Expr SrcOO Γ3 EsT := esSetH es0E (.snd .v2)
      let posE : Expr SrcOO Γ3 posTy :=
        .pair (otherE p0E) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
      refine (pureAux_iteC M (Γ := Γ3) (Bb := 0) (Bbody := max B_cm B_inj)
        (pureAux_noOp0 M (Q := fun _ _ => True)
          (hno := hTriv.noOps _ _ trivial ⟨trivial, trivial, trivial⟩)
          (hfit := fun ρ3 hp3 _ => by
            obtain ⟨hes, _, _, hGs, _⟩ := hBase _ hp3.1.1.1.1
            exact hTriv.fits _ _ _ (by
              eval_env_proj; dsimp only [compilePureAuxExpr, Expr.eval] at hes
              exact (congrArg Prod.fst hes) ▸ hGs)
              trivial ⟨exprFitsW_otherE trivial, trivial, trivial⟩)
          fun _ _ _ => trivial) ?_ ?_) <~ (Nat.zero_add _).le
      · refine (pureAux_bind M (Bc := B_cm) (Bk := 0)
          (commitEC_step_sessOK M hk L hLFit hL1Fit hHk (Γ := Γ3)
            (fun ρ3 hp3 => by dsimp only [Γ3]; eval_env_proj; exact haux _ hp3.1.1.1.1.1)
            es'E (esG es0E) p0E (pGet (cGsSt (esG es0E)) p0E) (.fst .v0) posE
            (esVal := fun ρ3 => ((esBase (envTl (envTl (envTl ρ3)))).1,
              (envHd (envTl (envTl ρ3))).2, (esBase (envTl (envTl (envTl ρ3)))).2.2))
            (sVal := fun ρ3 => (esBase (envTl (envTl (envTl ρ3)))).1)
            (by dsimp only [es'E, es0E]; no_ops) trivial trivial
            (by dsimp only [es0E, p0E]; no_ops) trivial ⟨trivial, trivial, trivial⟩
            (by dsimp only [es'E, es0E]; triv_fit) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
            (fun _ _ _ => exprFitsW_pGet trivial trivial) (fun _ _ _ => trivial)
            (fun _ _ _ => ⟨exprFitsW_otherE trivial, trivial, trivial⟩)
            fun ρ3 hp3 _ => by
              obtain ⟨hes, _, _, hGs, _⟩ := hBase _ hp3.1.1.1.1.1
              rcases h0 : envHd ρ3 with ⟨st0, t0, i0, m0⟩
              have hvrOk := hp3.1.1.1.1.2.2 st0 t0 i0 m0
                (hp3.1.1.1.2.trans (congrArg some (hp3.1.1.2.trans (congrArg some h0))))
              have hesE : (cE M es0E).eval ρ3 = esBase (envTl (envTl (envTl ρ3))) := by
                dsimp only [es0E]; eval_env_proj; exact hes
              refine ⟨by
                  dsimp only [es'E, es0E]; eval_env_proj
                  exact congrArg (fun x => (x.1, (envHd (envTl (envTl ρ3))).2, x.2.2)) hes,
                by dsimp only [es0E]; eval_env_proj; exact congrArg Prod.fst hes,
                hp3.1.1.1.1.2.1, hGs, hGs, ?_, by eval_env_proj; rw [h0]; exact hvrOk.2.2.2.1,
                by dsimp only [posE]; eval_env_proj; rw [h0]; exact hvrOk.2.1,
                by dsimp only [posE]; eval_env_proj; rw [h0]; exact hvrOk.2.2.1⟩
              dsimp only [pGet, cGsSt, esG, compilePureAuxExpr, Expr.eval]; rw [hesE]; exact hGs.vpP _)
          ?_) <~ (by bound_solve)
        refine pureAux_caseOpt_fst0 M ?_ ?_
        · paux_ret0 fun ρ4 hp4 _ => by
            eval_env_proj; obtain ⟨_, hab, hwin, hGs, _⟩ := hBase _ hp4.1.1.1.1.1.1.1
            exact recvOutPost_of_active M hab hwin
              (hp4.1.2.1 ▸ hGs.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost) hp4.1.2.2.1
              (fun _ _ _ h => nomatch h)
        · paux_ret_noOps M
          · no_ops
          · triv_fit
          · intro ρ5 hp5 _
            simp only [esSetG]; eval_env_proj
            obtain ⟨_, hab, hwin, _, _⟩ := hBase _ hp5.1.1.1.1.1.1.1
            rcases h0 : envHd (envTl (envTl ρ5)) with ⟨st0, t0, i0, m0⟩
            have hvrOk := hp5.1.1.1.1.1.1.2.2 st0 t0 i0 m0
              (hp5.1.1.1.1.1.2.trans (congrArg some (hp5.1.1.1.1.2.trans (congrArg some h0))))
            rcases hp5.1.2.2.2 with ⟨hn, _⟩ | ⟨_, hs', _, _, hGsAcc⟩
            · exact nomatch hp5.2.symm.trans hn
            · cases Option.some.inj (hp5.2.symm.trans hs')
              refine recvOutPost_of_active M hab hwin hGsAcc hp5.1.2.2.1 fun t' i' mOut hy => ?_
              rcases Prod.mk.inj (Sum.inr.inj (Option.some.inj hy)) with ⟨rfl, hrest⟩
              rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
              exact ⟨hvrOk.2.1, hvrOk.2.2.1, fun m' hm' => Option.some.inj hm' ▸ hvrOk.2.2.2.2⟩
      · exact retPairEsSetWin_sessOK M (Γ := Γ3)
          (esBase := fun ρ3 => esBase (envTl (envTl (envTl ρ3))))
          (es'Val := fun ρ3 => ((esBase (envTl (envTl (envTl ρ3)))).1,
            (envHd (envTl (envTl ρ3))).2, (esBase (envTl (envTl (envTl ρ3)))).2.2))
          (.some (.inl .unit)) es'E (cfg.injectFullE (.fst (.snd .v0))) (esG es0E)
          (le_max_right B_cm B_inj) trivial (fun _ _ _ => trivial)
          (pureAux_noOp0 M fun _ _ _ _ _ _ h => by cases h)
          (pureAux_noOp0 M (hno := by dsimp only [es'E, es0E]; no_ops)
            (hfit := by dsimp only [es'E, es0E]; triv_fit) fun ρ3 hp3 _ => by
              dsimp only [es'E, es0E]; eval_env_proj
              exact congrArg (fun x => (x.1, (envHd (envTl (envTl ρ3))).2, x.2.2))
                (hBase _ hp3.1.1.1.1.1).1)
          (hInjFull (.fst (.snd .v0) : Expr SrcOO Γ3 .nat)
            (fun ρ3 hp3 => by dsimp only [Γ3]; eval_env_proj; exact haux _ hp3.1.1.1.1.1)
            trivial fun ρ3 hp3 _ => by
              eval_env_proj; rcases h0 : envHd ρ3 with ⟨st0, t0, i0, m0⟩
              have hvrOk := hp3.1.1.1.1.2.2 st0 t0 i0 m0
                (hp3.1.1.1.2.trans (congrArg some (hp3.1.1.2.trans (congrArg some h0))))
              exact ⟨trivial, by rw [← h0]; exact hp3.1.2 rfl, hvrOk.2.1⟩)
          fun ρ3 hp3 => by
            obtain ⟨hes, hab, hwin, hGs, _⟩ := hBase _ hp3.1.1.1.1.1
            refine ⟨hab, hwin, ?_, hp3.1.1.1.1.2.1⟩
            dsimp only [es0E]; eval_env_proj
            exact (congrArg Prod.fst hes) ▸ hGs.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost

private def injectCoreC (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L Δsafe qep : ℕ)
    (trivFn : TrivFn) (cfg : ConfigEC SrcOO) {Γ'}
    (es : Expr SrcOO Γ' EsT) (arg : Expr SrcOO Γ' (.prod .bool ckaHdrCtT')) :
    Comp SrcOO I₁ Γ' OutT :=
  let s01 := esG (.fst .v0)
  let refuse := orE (esAbort (.fst .v0))
    (orE (cGsWin s01) (orE (isSomeE (cInTransitE L s01 (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
      (.not (cSafeInjE Δsafe s01))))
  .bind (.ret (.pair es arg))
    (.ite refuse (.ret (.pair .none (.fst .v0)))
      (vRecvThenPostTrivC hk L trivFn cfg .zero (.snd (.snd .v0))
        (.lt (.nat (qep + 1)) (.fst (.snd .v0)))))

private theorem injectCore_step_sessOK (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (L Δsafe qep : ℕ) (trivFn : TrivFn) (cfg : ConfigEC SrcOO)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hEpFit : Fits w epCap)
    (hEpDSafe : Fits w (epCap + Δsafe)) (hQep1Fit : Fits w (qep + 1)) {B_inj : ℕ}
    (hHk : RHStepH hk) (hOps : ROpH) (hTriv : TrivOK trivFn)
    (hInjFull : InjFullOK M auxT AuxOK qep epCap cfg B_inj)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ (.prod .bool ckaHdrCtT'))
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (cE M es).eval ρ = esVal ρ ∧
      GsPre (esVal ρ).1 ∧ HsPre (esVal ρ).2.1 ∧ HdrCtOK ((cE M arg).eval ρ).2) :
    SOk P (lRC0 (cC M (injectCoreC hk L Δsafe qep trivFn cfg es arg)))
      (fun ρ res => ROutP (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj) := by
  have hLFit : Fits w L := eng_fits_mono (Nat.le_succ L) hL1Fit
  have hVpPrePost : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  let tupT : Ty SrcS := .prod EsT (.prod .bool ckaHdrCtT')
  let Γ1 := tupT :: Γ; let Btot := used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj
  dsimp only [injectCoreC]
  refine (pureAux_bind M (Bc := 0) (Bk := Btot)
    (Qa := fun ρ (tup : Den M tupT) => tup.1 = esVal ρ ∧ GsPre (esVal ρ).1 ∧
      HsPre (esVal ρ).2.1 ∧ HdrCtOK tup.2.2)
    (pureAux_ret M (pureAux_of_noOps M (.pair es arg) ⟨hesNo, hargNo⟩
      (fun ρ hp hρ => ⟨hesFit ρ hp hρ, hargFit ρ hp hρ⟩) hPre)) ?_) <~ (Nat.zero_add Btot).le
  let P1 : MEnv M auxT Γ1 → Prop := fun ρ1 =>
    P (envTl ρ1) ∧ (envHd ρ1).1 = esVal (envTl ρ1) ∧
    GsPre (esVal (envTl ρ1)).1 ∧ HsPre (esVal (envTl ρ1)).2.1 ∧ HdrCtOK (envHd ρ1).2.2
  have hInTr := cInTransit_var_sessOK M L hLFit hOps (Γ := Γ1) (P := P1) .zero (.snd (.snd .v0))
    (fun ρ1 hp1 => by dsimp only [Γ1]; eval_env_proj; exact haux _ hp1.1)
    (fun ρ1 hp1 => by eval_env_proj; exact hp1.2.1 ▸ hp1.2.2.1)
    (fun ρ1 hp1 => by eval_env_proj; exact hp1.2.2.2.2)
  have hSafeNot : SOk P1 (lRE0 (cE M (.not (cSafeInjE Δsafe (esG (.fst .v0))) : Expr SrcOO Γ1 .bool)))
      (fun _ _ => True) 0 :=
    pureAux_noOp0 M (hno := exprOps_false_cSafeInjE Δsafe trivial)
      (hfit := fun ρ1 hp1 _ => exprFitsW_cSafeInjE M Δsafe hEpDSafe (esG (.fst .v0)) ρ1
        (by eval_env_proj; exact hp1.2.1 ▸ hp1.2.2.1) trivial)
      fun _ _ _ => trivial
  have hRefuse := liftReE_orE_det M
    (pureAux_noOp0 M (e := (esAbort (.fst .v0) : Expr SrcOO Γ1 .bool))
      (Q := fun ρ1 b => b = (esVal (envTl ρ1)).2.2) fun ρ1 hp1 _ => by
        eval_env_proj; exact congrArg (fun x => x.2.2) hp1.2.1)
    (liftReE_orE_det M
      (pureAux_noOp0 M (e := (cGsWin (esG (.fst .v0)) : Expr SrcOO Γ1 .bool))
        (Q := fun ρ1 b => b = (esVal (envTl ρ1)).1.2.2.1) fun ρ1 hp1 _ => by
          eval_env_proj; exact congrArg (fun x => x.1.2.2.1) hp1.2.1)
      (liftReE_orE_ok M (liftReE_isSomeE_ok M hInTr) hSafeNot))
  refine (pureAux_iteC M (Γ := Γ1)
    (Bb := 0 + (0 + (((0 + (0 + 0)) + used * (B_eqT + B_eqE)) + 0)))
    (Bbody := (B_sr + B_fr) + max B_cm B_inj) hRefuse ?_ ?_) <~ (by dsimp only [Btot]; bound_solve)
  · paux_ret0 fun ρ1 hp1 _ => by
      eval_env_proj; rw [hp1.1.2.1]
      exact recvOutPost_idle_step M hVpPrePost hp1.1.2.2.1 (hHk.hs_mono _ hp1.1.2.2.2.1)
  · exact vRecvThenPostTriv_step_sessOK M hk L qep trivFn cfg h2Fit hL1Fit hEpFit hHk hTriv
      hInjFull .zero (.snd (.snd .v0)) (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
      (esBase := fun ρ1 => esVal (envTl ρ1)) (fun ρ1 hp1 => by eval_env_proj; exact haux _ hp1.1.1)
      trivial (fun _ _ _ => trivial) (by no_ops) (fun _ => ⟨hQep1Fit, trivial⟩)
      (fun ρ3 hb => by eval_env_proj at hb; exact Nat.not_lt.mp (of_decide_eq_false hb))
      fun ρ1 hp1 => by
        obtain ⟨hp, hf⟩ := hp1; obtain ⟨hab, hf2⟩ := hf rfl; eval_env_proj
        exact ⟨hp.2.1, hab, (hf2 rfl).1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

private def deliverForgeCoreC (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT) (L qep : ℕ)
    (trivFn : TrivFn) (cfg : ConfigEC SrcOO) {Γ'} (es : Expr SrcOO Γ' EsT)
    (arg : Expr SrcOO Γ' (.prod .bool (.prod ckaHdrCtT' ckaHdrCtT'))) :
    Comp SrcOO I₁ Γ' OutT :=
  let s01 := esG (.fst .v0)
  .bind (.ret (.pair es arg))
    (.ite (orE (esAbort (.fst .v0)) (cGsWin s01)) (.ret (.pair .none (.fst .v0)))
      (.caseOpt (cInTransitE L s01 (otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0))))
        (.ret (.pair .none (.fst .v0)))
        (let s02 := esG (.fst .v1); let p02 := Expr.fst (.snd .v1)
         let c02 := Expr.fst (.snd (.snd .v1)); let c'02 := Expr.snd (.snd (.snd .v1))
         let bad1 := orE (isSomeE (cInTransitE L s02 (otherE p02) c'02))
           (orE (cCompContainsE L s02 (cRecPos .v0)) (.not (hdrEqE c02 c'02)))
         .ite bad1 (.ret (.pair .none (.fst .v1)))
           (vRecvThenPostTrivC hk L trivFn cfg (.succ .zero) c'02
             (orE (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
               (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))))))))

private theorem deliverForgeCore_step_sessOK (hk : HooksC SrcOO I₁ γvT svT ssvT rsvT hsT)
    (L qep : ℕ) (trivFn : TrivFn) (cfg : ConfigEC SrcOO)
    (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hEpFit : Fits w epCap)
    (hQep1Fit : Fits w (qep + 1)) {B_inj : ℕ}
    (hHk : RHStepH hk) (hOps : ROpH) (hTriv : TrivOK trivFn)
    (hInjFull : InjFullOK M auxT AuxOK qep epCap cfg B_inj)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ (.prod .bool (.prod ckaHdrCtT' ckaHdrCtT')))
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → (cE M es).eval ρ = esVal ρ ∧
      GsPre (esVal ρ).1 ∧ HsPre (esVal ρ).2.1 ∧
      HdrCtOK ((cE M arg).eval ρ).2.1 ∧ HdrCtOK ((cE M arg).eval ρ).2.2) :
    SOk P (lRC0 (cC M (deliverForgeCoreC hk L qep trivFn cfg es arg)))
      (fun ρ res => ROutP (esVal ρ) res)
      (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) := by
  have hLFit : Fits w L := eng_fits_mono (Nat.le_succ L) hL1Fit
  have hVpPrePost : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  let tupT : Ty SrcS := .prod EsT (.prod .bool (.prod ckaHdrCtT' ckaHdrCtT'))
  dsimp only [deliverForgeCoreC]
  refine abWinInTransit_step_sessOK M L hLFit
    (Brest := used * (B_eqT + B_eqE) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) (by bound_solve)
    hVpPrePost hHk.hs_mono hOps
    (ArgOK := fun (a : Den M (.prod .bool (.prod ckaHdrCtT' ckaHdrCtT'))) =>
      HdrCtOK a.2.1 ∧ HdrCtOK a.2.2)
    es arg (.fst (.snd (.snd .v0))) _ haux hesNo hargNo trivial hesFit hargFit (fun _ => trivial)
    (fun ρ hp hρ => let ⟨h1, h2, h3, h4, h5⟩ := hPre ρ hp hρ; ⟨h1, h2, h3, h4, h5⟩)
    (fun ρ1 h => by cases ρ1; exact h.1) ?_
  let Γ2 := cRecTy' :: tupT :: Γ
  let P2 : MEnv M auxT Γ2 → Prop := fun ρ2 =>
    ((P (envTl (envTl ρ2)) ∧ (envHd (envTl ρ2)).1 = esVal (envTl (envTl ρ2)) ∧
      GsPre (esVal (envTl (envTl ρ2))).1 ∧ HsPre (esVal (envTl (envTl ρ2))).2.1 ∧
      (HdrCtOK (envHd (envTl ρ2)).2.2.1 ∧ HdrCtOK (envHd (envTl ρ2)).2.2.2)) ∧
      false = ((esVal (envTl (envTl ρ2))).2.2 || (esVal (envTl (envTl ρ2))).1.2.2.1)) ∧
    ((envHd ρ2).1.2.1 ≤ epCap ∧ (envHd ρ2).1.2.2 ≤ maxAccCap ∧ RecOK (envHd ρ2))
  have hInTr2 := cInTransit_var_sessOK M L hLFit hOps (Γ := Γ2) (P := P2) (.succ .zero) (.snd (.snd (.snd .v1)))
    (fun ρ2 hp2 => by dsimp only [Γ2]; eval_env_proj; exact haux _ hp2.1.1.1)
    (fun ρ2 hp2 => by eval_env_proj; exact hp2.1.1.2.1 ▸ hp2.1.1.2.2.1)
    (fun ρ2 hp2 => by eval_env_proj; exact hp2.1.1.2.2.2.2.2)
  have hCompC : SOk P2 (lRE0 (cE M (cCompContainsE L (esG (.fst .v1)) (cRecPos .v0) : Expr SrcOO Γ2 .bool)))
      (fun _ _ => True) 0 :=
    pureAux_noOp0 M (hno := exprOps_false_cCompContainsE L trivial trivial)
      (hfit := fun ρ2 _ _ => exprFitsW_cCompContainsE M L (esG (.fst .v1)) (cRecPos .v0) ρ2 trivial trivial)
      fun _ _ _ => trivial
  have hNotHdr : SOk P2 (lRE0 (cE M
      (.not (hdrEqE (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1)))) : Expr SrcOO Γ2 .bool)))
      (fun _ _ => True) ((0 + 0) + B_eqT) := by
    dsimp only [compilePureAuxExpr]
    exact (liftReE_not (hdrEqE_sessOK M (Γ := Γ2) (P := P2)
      (c₁ := .fst (.snd (.snd .v1))) (c₂ := .snd (.snd (.snd .v1)))
      (Q₁ := fun _ cv => HdrCtOK cv) (Q₂ := fun _ cv => HdrCtOK cv)
      (pureAux_noOp0 M fun ρ2 hp2 _ => by eval_env_proj; exact hp2.1.1.2.2.2.2.1)
      (pureAux_noOp0 M fun ρ2 hp2 _ => by eval_env_proj; exact hp2.1.1.2.2.2.2.2)
      (fun ρ2 a b x y hp2 ha hb hax hby => by
        dsimp only [Γ2]; eval_env_proj; exact hOps.eqT_hdr a b x y _ (haux _ hp2.1.1.1) ha hb hax hby)
      hOps.heqT)) <~T le_rfl
  refine (pureAux_iteC M (Γ := Γ2)
    (Bb := ((0 + (0 + 0)) + used * (B_eqT + B_eqE)) + (0 + ((0 + 0) + B_eqT)))
    (Bbody := (B_sr + B_fr) + max B_cm B_inj)
    (liftReE_orE_ok M (liftReE_isSomeE_ok M hInTr2) (liftReE_orE_ok M hCompC hNotHdr)) ?_ ?_) <~ (by bound_solve)
  · paux_ret0 fun ρ2 hp2 _ => by
      eval_env_proj; rw [hp2.1.1.1.2.1]
      exact recvOutPost_idle_step M hVpPrePost hp2.1.1.1.2.2.1 (hHk.hs_mono _ hp2.1.1.1.2.2.2.1)
  · exact vRecvThenPostTriv_step_sessOK M hk L qep trivFn cfg h2Fit hL1Fit hEpFit hHk hTriv
      hInjFull (.succ .zero) (.snd (.snd (.snd .v1)))
      (orE (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
        (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))))
      (esBase := fun ρ2 => esVal (envTl (envTl ρ2)))
      (fun ρ2 hp2 => by eval_env_proj; exact haux _ hp2.1.1.1.1)
      trivial (fun _ _ _ => trivial) (by no_ops)
      (fun _ => exprFitsW_orE
        (a := cE M (.lt (.nat (qep + 1)) (.fst (.snd .v0)) : Expr SrcOO _ .bool))
        (b := cE M (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3))) : Expr SrcOO _ .bool))
        ⟨hQep1Fit, trivial⟩ ⟨trivial, trivial⟩)
      (fun ρ5 hb => by
        by_contra hlt
        have hlt' : qep + 1 < (envHd ρ5).2.1 := Nat.lt_of_not_ge hlt
        dsimp only [orE] at hb; eval_env_proj at hb
        rw [decide_eq_true hlt'] at hb; simp at hb)
      fun ρ2 hp2 => by
        eval_env_proj; have habw := Bool.or_eq_false_iff.mp hp2.1.1.2.symm
        exact ⟨hp2.1.1.1.2.1, habw.1, habw.2, hp2.1.1.1.2.2.1, hp2.1.1.1.2.2.2.1, hp2.1.1.1.2.2.2.2.2⟩

omit [BitCodec Pt] in
private theorem trivOK_triv (L Δ : ℕ) (hL1Fit : Fits w (L + 1)) (hEpDFit : Fits w (epCap + Δ)) :
    TrivOK (fun sE posE => cTrivialE L Δ sE posE) :=
  ⟨fun _ _ hs hp => exprOps_false_cTrivialE L Δ hs hp,
   fun sE posE ρ hs hsF hpF => exprFitsW_cTrivialE M L Δ (eng_fits_mono (Nat.le_succ L) hL1Fit)
     hEpDFit sE posE ρ hs hsF hpF⟩

omit [BitCodec Pt] in
private theorem trivOK_b1 (L tStar : ℕ) (hL1Fit : Fits w (L + 1)) (hEp2Fit : Fits w (epCap + 2))
    (htStarFit : Fits w tStar) :
    TrivOK (fun sE posE => cTrivialB1E L tStar sE posE) :=
  ⟨fun _ _ hs hp => exprOps_false_cTrivialB1E L tStar hs hp,
   fun sE posE ρ hs hsF hpF => exprFitsW_cTrivialB1E M L tStar
     (eng_fits_mono (Nat.le_succ L) hL1Fit) hEp2Fit htStarFit sE posE ρ hs hsF hpF⟩

end PrivRecv

section RecvHandlers

variable (hk : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamB defaultE) I₁ γvT svT ssvT rsvT hsT)

local notation "Arg1T" => Ty.prod Ty.bool ckaHdrCtT'
local notation "Arg2T" => Ty.prod Ty.bool (Ty.prod ckaHdrCtT' ckaHdrCtT')
local macro "Pre1" P:term:arg epCap:term:arg idxCap:term:arg maxAccCap:term:arg used:term:arg
    RecOK:term:arg HdrCtOK:term:arg es:term:arg arg:term:arg esVal:term:arg VpPre:term:arg
    HsPre:term:arg : term =>
  `(∀ ρ, $P ρ → EnvFitsW w enc ρ → (cE M $es).eval ρ = $esVal ρ ∧
      GsO M $epCap $idxCap $maxAccCap $used $VpPre $RecOK ($esVal ρ).1 ∧
      $HsPre ($esVal ρ).2.1 ∧ $HdrCtOK ((cE M $arg).eval ρ).2)
local macro "Pre2" P:term:arg epCap:term:arg idxCap:term:arg maxAccCap:term:arg used:term:arg
    RecOK:term:arg HdrCtOK:term:arg es:term:arg arg:term:arg esVal:term:arg VpPre:term:arg
    HsPre:term:arg : term =>
  `(∀ ρ, $P ρ → EnvFitsW w enc ρ → (cE M $es).eval ρ = $esVal ρ ∧
      GsO M $epCap $idxCap $maxAccCap $used $VpPre $RecOK ($esVal ρ).1 ∧
      $HsPre ($esVal ρ).2.1 ∧ $HdrCtOK ((cE M $arg).eval ρ).2.1 ∧
      $HdrCtOK ((cE M $arg).eval ρ).2.2)

/-- `deliverEC` `SessOK` rule advancing `HsPre → HsPost`. -/
theorem deliverEC_step_sessOK (L maxSkip : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM : ℕ}
    (hHk : RHStep M hk epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost
      RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm)
    (hOps : ROp M epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ Arg1T)
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : Pre1 P epCap idxCap maxAccCap used RecOK HdrCtOK es arg esVal VpPre HsPre) :
    SOk P (lRC0 (cC M (deliverEC hk L maxSkip cfg es arg)))
      (fun ρ res => ROut M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + B_cm + B_eqM) := by
  have hLFit : Fits w L := eng_fits_mono (Nat.le_succ L) hL1Fit
  have hVpPrePost : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vp_mid_post v (hHk.vp_pre_mid v hv)
  let tupT : Ty SrcS := .prod EsT Arg1T
  dsimp only [deliverEC]
  refine abWinInTransit_step_sessOK M L hLFit (Brest := (B_sr + B_fr) + (B_cm + B_eqM))
    (by bound_solve) hVpPrePost hHk.hs_mono hOps (ArgOK := fun a => HdrCtOK a.2) es arg
    (.snd (.snd .v0)) _ haux hesNo hargNo trivial hesFit hargFit (fun _ => trivial) hPre
    (fun ρ1 h => by cases ρ1; exact h) ?_
  let Γ2 := cRecTy' :: tupT :: Γ
  refine esVRecvBind_step_sessOK M hk h2Fit hEpFit hHk (Γ := Γ2)
    (esBase := fun ρ2 => esVal (envTl (envTl ρ2))) (.succ .zero) (.snd (.snd .v1)) (.some .v0) _ _
    (fun ρ2 hp2 => by dsimp only [Γ2]; eval_env_proj; exact haux _ hp2.1.1.1) trivial trivial
    (fun ρ2 hp2 => by
      eval_env_proj; have habw := Bool.or_eq_false_iff.mp hp2.1.2.symm
      exact ⟨hp2.1.1.2.1, habw.1, habw.2, hp2.1.1.2.2.1, hp2.1.1.2.2.2.1, hp2.1.1.2.2.2.2,
        fun r hr => Option.some.inj hr ▸ hp2.2⟩) ?_ ?_ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  · let Γ4 := .opt VrInT :: VrResT :: Γ2
    refine SessOK.conseq (pureAux_ret_noOps M (Γ := Γ4)
      ⟨trivial, ⟨⟨⟨trivial, exprOps_false_cMustBeCorrectE L maxSkip trivial trivial trivial⟩,
        exprOps_false_cGsSetWin trivial trivial, trivial⟩, trivial, trivial⟩⟩
      (fun ρ4 hp4 _ => by
        have hsGs : GsO M epCap idxCap maxAccCap used VpPre RecOK
            ((cE M (esG (.fst .v3) : Expr SrcOO Γ4 GsT)).eval ρ4) := by
          eval_env_proj; exact hp4.1.1.1.1.2.1 ▸ hp4.1.1.1.1.2.2.1
        refine ⟨trivial, ⟨⟨trivial, exprFitsW_cMustBeCorrectE M L maxSkip
          (esG (.fst .v3) : Expr SrcOO Γ4 _) (.fst (.snd .v3)) .v2 _ hSkipFit hsGs trivial trivial trivial⟩, ?_⟩,
          trivial, trivial⟩
        exact eng_ite_of_both (exprFitsW_cGsSetWin M (s := esG (.fst .v3)) (win := .bool true) trivial trivial)
          trivial)
      fun ρ4 hp4 _ => by
        have habw := Bool.or_eq_false_iff.mp hp4.1.1.1.2.symm
        have hsGsPost : GsO M epCap idxCap maxAccCap used VpPost RecOK
            ((cE M (esG (.fst .v3) : Expr SrcOO Γ4 GsT)).eval ρ4) := by
          eval_env_proj; exact hp4.1.1.1.1.2.1 ▸ hp4.1.1.1.1.2.2.1.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost
        refine recvOutPost_of_active M habw.1 habw.2 ?_ (by eval_env_proj; exact hp4.1.2.1)
          (fun _ _ _ h => nomatch h)
        change GsO M epCap idxCap maxAccCap used VpPost RecOK
          (if _ then (cE M (cGsSetWin (esG (.fst .v3)) (.bool true) : Expr SrcOO Γ4 _)).eval ρ4
           else (cE M (esG (.fst .v3) : Expr SrcOO Γ4 _)).eval ρ4)
        split_ifs; exact gsOK_cGsSetWin M _ _ _ hsGsPost; exact hsGsPost)
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
  · let Γ5 := VrInT :: .opt VrInT :: VrResT :: Γ2
    refine (pureAux_bind M (Bc := B_cm) (Bk := B_eqM)
      (commitEC_step_sessOK M hk L hLFit hL1Fit hHk (Γ := Γ5)
        (fun ρ5 hp5 => by dsimp only [Γ5, Γ2] at ρ5 ⊢; eval_env_proj; exact haux _ hp5.1.1.1.1.1.1)
        (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4)) (.fst (.snd .v4))
        (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0) (cRecPos .v3)
        (esVal := fun ρ5 => ((esVal (envTl (envTl (envTl (envTl (envTl ρ5)))))).1,
          (envHd (envTl (envTl ρ5))).2, (esVal (envTl (envTl (envTl (envTl (envTl ρ5)))))).2.2))
        (sVal := fun ρ5 => (esVal (envTl (envTl (envTl (envTl (envTl ρ5)))))).1)
        (by no_ops) trivial trivial (by no_ops) trivial trivial
        (by triv_fit) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ _ => exprFitsW_pGet trivial trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        fun ρ5 hp5 _ => by
          rcases h0 : envHd ρ5 with ⟨st', t', i', m'⟩
          have hvrOk := hp5.1.1.2.2 st' t' i' m'
            (hp5.1.2.trans (congrArg some (hp5.2.trans (congrArg some h0))))
          have hesEq := hp5.1.1.1.1.1.2.1; have hGs0 := hp5.1.1.1.1.1.2.2.1
          refine ⟨by eval_env_proj; exact congrArg (fun x => (x.1, (envHd (envTl (envTl ρ5))).2, x.2.2)) hesEq,
            by eval_env_proj; exact congrArg Prod.fst hesEq, hp5.1.1.2.1, hGs0, hGs0,
            by eval_env_proj; rw [hesEq]; exact hGs0.vpP _,
            by eval_env_proj; rw [h0]; exact hvrOk.2.2.2.1,
            by eval_env_proj; exact hp5.1.1.1.2.1, by eval_env_proj; exact hp5.1.1.1.2.2.1⟩) ?_) <~ le_rfl
    refine pureAux_caseOpt_fst0 M ?_ ?_
    · paux_ret0 fun ρ6 hp6 _ => by
        eval_env_proj
        obtain ⟨⟨⟨⟨⟨⟨⟨_, _, hGs0, _⟩, habwEq⟩, _⟩, _⟩, _⟩, _⟩, hcm1, hcmHs, hcmOr⟩ := hp6.1
        have habw := Bool.or_eq_false_iff.mp habwEq.symm
        rcases hcmOr with ⟨_, _⟩ | ⟨_, hsnd, _⟩
        · exact recvOutPost_of_active M habw.1 habw.2
            (hcm1 ▸ hGs0.mono le_rfl le_rfl le_rfl le_rfl hVpPrePost) hcmHs (fun _ _ _ h => nomatch h)
        · exact nomatch hp6.2.trans hsnd
    · let Γ7 := GsT :: .prod (.opt GsT) EsT :: Γ5
      let lhsE : Expr SrcOO Γ7 (.opt ckaRrT') := .some (.inr (.pair (.fst (.snd .v2))
        (.pair (.fst (.snd (.snd .v2)))
          (.ite (cChallContainsE L (esG (.fst .v6)) (cRecPos .v5)) .none (.some (.snd (.snd (.snd .v2))))))))
      let condE : Expr SrcOO Γ7 .bool := .and (.and (.bool cfg.deliverWin)
          (cMustBeCorrectE L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5))
        (.not (.and (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
          (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)))
            (Expr.op (O := SrcOO) CKAOp.eqM (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5))))))
      refine retPairEsSetWin_sessOK M (Γ := Γ7)
        (esBase := fun ρ7 => esVal (envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ7))))))))
        (es'Val := fun ρ7 => (envHd (envTl ρ7)).2) lhsE (.snd .v1) condE .v0 le_rfl trivial
        (fun _ _ _ => trivial) ?_ (pureAux_noOp0 M (e := .snd .v1) fun ρ7 _ _ => by eval_env_proj) ?_ ?_
      · exact pureAux_noOp0 M (e := lhsE)
          (hno := ⟨trivial, trivial, exprOps_false_cChallContainsE L trivial trivial, trivial, trivial⟩)
          (hfit := fun ρ7 _ _ => ⟨trivial, trivial,
            exprFitsW_cChallContainsE M L hLFit (esG (.fst .v6)) (cRecPos .v5) ρ7 trivial trivial,
            eng_ite_of_both trivial trivial⟩)
          fun ρ7 hp7 _ t' i' mOut hy => by
            rcases h0 : envHd (envTl (envTl ρ7)) with ⟨st0, t0, i0, m0⟩
            have hvrOk := hp7.1.1.1.1.2.2 st0 t0 i0 m0
              (hp7.1.1.1.2.trans (congrArg some (hp7.1.1.2.trans (congrArg some h0))))
            dsimp only [lhsE] at hy; eval_env_proj at hy; simp only [h0] at hy
            rcases Prod.mk.inj (Sum.inr.inj (Option.some.inj hy)) with ⟨rfl, hrest⟩
            rcases Prod.mk.inj hrest with ⟨rfl, hmEq⟩
            refine ⟨hvrOk.2.1, hvrOk.2.2.1, fun m' hm' => ?_⟩
            rw [hm'] at hmEq; split_ifs at hmEq; cases Option.some.inj hmEq; exact hvrOk.2.2.2.2
      · dsimp only [condE, compilePureAuxExpr]
        refine (liftReE_and
          (pureAux_noOp0 M (Q := fun _ _ => True)
            (e := (.and (.bool cfg.deliverWin)
              (cMustBeCorrectE L maxSkip (esG (.fst .v6)) (.fst (.snd .v6)) .v5) : Expr SrcOO Γ7 .bool))
            (hno := ⟨trivial, exprOps_false_cMustBeCorrectE L maxSkip trivial trivial trivial⟩)
            (hfit := fun ρ7 hp7 _ => by
              obtain ⟨⟨⟨⟨⟨⟨⟨_, hesEq, hGs0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hp7.1
              exact ⟨trivial, exprFitsW_cMustBeCorrectE M L maxSkip (esG (.fst .v6))
                (.fst (.snd .v6)) .v5 _ hSkipFit (by eval_env_proj; exact hesEq ▸ hGs0)
                trivial trivial trivial⟩)
            fun _ _ _ => trivial)
          (liftReE_not (liftReE_and
            (pureAux_noOp0 M (Q := fun _ _ => True)
              (e := (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)) : Expr SrcOO Γ7 .bool))
              (hno := by no_ops) (hfit := fun _ _ _ => ⟨trivial, trivial⟩) fun _ _ _ => trivial)
            (liftReE_and
              (pureAux_noOp0 M (Q := fun _ _ => True)
                (e := (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)) : Expr SrcOO Γ7 .bool))
                (hno := by no_ops) (hfit := fun _ _ _ => ⟨trivial, trivial⟩) fun _ _ _ => trivial)
              ((pureAux_op M CKAOp.eqM (Γ := Γ7)
                (a := .pair (.snd (.snd (.snd .v2))) (cRecMsg .v5))
                (pureAux_noOp0 M (Q := fun ρ7 x => x = (cE M (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5))).eval ρ7)
                  (hno := by no_ops) (hfit := fun _ _ _ => ⟨trivial, trivial⟩) fun _ _ _ => rfl)
                (fun ρ7 _ hp7 hx => by
                  subst hx; dsimp only [Γ7, Γ5, Γ2] at ρ7 ⊢; eval_env_proj
                  rcases h0 : envHd (envTl (envTl ρ7)) with ⟨st0, t0, i0, m0⟩
                  obtain ⟨⟨⟨⟨⟨⟨⟨hPρ, _⟩, _⟩, _, _, hRec1⟩, _, hvrPost⟩, hvr1⟩, hri⟩, _⟩ := hp7.1
                  have hvrOk := hvrPost st0 t0 i0 m0
                    (hvr1.trans (congrArg some (hri.trans (congrArg some h0))))
                  exact hOps.eqM_out t0 i0 m0 _ _ (haux _ hPρ) hvrOk.2.1 hvrOk.2.2.1 hvrOk.2.2.2.2 hRec1)
                hOps.heqM) <~T le_rfl))))) <~T (by bound_solve)
      · intro ρ7 hp7; eval_env_proj
        obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, habwEq⟩, _⟩, _⟩, _⟩, _⟩, _, hcmHs, hcmOr⟩ := hp7.1
        have habw := Bool.or_eq_false_iff.mp habwEq.symm
        rcases hcmOr with ⟨hn, _⟩ | ⟨_, hs', _, _, hG⟩
        · exact nomatch hp7.2.symm.trans hn
        · cases Option.some.inj (hp7.2.symm.trans hs'); exact ⟨habw.1, habw.2, hG, hcmHs⟩

/-- **`deliverEC_sessOK`**: proves `RecvOutPost` on `deliverEC hk L maxSkip cfg es arg` with dynamic
work **`used * (B_eqT + B_eqE) + (B_sr + B_fr) + B_cm + B_eqM`**. -/
theorem deliverEC_sessOK (L maxSkip : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM : ℕ}
    (hHk : RH M hk epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm)
    (hOps : ROp M epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ Arg1T)
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : Pre1 P epCap idxCap maxAccCap used RecOK HdrCtOK es arg esVal VpPre HsOK) :
    SOk P (lRC0 (cC M (deliverEC hk L maxSkip cfg es arg)))
      (fun ρ res => ROut M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + B_cm + B_eqM) :=
  deliverEC_step_sessOK M hk L maxSkip cfg h2Fit hL1Fit hEpFit hSkipFit
    hHk.toStep hOps haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`injectEC_step_sessOK`**: proves `RecvOutPost` on `injectEC hk L Δ qep cfg es arg`. -/
theorem injectEC_step_sessOK (L Δ qep : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEpDFit : Fits w (epCap + Δ)) (hQep1Fit : Fits w (qep + 1))
    {AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RHStep M hk epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost
      RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm)
    (hOps : ROp M epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : InjFullOK M auxT AuxOK qep epCap cfg B_inj)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ Arg1T)
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : Pre1 P epCap idxCap maxAccCap used RecOK HdrCtOK es arg esVal VpPre HsPre) :
    SOk P (lRC0 (cC M (injectEC hk L Δ qep cfg es arg)))
      (fun ρ res => ROut M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj) :=
  injectCore_step_sessOK M hk L Δ qep (fun sE posE => cTrivialE L Δ sE posE) cfg
    h2Fit hL1Fit hEpFit hEpDFit hQep1Fit hHk hOps (trivOK_triv M L Δ hL1Fit hEpDFit)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`injectEC_sessOK`**: proves `RecvOutPost` on `injectEC hk L Δ qep cfg es arg`. -/
theorem injectEC_sessOK (L Δ qep : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEpDFit : Fits w (epCap + Δ)) (hQep1Fit : Fits w (qep + 1))
    {AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RH M hk epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm)
    (hOps : ROp M epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : InjFullOK M auxT AuxOK qep epCap cfg B_inj)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ Arg1T)
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : Pre1 P epCap idxCap maxAccCap used RecOK HdrCtOK es arg esVal VpPre HsOK) :
    SOk P (lRC0 (cC M (injectEC hk L Δ qep cfg es arg)))
      (fun ρ res => ROut M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj) :=
  injectEC_step_sessOK M hk L Δ qep cfg h2Fit hL1Fit hEpFit hEpDFit hQep1Fit
    hHk.toStep hOps hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`injectECB1_sessOK`**: proves `RecvOutPost` on `injectECB1 hk L qep tStar cfg es arg`. -/
theorem injectECB1_sessOK (L qep tStar : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEp2Fit : Fits w (epCap + 2)) (hQep1Fit : Fits w (qep + 1))
    (htStarFit : Fits w tStar)
    {AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RH M hk epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm)
    (hOps : ROp M epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : InjFullOK M auxT AuxOK qep epCap cfg B_inj)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ Arg1T)
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : Pre1 P epCap idxCap maxAccCap used RecOK HdrCtOK es arg esVal VpPre HsOK) :
    SOk P (lRC0 (cC M (injectECB1 hk L qep tStar cfg es arg)))
      (fun ρ res => ROut M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj) :=
  injectCore_step_sessOK M hk L 2 qep (fun sE posE => cTrivialB1E L tStar sE posE) cfg
    h2Fit hL1Fit hEpFit hEp2Fit hQep1Fit hHk.toStep hOps (trivOK_b1 M L tStar hL1Fit hEp2Fit htStarFit)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`deliverForgeEC_step_sessOK`**: proves `RecvOutPost` on `deliverForgeEC hk L Δ qep cfg es arg`. -/
theorem deliverForgeEC_step_sessOK (L Δ qep : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEpDFit : Fits w (epCap + Δ)) (hQep1Fit : Fits w (qep + 1))
    {AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RHStep M hk epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost
      RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm)
    (hOps : ROp M epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : InjFullOK M auxT AuxOK qep epCap cfg B_inj)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ Arg2T)
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : Pre2 P epCap idxCap maxAccCap used RecOK HdrCtOK es arg esVal VpPre HsPre) :
    SOk P (lRC0 (cC M (deliverForgeEC hk L Δ qep cfg es arg)))
      (fun ρ res => ROut M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (esVal ρ) res)
      (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) :=
  deliverForgeCore_step_sessOK M hk L qep (fun sE posE => cTrivialE L Δ sE posE) cfg
    h2Fit hL1Fit hEpFit hQep1Fit hHk hOps (trivOK_triv M L Δ hL1Fit hEpDFit)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`deliverForgeEC_sessOK`**: proves `RecvOutPost` on `deliverForgeEC hk L Δ qep cfg es arg`. -/
theorem deliverForgeEC_sessOK (L Δ qep : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEpDFit : Fits w (epCap + Δ)) (hQep1Fit : Fits w (qep + 1))
    {AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RH M hk epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm)
    (hOps : ROp M epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : InjFullOK M auxT AuxOK qep epCap cfg B_inj)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ Arg2T)
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : Pre2 P epCap idxCap maxAccCap used RecOK HdrCtOK es arg esVal VpPre HsOK) :
    SOk P (lRC0 (cC M (deliverForgeEC hk L Δ qep cfg es arg)))
      (fun ρ res => ROut M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) :=
  deliverForgeEC_step_sessOK M hk L Δ qep cfg h2Fit hL1Fit hEpFit hEpDFit hQep1Fit
    hHk.toStep hOps hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

/-- **`deliverForgeECB1_sessOK`**: proves `RecvOutPost` on
`deliverForgeECB1 hk L qep tStar cfg es arg`. -/
theorem deliverForgeECB1_sessOK (L qep tStar : ℕ) (cfg : ConfigEC SrcOO)
    {epCap idxCap maxAccCap used : ℕ} (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEp2Fit : Fits w (epCap + 2)) (hQep1Fit : Fits w (qep + 1))
    (htStarFit : Fits w tStar)
    {AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre}
    {B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj : ℕ}
    (hHk : RH M hk epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsOK RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm)
    (hOps : ROp M epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : InjFullOK M auxT AuxOK qep epCap cfg B_inj)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop}
    (haux : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)))
    (es : Expr SrcOO Γ EsT) (arg : Expr SrcOO Γ Arg2T)
    {esVal : MEnv M auxT Γ → Den M EsT} (hesNo : NO es) (hargNo : NO arg)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M es ρ)
    (hargFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M arg ρ)
    (hPre : Pre2 P epCap idxCap maxAccCap used RecOK HdrCtOK es arg esVal VpPre HsOK) :
    SOk P (lRC0 (cC M (deliverForgeECB1 hk L qep tStar cfg es arg)))
      (fun ρ res => ROut M epCap idxCap maxAccCap used VpPost HsOK RecOK OutMsgOK (esVal ρ) res)
      (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) :=
  deliverForgeCore_step_sessOK M hk L qep (fun sE posE => cTrivialB1E L tStar sE posE) cfg
    h2Fit hL1Fit hEpFit hQep1Fit hHk.toStep hOps (trivOK_b1 M L tStar hL1Fit hEp2Fit htStarFit)
    hInjFull haux es arg hesNo hargNo hesFit hargFit hPre

end RecvHandlers

end RecvImpl

end RecvEngine

end Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK
