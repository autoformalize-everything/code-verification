/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket  -- proof-setup: allow-public-import ckaSrcIface appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaSrcSig appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK and EngineWordFit appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK  -- proof-setup: allow-public-import PureAuxBundle, liftReE, liftReC, SessOK appear in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import corrECShiftedPaper appears in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA  -- proof-setup: allow-public-import redCKAAuthDFPaperBucketProgGen appears in exported signatures
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# Generic `DeliverForge` Send & Corrupt Engine `SessOK` (`OuterDFEngineSendSOK`, `#54`–`#59`)

**Not trusted.** Shared `HooksC`-polymorphic send & corrupt engine half (companion to
`OuterDFEngineRecvSOK`), serving `#54` (`B_cka`) through `#59` (`B_fs_u`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaOps ckaPsTy ckaRrTy
  ckaSMCodecDF ckaSig)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq healedByE isSomeE leN maxN maxOptE orE otherE pGet pSet posEpoch
  posIdx posSender posTy sendsInE)
open CryptoGames.SM.Construction (Header Mode bucketParPaperAuthCfgEC ckaBucketEsTy ckaEsTy
  ckaHsTy ckaVpTy hooksCKABucketParPaperC redCKAAuthDFPaperBucketProgGen)
open CryptoGames.SM.Engine (ConfigEC EState HooksC Policy cAfterCorrE cAfterCorrShiftedE
  cCompContainsE cCompInsertE cCompSetE cCorrAllowedE cCorrAllowedPaperE cEpMgmtE cGsB cGsChall
  cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSt cGsTL cGsTrans cGsTy cGsWin
  cLeakE cRecPos cRecTy cRecordE cSafeChE challEC corrDoomE corrEC corrECShiftedPaper deliverEC
  deliverForgeEC esAbort esG esH esMk esSetAbort esTy injectEC leakDoomE modeCfgEC transmitEC
  vSendC vSendStep1C vpId vpMk vpRoot vpSetVS vpTcur vpTcurNat vpTblTy vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaPureAuxBundle fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (ckaSrcIface)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK
  eng_envHd_cons eng_envTl_cons eng_env_get_succ eng_env_get_zero eng_fits_mono
  eng_get_auxVar_cons eng_get_mapVarAux_succ exprFitsW_boolEq exprFitsW_cAfterCorrShiftedE
  exprFitsW_cAfterCorr_gen exprFitsW_cCorrAllowedPaperE exprFitsW_cEpMgmtE exprFitsW_cLeakE
  exprFitsW_cRecordE exprFitsW_corrDoomE exprFitsW_isSomeE exprFitsW_leakDoomE exprFitsW_maxN
  exprFitsW_orE exprFitsW_pGet exprFitsW_pSet exprFitsW_sendsInE
  exprOps_false_cAfterCorrShiftedE exprOps_false_cCompContainsE exprOps_false_cCorrAllowedPaperE
  exprOps_false_cEpMgmtE exprOps_false_cRecordE exprOps_false_corrDoomE exprOps_false_leakDoomE
  gsOK_cLeakE gs_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_ret_eq liftReE_bool
  liftReE_eqN liftReE_fst liftReE_ite liftReE_nat liftReE_pair liftReE_snd liftReE_some
  liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC
  pureAux_caseSumC pureAux_iteC pureAux_of_noOps pureAux_op pureAux_ret)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

private theorem sessOK_le {S : Sig} {O : Ops S} {ι : Type} {TSpec : OracleSpec ι}
    {I : Iface S TSpec} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (hB : B ≤ B') (h : SessOK w enc A Wd P cm Q B) : SessOK w enc A Wd P cm Q B' :=
  h <~ hB

open Lean Meta Elab Tactic in
private meta def pauxExtractIAndAst : TacticM (Lean.Expr × Lean.Expr) := do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  if tgt.getAppNumArgs < 4 then throwError "paux: expected SessOK goal, got {tgt}"
  let cm := tgt.getArg! (tgt.getAppNumArgs - 3)
  return (cm.appFn!.appFn!.appFn!.appFn!.appArg!, cm.appArg!.appArg!)

open Lean Meta Elab Tactic in
local elab "paux_bind " m:term " , " qa:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let kStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_bind (I := $iStx) (M := $m) (c := $cStx) (k := $kStx) (Qa := $qa) ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_ite " m:term " , " qb:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let bStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let dStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_iteC (I := $iStx) (M := $m) (b := $bStx) (c := $cStx) (d := $dStx) (Qb := $qb) ?_ ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_caseOpt " m:term " , " qe:term " , " qa:term " , " hsome:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let nStx ← Term.exprToSyntax ast.appFn!.appArg!
  let sStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_caseOptC (I := $iStx) (M := $m) (e := $eStx) (n := $nStx) (s := $sStx) (Qe := $qe) (Qa := $qa) ?_ $hsome ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_caseSum " m:term " , " qe:term " , " qa:term " , " qb:term " , " hinl:term " , " hinr:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let lStx ← Term.exprToSyntax ast.appFn!.appArg!
  let rStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_caseSumC (I := $iStx) (M := $m) (e := $eStx) (l := $lStx) (r := $rStx) (Qe := $qe) (Qa := $qa) (Qb := $qb) ?_ $hinl $hinr ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_ret " m:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_ret (I := $iStx) (M := $m) (e := $eStx) ?_))

open Lean Meta Elab Tactic in
local elab "paux_noOps " m:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast
  evalTactic (← `(tactic| refine pureAux_of_noOps (I := $iStx) $m $eStx ?_ ?_ ?_))

local macro "es_no_ops" : tactic =>
  `(tactic| simp [ExprOps, esMk, esG, esH, esAbort, esSetAbort, vpMk, vpId, vpRoot, vpVS,
    vpVR, vpΓ, vpTcur, vpTcurNat, vpSetVS, cGsB, cGsChall, cGsComp, cGsCorrs, cGsEpoch,
    cGsIdx, cGsLeaks, cGsMaxAcc, cGsMk, cGsSt, cGsTL, cGsTrans, cGsWin, cRecPos,
    posSender, posEpoch, posIdx, pGet, pSet, orE, boolEq, otherE, isSomeE, sendsInE,
    cSafeChE, healedByE, leN, maxN, maxOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Expr.v5, Expr.v6, Expr.v7])

local macro "paux_ret0 " m:term " , " hno:tactic " , " hfit:tactic " , " hpost:tactic : tactic =>
  `(tactic| (paux_ret $m; paux_noOps $m; { skip; $hno }; { skip; $hfit }; { skip; $hpost }))

local macro "paux_opt_fst " m:term " , " qa:term : tactic =>
  `(tactic| (
    refine sessOK_le (Nat.zero_add _).le ?_
    paux_caseOpt $m, (fun ρ o => o = (envHd ρ).1), $qa, (fun _ _ _ h => h.symm)
    · paux_noOps $m
      · es_no_ops
      · exact fun _ _ _ => trivial
      · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl))

open Lean.Parser.Tactic in
local macro "eval_env_proj" loc:(location)? : tactic =>
  `(tactic| simp only [esMk, esG, esH, esAbort, cGsSt, cGsEpoch, cGsIdx, cRecPos, posIdx, pGet,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    compilePureAuxExpr, Expr.eval, mapVarAux, eng_get_auxVar_cons, eng_get_mapVarAux_succ,
    eng_env_get_succ, eng_env_get_zero, eng_envHd_cons, eng_envTl_cons] $(loc)?)

/-! ## §1. Pure `exprOps_false` / `exprFitsW` / `GsOK` preservation on Send & Corrupt -/

section AbstractSendFit

variable {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "cRecTy'" =>
  cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR) (RSt := RSt)
    (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)
local notation "cE" => compilePureAuxExpr

theorem exprOps_false_cAfterCorrE {O₁ : Ops SrcS} {vpT : Ty SrcS} {Γ : List (Ty SrcS)}
    (L : ℕ) {s : Expr O₁ Γ (cGsTy vpT)} {p : Expr O₁ Γ .bool}
    (hs : ExprOps (fun _ => False) s) (hp : ExprOps (fun _ => False) p) :
    ExprOps (fun _ => False) (cAfterCorrE L s p) := by
  simp [cAfterCorrE, cCompInsertE, cCompSetE, cLeakE, maxOptE, maxN, leN, boolEq, otherE, pSet,
    pGet, cRecPos, posSender, posEpoch, posIdx, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx,
    cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
    ExprOps, Expr.v0, Expr.v1, Expr.v2, hs, hp]

variable {S₂ : Sig} {O₁ : Ops (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {O₂ : Ops S₂} {ι : Type} {TSpec : OracleSpec ι}
  {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) TSpec}
  {I₂ : Iface S₂ TSpec} {auxT : Ty S₂}
  {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}

theorem exprFitsW_cAfterCorrE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop} {RecOK : (mapTy M.fSort cRecTy').denote → Prop}
    (L : ℕ) (hL : Fits w L) (hU1 : Fits w (used + 1))
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hsF : exprFitsW w enc (cE M s) ρ) (hpF : exprFitsW w enc (cE M p) ρ) :
    exprFitsW w enc (cE M (cAfterCorrE L s p)) ρ := by
  dsimp only [cAfterCorrE]
  exact exprFitsW_cAfterCorr_gen M L hL hU1 s p
    (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))) ρ hs hsF hpF
    (exprFitsW_maxN trivial trivial)

private theorem gsOK_tuple (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {epCap idxCap maxAccCap used : ℕ} {VpOK : (mapTy M.fSort vpT).denote → Prop}
    {RecOK : (mapTy M.fSort cRecTy').denote → Prop}
    (vSt : (mapTy M.fSort vpT).denote × (mapTy M.fSort vpT).denote)
    (vB vWin : Bool) (vEp vIdx : ℕ × ℕ) (vTL : Option ℕ)
    (vTr : List (mapTy M.fSort cRecTy').denote)
    (vCh : List (Bool × ℕ × ℕ)) (vComp : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) (vMa : (ℕ → ℕ) × (ℕ → ℕ))
    (vLk : List ℕ) (vCr : List (Bool × ℕ)) (vpA : VpOK vSt.1) (vpB : VpOK vSt.2)
    (epA : vEp.1 ≤ epCap) (epB : vEp.2 ≤ epCap) (idxA : vIdx.1 ≤ idxCap) (idxB : vIdx.2 ≤ idxCap)
    (tL_le : ∀ x, vTL = some x → x ≤ epCap) (trans_len : vTr.length ≤ used)
    (trans_pos : ∀ r ∈ vTr, r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap) (trans_rec : ∀ r ∈ vTr, RecOK r)
    (chall_len : vCh.length ≤ used) (chall_pos : ∀ pos ∈ vCh, pos.2.1 ≤ epCap ∧ pos.2.2 ≤ maxAccCap)
    (maxAccA : ∀ t, vMa.1 t ≤ maxAccCap) (maxAccB : ∀ t, vMa.2 t ≤ maxAccCap)
    (leaks_len : vLk.length ≤ used) (leaks_le : ∀ lk ∈ vLk, lk ≤ epCap)
    (corrs_len : vCr.length ≤ used) (corrs_le : ∀ pe ∈ vCr, pe.2 ≤ epCap) :
    GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK
      (vSt, vB, vWin, vEp, vIdx, vTL, vTr, vCh, vComp, vMa, vLk, vCr) :=
  ⟨vpA, vpB, epA, epB, idxA, idxB, tL_le, trans_len, trans_pos, trans_rec, chall_len, chall_pos,
    maxAccA, maxAccB, leaks_len, leaks_le, corrs_len, corrs_le⟩

theorem gsOK_cEpMgmtE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop} {RecOK : (mapTy M.fSort cRecTy').denote → Prop}
    (Δ qep : ℕ) (hqep : qep ≤ epCap)
    (s : Expr O₁ Γ (cGsTy vpT)) (p bad : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ)) :
    ∀ s1, (cE M (cEpMgmtE Δ qep s p bad)).eval ρ = some s1 →
      GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK s1 ∧
      s1.1 = ((cE M s).eval ρ).1 := by
  intro s1 heq
  set sv := (cE M s).eval ρ; set pv := (cE M p).eval ρ; set bv := (cE M bad).eval ρ
  let ρ0 : Env (mapCtx M.fSort auxT (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ)) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) (.prod .bool .bool))) (sv, pv, bv) ρ
  unfold cEpMgmtE at heq
  change (if (cE M (sendsInE (.fst (.snd .v0))
        (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))).eval ρ0 = true then
      if (cE M (.lt (.nat qep) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))).eval ρ0 = true
      then none
      else some ((cE M (cGsMk (cGsSt .v0) (cGsB .v0) (cGsWin .v0)
          (pSet (cGsEpoch .v0) (.fst (.snd .v1)) (.add (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
          (pSet (cGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
          (cGsTL .v0) (cGsTrans .v0) (cGsChall .v0) (cGsComp .v0) (cGsMaxAcc .v0) (cGsLeaks .v0) (cGsCorrs .v0))).eval
        (.cons (if (cE M (.and (.snd (.snd .v0)) (.not (cSafeChE Δ (.fst .v0) (.fst (.snd .v0)))))).eval ρ0 = true then
            (cE M (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))).eval ρ0
          else sv) ρ0))
    else if (cE M (.lt (.nat qep) (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))))).eval ρ0 = true
    then none else some sv) = some s1 at heq
  cases hsend : (cE M (sendsInE (.fst (.snd .v0))
      (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))).eval ρ0 with
  | false =>
      simp only [hsend, Bool.false_eq_true, ↓reduceIte] at heq
      cases hgt2 : (cE M (.lt (.nat qep) (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))))).eval ρ0 with
      | false =>
          simp only [hgt2, Bool.false_eq_true, ↓reduceIte] at heq
          injection heq with hs1; rw [← hs1]
          exact ⟨hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) (fun _ h => h), rfl⟩
      | true => simp only [hgt2, ↓reduceIte] at heq; cases heq
  | true =>
      simp only [hsend, ↓reduceIte] at heq
      cases hgt : (cE M (.lt (.nat qep) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))).eval ρ0 with
      | true => simp only [hgt, ↓reduceIte] at heq; cases heq
      | false =>
          simp only [hgt, Bool.false_eq_true, ↓reduceIte] at heq
          have hepLe : (if pv then sv.2.2.2.1.2 else sv.2.2.2.1.1) + 1 ≤ epCap := by
            change decide (qep < (if pv then sv.2.2.2.1.2 else sv.2.2.2.1.1) + 1) = false at hgt
            exact le_trans (Nat.le_of_not_lt (of_decide_eq_false hgt)) hqep
          injection heq with hs1; rw [← hs1]
          generalize hsbEq : (if (cE M (.and (.snd (.snd .v0))
              (.not (cSafeChE Δ (.fst .v0) (.fst (.snd .v0)))))).eval ρ0 = true then
            (cE M (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))).eval ρ0
            else sv) = sb
          have hsbSpec : GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK sb ∧
              sb.1 = sv.1 ∧ sb.2.2.2.1 = sv.2.2.2.1 := by
            rw [← hsbEq]; split_ifs
            · exact ⟨gsOK_cLeakE M (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
                ρ0 hs hepLe, rfl, rfl⟩
            · exact ⟨hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) (fun _ h => h), rfl, rfl⟩
          refine ⟨?_, hsbSpec.2.1⟩
          have hx := hsbSpec.1
          have hepSb : (if pv then sb.2.2.2.1.2 else sb.2.2.2.1.1) + 1 ≤ epCap := by
            rw [hsbSpec.2.2]; exact hepLe
          dsimp only [ρ0, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
            cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, pSet, pGet, Expr.v0, Expr.v1, compilePureAuxExpr,
            Expr.eval, mapVarAux, Env.get_cons_zero, Env.get_cons_succ]
          cases hp : pv <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hepSb ⊢ <;>
            exact ⟨hx.vpA, hx.vpB, by first | exact hepSb | exact hx.epA,
              by first | exact hepSb | exact hx.epB, by first | exact Nat.zero_le _ | exact hx.idxA,
              by first | exact Nat.zero_le _ | exact hx.idxB, hx.tL_le, hx.trans_len, hx.trans_pos,
              hx.trans_rec, hx.chall_len, hx.chall_pos, hx.maxAccA, hx.maxAccB, hx.leaks_len,
              hx.leaks_le, hx.corrs_len, hx.corrs_le⟩

theorem gsOK_cRecordE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap idxCap' maxAccCap used : ℕ}
    {VpOK VpOK' : (mapTy M.fSort vpT).denote → Prop} {RecOK : (mapTy M.fSort cRecTy').denote → Prop}
    (L Δ : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (r : Expr O₁ Γ cRecTy) (isCh : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hvpMono : ∀ v, VpOK v → VpOK' v) (hidxMono : idxCap ≤ idxCap')
    (hst' : VpOK' ((cE M st').eval ρ)) (hrRec : RecOK ((cE M r).eval ρ))
    (hrEp : ((cE M r).eval ρ).1.2.1 ≤ epCap) (hrIdx1 : ((cE M r).eval ρ).1.2.2 ≤ idxCap')
    (hrIdxMa : ((cE M r).eval ρ).1.2.2 ≤ maxAccCap) :
    GsOK M.fSort epCap idxCap' maxAccCap (used + 1) VpOK' RecOK
      ((cE M (cRecordE L Δ s p st' r isCh)).eval ρ) := by
  dsimp only [cRecordE, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
    cGsMaxAcc, cGsLeaks, cGsCorrs, cRecPos, posIdx, pSet, Expr.v0, compilePureAuxExpr, Expr.eval,
    mapVarAux, Env.get_cons_zero]
  cases (cE M p).eval ρ <;> cases (cE M isCh).eval ρ <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by first | exact hst' | exact hvpMono _ hs.vpA,
      by first | exact hst' | exact hvpMono _ hs.vpB, hs.epA, hs.epB,
      by first | exact hrIdx1 | exact hs.idxA.trans hidxMono,
      by first | exact hrIdx1 | exact hs.idxB.trans hidxMono,
      hs.tL_le, Nat.succ_le_succ hs.trans_len,
      fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact ⟨hrEp, hrIdxMa⟩; exact hs.trans_pos x hm,
      fun x hx => by rcases List.mem_cons.1 hx with rfl | hm; exact hrRec; exact hs.trans_rec x hm,
      by first | exact Nat.succ_le_succ hs.chall_len | exact Nat.le_succ_of_le hs.chall_len,
      fun pos hpos => by
        first | exact hs.chall_pos pos hpos |
          (rcases List.mem_cons.1 hpos with rfl | hm; exact ⟨hrEp, hrIdxMa⟩; exact hs.chall_pos pos hm),
      hs.maxAccA, hs.maxAccB, Nat.le_succ_of_le hs.leaks_len, hs.leaks_le,
      Nat.le_succ_of_le hs.corrs_len, hs.corrs_le⟩

private theorem gsOK_cAfterCorr_gen (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop} {RecOK : (mapTy M.fSort cRecTy').denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool)
    (lkExpr : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) .nat) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ))
    (hLk : (cE M lkExpr).eval (Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .bool))
      ((cE M s).eval ρ, (cE M p).eval ρ) ρ) ≤ epCap) :
    let compE : Expr O₁ (.prod (cGsTy vpT) .bool :: Γ) (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))) :=
      .foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
        (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1)
    let s1E := cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
      (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
      (cGsTrans (.fst .v0)) (cGsChall (.fst .v0)) compE
      (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0))
    let s2E := cLeakE s1E lkExpr
    GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK
      ((cE M (.letE (.pair s p)
        (cGsMk (cGsSt s2E) (cGsB s2E) (cGsWin s2E) (cGsEpoch s2E) (cGsIdx s2E) (cGsTL s2E)
          (cGsTrans s2E) (cGsChall s2E) (cGsComp s2E) (cGsMaxAcc s2E) (cGsLeaks s2E)
          (.cons (.pair (.snd .v0) (pGet (cGsEpoch (.fst .v0)) (.snd .v0))) (cGsCorrs s2E))))).eval ρ) := by
  intro compE s1E s2E
  let ρ0 : Env (mapCtx M.fSort auxT (.prod (cGsTy vpT) .bool :: Γ)) :=
    Env.cons (t := mapTy M.fSort (.prod (cGsTy vpT) .bool)) ((cE M s).eval ρ, (cE M p).eval ρ) ρ
  have hs1 : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s1E).eval ρ0) := by
    dsimp only [s1E, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
      cGsMaxAcc, cGsLeaks, cGsCorrs, Expr.v0, compilePureAuxExpr, Expr.eval, ρ0, mapVarAux, Env.get_cons_zero]
    exact gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _ hs.vpA hs.vpB hs.epA hs.epB hs.idxA hs.idxB hs.tL_le
      hs.trans_len hs.trans_pos hs.trans_rec hs.chall_len hs.chall_pos hs.maxAccA hs.maxAccB
      hs.leaks_len hs.leaks_le hs.corrs_len hs.corrs_le
  have hs2 := gsOK_cLeakE M s1E lkExpr ρ0 hs1 hLk
  have hcorrsEq : ((cE M s2E).eval ρ0).2.2.2.2.2.2.2.2.2.2.2 =
      ((cE M s).eval ρ).2.2.2.2.2.2.2.2.2.2.2 := rfl
  dsimp only [cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp,
    cGsMaxAcc, cGsLeaks, cGsCorrs, pGet, Expr.v0, compilePureAuxExpr, Expr.eval, mapVarAux, Env.get_cons_zero]
  exact gsOK_tuple M _ _ _ _ _ _ _ _ _ _ _ _ hs2.vpA hs2.vpB hs2.epA hs2.epB hs2.idxA hs2.idxB hs2.tL_le
    hs2.trans_len hs2.trans_pos hs2.trans_rec hs2.chall_len hs2.chall_pos hs2.maxAccA hs2.maxAccB
    hs2.leaks_len hs2.leaks_le (Nat.succ_le_succ (hcorrsEq.symm ▸ hs.corrs_len)) fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hmem
      · exact hs.epP ((cE M p).eval ρ)
      · exact hs2.corrs_le q hmem

theorem gsOK_cAfterCorrE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop} {RecOK : (mapTy M.fSort cRecTy').denote → Prop}
    (L : ℕ) (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ)) :
    GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK
      ((cE M (cAfterCorrE L s p)).eval ρ) :=
  gsOK_cAfterCorr_gen M L s p (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))) ρ hs <| by
    change (maxN (cE M (.fst (cGsEpoch (.fst .v0)))) (cE M (.snd (cGsEpoch (.fst .v0))))).eval _ ≤ epCap
    rw [OuterDFEnginePureSOK.eval_maxN]; exact max_le hs.epA hs.epB

theorem gsOK_cAfterCorrShiftedE (M : PureAuxBundle SrcS S₂ O₁ O₂ I₁ I₂ auxT)
    {vpT : Ty SrcS} {Γ : List (Ty SrcS)} {epCap idxCap maxAccCap used : ℕ}
    {VpOK : (mapTy M.fSort vpT).denote → Prop} {RecOK : (mapTy M.fSort cRecTy').denote → Prop}
    (L l : ℕ) (hlCap : l - 1 ≤ epCap)
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    (hs : GsOK M.fSort epCap idxCap maxAccCap used VpOK RecOK ((cE M s).eval ρ)) :
    GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpOK RecOK
      ((cE M (cAfterCorrShiftedE L l s p)).eval ρ) :=
  gsOK_cAfterCorr_gen M L s p
    (.ite (.and (.eqN (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))) (.nat l))
        (leN (.add (pGet (cGsEpoch (.fst .v0)) (.snd .v0)) (.nat 1)) (.nat l)))
      (.nat (l - 1)) (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))) ρ hs <| by
    change (if _ then l - 1 else (maxN (cE M (.fst (cGsEpoch (.fst .v0))))
      (cE M (.snd (cGsEpoch (.fst .v0))))).eval _) ≤ epCap
    split_ifs
    · exact hlCap
    · rw [OuterDFEnginePureSOK.eval_maxN]; exact max_le hs.epA hs.epB

end AbstractSendFit

/-! ## §2. `modeCfgEC` `0`-work `SessOK` helpers -/

section ModeCfg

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

local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "cE" => compilePureAuxExpr

theorem modeCfgEC_injectFullE_sessOK {O₁ : Ops SrcS} {I₁ : Iface SrcS (unifSpec + W)}
    {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    (mo : Mode) (htStar : Fits w mo.tStar) {Γ : List (Ty SrcS)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} {e : Expr O₁ Γ .nat} {Be : ℕ}
    (he : SessOK w enc A Wd P (lRE0 (cE M e)) (fun _ _ => True) Be) :
    SessOK w enc A Wd P (lRE0 (cE M ((modeCfgEC O₁ mo).injectFullE e))) (fun _ _ => True) Be := by
  dsimp only [modeCfgEC]; cases mo.auth
  · exact (liftReE_bool P false) <~T (Nat.zero_le Be)
  · exact (liftReE_eqN he (liftReE_nat P mo.tStar htStar)) <~T (Nat.add_zero Be).le

theorem modeCfgEC_challOKE_sessOK {O₁ : Ops SrcS} {I₁ : Iface SrcS (unifSpec + W)}
    {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT)
    (mo : Mode) (htStar : Fits w mo.tStar) {Γ : List (Ty SrcS)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} {e : Expr O₁ Γ .nat} {Be : ℕ}
    (he : SessOK w enc A Wd P (lRE0 (cE M e)) (fun _ _ => True) Be) :
    SessOK w enc A Wd P (lRE0 (cE M ((modeCfgEC O₁ mo).challOKE e))) (fun _ _ => True) Be := by
  dsimp only [modeCfgEC]; cases mo.auth
  · exact (liftReE_eqN he (liftReE_nat P mo.tStar htStar)) <~T (Nat.add_zero Be).le
  · exact (liftReE_bool P false) <~T (Nat.zero_le Be)

end ModeCfg

/-! ## §3. Generic `SendHooksSOK` & Send/Corrupt Handlers -/

section EngineSend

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
  {ckaInitA : KC → Γt} {ckaInitB : KC → Γt} {ckaSend : Γt → CCoins → Γt × T × Ibase}
  {ckaReceive : Γt → T → Γt × Ibase} {prngInit : KR → RSt} {prngUp : RSt → Ibase → RSt × Kbase}
  {fsInitSender : Kbase → SS} {fsInitReceiver : Kbase → RS}
  {fsSend : SS → Header T → Mty → SS × Ety}
  {fsReceive : RS → Header T → Ety → Option (RS × ℕ × Mty)}
  {eqT : T → T → Bool} {eqI : Ibase → Ibase → Bool} {eqM : Mty → Mty → Bool}
  {eqE : Ety → Ety → Bool} {lamI : Ibase} {defaultE : Ety}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamI defaultE
local notation "PAB" I₁:arg auxT:arg =>
  PureAuxBundle SrcS sSig OO aFig8Ops I₁ (withAtomicSmp I) auxT
local notation "vpT'" a:arg b:arg c:arg d:arg =>
  @vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety a b c d
local notation "cRecTy'" =>
  cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR) (RSt := RSt)
    (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety)
local notation "ckaHdrT'" => ckaHdrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "ckaHdrCtT'" => ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "ckaPsT'" => ckaPsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "lRC0" => liftReC C K Dh encPt encT decT lam I hw0
local macro "SOk" P:term:arg c:term:arg Q:term:arg B:term:arg : term =>
  `(SessOK w enc A Wd $P $c $Q $B)
local notation "NO" => ExprOps (fun _ => False)
local notation "cE" => compilePureAuxExpr
local notation "cC" => compilePureAuxComp
set_option quotPrecheck false in
local notation "Den" M:arg ty:arg => (mapTy (PureAuxBundle.fSort M) ty).denote
set_option quotPrecheck false in
local notation "MEnv" M:arg auxT:arg Γ:arg => Env (mapCtx (PureAuxBundle.fSort M) auxT Γ)
local notation "EFit" M:arg e:arg ρ:arg => exprFitsW w enc (cE M e) ρ

abbrev StartSendSpec {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (stepOrder : Bool) (AuxOK : auxT.denote → Prop) (HsPre HsPost : Den M hsT → Prop)
    (CtxOK : Den M (cGsTy (vpT' γvT svT ssvT rsvT)) → Prop)
    (VpPre VpMid : Den M (vpT' γvT svT ssvT rsvT) → Prop) (BstartSend : ℕ) : Prop :=
  ∀ {Γ : List (Ty SrcS)}
    (hE : Expr OO Γ hsT) (ctxE : Expr OO Γ (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool) (tE : Expr OO Γ .nat) (γvE : Expr OO Γ γvT) (σE : Expr OO Γ svT)
    (rE : Expr OO Γ (.opt (.base .ccoins))) (s0E : Expr OO Γ (vpT' γvT svT ssvT rsvT))
    {P : MEnv M auxT Γ → Prop},
    (NO hE ∧ NO ctxE ∧ NO pE ∧ NO tE ∧ NO γvE ∧ NO σE ∧ NO rE) →
    (∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsPre ((cE M hE).eval ρ) ∧ CtxOK ((cE M ctxE).eval ρ) ∧ VpPre ((cE M s0E).eval ρ) ∧
      Bool.rec
        ((cE M tE).eval ρ = ((cE M s0E).eval ρ).2.2.2.2.2.2 + 1 ∧
         (cE M γvE).eval ρ = ((cE M s0E).eval ρ).2.2.2.2.1 ∧
         (cE M σE).eval ρ = ((cE M s0E).eval ρ).2.1 ∧
         EFit M hE ρ ∧ EFit M ctxE ρ ∧ EFit M pE ρ ∧ EFit M tE ρ ∧
         EFit M γvE ρ ∧ EFit M σE ρ ∧ EFit M rE ρ)
        ((cE M γvE).eval ρ = ((cE M s0E).eval ρ).2.2.2.2.1 ∧
         (cE M σE).eval ρ = ((cE M s0E).eval ρ).2.1 ∧
         (cE M tE).eval ρ = ((cE M s0E).eval ρ).2.2.2.2.2.2 + 1 ∧
         EFit M hE ρ ∧ EFit M ctxE ρ ∧ EFit M pE ρ ∧ EFit M tE ρ ∧
         EFit M γvE ρ ∧ EFit M σE ρ ∧ EFit M rE ρ)
        stepOrder) →
    SOk P (lRC0 (cC M (hk.startSend hE ctxE pE tE γvE σE rE)))
      (fun ρ y => HsPost y.2 ∧ ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
        let s0 := (cE M s0E).eval ρ
        VpMid (s0.1, σ', some ss, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1)) BstartSend

abbrev FsSendSpec {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (AuxOK : auxT.denote → Prop) (HsPost : Den M hsT → Prop)
    (CtxOK : Den M (cGsTy (vpT' γvT svT ssvT rsvT)) → Prop)
    (VpMid VpPost : Den M (vpT' γvT svT ssvT rsvT) → Prop)
    (MsgOK : Den M (.base .msg) → Prop) (CtOK : Den M ckaHdrCtT' → Prop) (BfsSend : ℕ) : Prop :=
  ∀ {Γ : List (Ty SrcS)} (hE : Expr OO Γ hsT)
    (ctxE : Expr OO Γ (cGsTy (vpT' γvT svT ssvT rsvT)))
    (pE : Expr OO Γ .bool) (tE : Expr OO Γ .nat) (ssE : Expr OO Γ ssvT) (hdrE : Expr OO Γ ckaHdrT')
    (mE : Expr OO Γ (.base .msg)) (pairE : Expr OO Γ (.opt (.prod (.base .msg) (.base .msg))))
    (s1E : Expr OO Γ (vpT' γvT svT ssvT rsvT)) {P : MEnv M auxT Γ → Prop},
    (NO hE ∧ NO ctxE ∧ NO pE ∧ NO tE ∧ NO ssE ∧ NO hdrE ∧ NO mE ∧ NO pairE) →
    (∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsPost ((cE M hE).eval ρ) ∧ CtxOK ((cE M ctxE).eval ρ) ∧ VpMid ((cE M s1E).eval ρ) ∧
      ((cE M s1E).eval ρ).2.2.1 = some ((cE M ssE).eval ρ) ∧
      (cE M tE).eval ρ = ((cE M s1E).eval ρ).2.2.2.2.2.2 ∧
      (cE M hdrE).eval ρ = (((cE M s1E).eval ρ).2.2.2.2.2.2, ((cE M s1E).eval ρ).2.2.2.2.2.1) ∧
      MsgOK ((cE M mE).eval ρ) ∧
      EFit M hE ρ ∧ EFit M ctxE ρ ∧ EFit M pE ρ ∧ EFit M tE ρ ∧
      EFit M ssE ρ ∧ EFit M hdrE ρ ∧ EFit M mE ρ ∧ EFit M pairE ρ) →
    SOk P (lRC0 (cC M (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE)))
      (fun ρ y => HsPost y.2 ∧ ∀ v' ct, y.1 = some (v', ct) →
        let s1 := (cE M s1E).eval ρ
        VpPost (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) ∧
        CtOK ((s1.2.2.2.2.2.2, s1.2.2.2.2.2.1), ct)) BfsSend

/-- Hook certificate bundle for `vSendStep1C` / `vSendC` (`3`-stage `VpPre → VpMid → VpPost`). -/
structure SendHooksSOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (AuxOK : auxT.denote → Prop) (HsOK : Den M hsT → Prop)
    (CtxOK : Den M (cGsTy (vpT' γvT svT ssvT rsvT)) → Prop)
    (VpPre VpMid VpPost : Den M (vpT' γvT svT ssvT rsvT) → Prop)
    (MsgOK : Den M (.base CKASort.msg) → Prop) (CtOK : Den M ckaHdrCtT' → Prop)
    (epCap : ℕ) (BstartSend BfsSend BdefE : ℕ) : Prop where
  vpPre_mid : ∀ v, VpPre v → VpMid v
  vpMid_post : ∀ v, VpMid v → VpPost v
  vpPre_tcur : ∀ v, VpPre v → v.2.2.2.2.2.2 ≤ epCap
  vpMid_tcur : ∀ v, VpMid v → v.2.2.2.2.2.2 ≤ epCap + 1
  startSend_ok : StartSendSpec (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk false
    AuxOK HsOK HsOK CtxOK VpPre VpMid BstartSend
  fsSend_ok : FsSendSpec (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
    AuxOK HsOK CtxOK VpMid VpPost MsgOK CtOK BfsSend
  defaultE_ok : SOk (fun ρ => AuxOK (envHd (envTl ρ))) (lRE0 (M.opMacro CKAOp.defaultE))
    (fun _ ct => ∀ ep ≤ epCap + 1, ∀ t?, CtOK ((ep, t?), ct)) BdefE

/-- Two-point (`HsPre → HsPost`) send-hook contract. -/
structure SendHooksStepSOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} (M : PAB I₁ auxT)
    {γvT svT ssvT rsvT hsT : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (AuxOK : auxT.denote → Prop) (HsPre HsPost : Den M hsT → Prop)
    (CtxOK : Den M (cGsTy (vpT' γvT svT ssvT rsvT)) → Prop)
    (VpPre VpMid VpPost : Den M (vpT' γvT svT ssvT rsvT) → Prop)
    (MsgOK : Den M (.base .msg) → Prop) (CtOK : Den M ckaHdrCtT' → Prop)
    (epCap BstartSend BfsSend BdefE : ℕ) : Prop where
  hs_mono : ∀ hv, HsPre hv → HsPost hv
  vpPre_mid : ∀ v, VpPre v → VpMid v
  vpMid_post : ∀ v, VpMid v → VpPost v
  vpPre_tcur : ∀ v, VpPre v → v.2.2.2.2.2.2 ≤ epCap
  vpMid_tcur : ∀ v, VpMid v → v.2.2.2.2.2.2 ≤ epCap + 1
  startSend_ok : StartSendSpec (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk true
    AuxOK HsPre HsPost CtxOK VpPre VpMid BstartSend
  fsSend_ok : FsSendSpec (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
    AuxOK HsPost CtxOK VpMid VpPost MsgOK CtOK BfsSend
  defaultE_ok : SOk (fun ρ : Env [.unit, auxT] => AuxOK (envHd (envTl ρ)))
    (lRE0 (M.opMacro CKAOp.defaultE))
    (fun _ ct => ∀ ep ≤ epCap + 1, ∀ t?, CtOK ((ep, t?), ct)) BdefE

/-- Lift a 1-point `SendHooksSOK` (`HsOK → HsOK`) to a 2-point `SendHooksStepSOK`. -/
theorem SendHooksSOK.toStep {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty sSig} {M : PAB I₁ auxT}
    {γvT svT ssvT rsvT hsT : Ty SrcS} {hk : HooksC OO I₁ γvT svT ssvT rsvT hsT}
    {AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK} {epCap BstartSend BfsSend BdefE : ℕ}
    (h : SendHooksSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE) :
    SendHooksStepSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) M hk
      AuxOK HsOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE where
  hs_mono _ hh := hh
  vpPre_mid := h.vpPre_mid
  vpMid_post := h.vpMid_post
  vpPre_tcur := h.vpPre_tcur
  vpMid_tcur := h.vpMid_tcur
  startSend_ok := fun {_} hE ctxE pE tE γvE σE rE s0E {_} hNo hPre =>
    h.startSend_ok hE ctxE pE tE γvE σE rE s0E hNo fun ρ hp hρ =>
      let x := hPre ρ hp hρ
      ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.1,
        x.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩
  fsSend_ok := h.fsSend_ok
  defaultE_ok := h.defaultE_ok

local macro "SH" M:term:arg a1:term:arg a2:term:arg a3:term:arg a4:term:arg a5:term:arg
    a6:term:arg a7:term:arg a8:term:arg a9:term:arg a10:term:arg a11:term:arg
    a12:term:arg a13:term:arg : term =>
  `(SendHooksSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) $M
    $a1 $a2 $a3 $a4 $a5 $a6 $a7 $a8 $a9 $a10 $a11 $a12 $a13)
local macro "SHStep" M:term:arg a1:term:arg a2:term:arg a3:term:arg a4:term:arg a5:term:arg
    a6:term:arg a7:term:arg a8:term:arg a9:term:arg a10:term:arg a11:term:arg
    a12:term:arg a13:term:arg a14:term:arg : term =>
  `(SendHooksStepSOK (A := A) (Wd := Wd) (hw0 := hw0) (enc := enc) $M
    $a1 $a2 $a3 $a4 $a5 $a6 $a7 $a8 $a9 $a10 $a11 $a12 $a13 $a14)

section SendImpl

variable {I₁ : Iface (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) (unifSpec + W)}
  {auxT : Ty (atomicSig ℓ Pt)}
  (M : PureAuxBundle (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) (atomicSig ℓ Pt)
    (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender fsInitReceiver
      fsSend fsReceive eqT eqI eqM eqE lamI defaultE)
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)

local notation "PairMsgT" => Ty.opt (Ty.prod (Ty.base CKASort.msg) (Ty.base CKASort.msg))
local notation "OptCoinsT" => Ty.opt (Ty.base CKASort.ccoins)
local notation "TrArgT" => Ty.prod Ty.bool (Ty.prod (Ty.base CKASort.msg) OptCoinsT)
local notation "ChArgT" =>
  Ty.prod Ty.bool (Ty.prod (Ty.base CKASort.msg) (Ty.prod (Ty.base CKASort.msg) OptCoinsT))
local notation "GsM" => GsOK M.fSort

section PrivSend

variable {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)}
  {AuxOK : auxT.denote → Prop} {HsPre HsPost : (mapTy M.fSort hsT).denote → Prop}
  {CtxOK : (mapTy M.fSort (cGsTy (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT))).denote → Prop}
  {VpPre VpMid VpPost : (mapTy M.fSort (@vpTblTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety γvT svT ssvT rsvT)).denote → Prop}
  {MsgOK : (mapTy M.fSort (.base .msg)).denote → Prop}
  {CtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
  {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase)
    (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety))).denote → Prop}
  {L Δ epCap idxCap maxAccCap used BstartSend BfsSend BdefE : ℕ}

local notation "VpT" => vpT' γvT svT ssvT rsvT
local notation "EsT" => esTy VpT hsT
local notation "GsT" => cGsTy VpT
local notation "Res2T" => Ty.prod VpT ckaHdrCtT'
local notation "Res1T" => Ty.prod (Ty.opt Res2T) hsT
local notation "GsPre0" => GsM epCap idxCap maxAccCap used VpPre RecOK
local notation "GsPre1" => GsM epCap idxCap maxAccCap (used + 1) VpPre RecOK
local notation "GsPost2" => GsM epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK

private theorem vSendStep1C_step_sessOK (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (hHk : SHStep M hk AuxOK HsPre HsPost CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (h2 : Fits w 2) (hEp1 : Fits w (epCap + 1)) {Γ : List (Ty SrcS)}
    (hE : Expr OO Γ hsT) (ctxE : Expr OO Γ GsT) (pE : Expr OO Γ .bool) (sE : Expr OO Γ VpT)
    (rE : Expr OO Γ OptCoinsT) {P : MEnv M auxT Γ → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsPre ((cE M hE).eval ρ) ∧ CtxOK ((cE M ctxE).eval ρ) ∧ VpPre ((cE M sE).eval ρ) ∧
      EFit M hE ρ ∧ EFit M ctxE ρ ∧ EFit M pE ρ ∧ EFit M sE ρ ∧ EFit M rE ρ)
    (hNoOps : NO hE ∧ NO ctxE ∧ NO pE ∧ NO sE ∧ NO rE) :
    SOk P (lRC0 (cC M (vSendStep1C hk hE ctxE pE sE rE)))
      (fun _ y => HsPost y.2 ∧ ∀ s1, y.1 = some s1 → VpMid s1) BstartSend := by
  have h1 : Fits w 1 := eng_fits_mono (by bound_solve) h2
  dsimp only [vSendStep1C]; refine sessOK_le (Nat.zero_add BstartSend).le ?_
  paux_bind M, (fun ρ tup => AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
    HsPre tup.1 ∧ CtxOK tup.2.1 ∧ VpPre tup.2.2.2.1)
  · paux_ret0 M, exact ⟨hNoOps.1, hNoOps.2.1, hNoOps.2.2.1, hNoOps.2.2.2.1, hNoOps.2.2.2.2⟩,
      (intro ρ hp hρ; have h := hPre ρ hp hρ
       exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩),
      (intro ρ hp hρ; have h := hPre ρ hp hρ; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  · refine sessOK_le (Nat.zero_add BstartSend).le ?_
    paux_ite M, (fun _ _ => True)
    · paux_noOps M
      · es_no_ops
      · intro ρ hp _; rcases ρ with _ | ⟨_, _⟩
        exact exprFitsW_sendsInE h2 trivial
          ⟨trivial, h1, eng_fits_mono (Nat.succ_le_succ (hHk.vpPre_tcur _ hp.2.2.2.2)) hEp1⟩
      · exact fun _ _ _ => trivial
    · refine sessOK_le (Nat.add_zero BstartSend).le ?_
      paux_bind M, (fun ρ y => HsPost y.2 ∧ ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
        let s0 := (cE M (.fst (.snd (.snd (.snd .v0))))).eval ρ
        VpMid (s0.1, σ', some ss, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1))
      · refine hHk.startSend_ok (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
          (vpΓ (.fst (.snd (.snd (.snd .v0))))) (vpRoot (.fst (.snd (.snd (.snd .v0)))))
          (.snd (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd .v0))))
          ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops,
            by es_no_ops⟩ ?_
        intro ρ hp _; rcases ρ with _ | ⟨_, _⟩
        exact ⟨hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2, rfl, rfl, rfl, trivial, trivial,
          trivial, ⟨trivial, h1, eng_fits_mono (Nat.succ_le_succ (hHk.vpPre_tcur _ hp.1.2.2.2.2)) hEp1⟩,
          trivial, trivial, trivial⟩
      · paux_opt_fst M, (fun ρ x => (envHd ρ).1 = some x)
        · paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, trivial⟩,
            exact fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1.2.1, fun _ h => by cases h⟩
        · paux_ret0 M, es_no_ops,
            (intro ρ hp _; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
             exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial,
               ⟨trivial, h1, eng_fits_mono (Nat.succ_le_succ (hHk.vpPre_tcur _ hp.1.1.1.2.2.2.2)) hEp1⟩⟩, trivial⟩),
            (intro ρ hp _; rcases ρ with _ | ⟨⟨γ', T', σ', ss⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
             exact ⟨hp.1.2.1, fun s1 hs1 => by cases Option.some.inj hs1; exact hp.1.2.2 γ' T' σ' ss hp.2⟩)
    · refine sessOK_le (Nat.zero_le _) ?_
      paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, trivial⟩,
        (intro ρ hp _; rcases ρ with _ | ⟨_, _⟩
         exact ⟨hHk.hs_mono _ hp.1.2.2.1, fun s1 hs1 => by
           cases Option.some.inj hs1; exact hHk.vpPre_mid _ hp.1.2.2.2.2⟩)

private theorem vSendC_step_sessOK (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (hHk : SHStep M hk AuxOK HsPre HsPost CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (h2 : Fits w 2) (hEp1 : Fits w (epCap + 1)) {Γ : List (Ty SrcS)}
    (hE : Expr OO Γ hsT) (ctxE : Expr OO Γ GsT) (pE : Expr OO Γ .bool) (sE : Expr OO Γ VpT)
    (mE : Expr OO Γ (.base .msg)) (pairE : Expr OO Γ PairMsgT) (rE : Expr OO Γ OptCoinsT)
    {P : MEnv M auxT Γ → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      HsPre ((cE M hE).eval ρ) ∧ CtxOK ((cE M ctxE).eval ρ) ∧ VpPre ((cE M sE).eval ρ) ∧
      MsgOK ((cE M mE).eval ρ) ∧ EFit M hE ρ ∧ EFit M ctxE ρ ∧ EFit M pE ρ ∧ EFit M sE ρ ∧
      EFit M mE ρ ∧ EFit M pairE ρ ∧ EFit M rE ρ)
    (hNoOps : NO hE ∧ NO ctxE ∧ NO pE ∧ NO sE ∧ NO mE ∧ NO pairE ∧ NO rE) :
    SOk P (lRC0 (cC M (vSendC hk hE ctxE pE sE mE pairE rE)))
      (fun _ y => HsPost y.2 ∧ ∀ st' hc, y.1 = some (st', hc) → VpPost st' ∧ CtOK hc)
      (BstartSend + max BdefE BfsSend) := by
  dsimp only [vSendC]; refine sessOK_le (Nat.zero_add _).le ?_
  paux_bind M, (fun ρ tup => AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
    HsPre tup.1 ∧ CtxOK tup.2.1 ∧ VpPre tup.2.2.2.1 ∧ MsgOK tup.2.2.2.2.1)
  · paux_ret0 M,
      exact ⟨hNoOps.1, hNoOps.2.1, hNoOps.2.2.1, hNoOps.2.2.2.1,
        hNoOps.2.2.2.2.1, hNoOps.2.2.2.2.2.1, hNoOps.2.2.2.2.2.2⟩,
      (intro ρ hp hρ; have h := hPre ρ hp hρ
       exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩),
      (intro ρ hp hρ; have h := hPre ρ hp hρ; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  · paux_bind M, (fun _ y => HsPost y.2 ∧ ∀ s1, y.1 = some s1 → VpMid s1)
    · exact vSendStep1C_step_sessOK M hk hHk h2 hEp1 (.fst .v0) (.fst (.snd .v0))
        (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
        (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _⟩
          exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, trivial, trivial, trivial, trivial, trivial⟩)
        ⟨trivial, trivial, trivial, trivial, trivial⟩
    · paux_opt_fst M, (fun ρ s1 => (envHd ρ).1 = some s1)
      · refine sessOK_le (Nat.zero_le _) ?_
        paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, trivial⟩,
          exact fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1.2.1, fun _ _ h => by cases h⟩
      · refine sessOK_le (Nat.zero_add _).le ?_
        paux_caseOpt M, (fun ρ o => o = (envHd ρ).2.2.1), (fun ρ v => (envHd ρ).2.2.1 = some v),
          (fun _ _ _ h => h.symm)
        · paux_noOps M
          · es_no_ops
          · exact fun _ _ _ => trivial
          · exact fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
        · paux_ret M
          refine (liftReE_pair (liftReE_some (liftReE_pair (liftReE_var _ (mapVarAux M.fSort auxT .zero))
              (liftReE_pair (liftReE_pair
                  (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
                    (liftReE_var _ (mapVarAux M.fSort auxT .zero))))))))
                  (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
                    (liftReE_var _ (mapVarAux M.fSort auxT .zero)))))))))
                (pureAux_op M CKAOp.defaultE (a := .unit) (OuterDFPrngLiftE.liftReE_unit _)
                  (fun ρ _ hp _ => by eval_env_proj; exact hp.1.1.1.2.1) hHk.defaultE_ok))))
            (liftReE_snd (liftReE_var _ (mapVarAux M.fSort auxT (.succ .zero))))).conseq
            (fun _ h => h) ?_ (by bound_solve)
          intro ρ y hp hy; rcases ρ with _ | ⟨s1, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          have hMid : VpMid s1 := hp.1.1.2.2 s1 hp.1.2
          refine ⟨by rcases hy.2 with ⟨_, hp2, hy2⟩; rw [hy2, hp2]; exact hp.1.1.2.1, fun st' hc hEq => ?_⟩
          rcases hy.1 with ⟨⟨s1', ⟨tNat, tCur⟩, ct⟩,
            ⟨hs1', ⟨⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, htNatEq⟩,
                   ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, htCurEq⟩⟩,
             _, _, hctPost⟩, hSome⟩
          dsimp only at hs1' htNatEq htCurEq; cases Option.some.inj (hEq.symm.trans hSome)
          rw [hs1', htNatEq, htCurEq]; exact ⟨hHk.vpMid_post _ hMid, hctPost _ (hHk.vpMid_tcur _ hMid) _⟩
        · refine sessOK_le (show BfsSend + 0 ≤ max BdefE BfsSend by bound_solve) ?_
          paux_bind M, (fun ρ y => HsPost y.2 ∧ ∀ v' ct, y.1 = some (v', ct) →
            let s1 := (cE M .v1).eval ρ
            VpPost (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) ∧
            CtOK ((s1.2.2.2.2.2.2, s1.2.2.2.2.2.1), ct))
          · refine hHk.fsSend_ok (.snd .v2) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
              (vpTcurNat .v1) .v0 (.pair (vpTcurNat .v1) (vpTcur .v1))
              (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3)))))) .v1
              ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops,
                by es_no_ops, by es_no_ops⟩ ?_
            intro ρ hp _; rcases ρ with _ | ⟨_, _ | ⟨s1, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
            exact ⟨hp.1.1.1.2.1, hp.1.1.2.1, hp.1.1.1.2.2.2.1, hp.1.1.2.2 s1 hp.1.2, hp.2, rfl, rfl,
              hp.1.1.1.2.2.2.2.2, trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩,
              trivial, trivial⟩
          · paux_opt_fst M, (fun ρ vc => (envHd ρ).1 = some vc)
            · paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, trivial⟩,
                exact fun ρ hp _ => by
                  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hp.1.2.1, fun _ _ h => by cases h⟩
            · paux_ret0 M, es_no_ops,
                exact fun _ _ _ => ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial,
                  trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩,
                (intro ρ hp _; rcases ρ with _ | ⟨⟨v', ct⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
                 exact ⟨hp.1.2.1, fun _ _ hEq => by cases Option.some.inj hEq; exact hp.1.2.2 v' ct hp.2⟩)

/-! ## §4. Full Engine Send & Corrupt Handlers (`transmitEC`, `challEC`, `corrECShiftedPaper`, Bucket Arms) -/

/-- Shared `bind (vSendC ...) (caseOpt (fst v0) failRet okRet)` tail unifying
`transmitEC`, `challEC`, and `bucketHandle_trArm_sessOK`. -/
private theorem vSendRecordTail_sessOK {rT stOutT : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (h1 : Fits w 1) (h2 : Fits w 2) (hEp1 : Fits w (epCap + 1)) (hEpD : Fits w (epCap + Δ))
    (hU2 : Fits w (used + 2)) (hIdx1 : Fits w (idxCap + 1)) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hHk : SHStep M hk AuxOK HsPre HsPost GsPre1 VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    {ΓRest : List (Ty SrcS)} (isCh : Bool)
    (es0 : Expr OO (GsT :: ΓRest) EsT) (pE1 : Expr OO (GsT :: ΓRest) .bool)
    (mE1 : Expr OO (GsT :: ΓRest) (.base .msg)) (pairE1 : Expr OO (GsT :: ΓRest) PairMsgT)
    (rE1 : Expr OO (GsT :: ΓRest) OptCoinsT)
    (esFail : Expr OO (Res1T :: GsT :: ΓRest) EsT)
    (esOk : Expr OO (Res2T :: Res1T :: GsT :: ΓRest) EsT)
    (pE2 : Expr OO (Res2T :: Res1T :: GsT :: ΓRest) .bool)
    (mE2 : Expr OO (Res2T :: Res1T :: GsT :: ΓRest) (.base .msg))
    (wrapOut : ∀ {Γ'}, Expr OO Γ' (.opt ckaHdrCtT') → Expr OO Γ' rT)
    (hWrapNo : ∀ {Γ'} (e : Expr OO Γ' (.opt ckaHdrCtT')), NO e → NO (wrapOut e))
    (hWrapFit : ∀ {Γ'} (e : Expr OO Γ' (.opt ckaHdrCtT')) (ρ : MEnv M auxT Γ'), EFit M e ρ → EFit M (wrapOut e) ρ)
    (RPost : Den M rT → Prop)
    (hWrapNone : ∀ {Γ'} (ρ : MEnv M auxT Γ'), RPost ((cE M (wrapOut .none)).eval ρ))
    (hWrapSome : ∀ {Γ'} (e : Expr OO Γ' ckaHdrCtT') (ρ : MEnv M auxT Γ'),
      CtOK ((cE M e).eval ρ) → RPost ((cE M (wrapOut (.some e))).eval ρ))
    (mkStFail : Expr OO (Res1T :: GsT :: ΓRest) EsT → Expr OO (Res1T :: GsT :: ΓRest) stOutT)
    (mkStOk : Expr OO (Res2T :: Res1T :: GsT :: ΓRest) EsT → Expr OO (Res2T :: Res1T :: GsT :: ΓRest) stOutT)
    (StPost : Den M stOutT → Prop) {P : MEnv M auxT (GsT :: ΓRest) → Prop}
    (hNo : NO es0 ∧ NO pE1 ∧ NO mE1 ∧ NO pairE1 ∧ NO rE1 ∧ NO esFail ∧ NO esOk ∧ NO pE2 ∧ NO mE2)
    (hFit1 : ∀ ρ, P ρ → EFit M es0 ρ ∧ EFit M pE1 ρ ∧ EFit M mE1 ρ ∧ EFit M pairE1 ρ ∧ EFit M rE1 ρ)
    (hFit2 : ∀ ρ2, P (envTl (envTl ρ2)) → EFit M esOk ρ2 ∧ EFit M pE2 ρ2 ∧ EFit M mE2 ρ2)
    (hInv : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT _)) ∧
      HsPre ((cE M es0).eval ρ).2.1 ∧ GsPre1 (envHd ρ) ∧ MsgOK ((cE M mE1).eval ρ))
    (hFailSt : ∀ e, NO e → NO (mkStFail e))
    (hFailEsFit : ∀ ρ1, P (envTl ρ1) → EFit M esFail ρ1)
    (hFailFit : ∀ e (ρ1 : MEnv M auxT (Res1T :: GsT :: ΓRest)), P (envTl ρ1) → EFit M e ρ1 → EFit M (mkStFail e) ρ1)
    (hFailPost : ∀ (e : Expr OO (Res1T :: GsT :: ΓRest) EsT) (ρ1 : MEnv M auxT (Res1T :: GsT :: ΓRest)),
      P (envTl ρ1) → HsPost ((cE M e).eval ρ1).2.1 → ((cE M e).eval ρ1).1 = ((cE M esFail).eval ρ1).1 →
      GsPost2 ((cE M esFail).eval ρ1).1 → StPost ((cE M (mkStFail e)).eval ρ1))
    (hFailGs : ∀ (ρ1 : MEnv M auxT (Res1T :: GsT :: ΓRest)), P (envTl ρ1) → GsPre0 ((cE M esFail).eval ρ1).1)
    (hOkSt : ∀ e, NO e → NO (mkStOk e))
    (hOkFit : ∀ e (ρ2 : MEnv M auxT (Res2T :: Res1T :: GsT :: ΓRest)),
      P (envTl (envTl ρ2)) → EFit M e ρ2 → EFit M (mkStOk e) ρ2)
    (hOkPost : ∀ (e : Expr OO (Res2T :: Res1T :: GsT :: ΓRest) EsT)
      (ρ2 : MEnv M auxT (Res2T :: Res1T :: GsT :: ΓRest)), P (envTl (envTl ρ2)) →
      GsPost2 ((cE M e).eval ρ2).1 → HsPost ((cE M e).eval ρ2).2.1 → StPost ((cE M (mkStOk e)).eval ρ2))
    (hOkMsg : ∀ ρ2, P (envTl (envTl ρ2)) → MsgOK ((cE M mE2).eval ρ2)) :
    SOk P (lRC0 (cC M (.bind
      (vSendC hk (esH es0) .v0 pE1 (pGet (cGsSt .v0) pE1) mE1 pairE1 rE1)
      (.caseOpt (.fst .v0)
        (.ret (.pair (wrapOut .none) (mkStFail (esMk (esG esFail) (.snd .v0) (.bool true)))))
        (.ret (.pair (wrapOut (.some (.snd .v0)))
          (mkStOk (esMk (cRecordE L Δ .v2 pE2 (.fst .v0)
            (.pair (.pair pE2 (.pair (pGet (cGsEpoch .v2) pE2) (.add (pGet (cGsIdx .v2) pE2) (.nat 1))))
              (.pair mE2 (.snd .v0))) (.bool isCh)) (.snd .v1) (esAbort esOk)))))))))
      (fun _ y => RPost y.1 ∧ StPost y.2) (BstartSend + max BdefE BfsSend) := by
  have hVpMono : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vpMid_post _ (hHk.vpPre_mid _ hv)
  refine sessOK_le (Nat.add_zero _).le ?_
  paux_bind M, (fun _ y => HsPost y.2 ∧ ∀ st' hc, y.1 = some (st', hc) → VpPost st' ∧ CtOK hc)
  · refine vSendC_step_sessOK M hk hHk h2 hEp1 (esH es0) .v0 pE1 (pGet (cGsSt .v0) pE1) mE1 pairE1 rE1 ?_
      ⟨hNo.1, trivial, hNo.2.1, ⟨⟨trivial, hNo.2.1⟩, trivial, trivial, trivial⟩, hNo.2.2.1,
        hNo.2.2.2.1, hNo.2.2.2.2.1⟩
    intro ρ hp _; obtain ⟨hA, hHs, hGs1, hM1⟩ := hInv ρ hp
    obtain ⟨hfEs, hfP, hfM, hfPair, hfR⟩ := hFit1 ρ hp
    refine ⟨hA, hHs, by eval_env_proj; exact hGs1, by eval_env_proj; exact hGs1.vpP _, hM1,
      hfEs, trivial, hfP, exprFitsW_pGet trivial hfP, hfM, hfPair, hfR⟩
  · paux_opt_fst M, (fun ρ sc => (envHd ρ).1 = some sc)
    · paux_ret0 M, exact ⟨hWrapNo _ trivial, hFailSt _ ⟨hNo.2.2.2.2.2.1, trivial, trivial⟩⟩,
        (intro ρ1 hp _; exact ⟨hWrapFit _ ρ1 trivial, hFailFit _ ρ1 hp.1.1 ⟨by
          dsimp only [esG, compilePureAuxExpr, exprFitsW]; exact hFailEsFit ρ1 hp.1.1, trivial, trivial⟩⟩),
        (intro ρ1 hp _
         exact ⟨hWrapNone ρ1, hFailPost _ ρ1 hp.1.1 (by eval_env_proj; exact hp.1.2.1) rfl
           ((hFailGs ρ1 hp.1.1).mono le_rfl (Nat.le_succ _) le_rfl (by bound_solve) hVpMono)⟩)
    · paux_ret0 M,
        exact ⟨hWrapNo _ trivial, hOkSt _ ⟨exprOps_false_cRecordE L Δ trivial hNo.2.2.2.2.2.2.2.1 trivial
          ⟨⟨hNo.2.2.2.2.2.2.2.1, ⟨⟨trivial, hNo.2.2.2.2.2.2.2.1⟩, trivial, trivial, trivial⟩,
            ⟨⟨trivial, hNo.2.2.2.2.2.2.2.1⟩, trivial, trivial, trivial⟩, trivial⟩, hNo.2.2.2.2.2.2.2.2, trivial⟩
          trivial, trivial, hNo.2.2.2.2.2.2.1⟩⟩,
        (intro ρ2 hp _
         obtain ⟨hfEs, hfP, hfM⟩ := hFit2 ρ2 hp.1.1
         have hGs1 := (hInv (envTl (envTl ρ2)) hp.1.1).2.2.1
         let recE : Expr OO _ cRecTy' := .pair (.pair pE2 (.pair (pGet (cGsEpoch .v2) pE2)
           (.add (pGet (cGsIdx .v2) pE2) (.nat 1)))) (.pair mE2 (.snd .v0))
         exact ⟨hWrapFit _ ρ2 trivial, hOkFit _ ρ2 hp.1.1
           ⟨exprFitsW_cRecordE (idxCap := idxCap) (maxAccCap := maxAccCap) (VpOK := VpPre) (RecOK := RecOK)
             M L Δ .v2 pE2 (.fst .v0) recE (.bool isCh) ρ2 trivial hfP trivial
             ⟨⟨hfP, exprFitsW_pGet trivial hfP, ⟨exprFitsW_pGet trivial hfP, h1, by
               eval_env_proj; exact eng_fits_mono (Nat.succ_le_succ (hGs1.idxP _)) hIdx1⟩⟩, hfM, trivial⟩
             trivial (by eval_env_proj; exact hGs1) hEpD hU2, trivial, hfEs⟩⟩),
        (intro ρ2 hp _
         have hGs1 := (hInv (envTl (envTl ρ2)) hp.1.1).2.2.1
         have hm2 := hOkMsg ρ2 hp.1.1
         have hOut : VpPost (envHd ρ2).1 ∧ CtOK (envHd ρ2).2 := by
           rcases ρ2 with _ | ⟨⟨st', hc⟩, _ | ⟨_, _⟩⟩; exact hp.1.2.2 st' hc hp.2
         refine ⟨hWrapSome (.snd .v0) ρ2 (by eval_env_proj; exact hOut.2),
           hOkPost _ ρ2 hp.1.1 ?_ (by eval_env_proj; exact hp.1.2.1)⟩
         have hGs2 : GsPre1 ((cE M (.v2 : Expr OO _ _)).eval ρ2) := by eval_env_proj; exact hGs1
         let pv := (cE M pE2).eval ρ2
         let recE : Expr OO _ cRecTy' := .pair (.pair pE2 (.pair (pGet (cGsEpoch .v2) pE2)
           (.add (pGet (cGsIdx .v2) pE2) (.nat 1)))) (.pair mE2 (.snd .v0))
         exact gsOK_cRecordE M L Δ .v2 pE2 (.fst .v0) recE (.bool isCh) ρ2 hGs2 hVpMono (Nat.le_succ _)
           (by eval_env_proj; exact hOut.1)
           (hRec pv _ _ _ _ (hGs2.epP pv) (Nat.succ_le_succ (hGs2.idxP pv)) hm2 (by eval_env_proj; exact hOut.2))
           (hGs2.epP pv) (Nat.succ_le_succ (hGs2.idxP pv)) (Nat.le_trans (Nat.succ_le_succ (hGs2.idxP pv)) hIdxMa))

/-- Shared `ite (abort || win) (.ret idleRet) (.caseOpt (cEpMgmtE ...) (.ret idleRet) body)` spine
unifying `sendEpMgmtPrefix_sessOK` (`transmitEC`, `challEC`) and `bucketHandle_trArm_sessOK`. -/
private theorem iteAbortEpMgmt_sessOK {outT : Ty SrcS} {qep Bbody : ℕ}
    (h2 : Fits w 2) (hQepFit : Fits w qep) (hEp1 : Fits w (epCap + 1))
    (hEpD : Fits w (epCap + Δ)) (hU1 : Fits w (used + 1)) (hQep : qep ≤ epCap)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop} {Qout : MEnv M auxT Γ → Den M outT → Prop}
    (esE : Expr OO Γ EsT) (pE badE : Expr OO Γ .bool) (idleRet : Expr OO Γ outT)
    (body : Comp OO I₁ (GsT :: Γ) outT)
    (hesNo : NO esE) (hpNo : NO pE) (hbadNo : NO badE) (hidleNo : NO idleRet)
    (hesFit : ∀ ρ, P ρ → EFit M esE ρ) (hpFit : ∀ ρ, P ρ → EFit M pE ρ)
    (hbadFit : ∀ ρ, P ρ → EFit M badE ρ) (hidleFit : ∀ ρ, P ρ → EFit M idleRet ρ)
    (hGs : ∀ ρ, P ρ → GsPre0 ((cE M esE).eval ρ).1)
    (hIdle : ∀ ρ, P ρ → Qout ρ ((cE M idleRet).eval ρ))
    (hBody : SOk (fun ρ : MEnv M auxT (GsT :: Γ) =>
        (P (envTl ρ) ∧ True) ∧ (GsPre1 (envHd ρ) ∧ (envHd ρ).1 = ((cE M esE).eval (envTl ρ)).1.1))
      (lRC0 (cC M body)) (fun ρ y => Qout (envTl ρ) y) Bbody) :
    SOk P (lRC0 (cC M (.ite (orE (esAbort esE) (cGsWin (esG esE))) (.ret idleRet)
      (.caseOpt (cEpMgmtE Δ qep (esG esE) pE badE) (.ret idleRet) body)))) Qout Bbody := by
  refine sessOK_le (Nat.zero_add _).le ?_
  paux_ite M, (fun _ _ => True)
  · paux_noOps M
    · exact ⟨hesNo, trivial, hesNo⟩
    · exact fun ρ hp _ => exprFitsW_orE (hesFit ρ hp) (hesFit ρ hp)
    · exact fun _ _ _ => trivial
  · refine sessOK_le (Nat.zero_le _) ?_
    paux_ret0 M, exact hidleNo, exact fun ρ hp _ => hidleFit ρ hp.1, exact fun ρ hp _ => hIdle ρ hp.1
  · refine sessOK_le (Nat.zero_add _).le ?_
    paux_caseOpt M,
      (fun ρ o => ∀ s1, o = some s1 → GsPre1 s1 ∧ s1.1 = ((cE M esE).eval ρ).1.1),
      (fun ρ s1 => GsPre1 s1 ∧ s1.1 = ((cE M esE).eval ρ).1.1), (fun _ _ _ h => h _ rfl)
    · paux_noOps M
      · exact exprOps_false_cEpMgmtE Δ qep hesNo hpNo hbadNo
      · exact fun ρ hp _ => exprFitsW_cEpMgmtE M Δ qep _ _ _ ρ (hesFit ρ hp.1) (hpFit ρ hp.1)
          (hbadFit ρ hp.1) (hGs ρ hp.1) h2 hQepFit hEp1 hEpD hU1
      · exact fun ρ hp _ s1 hs1 => gsOK_cEpMgmtE M Δ qep hQep (esG esE) pE badE ρ (hGs ρ hp.1) s1 hs1
    · refine sessOK_le (Nat.zero_le _) ?_
      paux_ret0 M, exact hidleNo, exact fun ρ hp _ => hidleFit ρ hp.1.1, exact fun ρ hp _ => hIdle ρ hp.1.1
    · exact hBody

/-- Shared `bind (.ret (.pair esE argE)) -> iteAbortEpMgmt` prefix for `transmitEC` and `challEC`. -/
private theorem sendEpMgmtPrefix_sessOK {X : Ty SrcS} {qep l tStar maxSkip Bbody : ℕ}
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 2))
    (hQep : qep ≤ epCap) (hVpMono : ∀ v, VpPre v → VpPost v) {Γ : List (Ty SrcS)}
    (esE : Expr OO Γ EsT) (argE : Expr OO Γ (.prod .bool X))
    (badE : Expr OO (.prod EsT (.prod .bool X) :: Γ) .bool)
    (body : Comp OO I₁ (GsT :: .prod EsT (.prod .bool X) :: Γ) (.prod (.opt ckaHdrCtT') EsT))
    {P : MEnv M auxT Γ → Prop} {ArgOK : Den M (.prod .bool X) → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      GsPre0 ((cE M esE).eval ρ).1 ∧ HsPre ((cE M esE).eval ρ).2.1 ∧
      ArgOK ((cE M argE).eval ρ) ∧ EFit M esE ρ ∧ EFit M argE ρ)
    (hNoOps : NO esE ∧ NO argE) (hBadNo : NO badE) (hBadFit : ∀ ρ, EFit M badE ρ)
    (hBody : SOk (fun ρ : MEnv M auxT (GsT :: .prod EsT (.prod .bool X) :: Γ) =>
        ((P (envTl (envTl ρ)) ∧ AuxOK ((envTl (envTl ρ)).get (auxVar M.fSort auxT Γ)) ∧
          GsPre0 (envHd (envTl ρ)).1.1 ∧ HsPre (envHd (envTl ρ)).1.2.1 ∧
          ArgOK (envHd (envTl ρ)).2) ∧ True) ∧
        (GsPre1 (envHd ρ) ∧ (envHd ρ).1 = (envHd (envTl ρ)).1.1.1))
      (lRC0 (cC M body))
      (fun _ y => (∀ hc, y.1 = some hc → CtOK hc) ∧ GsPost2 y.2.1 ∧ HsPre y.2.2.1) Bbody) :
    SOk P (lRC0 (cC M (.bind (.ret (.pair esE argE))
      (.ite (orE (esAbort (.fst .v0)) (cGsWin (esG (.fst .v0)))) (.ret (.pair .none (.fst .v0)))
        (.caseOpt (cEpMgmtE Δ qep (esG (.fst .v0)) (.fst (.snd .v0)) badE)
          (.ret (.pair .none (.fst .v0))) body)))))
      (fun _ y => (∀ hc, y.1 = some hc → CtOK hc) ∧ GsPost2 y.2.1 ∧ HsPre y.2.2.1) Bbody := by
  refine sessOK_le (Nat.zero_add _).le ?_
  paux_bind M, (fun ρ tup => AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
    GsPre0 tup.1.1 ∧ HsPre tup.1.2.1 ∧ ArgOK tup.2)
  · paux_ret0 M, exact hNoOps,
      exact fun ρ hp hρ => ⟨(hPre ρ hp hρ).2.2.2.2.1, (hPre ρ hp hρ).2.2.2.2.2⟩,
      (intro ρ hp hρ; have h := hPre ρ hp hρ; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  · exact iteAbortEpMgmt_sessOK M hFit.fit2 (eng_fits_mono (by bound_solve) hFit.fitQep1)
      (eng_fits_mono (by bound_solve) hFit.fitEpDelta) (eng_fits_mono (by bound_solve) hFit.fitEpDelta)
      (eng_fits_mono (by bound_solve) hFit.fitUsed1) hQep (.fst .v0) (.fst (.snd .v0)) badE
      (.pair .none (.fst .v0)) body trivial trivial hBadNo (by es_no_ops) (fun _ _ => trivial)
      (fun _ _ => trivial) (fun ρ _ => hBadFit ρ) (fun _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp => by eval_env_proj; exact hp.2.2.1)
      (fun ρ hp => by eval_env_proj; exact ⟨(fun _ h => by cases h),
        hp.2.2.1.mono le_rfl (Nat.le_succ _) le_rfl (by bound_solve) hVpMono, hp.2.2.2.1⟩)
      (hBody.conseq (fun ρ hp => ⟨hp.1, hp.2.1, by eval_env_proj at hp; exact hp.2.2⟩) (fun _ _ _ h => h) le_rfl)

/-- Shared `ite (leakDoomE ...) -> vSendRecordTail` for `transmitEC` and `challEC`. -/
private theorem leakDoomVSendRecord_sessOK {X : Ty SrcS} (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {qep l tStar maxSkip : ℕ} (π : Policy)
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 2))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hHk : SH M hk AuxOK HsPre GsPre1 VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    {Γ : List (Ty SrcS)} (isCh : Bool)
    (mE1 : Expr OO (GsT :: .prod EsT (.prod .bool X) :: Γ) (.base .msg))
    (pairE1 : Expr OO (GsT :: .prod EsT (.prod .bool X) :: Γ) PairMsgT)
    (rE1 : Expr OO (GsT :: .prod EsT (.prod .bool X) :: Γ) OptCoinsT)
    (mE2 : Expr OO (Res2T :: Res1T :: GsT :: .prod EsT (.prod .bool X) :: Γ) (.base .msg))
    {P : MEnv M auxT (GsT :: .prod EsT (.prod .bool X) :: Γ) → Prop}
    (hmNo1 : NO mE1) (hpairNo1 : NO pairE1) (hrNo1 : NO rE1) (hmNo2 : NO mE2)
    (hmFit1 : ∀ ρ, P ρ → EFit M mE1 ρ) (hpairFit1 : ∀ ρ, P ρ → EFit M pairE1 ρ)
    (hrFit1 : ∀ ρ, P ρ → EFit M rE1 ρ) (hmFit2 : ∀ ρ2, P (envTl (envTl ρ2)) → EFit M mE2 ρ2)
    (hmOk2 : ∀ ρ2, P (envTl (envTl ρ2)) → MsgOK ((cE M mE2).eval ρ2))
    (hInv : ∀ ρ, P ρ → AuxOK (ρ.get (auxVar M.fSort auxT _)) ∧
      GsPre0 (envHd (envTl ρ)).1.1 ∧ HsPre (envHd (envTl ρ)).1.2.1 ∧
      GsPre1 (envHd ρ) ∧ MsgOK ((cE M mE1).eval ρ)) :
    SOk P (lRC0 (cC M
      (.ite (leakDoomE L π (esG (.fst .v1)) .v0) (.ret (.pair .none (esSetAbort (.fst .v1) (.bool true))))
        (.bind (vSendC hk (esH (.fst .v1)) .v0 (.fst (.snd .v1)) (pGet (cGsSt .v0) (.fst (.snd .v1))) mE1 pairE1 rE1)
          (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v2)) (.snd .v0) (.bool true))))
            (.ret (.pair (.some (.snd .v0))
              (esMk (cRecordE L Δ .v2 (.fst (.snd .v3)) (.fst .v0)
                (.pair (.pair (.fst (.snd .v3)) (.pair (pGet (cGsEpoch .v2) (.fst (.snd .v3)))
                  (.add (pGet (cGsIdx .v2) (.fst (.snd .v3))) (.nat 1))))
                  (.pair mE2 (.snd .v0))) (.bool isCh)) (.snd .v1) (esAbort (.fst .v3))))))))))
      (fun _ y => (∀ hc, y.1 = some hc → CtOK hc) ∧ GsPost2 y.2.1 ∧ HsPre y.2.2.1)
      (BstartSend + max BdefE BfsSend) := by
  have h1 : Fits w 1 := eng_fits_mono (by bound_solve) hFit.fit2
  have hL : Fits w L := eng_fits_mono (by bound_solve) hFit.fitL1
  have hEp1 : Fits w (epCap + 1) := eng_fits_mono (by bound_solve) hFit.fitEpDelta
  have hEpD : Fits w (epCap + Δ) := eng_fits_mono (by bound_solve) hFit.fitEpDelta
  have hU2 : Fits w (used + 2) := eng_fits_mono (by bound_solve) hFit.fitUsed1
  have hIdx1 : Fits w (idxCap + 1) := eng_fits_mono (by bound_solve) hFit.fitIdx1
  have hPiFit : Fits w π.tStar := eng_fits_mono (by bound_solve) hFit.fitTStar
  have hVpMono : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vpMid_post _ (hHk.vpPre_mid _ hv)
  refine sessOK_le (Nat.zero_add _).le ?_
  paux_ite M, (fun _ _ => True)
  · paux_noOps M
    · exact exprOps_false_leakDoomE L π trivial trivial
    · exact fun ρ _ _ => exprFitsW_leakDoomE M L π _ _ ρ hL hPiFit hPiTL trivial trivial
    · exact fun _ _ _ => trivial
  · refine sessOK_le (Nat.zero_le _) ?_
    paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
      (intro ρ hp _; obtain ⟨_, hGs0, hHs, _⟩ := hInv ρ hp.1; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
       exact ⟨(fun _ h => by cases h), hGs0.mono le_rfl (Nat.le_succ _) le_rfl (by bound_solve) hVpMono, hHs⟩)
  · exact vSendRecordTail_sessOK M hk h1 hFit.fit2 hEp1 hEpD hU2 hIdx1 hIdxMa hRec hHk.toStep
      isCh (.fst .v1) (.fst (.snd .v1)) mE1 pairE1 rE1 (.fst .v2) (.fst .v3) (.fst (.snd .v3)) mE2
      (fun e => e) (fun _ h => h) (fun _ _ h => h) (fun o => ∀ hc, o = some hc → CtOK hc)
      (fun _ _ h => by cases h) (fun _ _ hct _ h => by cases Option.some.inj h; exact hct)
      (fun e => e) (fun e => e) (fun es => GsPost2 es.1 ∧ HsPre es.2.1)
      ⟨trivial, trivial, hmNo1, hpairNo1, hrNo1, trivial, trivial, trivial, hmNo2⟩
      (fun ρ hp => ⟨trivial, trivial, hmFit1 ρ hp.1, hpairFit1 ρ hp.1, hrFit1 ρ hp.1⟩)
      (fun ρ2 hp => ⟨trivial, trivial, hmFit2 ρ2 hp.1⟩)
      (fun ρ hp => let h := hInv ρ hp.1; ⟨h.1, by eval_env_proj; exact h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (fun _ h => h) (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ _ hHs hEq hGs => ⟨hEq ▸ hGs, hHs⟩)
      (fun ρ1 hp => by eval_env_proj; exact (hInv _ hp.1).2.1)
      (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ hGs hHs => ⟨hGs, hHs⟩)
      (fun ρ2 hp => hmOk2 ρ2 hp.1)

/-- Shared `ite (abort || win || ¬cCorrAllowedPaperE)` guard for `corrECShiftedPaper` & `bucketHandle_crArm`. -/
private theorem iteCorrAllowed_sessOK {vpT outT : Ty SrcS} {Breveal : ℕ} (hL : Fits w L)
    {Γ : List (Ty SrcS)} {P : MEnv M auxT Γ → Prop} {Qout : MEnv M auxT Γ → Den M outT → Prop}
    (es0 : Expr OO Γ (esTy vpT hsT)) (p0 : Expr OO Γ .bool) (idleRet : Expr OO Γ outT)
    (body : Comp OO I₁ Γ outT) (hesNo : NO es0) (hpNo : NO p0) (hidleNo : NO idleRet)
    (hesFit : ∀ ρ, P ρ → EFit M es0 ρ) (hpFit : ∀ ρ, P ρ → EFit M p0 ρ)
    (hidleFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → EFit M idleRet ρ)
    (hIdle : ∀ ρ, P ρ → EnvFitsW w enc ρ → Qout ρ ((cE M idleRet).eval ρ))
    (hBody : SOk (fun ρ => P ρ ∧ True) (lRC0 (cC M body)) Qout Breveal) :
    SOk P (lRC0 (cC M (.ite (orE (esAbort es0) (orE (cGsWin (esG es0)) (.not (cCorrAllowedPaperE L (esG es0) p0))))
      (.ret idleRet) body))) Qout Breveal := by
  refine sessOK_le (Nat.zero_add Breveal).le ?_
  paux_ite M, (fun _ _ => True)
  · paux_noOps M
    · exact ⟨hesNo, trivial, hesNo, trivial, exprOps_false_cCorrAllowedPaperE L hesNo hpNo⟩
    · exact fun ρ hp _ => exprFitsW_orE (hesFit ρ hp) (exprFitsW_orE (hesFit ρ hp)
        (exprFitsW_cCorrAllowedPaperE M L hL _ _ ρ (hesFit ρ hp) (hpFit ρ hp)))
    · exact fun _ _ _ => trivial
  · refine sessOK_le (Nat.zero_le Breveal) ?_
    paux_ret0 M, exact hidleNo, exact fun ρ hp hρ => hidleFit ρ hp.1 hρ, exact fun ρ hp hρ => hIdle ρ hp.1 hρ
  · exact hBody

end PrivSend

theorem transmitEC_sessOK {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) {AuxOK HsOK VpPre VpMid VpPost MsgOK CtOK RecOK}
    {L Δ qep l tStar maxSkip epCap idxCap maxAccCap used BstartSend BfsSend BdefE : ℕ} (π : Policy)
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 2))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x)
    (hQep : qep ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hHk : SH M hk AuxOK HsOK (GsM epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    {Γ : List (Ty SrcS)} (esE : Expr OO Γ (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (argE : Expr OO Γ TrArgT) {P : MEnv M auxT Γ → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      GsM epCap idxCap maxAccCap used VpPre RecOK ((cE M esE).eval ρ).1 ∧
      HsOK ((cE M esE).eval ρ).2.1 ∧ MsgOK ((cE M argE).eval ρ).2.1 ∧ EFit M esE ρ ∧ EFit M argE ρ)
    (hNoOps : NO esE ∧ NO argE) :
    SOk P (lRC0 (cC M (transmitEC hk L Δ qep π esE argE)))
      (fun _ y => (∀ hc, y.1 = some hc → CtOK hc) ∧
        GsM epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧ HsOK y.2.2.1)
      (BstartSend + max BdefE BfsSend) := by
  dsimp only [transmitEC]
  refine sendEpMgmtPrefix_sessOK M hFit hQep (fun v hv => hHk.vpMid_post _ (hHk.vpPre_mid _ hv))
    (ArgOK := fun a => MsgOK a.2.1) esE argE (isSomeE (.snd (.snd (.snd .v0)))) _ hPre hNoOps
    (by es_no_ops) (fun _ => exprFitsW_isSomeE trivial) ?_
  exact leakDoomVSendRecord_sessOK M hk π hFit hTStarPi hPiTL hIdxMa hRec hHk false
    (.fst (.snd (.snd .v1))) .none (.snd (.snd (.snd .v1))) (.fst (.snd (.snd .v3)))
    trivial trivial trivial trivial (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun ρ2 hp => by eval_env_proj; exact hp.1.1.2.2.2.2)
    fun ρ hp => by eval_env_proj; exact ⟨hp.1.1.2.1, hp.1.1.2.2.1, hp.1.1.2.2.2.1, hp.2.1, hp.1.1.2.2.2.2⟩

theorem challEC_sessOK_fixed {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) (cfg : ConfigEC OO)
    {AuxOK HsOK VpPre VpMid VpPost MsgOK CtOK RecOK}
    {L Δ qep l tStar maxSkip epCap idxCap maxAccCap used BstartSend BfsSend BdefE BchOK : ℕ} (π : Policy)
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 2))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x)
    (hQep : qep ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hHk : SH M hk AuxOK HsOK (GsM epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hChallOK : ∀ {Γ' : List (Ty SrcS)} (tE : Expr OO Γ' .nat) {P' : MEnv M auxT Γ' → Prop},
      NO tE → (∀ ρ, P' ρ → EnvFitsW w enc ρ → EFit M tE ρ) →
      SOk P' (lRE0 (cE M (cfg.challOKE tE))) (fun _ _ => True) BchOK)
    (hChallMsg : ∀ {Γ' : List (Ty SrcS)} (tE : Expr OO Γ' .nat) (bE : Expr OO Γ' .bool)
      (m0E m1E : Expr OO Γ' (.base .msg)), NO tE → NO bE → NO m0E → NO m1E →
      NO (cfg.challMsgE tE bE m0E m1E) ∧
      (∀ ρ, EFit M bE ρ → EFit M m0E ρ → EFit M m1E ρ → EFit M (cfg.challMsgE tE bE m0E m1E) ρ) ∧
      (∀ ρ, MsgOK ((cE M m0E).eval ρ) → MsgOK ((cE M m1E).eval ρ) →
        MsgOK ((cE M (cfg.challMsgE tE bE m0E m1E)).eval ρ)))
    {Γ : List (Ty SrcS)} (esE : Expr OO Γ (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (argE : Expr OO Γ ChArgT) {P : MEnv M auxT Γ → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      GsM epCap idxCap maxAccCap used VpPre RecOK ((cE M esE).eval ρ).1 ∧
      HsOK ((cE M esE).eval ρ).2.1 ∧ MsgOK ((cE M argE).eval ρ).2.1 ∧
      MsgOK ((cE M argE).eval ρ).2.2.1 ∧ EFit M esE ρ ∧ EFit M argE ρ)
    (hNoOps : NO esE ∧ NO argE) :
    SOk P (lRC0 (cC M (challEC hk L Δ qep cfg π esE argE)))
      (fun _ y => (∀ hc, y.1 = some hc → CtOK hc) ∧
        GsM epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧ HsOK y.2.2.1)
      (BchOK + (BstartSend + max BdefE BfsSend)) := by
  have hΔ : Fits w Δ := eng_fits_mono (by bound_solve) hFit.fitEpDelta
  have hEpD : Fits w (epCap + Δ) := eng_fits_mono (by bound_solve) hFit.fitEpDelta
  have hVpMono : ∀ v, VpPre v → VpPost v := fun v hv => hHk.vpMid_post _ (hHk.vpPre_mid _ hv)
  dsimp only [challEC]
  refine sendEpMgmtPrefix_sessOK M hFit hQep hVpMono
    (ArgOK := fun a => MsgOK a.2.1 ∧ MsgOK a.2.2.1) esE argE (isSomeE (.snd (.snd (.snd (.snd .v0))))) _
    (fun ρ hp hρ => let h := hPre ρ hp hρ
      ⟨h.1, h.2.1, h.2.2.1, ⟨h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
    hNoOps (by es_no_ops) (fun _ => exprFitsW_isSomeE trivial) ?_
  paux_ite M, (fun _ _ => True)
  · refine sessOK_le (Nat.zero_add BchOK).le (liftReE_ite (Qc := fun _ _ => True) ?_ ?_ ?_)
    · paux_noOps M
      · es_no_ops
      · intro ρ hp _; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
        exact ⟨⟨trivial, trivial⟩, OuterDFEnginePureSOK.exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
          fun x hx => ⟨hΔ, lt_of_le_of_lt (Nat.add_le_add_right (hp.2.1.tL_le x hx) Δ) hEpD⟩⟩
      · exact fun _ _ _ => trivial
    · exact sessOK_le (Nat.zero_le BchOK) ((liftReE_bool _ true) <~T le_rfl)
    · refine (OuterDFPrngLiftE.liftReE_not (Qa := fun _ _ => True) ?_) <~T le_rfl
      exact hChallOK (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (by es_no_ops) (fun _ _ _ => exprFitsW_pGet trivial trivial)
  · refine sessOK_le (Nat.zero_le _) ?_
    paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, trivial⟩,
      (intro ρ hp _; eval_env_proj
       exact ⟨(fun _ h => by cases h),
         hp.1.1.1.2.2.1.mono le_rfl (Nat.le_succ _) le_rfl (by bound_solve) hVpMono, hp.1.1.1.2.2.2.1⟩)
  · let vpT0 := vpT' γvT svT ssvT rsvT
    let Γ₁ : List (Ty SrcS) := cGsTy vpT0 :: .prod (esTy vpT0 hsT) ChArgT :: Γ
    let Γ₂ : List (Ty SrcS) := .prod vpT0 ckaHdrCtT' :: .prod (.opt (.prod vpT0 ckaHdrCtT')) hsT :: Γ₁
    have hM1 := hChallMsg (Γ' := Γ₁) (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (cGsB (esG (.fst .v1)))
      (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))) (by es_no_ops) (by es_no_ops) trivial trivial
    have hM2 := hChallMsg (Γ' := Γ₂) (pGet (cGsEpoch .v2) (.fst (.snd .v3))) (cGsB (esG (.fst .v3)))
      (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3)))) (by es_no_ops) (by es_no_ops) trivial trivial
    exact leakDoomVSendRecord_sessOK M hk π hFit hTStarPi hPiTL hIdxMa hRec hHk true
      (cfg.challMsgE (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (cGsB (esG (.fst .v1))) (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))))
      (.some (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))))) (.snd (.snd (.snd (.snd .v1))))
      (cfg.challMsgE (pGet (cGsEpoch .v2) (.fst (.snd .v3))) (cGsB (esG (.fst .v3))) (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3)))))
      hM1.1 ⟨trivial, trivial⟩ trivial hM2.1
      (fun ρ _ => hM1.2.1 ρ trivial trivial trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial)
      (fun ρ2 _ => hM2.2.1 ρ2 trivial trivial trivial)
      (fun ρ2 hp => hM2.2.2 _ (by eval_env_proj; exact hp.1.1.1.2.2.2.2.1) (by eval_env_proj; exact hp.1.1.1.2.2.2.2.2))
      fun ρ hp => ⟨by eval_env_proj; exact hp.1.1.1.2.1, hp.1.1.1.2.2.1, hp.1.1.1.2.2.2.1, hp.1.2.1,
        hM1.2.2 _ (by eval_env_proj; exact hp.1.1.1.2.2.2.2.1) (by eval_env_proj; exact hp.1.1.1.2.2.2.2.2)⟩

theorem corrECShiftedPaper_sessOK {γvT svT ssvT rsvT hsT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {AuxOK : auxT.denote → Prop} {HsOK : Den M hsT → Prop}
    {VpOK : Den M (vpT' γvT svT ssvT rsvT) → Prop} {RecOK : Den M cRecTy' → Prop} {PsOK : Den M ckaPsT' → Prop}
    {L Δ qep l tStar maxSkip epCap idxCap maxAccCap used Breveal : ℕ} (π : Policy)
    (hFit : EngineWordFit w L Δ qep maxSkip l tStar epCap idxCap maxAccCap (used + 1))
    (hTStarPi : π.tStar ≤ tStar) (hPiTL : ∀ x, π.tL = some x → Fits w x) (hlCap : l - 1 ≤ epCap)
    (hReveal : ∀ {Γ' : List (Ty SrcS)} (hE : Expr OO Γ' hsT)
      (ctxE : Expr OO Γ' (cGsTy (vpT' γvT svT ssvT rsvT))) (pE : Expr OO Γ' .bool)
      (vpE : Expr OO Γ' (vpT' γvT svT ssvT rsvT)) {P' : MEnv M auxT Γ' → Prop},
      (NO hE ∧ NO ctxE ∧ NO pE ∧ NO vpE) →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ')) ∧
        HsOK ((cE M hE).eval ρ) ∧ GsM epCap idxCap maxAccCap used VpOK RecOK ((cE M ctxE).eval ρ) ∧
        VpOK ((cE M vpE).eval ρ) ∧ EFit M hE ρ ∧ EFit M ctxE ρ ∧ EFit M pE ρ ∧ EFit M vpE ρ) →
      SOk P' (lRC0 (cC M (hk.reveal hE ctxE pE vpE)))
        (fun _ y => HsOK y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) Breveal)
    {Γ : List (Ty SrcS)} (esE : Expr OO Γ (esTy (vpT' γvT svT ssvT rsvT) hsT)) (pE : Expr OO Γ .bool)
    {P : MEnv M auxT Γ → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
      GsM epCap idxCap maxAccCap used VpOK RecOK ((cE M esE).eval ρ).1 ∧
      HsOK ((cE M esE).eval ρ).2.1 ∧ EFit M esE ρ ∧ EFit M pE ρ)
    (hNoOps : NO esE ∧ NO pE) :
    SOk P (lRC0 (cC M (corrECShiftedPaper hk L l π esE pE)))
      (fun _ y => (∀ ps, y.1 = some ps → PsOK ps) ∧
        GsM epCap idxCap maxAccCap (used + 1) VpOK RecOK y.2.1 ∧ HsOK y.2.2.1) Breveal := by
  have hlFit : Fits w l := eng_fits_mono (by bound_solve) hFit.fitLShift
  have hEp1 : Fits w (epCap + 1) := eng_fits_mono (by bound_solve) hFit.fitEpDelta
  have hL : Fits w L := eng_fits_mono (by bound_solve) hFit.fitL1
  have hU1 : Fits w (used + 1) := eng_fits_mono (by bound_solve) hFit.fitUsed1
  have hPiFit : Fits w π.tStar := eng_fits_mono (by bound_solve) hFit.fitTStar
  have hMono0 : ∀ s, GsM epCap idxCap maxAccCap used VpOK RecOK s →
      GsM epCap idxCap maxAccCap (used + 1) VpOK RecOK s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) (fun _ h => h)
  dsimp only [corrECShiftedPaper]; refine sessOK_le (Nat.zero_add _).le ?_
  paux_bind M, (fun ρ tup => AuxOK (ρ.get (auxVar M.fSort auxT Γ)) ∧
    GsM epCap idxCap maxAccCap used VpOK RecOK tup.1.1 ∧ HsOK tup.1.2.1)
  · paux_ret0 M, exact hNoOps, exact fun ρ hp hρ => ⟨(hPre ρ hp hρ).2.2.2.1, (hPre ρ hp hρ).2.2.2.2⟩,
      exact fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1, (hPre ρ hp hρ).2.2.1⟩
  · refine iteCorrAllowed_sessOK M hL (.fst .v0) (.snd .v0) (.pair .none (.fst .v0)) _
      trivial trivial (by es_no_ops) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by eval_env_proj; exact ⟨(fun _ h => by cases h), hMono0 _ hp.2.2.1, hp.2.2.2⟩) ?_
    refine sessOK_le (Nat.zero_add _).le ?_
    paux_ite M, (fun _ _ => True)
    · paux_noOps M
      · exact ⟨exprOps_false_leakDoomE L π trivial (exprOps_false_cAfterCorrShiftedE L l trivial trivial),
          trivial, exprOps_false_corrDoomE π trivial trivial⟩
      · exact fun ρ hp _ => exprFitsW_orE
          (exprFitsW_leakDoomE M L π _ _ ρ hL hPiFit hPiTL trivial
            (exprFitsW_cAfterCorrShiftedE M L l hL hlFit hEp1 hU1 _ _ ρ (by eval_env_proj; exact hp.1.2.2.1) trivial trivial))
          (exprFitsW_corrDoomE M π _ _ ρ hPiFit hPiTL trivial trivial)
      · exact fun _ _ _ => trivial
    · refine sessOK_le (Nat.zero_le _) ?_
      paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
        exact fun ρ hp _ => by
          dsimp only [esSetAbort, esMk, esG, esH, compilePureAuxExpr, Expr.eval, mapVarAux,
            Env.get_cons_zero]
          eval_env_proj; exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.2.2.1, hp.1.1.2.2.2⟩
    · refine sessOK_le (Nat.add_zero _).le ?_
      paux_bind M, (fun _ y => HsOK y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps)
      · refine hReveal (esH (.fst .v0)) (esG (.fst .v0)) (.snd .v0) (pGet (cGsSt (esG (.fst .v0))) (.snd .v0))
          ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops⟩ fun ρ hp _ => by
            eval_env_proj; exact ⟨hp.1.1.2.1, hp.1.1.2.2.2, hp.1.1.2.2.1, hp.1.1.2.2.1.vpP _,
              trivial, trivial, trivial, exprFitsW_pGet trivial trivial⟩
      · paux_opt_fst M, (fun ρ ps => (envHd ρ).1 = some ps)
        · paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩,
            exact fun ρ hp _ => by eval_env_proj; exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.2.2.1, hp.1.2.1⟩
        · paux_ret0 M, exact ⟨trivial, exprOps_false_cAfterCorrShiftedE L l trivial trivial, trivial, trivial⟩,
            (intro ρ hp _; exact ⟨trivial, exprFitsW_cAfterCorrShiftedE M L l hL hlFit hEp1 hU1 _ _ ρ
              (by eval_env_proj; exact hp.1.1.1.1.2.2.1) trivial trivial, trivial, trivial⟩),
            (intro ρ hp _; eval_env_proj
             exact ⟨fun _ hEq => by cases Option.some.inj hEq; exact hp.1.2.2 _ hp.2,
               gsOK_cAfterCorrShiftedE M L l hlCap (esG (.fst .v2)) (.snd .v2) ρ (by eval_env_proj; exact hp.1.1.1.1.2.2.1),
               hp.1.2.1⟩)

/-- Shared polymorphic `.tr` arm `SessOK` for bucket `handle` dispatchers (`#57` & `#58`). -/
theorem bucketHandle_trArm_sessOK {γvT svT ssvT rsvT hsT qT rT : Ty SrcS}
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {L Δ qep epCap idxCap maxAccCap used BstartSend BfsSend BdefE : ℕ}
    {AuxOK HsPre HsPost VpPre VpMid VpPost MsgOK CtOK RecOK} {WinEpOK : Option ℕ → Prop}
    (h1 : Fits w 1) (h2 : Fits w 2) (hQepFit : Fits w qep) (hEp1 : Fits w (epCap + 1))
    (hEpD : Fits w (epCap + Δ)) (hU1 : Fits w (used + 1)) (hU2 : Fits w (used + 2))
    (hIdx1 : Fits w (idxCap + 1)) (hQep : qep ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hSendHk : SHStep M hk AuxOK HsPre HsPost (GsM epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    {Γtail : List (Ty SrcS)}
    (vTup : Var Γtail (.prod (esTy (vpT' γvT svT ssvT rsvT) hsT) (.prod (.opt .nat) qT)))
    (wrapOut : ∀ {Γ'}, Expr OO Γ' (.opt ckaHdrCtT') → Expr OO Γ' rT)
    (hWrapNo : ∀ {Γ'} (e : Expr OO Γ' (.opt ckaHdrCtT')), NO e → NO (wrapOut e))
    (hWrapFit : ∀ {Γ'} (e : Expr OO Γ' (.opt ckaHdrCtT')) (ρ : MEnv M auxT Γ'), EFit M e ρ → EFit M (wrapOut e) ρ)
    (RPost : Den M rT → Prop)
    (hWrapNone : ∀ {Γ'} (ρ : MEnv M auxT Γ'), RPost ((cE M (wrapOut .none)).eval ρ))
    (hWrapSome : ∀ {Γ'} (e : Expr OO Γ' ckaHdrCtT') (ρ : MEnv M auxT Γ'),
      CtOK ((cE M e).eval ρ) → RPost ((cE M (wrapOut (.some e))).eval ρ))
    {P : MEnv M auxT (TrArgT :: Γtail) → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → let tup := (envTl ρ).get (mapVarAux M.fSort auxT vTup)
      AuxOK (ρ.get (auxVar M.fSort auxT (TrArgT :: Γtail))) ∧ MsgOK (envHd ρ).2.1 ∧
      GsM epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧ HsPre tup.1.2.1 ∧ WinEpOK tup.2.1) :
    let vpT0 := vpT' γvT svT ssvT rsvT
    let esT := esTy vpT0 hsT
    let Γ1 := TrArgT :: TrArgT :: Γtail
    let Γ2 := cGsTy vpT0 :: Γ1
    let Γ3 := .prod (.opt (.prod vpT0 ckaHdrCtT')) hsT :: Γ2
    let Γ4 := .prod vpT0 ckaHdrCtT' :: Γ3
    let es1 : Expr OO Γ1 esT := .fst (.var (.succ (.succ vTup)))
    let w1 : Expr OO Γ1 (.opt .nat) := .fst (.snd (.var (.succ (.succ vTup))))
    let es2 : Expr OO Γ2 esT := .fst (.var (.succ (.succ (.succ vTup))))
    let es3 : Expr OO Γ3 esT := .fst (.var (.succ (.succ (.succ (.succ vTup)))))
    let w3 : Expr OO Γ3 (.opt .nat) := .fst (.snd (.var (.succ (.succ (.succ (.succ vTup))))))
    let es4 : Expr OO Γ4 esT := .fst (.var (.succ (.succ (.succ (.succ (.succ vTup))))))
    let w4 : Expr OO Γ4 (.opt .nat) := .fst (.snd (.var (.succ (.succ (.succ (.succ (.succ vTup)))))))
    SOk P (lRC0 (cC M (.bind (.ret .v0)
      (.ite (orE (esAbort es1) (cGsWin (esG es1))) (.ret (.pair (wrapOut .none) (.pair es1 w1)))
        (.caseOpt (cEpMgmtE Δ qep (esG es1) (.fst .v0) (isSomeE (.snd (.snd .v0))))
          (.ret (.pair (wrapOut .none) (.pair es1 w1)))
          (.bind (vSendC hk (esH es2) .v0 (.fst .v1) (pGet (cGsSt .v0) (.fst .v1))
              (.fst (.snd .v1)) .none (.snd (.snd .v1)))
            (.caseOpt (.fst .v0) (.ret (.pair (wrapOut .none) (.pair (esMk (esG es3) (.snd .v0) (.bool true)) w3)))
              (.ret (.pair (wrapOut (.some (.snd .v0))) (.pair (esMk (cRecordE L Δ .v2 (.fst .v3) (.fst .v0)
                (.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3))
                  (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
                  (.pair (.fst (.snd .v3)) (.snd .v0))) (.bool false)) (.snd .v1) (esAbort es4)) w4))))))))))
      (fun _ y => RPost y.1 ∧ GsM epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1.1 ∧
        HsPost y.2.1.2.1 ∧ WinEpOK y.2.2) (BstartSend + max BdefE BfsSend) := by
  intro vpT0 esT Γ1 Γ2 Γ3 Γ4 es1 w1 es2 es3 w3 es4 w4
  have hVpMono : ∀ v, VpPre v → VpPost v := fun v hv => hSendHk.vpMid_post v (hSendHk.vpPre_mid v hv)
  refine sessOK_le (Nat.zero_add _).le ?_
  paux_bind M, (fun ρ x => let tup := (envTl ρ).get (mapVarAux M.fSort auxT vTup)
    AuxOK (ρ.get (auxVar M.fSort auxT (TrArgT :: Γtail))) ∧ MsgOK x.2.1 ∧
    GsM epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧ HsPre tup.1.2.1 ∧ WinEpOK tup.2.1)
  · paux_ret0 M, es_no_ops, exact fun _ _ _ => trivial,
      (intro ρ hp hρ; have h := hPre ρ hp hρ; rw [eng_get_auxVar_cons] at h; eval_env_proj; exact h)
  · refine iteAbortEpMgmt_sessOK M h2 hQepFit hEp1 hEpD hU1 hQep es1 (.fst .v0)
      (isSomeE (.snd (.snd .v0))) (.pair (wrapOut .none) (.pair es1 w1)) _
      trivial trivial (by es_no_ops) ⟨hWrapNo _ trivial, trivial, trivial⟩
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => exprFitsW_isSomeE trivial)
      (fun ρ _ => ⟨hWrapFit _ ρ trivial, trivial, trivial⟩)
      (fun ρ hp => by dsimp only [es1]; eval_env_proj; exact hp.2.2.2.1)
      (fun ρ hp => by dsimp only [es1, w1]; eval_env_proj; exact ⟨hWrapNone ρ,
        hp.2.2.2.1.mono le_rfl (Nat.le_succ _) le_rfl (by bound_solve) hVpMono,
        hSendHk.hs_mono _ hp.2.2.2.2.1, hp.2.2.2.2.2⟩) ?_
    exact vSendRecordTail_sessOK M hk h1 h2 hEp1 hEpD hU2 hIdx1 hIdxMa hRec hSendHk false
      es2 (.fst .v1) (.fst (.snd .v1)) .none (.snd (.snd .v1)) es3 es4 (.fst .v3) (.fst (.snd .v3))
      wrapOut hWrapNo hWrapFit RPost hWrapNone hWrapSome (fun e => .pair e w3) (fun e => .pair e w4)
      (fun p => GsM epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK p.1.1 ∧ HsPost p.1.2.1 ∧ WinEpOK p.2)
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      (fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial, trivial⟩)
      (fun ρ hp => ⟨by
          have haux := hp.1.1.2.1
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ'⟩⟩⟩
          exact haux,
        by dsimp only [es2]; eval_env_proj; exact hp.1.1.2.2.2.2.1,
        hp.2.1, by eval_env_proj; exact hp.1.1.2.2.1⟩)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ => trivial) (fun _ _ _ h => ⟨h, trivial⟩)
      (fun e ρ1 hp hHs hEq hGs => ⟨hEq ▸ hGs, hHs, by dsimp only [w3]; eval_env_proj; exact hp.1.1.2.2.2.2.2⟩)
      (fun ρ1 hp => by dsimp only [es3]; eval_env_proj; exact hp.1.1.2.2.2.1)
      (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => ⟨h, trivial⟩)
      (fun e ρ2 hp hGs hHs => ⟨hGs, hHs, by dsimp only [w4]; eval_env_proj; exact hp.1.1.2.2.2.2.2⟩)
      (fun ρ2 hp => by eval_env_proj; exact hp.1.1.2.2.1)

/-- Shared polymorphic `.cr` arm `SessOK` for bucket `handle` dispatchers (`#57` & `#58`). -/
theorem bucketHandle_crArm_sessOK {vpT hsT qT rT : Ty SrcS} {L epCap idxCap maxAccCap used Breveal : ℕ}
    {AuxOK : auxT.denote → Prop} {HsPre HsPost : Den M hsT → Prop}
    {VpPre VpPost : Den M vpT → Prop} {RecOK : Den M cRecTy' → Prop}
    {PsOK : Den M ckaPsT' → Prop} {WinEpOK : Option ℕ → Prop}
    (hL : Fits w L) (hU1 : Fits w (used + 1)) (hVpMono : ∀ v, VpPre v → VpPost v)
    (hHsMono : ∀ h, HsPre h → HsPost h) {Γtail : List (Ty SrcS)}
    (vTup : Var Γtail (.prod (esTy vpT hsT) (.prod (.opt .nat) qT)))
    (revC : Comp OO I₁ (.bool :: Γtail) (.prod (.opt ckaPsT') hsT))
    (hRev : ∀ {P' : MEnv M auxT (.bool :: Γtail) → Prop},
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → let tup := (envTl ρ).get (mapVarAux M.fSort auxT vTup)
        AuxOK (ρ.get (auxVar M.fSort auxT (.bool :: Γtail))) ∧ HsPre tup.1.2.1 ∧
        GsM epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧
        VpPre (if envHd ρ then tup.1.1.1.2 else tup.1.1.1.1)) →
      SOk P' (lRC0 (cC M revC)) (fun _ y => HsPost y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) Breveal)
    (wrapOut : ∀ {Γ'}, Expr OO Γ' (.opt ckaPsT') → Expr OO Γ' rT)
    (hWrapNo : ∀ {Γ'} (e : Expr OO Γ' (.opt ckaPsT')), NO e → NO (wrapOut e))
    (hWrapFit : ∀ {Γ'} (e : Expr OO Γ' (.opt ckaPsT')) (ρ : MEnv M auxT Γ'), EFit M e ρ → EFit M (wrapOut e) ρ)
    (RPost : Den M rT → Prop)
    (hWrapNone : ∀ {Γ'} (ρ : MEnv M auxT Γ'), RPost ((cE M (wrapOut .none)).eval ρ))
    (hWrapSome : ∀ {Γ'} (e : Expr OO Γ' ckaPsT') (ρ : MEnv M auxT Γ'),
      PsOK ((cE M e).eval ρ) → RPost ((cE M (wrapOut (.some e))).eval ρ))
    {P : MEnv M auxT (.bool :: Γtail) → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w enc ρ → let tup := (envTl ρ).get (mapVarAux M.fSort auxT vTup)
      AuxOK (ρ.get (auxVar M.fSort auxT (.bool :: Γtail))) ∧
      GsM epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧ HsPre tup.1.2.1 ∧ WinEpOK tup.2.1) :
    let esT := esTy vpT hsT
    let es0 : Expr OO (.bool :: Γtail) esT := .fst (.var (.succ vTup))
    let w0 : Expr OO (.bool :: Γtail) (.opt .nat) := .fst (.snd (.var (.succ vTup)))
    let es1 : Expr OO (.prod (.opt ckaPsT') hsT :: .bool :: Γtail) esT := .fst (.var (.succ (.succ vTup)))
    let w1 : Expr OO (.prod (.opt ckaPsT') hsT :: .bool :: Γtail) (.opt .nat) := .fst (.snd (.var (.succ (.succ vTup))))
    let es2 : Expr OO (ckaPsT' :: .prod (.opt ckaPsT') hsT :: .bool :: Γtail) esT := .fst (.var (.succ (.succ (.succ vTup))))
    let w2 : Expr OO (ckaPsT' :: .prod (.opt ckaPsT') hsT :: .bool :: Γtail) (.opt .nat) := .fst (.snd (.var (.succ (.succ (.succ vTup)))))
    SOk P (lRC0 (cC M
      (.ite (orE (esAbort es0) (orE (cGsWin (esG es0)) (.not (cCorrAllowedPaperE L (esG es0) .v0))))
        (.ret (.pair (wrapOut .none) (.pair es0 w0)))
        (.bind revC (.caseOpt (.fst .v0)
          (.ret (.pair (wrapOut .none) (.pair (esMk (esG es1) (.snd .v0) (.bool true)) w1)))
          (.ret (.pair (wrapOut (.some .v0))
            (.pair (esMk (cAfterCorrE L (esG es2) .v2) (.snd .v1) (esAbort es2)) w2))))))))
      (fun _ y => RPost y.1 ∧ GsM epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1.1 ∧
        HsPost y.2.1.2.1 ∧ WinEpOK y.2.2) Breveal := by
  intro esT es0 w0 es1 w1 es2 w2
  have hMono0 : ∀ s, GsM epCap idxCap maxAccCap used VpPre RecOK s →
      GsM epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (by bound_solve) hVpMono
  refine iteCorrAllowed_sessOK M hL es0 .v0 (.pair (wrapOut .none) (.pair es0 w0)) _
    trivial trivial ⟨hWrapNo _ trivial, trivial, trivial⟩ (fun _ _ => trivial) (fun _ _ => trivial)
    (fun ρ _ _ => ⟨hWrapFit _ ρ trivial, trivial, trivial⟩)
    (fun ρ hp hρ => by have h := hPre ρ hp hρ; dsimp only [es0, w0]; eval_env_proj
                       exact ⟨hWrapNone ρ, hMono0 _ h.2.1, hHsMono _ h.2.2.1, h.2.2.2⟩) ?_
  refine sessOK_le (Nat.add_zero Breveal).le ?_
  paux_bind M, (fun ρ y => HsPost y.2 ∧ (∀ ps, y.1 = some ps → PsOK ps) ∧
    GsM epCap idxCap maxAccCap used VpPre RecOK ((envTl ρ).get (mapVarAux M.fSort auxT vTup)).1.1 ∧
    WinEpOK ((envTl ρ).get (mapVarAux M.fSort auxT vTup)).2.1)
  · have hR := hRev (P' := fun ρ => (P ρ ∧ True) ∧ EnvFitsW w enc ρ) fun ρ hp _ =>
      let h := hPre ρ hp.1.1 hp.2; ⟨h.1, h.2.2.1, h.2.1, h.2.1.vpP (envHd ρ)⟩
    exact ⟨fun ρ hp hρ => hR.fits ρ ⟨hp, hρ⟩ hρ, fun ρ hp hρ y hy =>
      let h := hPre ρ hp.1 hρ; let hq := hR.post ρ ⟨hp, hρ⟩ hρ y hy; ⟨hq.1, hq.2, h.2.1, h.2.2.2⟩,
      fun ρ hp hρ => hR.dyn ρ ⟨hp, hρ⟩ hρ⟩
  · paux_opt_fst M, (fun ρ ps => (envHd ρ).1 = some ps)
    · paux_ret0 M, exact ⟨hWrapNo _ trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
        exact fun ρ _ _ => ⟨hWrapFit _ ρ trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
        (intro ρ hp _; dsimp only [es1, w1]; eval_env_proj
         exact ⟨hWrapNone ρ, hMono0 _ hp.1.2.2.2.1, hp.1.2.1, hp.1.2.2.2.2⟩)
    · paux_ret0 M, exact ⟨hWrapNo _ trivial, ⟨exprOps_false_cAfterCorrE L trivial trivial, trivial, trivial⟩, trivial⟩,
        (intro ρ hp _; exact ⟨hWrapFit _ ρ trivial, ⟨exprFitsW_cAfterCorrE M L hL hU1 (esG es2) .v2 _
          (by dsimp only [es2]; eval_env_proj; exact hp.1.2.2.2.1) trivial trivial, trivial, trivial⟩, trivial⟩),
        (intro ρ hp _; exact ⟨hWrapSome .v0 ρ (by eval_env_proj; exact hp.1.2.2.1 (envHd ρ) hp.2),
          (gsOK_cAfterCorrE M L (esG es2) .v2 _ (by dsimp only [es2]; eval_env_proj; exact hp.1.2.2.2.1)).mono
            le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ _) hVpMono,
          by eval_env_proj; exact hp.1.2.1, by dsimp only [w2]; eval_env_proj; exact hp.1.2.2.2.2⟩)

end SendImpl

end EngineSend

/-! ## §5. `#57` (`B_cka_u`) 6-Arm `handle` Dispatcher (`redCKAAuthDFPaperBucketProgGen`) -/

section BucketHandle

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}

local notation "lRC" => liftReC C K Dh encPt encT decT lam
local macro "SOkU" P:term:arg c:term:arg Q:term:arg B:term:arg : term =>
  `(SessOK w (aEnc ℓ Pt) A Wd $P $c $Q $B)
local notation "NO" => ExprOps (fun _ => False)
local notation "cE" => compilePureAuxExpr
local notation "cC" => compilePureAuxComp
local notation "ckaT_u" f:arg ℓ':arg Pt':arg =>
  f (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt') (BitVec 256) Pt' Pt'
    (BitVec 256) (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ')
    (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
local notation "ckaM" idOf:arg B0:arg =>
  ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "ckaOps" idOf:arg B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
set_option quotPrecheck false in
local notation "ckaEnv" Γ:arg =>
  Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)
set_option quotPrecheck false in
local notation "ckaDen" ty:arg => (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ty).denote

abbrev ckaDFQueryTy (ℓ : ℕ) (Pt : Type) : Ty (ckaSrcSig ℓ Pt) := (ckaT_u ckaSMCodecDF ℓ Pt).Q

set_option quotPrecheck false in
local notation "RecvArmOK" idOf:arg B0:arg epCap:arg idxCap:arg maxAccCap:arg used:arg
    VpPre:arg VpPost:arg HsOK:arg RecOK:arg RrOK:arg Qquery:arg xTy:arg qWrap:arg armFn:arg Barm:arg =>
  ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))} (esE : Expr (ckaOps idOf B0) Γ' ckaEsTy)
    (xE : Expr (ckaOps idOf B0) Γ' xTy) {P' : ckaEnv Γ' → Prop}, NO esE → NO xE →
    (∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let M := ckaM idOf B0
      ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK ((cE M esE).eval ρ).1 ∧
      HsOK ((cE M esE).eval ρ).2.1 ∧ Qquery (qWrap ((cE M xE).eval ρ)) ∧
      exprFitsW w (aEnc ℓ Pt) (cE M esE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (cE M xE) ρ) →
    let M := ckaM idOf B0
    SOkU P' (lRC (ckaTargetIface ℓ Pt) hw0 (cC M (armFn esE xE)))
      (fun _ y => (∀ rr, y.1 = some rr → RrOK rr) ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧
        HsOK y.2.2.1) Barm

set_option quotPrecheck false in
local notation "BucketRPost" CtOK:arg RrOK:arg PsOK:arg r:arg =>
  match r with
  | .inl (.inl (.inl (.inl (.inl ct?)))) => ∀ hc, ct? = some hc → CtOK hc
  | .inl (.inl (.inl (.inl (.inr ct?)))) => ct? = none
  | .inl (.inl (.inl (.inr rr?))) => ∀ rr, rr? = some rr → RrOK rr
  | .inl (.inl (.inr rr?)) => ∀ rr, rr? = some rr → RrOK rr
  | .inl (.inr ps?) => ∀ ps, ps? = some ps → PsOK ps
  | .inr rr? => ∀ rr, rr? = some rr → RrOK rr

local macro "paux_sum_id " m:term "," qe:term "," qa:term "," qb:term "," hscrut:tactic : tactic =>
  `(tactic| (
    refine sessOK_le (Nat.zero_add _).le ?_
    paux_caseSum $m, $qe, $qa, $qb, (fun _ _ _ h => h), (fun _ _ _ h => h)
    · paux_noOps $m; es_no_ops; exact fun _ _ _ => trivial; $hscrut))

local macro "paux_del_arm " hp:ident "," m:term "," qa:term "," Barm:term "," Bmax:term ","
    hLe:tactic "," hArm:term "," esV:term "," hTup:term "," hFitRet:tactic : tactic =>
  `(tactic| (
    refine sessOK_le (show $Barm + 0 ≤ $Bmax by skip; $hLe) ?_
    paux_bind $m, $qa
    · refine $hArm (.fst $esV) Expr.v0 (by es_no_ops) (by es_no_ops) fun ρ $hp _ => ?_
      refine ⟨?_, by eval_env_proj; exact ($hTup).2.1, by eval_env_proj; exact ($hTup).2.2,
        by eval_env_proj; exact ($hp).2, trivial, trivial⟩
      have haux := ($hTup).1.2; rw [eng_get_auxVar_cons, eng_get_auxVar_cons] at haux; eval_env_proj; exact haux
    · paux_ret0 $m, es_no_ops, $hFitRet, (intro ρ hp _; eval_env_proj; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩)))

theorem redCKAAuthDFPaperBucketProgGen_handle_sessOK (idOf : Party → IdentityKey)
    {B0 L B Δcka Δbucket qep maxSkip epCap idxCap maxAccCap used : ℕ} (tL : Option ℕ) (par : Bool)
    {Qquery : ckaDen (ckaDFQueryTy ℓ Pt) → Prop} {HsOK VpPre VpMid VpPost MsgOK CtOK RecOK}
    {RrOK : ckaDen (ckaT_u ckaRrTy ℓ Pt) → Prop} {PsOK : ckaDen (ckaT_u ckaPsTy ℓ Pt) → Prop}
    {BstartSend BfsSend BdefE Breveal Bdl Bij Bdf : ℕ}
    (hFit : EngineWordFit w L (2 + Δcka) qep maxSkip 0 0 epCap idxCap maxAccCap (used + 2))
    (hQep : qep ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap) (hVpMono : ∀ v, VpPre v → VpPost v)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hTrMsg : ∀ x, Qquery (.inl (.inl (.inl (.inl (.inl x))))) →
      ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.base .msg)) x.2.1 → MsgOK x.2.1)
    (hHk : SendHooksSOK (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (enc := aEnc ℓ Pt)
      (ckaM idOf B0) (hooksCKABucketParPaperC B Δcka Δbucket tL par)
      (fun aux => aux = (idOf .A, idOf .B)) HsOK
      (GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hReveal : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (ckaOps idOf B0) Γ' ckaHsTy)
      (ctxE : Expr (ckaOps idOf B0) Γ' (cGsTy ckaVpTy)) (pE : Expr (ckaOps idOf B0) Γ' .bool)
      (vpE : Expr (ckaOps idOf B0) Γ' ckaVpTy) {P' : ckaEnv Γ' → Prop},
      (NO hE ∧ NO ctxE ∧ NO pE ∧ NO vpE) →
      (∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let M := ckaM idOf B0
        ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B) ∧
        HsOK ((cE M hE).eval ρ) ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK ((cE M ctxE).eval ρ) ∧
        VpPre ((cE M vpE).eval ρ) ∧
        exprFitsW w (aEnc ℓ Pt) (cE M hE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (cE M ctxE) ρ ∧
        exprFitsW w (aEnc ℓ Pt) (cE M pE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (cE M vpE) ρ) →
      let M := ckaM idOf B0
      SOkU P' (lRC (ckaTargetIface ℓ Pt) hw0 (cC M
        ((hooksCKABucketParPaperC B Δcka Δbucket tL par).reveal hE ctxE pE vpE)))
        (fun _ y => HsOK y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) Breveal)
    (hDl : RecvArmOK idOf B0 epCap idxCap maxAccCap used VpPre VpPost HsOK RecOK RrOK Qquery
      (.prod .bool (ckaT_u ckaHdrCtTy ℓ Pt)) (fun v => .inl (.inl (.inl (.inr v))))
      (deliverEC (hooksCKABucketParPaperC B Δcka Δbucket tL par) L maxSkip (bucketParPaperAuthCfgEC Δbucket tL par)) Bdl)
    (hIj : RecvArmOK idOf B0 epCap idxCap maxAccCap used VpPre VpPost HsOK RecOK RrOK Qquery
      (.prod .bool (ckaT_u ckaHdrCtTy ℓ Pt)) (fun v => .inl (.inl (.inr v)))
      (injectEC (hooksCKABucketParPaperC B Δcka Δbucket tL par) L (2 + Δcka) qep (bucketParPaperAuthCfgEC Δbucket tL par)) Bij)
    (hDf : RecvArmOK idOf B0 epCap idxCap maxAccCap used VpPre VpPost HsOK RecOK RrOK Qquery
      (.prod .bool (.prod (ckaT_u ckaHdrCtTy ℓ Pt) (ckaT_u ckaHdrCtTy ℓ Pt))) Sum.inr
      (deliverForgeEC (hooksCKABucketParPaperC B Δcka Δbucket tL par) L (2 + Δcka) qep (bucketParPaperAuthCfgEC Δbucket tL par)) Bdf)
    {P : ckaEnv [ckaBucketEsTy, ckaDFQueryTy ℓ Pt] → Prop}
    (hPre : ∀ ρ, P ρ → ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        [ckaBucketEsTy, ckaDFQueryTy ℓ Pt]) = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK (envHd ρ).1.1 ∧
      HsOK (envHd ρ).1.2.1 ∧ Qquery (envHd (envTl ρ))) :
    let R : CostedReduction (ckaOps idOf B0) (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par
    let M := ckaM idOf B0
    SOkU P (lRC (ckaTargetIface ℓ Pt) hw0 (cC M R.handle))
      (fun _ y => BucketRPost CtOK RrOK PsOK y.1 ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1.1 ∧
        HsOK y.2.1.2.1)
      (max (max (max (max (BstartSend + max BdefE BfsSend) Bdl) Bij) Breveal) Bdf) := by
  intro R M
  let Bmax := max (max (max (max (BstartSend + max BdefE BfsSend) Bdl) Bij) Breveal) Bdf
  dsimp only [R, redCKAAuthDFPaperBucketProgGen]
  refine sessOK_le (Nat.zero_add Bmax).le ?_
  paux_bind M, (fun ρ tup =>
    (Qquery tup.2.2 ∧ ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      [ckaBucketEsTy, ckaDFQueryTy ℓ Pt]) = (idOf .A, idOf .B)) ∧
    GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧ HsOK tup.1.2.1)
  · paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, trivial, trivial⟩,
      (intro ρ hp _; have h := hPre ρ hp; eval_env_proj; exact ⟨⟨h.2.2.2, h.1⟩, h.2.1, h.2.2.1⟩)
  · paux_sum_id M, (fun _ q0 => Qquery q0), (fun _ qb => Qquery (.inl qb)), (fun _ xdf => Qquery (.inr xdf)),
      (intro ρ hp _; eval_env_proj; exact hp.2.1.1)
    · paux_sum_id M, (fun _ qb => Qquery (.inl qb)), (fun _ q4 => Qquery (.inl (.inl q4))),
        (fun _ p0 => Qquery (.inl (.inr p0))), (intro ρ hp _; eval_env_proj; exact hp.2)
      · paux_sum_id M, (fun _ q4 => Qquery (.inl (.inl q4))), (fun _ q3 => Qquery (.inl (.inl (.inl q3)))),
          (fun _ xij => Qquery (.inl (.inl (.inr xij)))), (intro ρ hp _; eval_env_proj; exact hp.2)
        · paux_sum_id M, (fun _ q3 => Qquery (.inl (.inl (.inl q3)))),
            (fun _ q2 => Qquery (.inl (.inl (.inl (.inl q2))))), (fun _ xdl => Qquery (.inl (.inl (.inl (.inr xdl))))),
            (intro ρ hp _; eval_env_proj; exact hp.2)
          · paux_sum_id M, (fun _ q2 => Qquery (.inl (.inl (.inl (.inl q2))))),
              (fun _ xtr => Qquery (.inl (.inl (.inl (.inl (.inl xtr)))))),
              (fun _ xch => Qquery (.inl (.inl (.inl (.inl (.inr xch)))))),
              (intro ρ hp _; eval_env_proj; exact hp.2)
            · refine (bucketHandle_trArm_sessOK (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
                (hw0 := hw0) (enc := aEnc ℓ Pt) M (hooksCKABucketParPaperC B Δcka Δbucket tL par)
                (L := L) (Δ := 2 + Δcka) (qep := qep) (epCap := epCap) (idxCap := idxCap)
                (maxAccCap := maxAccCap) (used := used) (WinEpOK := fun _ => True)
                (eng_fits_mono (by omega) hFit.fit2) hFit.fit2
                (eng_fits_mono (by omega) hFit.fitQep1)
                (eng_fits_mono (by omega) hFit.fitEpDelta)
                (eng_fits_mono (by omega) hFit.fitEpDelta)
                (eng_fits_mono (by omega) hFit.fitUsed1)
                (eng_fits_mono (by omega) hFit.fitUsed1)
                (eng_fits_mono (by omega) hFit.fitIdx1) hQep hIdxMa hRec hHk.toStep
                (vTup := .succ (.succ (.succ (.succ .zero))))
                (wrapOut := fun e => .inl (.inl (.inl (.inl (.inl e)))))
                (fun _ h => by simpa [ExprOps] using h)
                (fun _ _ h => by simpa [compilePureAuxExpr, exprFitsW] using h)
                (RPost := fun r => BucketRPost CtOK RrOK PsOK r)
                (fun _ _ h => by cases h) (fun _ _ hct _ h => by cases Option.some.inj h; exact hct)
                (fun ρ hp hρ => by
                  rcases ρ with _ | ⟨x, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
                  exact ⟨hp.1.1.1.1.1.2.1.2, hTrMsg x hp.2 hρ.1.2.1, hp.1.1.1.1.1.2.2.1,
                    hp.1.1.1.1.1.2.2.2, trivial⟩)).conseq
                (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (by dsimp only [Bmax]; omega)
            · refine sessOK_le (Nat.zero_le Bmax) ?_
              paux_ret0 M, es_no_ops, exact fun _ _ _ => ⟨trivial, trivial, trivial⟩,
                (intro ρ hp _; eval_env_proj; exact ⟨trivial,
                  hp.1.1.1.1.1.2.2.1.mono le_rfl (Nat.le_succ _) le_rfl (by omega) hVpMono,
                  hp.1.1.1.1.1.2.2.2⟩)
          · paux_del_arm hp, M, (fun _ y => (∀ rr, y.1 = some rr → RrOK rr) ∧
              GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧ HsOK y.2.2.1),
              Bdl, Bmax, (dsimp only [Bmax]; omega), hDl, Expr.v4, hp.1.1.1.1.2, exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
        · paux_del_arm hp, M, (fun _ y => (∀ rr, y.1 = some rr → RrOK rr) ∧
            GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧ HsOK y.2.2.1),
            Bij, Bmax, (dsimp only [Bmax]; omega), hIj, Expr.v3, hp.1.1.1.2,
            (intro _ _ _; exact ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, by split <;> exact trivial⟩⟩)
      · refine (bucketHandle_crArm_sessOK (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
          (hw0 := hw0) (enc := aEnc ℓ Pt) M (L := L) (epCap := epCap) (idxCap := idxCap)
          (maxAccCap := maxAccCap) (used := used) (Breveal := Breveal) (rT := (ckaT_u ckaSMCodecDF ℓ Pt).R)
          (AuxOK := fun aux => aux = (idOf .A, idOf .B)) (HsPre := HsOK) (HsPost := HsOK)
          (VpPre := VpPre) (VpPost := VpPost) (RecOK := RecOK) (PsOK := PsOK) (WinEpOK := fun _ => True)
          (eng_fits_mono (by omega) hFit.fitL1) (eng_fits_mono (by omega) hFit.fitUsed1)
          hVpMono (fun _ h => h) (vTup := .succ .zero)
          (revC := (hooksCKABucketParPaperC B Δcka Δbucket tL par).reveal (esH (.fst Expr.v2))
            (esG (.fst Expr.v2)) Expr.v0 (pGet (cGsSt (esG (.fst Expr.v2))) Expr.v0))
          (fun hRevPre => hReveal (esH (.fst Expr.v2)) (esG (.fst Expr.v2)) Expr.v0
            (pGet (cGsSt (esG (.fst Expr.v2))) Expr.v0) ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops⟩
            fun ρ hp hρ => by
              have h := hRevPre ρ hp hρ
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
              simp only [mapVarAux, eng_env_get_zero, eng_env_get_succ, eng_envHd_cons, eng_envTl_cons] at h
              exact ⟨h.1, by eval_env_proj; exact h.2.1, by eval_env_proj; exact h.2.2.1,
                by eval_env_proj; exact h.2.2.2,
                by dsimp only [esH, compilePureAuxExpr, exprFitsW]; trivial,
                by dsimp only [esG, compilePureAuxExpr, exprFitsW]; trivial,
                trivial, exprFitsW_pGet trivial trivial⟩)
          (wrapOut := fun e => .inl (.inr e)) (fun _ h => by dsimp only [ExprOps]; exact h)
          (fun _ _ h => by dsimp only [compilePureAuxExpr, exprFitsW]; exact h)
          (RPost := fun r => BucketRPost CtOK RrOK PsOK r)
          (fun _ _ h => by cases h) (fun _ _ hps _ h => by cases Option.some.inj h; exact hps)
          (fun ρ hp _ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
            exact ⟨hp.1.1.2.1.2, hp.1.1.2.2.1, hp.1.1.2.2.2, trivial⟩)).conseq
          (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (by dsimp only [Bmax]; omega)
    · paux_del_arm hp, M, (fun _ y => (∀ rr, y.1 = some rr → RrOK rr) ∧
        GsOK (fSortCKA ℓ Pt) epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1 ∧ HsOK y.2.2.1),
        Bdf, Bmax, (dsimp only [Bmax]; omega), hDf, Expr.v1, hp.1.2,
        (intro _ _ _; exact ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, by split <;> exact trivial⟩⟩)

end BucketHandle

end Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
