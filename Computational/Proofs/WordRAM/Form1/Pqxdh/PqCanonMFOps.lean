/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompOpsBLemmas
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK

/-!
# Closed `pqMFOpB` / `pqAuthMFOpB` Op Filters for Canonicalized Hoisted PQXDH Reductions (`PqCanonMFOps`, L5)

Untrusted, proofs only (`Computational/Proofs/`). Provides:
1. Boolean op-filter bridge (`redOpsB_of_sites`, `redOps2B_of_sites`) between
   `CompCompileOpsOn.compOpsB` and `SitesBudgetV.compOpsB`.
2. Closed `redOpsB pqMFOpB` / `redOps2B pqMFOpB` for the 3 hoisted `KeyInd` programs and
   `redOpsB pqAuthMFOpB` / `redOps2B pqAuthMFOpB` for hoisted `Auth` `sig`/`gdh`/`shcr`.
3. Canonical normalizer invariance (`canon*C_pqAuthMFOpB`, `redOps*_canon*_pqAuthMFOpB`)
   and `canonKiShcrHR2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

open OracleSpec
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig TwoStageCostedReduction
  Ty Var pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp mapExpr mapOpExpr tlAuthPrim
  tlAuthSigDdh tlPrimKeyInd tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlInsertAtPathC
  avlKvE avlRootE avlSearchB192C avlSearchPair32C avlShapeE avlTy orBoolE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt2 runAt3
  runAt4 runAt5 runAt6 shcrLiftLegArmK shcrRoArmK roShadowQueryC shcrRoListAtomicE wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  gdhLift1Key liftGdhAtomic roParsedPostPosShadowAtomicC roParsedShadowAtomicC
  roRawFallbackShadowAtomicC runAt1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrAccArmPostKH shcrInitArmPostKH shcrInitArmPreKH shcrKindHandlePostCH shcrKindHandlePreCH
   shcrKindResumeCH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (gdh1KeyKindInitC gdhKindRoArm initParams1KeyKindC liftSigDdhNoFgArm liftSigDdhSessArm
   shcr1KeyKindBaseInit shcr1KeyKindInitC sig1KeyKindBaseInit sig1KeyKindInitC sigKindRoArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindFinishCH gdh1KeyKindHandleCH
   gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH gdhKindInitiateSessLegH
   shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcrKeyInd1KeyKindAtomicProgH sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH
   sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH sigKindInitiateSessLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  liftExpr1 liftExpr2 roBaseShadowArmC roRootBaseShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (liftAuthPrim1 shcrAuth1KeyKindProgH shcrBaseArmC shcrKindHandlePostC shcrKindHandlePreC
   shcrKindInitC shcrKindResumeC syncShcrShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindFinish
  a1g2KindInit a1gHaltGuard2E a1gWrapCoreArm a1sCaseAPa2AtomicE a1sDelegateCoreArm a1sIsFrozenE
  a1sPutSimSigBE a1sSimAtomicE a1sWrapNonSendArm auxFgCtrE auxFgRootCtrE auxFgRootSessE
  auxFgSessE auxSessSliceE fgCoreArm_corrupt fgCoreArm_genOPK fgCoreArm_initPrin fgCoreArm_recv
  fgCoreArm_registerKey fgCoreArm_revealDh fgCoreArm_roQuery fgRecvShadowB liftCs0 liftCs1
  liftGdh0 liftGdh1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindHandleH a1g2KindProgH a1gGenSpk2LegCH a1s2KindHandleH a1s2KindProgH a1sArm_sendH
   fgCoreArm_genSPKH fgCoreArm_roRootQueryH fgCoreArm_sendH fgSend2ShadowCH roRootBoth32E)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB exprOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind compOpsB_caseSum
  compOpsB_iteD compOpsB_rename exprOpsB_rename)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqLitK pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit (compOpsB_dispatch)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths PBT canonAuthPTagQuery
  canonAuthPrimC canonAuthPrimR canonAuthPrimR2 canonAuthSigDdhC canonPrfHmacC canonPrfHmacR
  canonPrfMkC canonPrfMkR canonSaltE castPB_exprOpsB mapQueryComp_compOpsB tightWidths
  widenAeadDom widenDmkDom widenPBE widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2)

/-! ## 1. Equivalence between `CompCompileOpsOn.compOpsB` and `SitesBudgetV.compOpsB` -/

section OpsBridge

private abbrev sExprOpsB {S_sig : Sig} {O : Ops S_sig} :=
  @Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB S_sig O

private abbrev sCompOpsB {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} :=
  @Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB S_sig O ι T I

private noncomputable def exprOpsRec {S_sig : Sig} {O : Ops S_sig} (p : O.Op → Bool)
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (e : Expr O Γ t) : Bool :=
  @Expr.rec S_sig O (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ a b c => a && b && c)
    (fun _ _ a b => a && b) (fun _ a => a) (fun _ a => a)
    (fun _ a => a) (fun _ a => a) true (fun _ a => a)
    (fun _ _ _ a b c => a && b && c) (fun _ _ _ a b c => a && b && c)
    (fun _ _ a b => a && b) (fun o _ a => p o && a)
    true (fun _ _ a b => a && b) (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ _ a b c => a && b && c)
    (fun _ a => a) (fun _ _ a b => a && b) (fun _ _ _ a b c => a && b && c)
    Γ t e

private noncomputable def compOpsRec {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (p : O.Op → Bool) {Γ : List (Ty S_sig)} {t : Ty S_sig}
    (c : Comp O I Γ t) : Bool :=
  @Comp.rec S_sig ι T O I (fun _ _ _ => Bool)
    (fun e => exprOpsRec p e)
    (fun _ _ a b => a && b)
    (fun b _ _ c d => exprOpsRec p b && c && d)
    (fun e _ _ n s => exprOpsRec p e && n && s)
    (fun e _ _ l r => exprOpsRec p e && l && r)
    (fun _ e => exprOpsRec p e)
    (fun _ e => exprOpsRec p e)
    (fun _ e _ b => exprOpsRec p e && b)
    (fun _ e _ b => exprOpsRec p e && b)
    (fun _ e _ b => exprOpsRec p e && b)
    (fun _ e _ b => exprOpsRec p e && b)
    (fun _ l _ mk q => exprOpsRec p l && q && exprOpsRec p mk)
    (fun _ l z _ f => exprOpsRec p l && exprOpsRec p z && f)
    Γ t c

private theorem sExprOpsB_eq_rec {S_sig : Sig} {O : Ops S_sig} (p : O.Op → Bool)
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (e : Expr O Γ t) :
    sExprOpsB p e = exprOpsRec p e := by
  induction e <;> simp only [sExprOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB,
    exprOpsRec, *]

private theorem sCompOpsB_eq_rec {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (p : O.Op → Bool) {Γ : List (Ty S_sig)} {t : Ty S_sig}
    (c : Comp O I Γ t) :
    sCompOpsB p c = compOpsRec p c := by
  induction c <;> simp only [sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    compOpsRec, sExprOpsB_eq_rec, *]

private theorem sExprOpsB_of_rec {S_sig : Sig} {O : Ops S_sig} {p : O.Op → Bool}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} {e : Expr O Γ t} (h : exprOpsRec p e = true) :
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB p e = true :=
  (sExprOpsB_eq_rec p e).trans h

private theorem sCompOpsB_of_rec {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {p : O.Op → Bool} {Γ : List (Ty S_sig)} {t : Ty S_sig}
    {c : Comp O I Γ t} (h : compOpsRec p c = true) :
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p c = true :=
  (sCompOpsB_eq_rec p c).trans h

private theorem exprOpsB_eq_sites {S_sig : Sig} {O : Ops S_sig} (p : O.Op → Bool)
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (e : Expr O Γ t) :
    exprOpsB p e = sExprOpsB p e := by
  induction e <;>
    simp_all [exprOpsB, sExprOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB,
      Bool.and_assoc]

private theorem compOpsB_eq_sites {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (p : O.Op → Bool) {Γ : List (Ty S_sig)} {t : Ty S_sig}
    (c : Comp O I Γ t) :
    compOpsB p c = sCompOpsB p c := by
  induction c <;>
    simp_all [compOpsB, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      exprOpsB_eq_sites, Bool.and_assoc]

theorem redOpsB_of_sites {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig} {p : O.Op → Bool}
    {R : CostedReduction O I G Cd rIn aIn aOut out}
    (h1 : Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p R.init = true)
    (h2 : Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p R.handle = true)
    (h3 : Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p R.finish = true) :
    redOpsB p R = true := by
  unfold redOpsB
  simp only [compOpsB_eq_sites, sCompOpsB, h1, h2, h3, Bool.and_self]

theorem redOps2B_of_sites {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut ch rIn2 out : Ty S_sig} {p : O.Op → Bool}
    {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out}
    (h1 : Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p R.init = true)
    (h2 : Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p R.handlePre = true)
    (h3 : Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p R.chDone = true)
    (h4 : Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p R.resume = true)
    (h5 : Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p R.handlePost = true)
    (h6 : Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB p R.finish = true) :
    redOps2B p R = true := by
  unfold redOps2B
  simp only [compOpsB_eq_sites, sCompOpsB, h1, h2, h3, h4, h5, h6, Bool.and_self]

end OpsBridge

local macro "ops_rfl" : tactic =>
  `(tactic| first
    | exact sCompOpsB_of_rec (by as_aux_lemma => kernel_rfl)
    | exact sExprOpsB_of_rec (by as_aux_lemma => kernel_rfl)
    | (as_aux_lemma => kernel_rfl))

/-! ## 2. Factoring helpers for `LegacyCosted.pqxdhOps` lifts -/

section LegacyLiftHelpers

private theorem sCompOpsB_caseOpt {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {p : O.Op → Bool} {Γ : List (Ty S_sig)} {a b : Ty S_sig}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ b} {s : Comp O I (a :: Γ) b}
    (he : sExprOpsB p e = true) (hn : sCompOpsB p n = true) (hs : sCompOpsB p s = true) :
    sCompOpsB p (.caseOpt e n s) = true := by
  simp [sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB, he, hn, hs]

private def legacyLitMFB : pqxdhOps.Op → Bool
  | .inl (.lit _ v) => decide (v.length ≤ pqLitK)
  | _ => true

private theorem exprOpsB_mapOpExpr_pqMF (o : pqxdhOps.Op) {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) :
    sExprOpsB pqMFOpB (mapOpExpr o a) = (legacyLitMFB o && sExprOpsB pqMFOpB a) := by
  rcases o with o | o <;> cases o <;> rfl

private theorem exprOpsB_mapOpExpr_pqAuthMF (o : pqxdhOps.Op) {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) :
    sExprOpsB pqAuthMFOpB (mapOpExpr o a) = (legacyLitMFB o && sExprOpsB pqAuthMFOpB a) := by
  rcases o with o | o <;> cases o <;> first
    | rfl
    | (dsimp [mapOpExpr, sExprOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB,
         pqAuthMFOpB, pqMFOpB, Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthExtraOpB,
         legacyLitMFB]
       simp only [Bool.or_false]; rfl)

private theorem exprOpsB_mapExpr_pqMF {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) :
    sExprOpsB pqMFOpB (mapExpr e) = sExprOpsB legacyLitMFB e := by
  induction e <;>
    simp [mapExpr, sExprOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB,
      exprOpsB_mapOpExpr_pqMF, *]

private theorem exprOpsB_mapExpr_pqAuthMF {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) :
    sExprOpsB pqAuthMFOpB (mapExpr e) = sExprOpsB legacyLitMFB e := by
  induction e <;>
    simp [mapExpr, sExprOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB,
      exprOpsB_mapOpExpr_pqAuthMF, *]

private theorem compOpsB_mapComp_tlPrimKeyInd_pqMF :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      sCompOpsB legacyLitMFB c = true →
      sCompOpsB pqMFOpB (mapComp tlPrimKeyInd c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    have he := (exprOpsB_mapExpr_pqMF e).trans h
    cases g <;> first | exact he | rfl
  | _ =>
    simp_all [mapComp, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      exprOpsB_mapExpr_pqMF]

private theorem compOpsB_mapComp_tlSigDdhKeyInd_pqMF :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t),
      sCompOpsB legacyLitMFB c = true →
      sCompOpsB pqMFOpB (mapComp tlSigDdhKeyInd c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    have he := (exprOpsB_mapExpr_pqMF e).trans h
    rcases g with g | (m | _)
    · cases g <;> first | exact he | rfl
    · exact he
    · exact he
  | _ =>
    simp_all [mapComp, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      exprOpsB_mapExpr_pqMF]

private theorem compOpsB_mapComp_tlAuthPrim_pqAuthMF :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      sCompOpsB legacyLitMFB c = true →
      sCompOpsB pqAuthMFOpB (mapComp tlAuthPrim c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    have hq : sCompOpsB pqAuthMFOpB (tlAuthPrim.mapQuery g (mapExpr e)) =
        sExprOpsB pqAuthMFOpB (mapExpr e) := by cases g <;> rfl
    exact hq.trans ((exprOpsB_mapExpr_pqAuthMF e).trans h)
  | _ =>
    simp_all [mapComp, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      exprOpsB_mapExpr_pqAuthMF]

private theorem compOpsB_mapComp_tlAuthSigDdh_pqAuthMF :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t),
      sCompOpsB legacyLitMFB c = true →
      sCompOpsB pqAuthMFOpB (mapComp tlAuthSigDdh c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => intro _; cases s <;> rfl
  | query g e =>
    intro h
    have hq : sCompOpsB pqAuthMFOpB (tlAuthSigDdh.mapQuery g (mapExpr e)) =
        sExprOpsB pqAuthMFOpB (mapExpr e) := by
      rcases g with g | (m | _)
      · cases g <;> rfl
      · rfl
      · rfl
    exact hq.trans ((exprOpsB_mapExpr_pqAuthMF e).trans h)
  | _ =>
    simp_all [mapComp, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      exprOpsB_mapExpr_pqAuthMF]

private theorem compOpsB_liftGdhComp_legacy :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t),
      sCompOpsB legacyLitMFB (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c) =
        sCompOpsB legacyLitMFB c := by
  intro Γ t c
  induction c with
  | query g e => rcases g with g | _ <;> rfl
  | _ => simp_all [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp,
      sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB]

private theorem compOpsB_liftGdhToSigDdh_legacy :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig}
      (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t),
      sCompOpsB legacyLitMFB (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh c) =
        sCompOpsB legacyLitMFB c := by
  intro Γ t c
  induction c with
  | query g e => rcases g with g | _ <;> rfl
  | _ => simp_all [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh,
      sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB]

private theorem compOpsB_runAt1 {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {c : Comp pqAtomicOps I [A] R}
    (ha : sExprOpsB p aE = true) (hc : sCompOpsB p c = true) :
    sCompOpsB p (runAt1 aE c) = true := by
  simp [runAt1, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    compOpsB_rename, ha, hc]

private theorem compOpsB_runAt2 {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {c : Comp pqAtomicOps I [A, B] R}
    (ha : sExprOpsB p aE = true) (hb : sExprOpsB p bE = true) (hc : sCompOpsB p c = true) :
    sCompOpsB p (runAt2 aE bE c) = true := by
  simp [runAt2, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    exprOpsB_rename, compOpsB_rename, ha, hb, hc]

private theorem compOpsB_runAt3 {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {c : Comp pqAtomicOps I [A, B, C] R}
    (ha : sExprOpsB p aE = true) (hb : sExprOpsB p bE = true) (hcE : sExprOpsB p cE = true)
    (hc : sCompOpsB p c = true) :
    sCompOpsB p (runAt3 aE bE cE c) = true := by
  simp [runAt3, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    exprOpsB_rename, compOpsB_rename, ha, hb, hcE, hc]

private theorem compOpsB_runAt4 {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ D} {c : Comp pqAtomicOps I [A, B, C, D] R}
    (ha : sExprOpsB p aE = true) (hb : sExprOpsB p bE = true) (hcE : sExprOpsB p cE = true)
    (hd : sExprOpsB p dE = true) (hc : sCompOpsB p c = true) :
    sCompOpsB p (runAt4 aE bE cE dE c) = true := by
  simp [runAt4, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    exprOpsB_rename, compOpsB_rename, ha, hb, hcE, hd, hc]

private theorem compOpsB_runAt5 {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ D} {eE : Expr pqAtomicOps Γ E}
    {c : Comp pqAtomicOps I [A, B, C, D, E] R}
    (ha : sExprOpsB p aE = true) (hb : sExprOpsB p bE = true) (hcE : sExprOpsB p cE = true)
    (hd : sExprOpsB p dE = true) (he : sExprOpsB p eE = true) (hc : sCompOpsB p c = true) :
    sCompOpsB p (runAt5 aE bE cE dE eE c) = true := by
  simp [runAt5, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    exprOpsB_rename, compOpsB_rename, ha, hb, hcE, hd, he, hc]

private theorem compOpsB_runAt6 {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {A B C D E F R : Ty pqAtomicSig}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ D} {eE : Expr pqAtomicOps Γ E} {fE : Expr pqAtomicOps Γ F}
    {c : Comp pqAtomicOps I [A, B, C, D, E, F] R}
    (ha : sExprOpsB p aE = true) (hb : sExprOpsB p bE = true) (hcE : sExprOpsB p cE = true)
    (hd : sExprOpsB p dE = true) (he : sExprOpsB p eE = true) (hf : sExprOpsB p fE = true)
    (hc : sCompOpsB p c = true) :
    sCompOpsB p (runAt6 aE bE cE dE eE fE c) = true := by
  simp [runAt6, sCompOpsB, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    exprOpsB_rename, compOpsB_rename, ha, hb, hcE, hd, he, hf, hc]

private theorem compOpsB_avlSearchB192C {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V)}
    {keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)}
    (hLt : p (.bytesLtOp 192 192) = true) (hEq : p (.bytesEq 192 192) = true)
    (ht : sExprOpsB p tblE = true) (hk : sExprOpsB p keyE = true) :
    sCompOpsB p (avlSearchB192C (I := I) cap tblE keyE) = true := by
  simp [avlSearchB192C, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB,
    avlRootE, avlShapeE, avlKvE, Expr.v0, Expr.v1, Expr.v2, hLt, hEq, ht, hk]

private theorem compOpsB_avlSearchPair32C {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE : Expr pqAtomicOps Γ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {keyE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))}
    (hLt : p (.bytesLtOp 32 32) = true) (hEq : p (.bytesEq 32 32) = true)
    (ht : sExprOpsB p tblE = true) (hk : sExprOpsB p keyE = true) :
    sCompOpsB p (avlSearchPair32C (I := I) cap tblE keyE) = true := by
  simp [avlSearchPair32C, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB,
    avlRootE, avlShapeE, avlKvE, orBoolE, Expr.v0, Expr.v1, Expr.v2, hLt, hEq, ht, hk]

private theorem compOpsB_avlInsertAtPathC {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (cap : Nat) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    {tblE : Expr pqAtomicOps Γ (avlTy K V)} {pathE : Expr pqAtomicOps Γ _}
    {keyE : Expr pqAtomicOps Γ K} {valE : Expr pqAtomicOps Γ V}
    (ht : sExprOpsB p tblE = true) (hp : sExprOpsB p pathE = true)
    (hk : sExprOpsB p keyE = true) (hv : sExprOpsB p valE = true) :
    sCompOpsB p (avlInsertAtPathC (I := I) cap tblE pathE keyE valE) = true := by
  unfold avlInsertAtPathC
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, ht, hp, hk, hv]) ?_
  ops_rfl

private theorem compOpsB_roRawFallbackShadowAtomicC_pqMF (f : KeyIndKFuels) :
    sCompOpsB pqMFOpB (roRawFallbackShadowAtomicC gdhLift1Key f) = true := by
  unfold roRawFallbackShadowAtomicC
  refine compOpsB_bind (compOpsB_avlSearchB192C f.kAvl rfl rfl rfl rfl) ?_
  refine sCompOpsB_caseOpt rfl ?_ ?_
  · refine compOpsB_bind rfl ?_
    refine compOpsB_bind (compOpsB_avlInsertAtPathC f.kAvl rfl rfl rfl rfl) ?_
    refine compOpsB_bind (compOpsB_runAt3 rfl rfl rfl ?_) rfl
    exact (exprOpsB_mapExpr_pqMF _).trans (by ops_rfl)
  · refine compOpsB_bind (compOpsB_runAt3 rfl rfl rfl ?_) rfl
    exact (exprOpsB_mapExpr_pqMF _).trans (by ops_rfl)

private theorem compOpsB_roParsedPostPosShadowAtomicC_pqMF (f : KeyIndKFuels) :
    sCompOpsB pqMFOpB (roParsedPostPosShadowAtomicC gdhLift1Key f) = true := by
  unfold roParsedPostPosShadowAtomicC
  refine compOpsB_bind (compOpsB_avlSearchB192C f.kAvl rfl rfl rfl rfl) ?_
  refine compOpsB_bind (compOpsB_runAt3 rfl rfl rfl ?_) ?_
  · unfold liftGdhAtomic
    exact compOpsB_mapComp_tlSigDdhKeyInd_pqMF _
      ((compOpsB_liftGdhComp_legacy _).trans (by ops_rfl))
  · refine sCompOpsB_caseOpt rfl ?_ ?_
    · refine sCompOpsB_caseOpt rfl ?_ ?_
      · refine compOpsB_bind rfl ?_
        refine compOpsB_bind (compOpsB_avlInsertAtPathC f.kAvl rfl rfl rfl rfl) ?_
        refine compOpsB_bind (compOpsB_runAt4 rfl rfl rfl rfl ?_) rfl
        exact (exprOpsB_mapExpr_pqMF _).trans (by ops_rfl)
      · refine compOpsB_bind (compOpsB_runAt3 rfl rfl rfl ?_) rfl
        exact (exprOpsB_mapExpr_pqMF _).trans (by ops_rfl)
    · refine compOpsB_bind (compOpsB_runAt3 ?_ rfl rfl ?_) rfl
      · dsimp only [sExprOpsB]; rw [exprOpsB_rename]; exact (exprOpsB_mapExpr_pqMF _).trans rfl
      · exact (exprOpsB_mapExpr_pqMF _).trans (by ops_rfl)

private theorem compOpsB_roParsedShadowAtomicC_pqMF (f : KeyIndKFuels) :
    sCompOpsB pqMFOpB (roParsedShadowAtomicC gdhLift1Key f) = true := by
  unfold roParsedShadowAtomicC
  have hfb := compOpsB_roRawFallbackShadowAtomicC_pqMF f
  have hpost := compOpsB_roParsedPostPosShadowAtomicC_pqMF f
  have h160 : sCompOpsB pqMFOpB
      (liftGdhAtomic gdhLift1Key
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roParsedPrePos160C
          (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192]) (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)) = true := by
    unfold liftGdhAtomic
    exact compOpsB_mapComp_tlSigDdhKeyInd_pqMF _
      ((compOpsB_liftGdhComp_legacy _).trans (by ops_rfl))
  have h192 : sCompOpsB pqMFOpB
      (liftGdhAtomic gdhLift1Key
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roParsedPrePos192C
          (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192]) (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)) = true := by
    unfold liftGdhAtomic
    exact compOpsB_mapComp_tlSigDdhKeyInd_pqMF _
      ((compOpsB_liftGdhComp_legacy _).trans (by ops_rfl))
  refine compOpsB_iteD (by rw [exprOpsB_rename]; exact (exprOpsB_mapExpr_pqMF _).trans rfl) hfb ?_
  refine compOpsB_iteD (by rw [exprOpsB_rename]; exact (exprOpsB_mapExpr_pqMF _).trans rfl)
    (compOpsB_bind (compOpsB_runAt1 rfl h160) (compOpsB_runAt3 rfl rfl rfl hpost)) ?_
  refine compOpsB_iteD (by rw [exprOpsB_rename]; exact (exprOpsB_mapExpr_pqMF _).trans rfl)
    (compOpsB_bind (compOpsB_runAt1 rfl h192) (compOpsB_runAt3 rfl rfl rfl hpost)) hfb

/-! ## 3. Closed `redOpsB pqMFOpB` / `redOps2B pqMFOpB` for the 3 hoisted `KeyInd` programs -/

private theorem gdhKH_liftNoFg_pqMF (S : Setup)
    {stTy qPayTy : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {PayAtomic : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q])
      (embedTy qPayTy)}
    {arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [stTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy stTy)}
    (hp : sExprOpsB pqMFOpB payE = true) (ha : sCompOpsB legacyLitMFB arm = true) :
    sCompOpsB pqMFOpB (liftSigDdhNoFgArm S payE arm) = true :=
  compOpsB_bind (compOpsB_runAt2 rfl hp (compOpsB_mapComp_tlSigDdhKeyInd_pqMF arm ha)) rfl

private theorem gdhKH_liftSess_pqMF (S : Setup)
    {stTy qPayTy : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {PayAtomic : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgShadowAtomicTy,
        (pqKeyIndCodec S).Q])
      (embedTy qPayTy)}
    {arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy,
       qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
        (.prod stTy
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy))}
    (hp : sExprOpsB pqMFOpB payE = true) (ha : sCompOpsB legacyLitMFB arm = true) :
    sCompOpsB pqMFOpB (liftSigDdhSessArm S payE arm) = true :=
  compOpsB_bind (compOpsB_runAt2 rfl hp (compOpsB_mapComp_tlSigDdhKeyInd_pqMF arm ha)) rfl

private theorem sigKH_roArm_pqMF (S : Setup) (f : KeyIndKFuels) :
    sCompOpsB pqMFOpB (sigKindRoArm S f) = true := by
  unfold sigKindRoArm
  refine compOpsB_iteD (by ops_rfl) rfl ?_
  exact compOpsB_bind
    (compOpsB_runAt2 (by ops_rfl) rfl (compOpsB_roParsedShadowAtomicC_pqMF f))
    (by ops_rfl)

private theorem gdhKH_roArm_pqMF (S : Setup) (f : KeyIndKFuels) :
    sCompOpsB pqMFOpB (gdhKindRoArm S f) = true := by
  unfold gdhKindRoArm
  exact compOpsB_bind (compOpsB_runAt2 rfl rfl (compOpsB_roParsedShadowAtomicC_pqMF f)) rfl

private theorem ki_acceptOpkGdh2ShadowBH_legacy (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₄ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₅ Δ]
    (pa : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty)
    (sm : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy)
    (bSt : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (fgSc : Var Γ₄ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)
    (x : Var Γ₅ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy) :
    sCompOpsB legacyLitMFB
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH.acceptOpkGdh2ShadowBH
        (Δ := Δ) S f pa sm bSt fgSc x) = true := by
  ops_rfl

private theorem ki_acceptNoOpkGdhShadowBH_legacy (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₄ Δ]
    (sm : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy)
    (bSt : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (fgSc : Var Γ₃ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.fgSessCtrTy)
    (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy) :
    sCompOpsB legacyLitMFB
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH.acceptNoOpkGdhShadowBH
        (Δ := Δ) S f sm bSt fgSc x) = true := by
  ops_rfl

private theorem ki_sigInitSessLeg_legacy (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    sCompOpsB legacyLitMFB (sigKindInitiateSessLegH S f hasOpk) = true := by
  unfold sigKindInitiateSessLegH
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_iteD rfl rfl ?_))
  refine compOpsB_bind rfl (compOpsB_bind (by ops_rfl) ?_)
  refine compOpsB_iteD rfl rfl ?_
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl ?_)))
  refine compOpsB_bind ((compOpsB_liftGdhToSigDdh_legacy _).trans ?_) rfl
  cases hasOpk <;> ops_rfl

private theorem ki_sigAccOpkSessLeg_legacy (S : Setup) (f : KeyIndKFuels) :
    sCompOpsB legacyLitMFB (sigKindAcceptOpkSessLegH S f) = true := by
  unfold sigKindAcceptOpkSessLegH
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_iteD rfl rfl ?_))
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl ?_)))
  exact compOpsB_bind ((compOpsB_liftGdhToSigDdh_legacy _).trans
    (ki_acceptOpkGdh2ShadowBH_legacy S f _ _ _ _ _)) rfl

private theorem ki_sigAccNoOpkSessLeg_legacy (S : Setup) (f : KeyIndKFuels) :
    sCompOpsB legacyLitMFB (sigKindAcceptNoOpkSessLegH S f) = true := by
  unfold sigKindAcceptNoOpkSessLegH
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_iteD rfl rfl ?_))
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl ?_))
  exact compOpsB_bind ((compOpsB_liftGdhToSigDdh_legacy _).trans
    (ki_acceptNoOpkGdhShadowBH_legacy S f _ _ _ _)) rfl

private theorem ki_gdhInitSessLeg_legacy (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    sCompOpsB legacyLitMFB (gdhKindInitiateSessLegH S f hasOpk) = true := by
  unfold gdhKindInitiateSessLegH
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl
    (compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl ?_))))))
  refine compOpsB_bind ((compOpsB_liftGdhComp_legacy _).trans ?_) rfl
  cases hasOpk <;> ops_rfl

private theorem ki_gdhAccOpkSessLeg_legacy (S : Setup) (f : KeyIndKFuels) :
    sCompOpsB legacyLitMFB (gdhKindAcceptOpkSessLegH S f) = true := by
  unfold gdhKindAcceptOpkSessLegH
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl
    (compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl ?_))))))
  exact compOpsB_bind ((compOpsB_liftGdhComp_legacy _).trans
    (ki_acceptOpkGdh2ShadowBH_legacy S f _ _ _ _ _)) rfl

private theorem ki_gdhAccNoOpkSessLeg_legacy (S : Setup) (f : KeyIndKFuels) :
    sCompOpsB legacyLitMFB (gdhKindAcceptNoOpkSessLegH S f) = true := by
  unfold gdhKindAcceptNoOpkSessLegH
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl
    (compOpsB_bind rfl (compOpsB_bind rfl ?_)))))
  exact compOpsB_bind ((compOpsB_liftGdhComp_legacy _).trans
    (ki_acceptNoOpkGdhShadowBH_legacy S f _ _ _ _)) rfl

private theorem sigKH_handle_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqMFOpB (sigKeyInd1KeyKindAtomicProgH S b).handle = true := by
  show sCompOpsB pqMFOpB (sig1KeyKindHandleCH S b) = true
  unfold sig1KeyKindHandleCH; dsimp only
  refine compOpsB_dispatch S rfl
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_liftNoFg_pqMF S ?_ ?_)
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_liftNoFg_pqMF S ?_ ?_)
    (gdhKH_liftSess_pqMF S ?_ (ki_sigInitSessLeg_legacy S _ true))
    (gdhKH_liftSess_pqMF S ?_ (ki_sigInitSessLeg_legacy S _ false))
    (gdhKH_liftSess_pqMF S ?_ (ki_sigAccOpkSessLeg_legacy S _))
    (gdhKH_liftSess_pqMF S ?_ (ki_sigAccNoOpkSessLeg_legacy S _))
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (sigKH_roArm_pqMF S _) rfl
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_liftNoFg_pqMF S rfl ?_)
    (gdhKH_liftNoFg_pqMF S ?_ ?_)
  all_goals ops_rfl

/-- **1. `sigKeyInd1KeyKindAtomicProgH` passes `redOpsB pqMFOpB`.** -/
theorem sigKH_pqMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqMFOpB (sigKeyInd1KeyKindAtomicProgH S b) = true := by
  refine redOpsB_of_sites ?_ (sigKH_handle_pqMF S b) (by ops_rfl)
  show sCompOpsB pqMFOpB (sig1KeyKindInitC S b) = true
  simp only [sig1KeyKindInitC, sig1KeyKindBaseInit,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV]
  split <;> ops_rfl

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bernoulliRatioGdhC chooseArm2C) in
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp) in
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqxdhOps) in
private theorem gdhKH_init_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqMFOpB (fgKeyInd1KeyGapDhKindAtomicProgH S b).init = true := by
  have hBern : ∀ {Δ : List PT} (A B : Nat),
      sCompOpsB pqMFOpB (mapComp tlSigDdhKeyInd (liftGdhComp (bernoulliRatioGdhC (Δ := Δ) A B))) =
        true := by
    intro Δ A B; unfold bernoulliRatioGdhC
    repeat' split
    all_goals ops_rfl
  have hChoose : ∀ {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ] (w1 w2 : Nat)
      (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α),
      (∀ {Δ' : List PT} [Ext Γ₁ Δ'],
        sCompOpsB pqMFOpB (mapComp tlSigDdhKeyInd (liftGdhComp (c1 (Δ' := Δ')))) = true) →
      (∀ {Δ' : List PT} [Ext Γ₁ Δ'],
        sCompOpsB pqMFOpB (mapComp tlSigDdhKeyInd (liftGdhComp (c2 (Δ' := Δ')))) = true) →
      sCompOpsB pqMFOpB (mapComp tlSigDdhKeyInd
        (liftGdhComp (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2))) = true := by
    intro Γ₁ Δ α _ w1 w2 c1 c2 h1 h2; unfold chooseArm2C
    split
    · exact h2
    split
    · exact h1
    exact compOpsB_bind (hBern w1 w2) (compOpsB_iteD rfl h1 h2)
  have hParams : ∀ {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
      (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
        (_root_.SignalPqxdh.LegacyCosted.B 32))),
      sCompOpsB pqMFOpB (mapComp tlSigDdhKeyInd
        (liftGdhComp (initParams1KeyKindC S b (Δ := Δ) uv))) = true := by
    intro Γ₁ Δ _ uv; unfold initParams1KeyKindC
    split
    · ops_rfl
    refine hChoose _ _ _ _ ?_ ?_ <;> intros <;> refine hChoose _ _ _ _ ?_ ?_ <;>
      intros <;> (split <;> ops_rfl)
  show sCompOpsB pqMFOpB (gdh1KeyKindInitC S b) = true
  unfold gdh1KeyKindInitC
    Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdh1KeyKindBaseInit
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  simp only [mapComp]
  refine compOpsB_bind
    (compOpsB_bind rfl (compOpsB_bind (hParams _) (by ops_rfl)))
    (by ops_rfl)

private theorem gdhKH_handle_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqMFOpB (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle = true := by
  show sCompOpsB pqMFOpB (gdh1KeyKindHandleCH S b) = true
  unfold gdh1KeyKindHandleCH; dsimp only
  refine compOpsB_dispatch S rfl
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_liftNoFg_pqMF S ?_ ?_)
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_liftNoFg_pqMF S ?_ ?_)
    (gdhKH_liftSess_pqMF S ?_ (ki_gdhInitSessLeg_legacy S _ true))
    (gdhKH_liftSess_pqMF S ?_ (ki_gdhInitSessLeg_legacy S _ false))
    (gdhKH_liftSess_pqMF S ?_ (ki_gdhAccOpkSessLeg_legacy S _))
    (gdhKH_liftSess_pqMF S ?_ (ki_gdhAccNoOpkSessLeg_legacy S _))
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_roArm_pqMF S _) rfl
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_liftNoFg_pqMF S rfl ?_)
    (gdhKH_liftNoFg_pqMF S ?_ ?_)
  all_goals ops_rfl

/-- **2. `fgKeyInd1KeyGapDhKindAtomicProgH` passes `redOpsB pqMFOpB`.** -/
theorem gdhKH_pqMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqMFOpB (fgKeyInd1KeyGapDhKindAtomicProgH S b) = true := by
  refine redOpsB_of_sites (gdhKH_init_pqMF S b) (gdhKH_handle_pqMF S b) ?_
  show sCompOpsB pqMFOpB (gdh1KeyKindFinishCH S b) = true
  unfold gdh1KeyKindFinishCH; dsimp only
  refine compOpsB_runAt2 rfl rfl ?_
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.liftGdhAtomic
  exact compOpsB_mapComp_tlSigDdhKeyInd_pqMF _ (by ops_rfl)

private theorem exprOpsB_shcrRoListAtomicE_pqMF {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy))
    (hs : sExprOpsB pqMFOpB sE = true) :
    sExprOpsB pqMFOpB (shcrRoListAtomicE sE) = true := by
  simp only [shcrRoListAtomicE, sExprOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename, hs, Bool.true_and]
  rfl

private theorem compOpsB_roShadowQueryC_prim_pqMF (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    {roListE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _} {secE : Expr pqAtomicOps Γ _}
    (h1 : sExprOpsB pqMFOpB roListE = true) (h2 : sExprOpsB pqMFOpB tblE = true)
    (h3 : sExprOpsB pqMFOpB secE = true) :
    sCompOpsB pqMFOpB (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) = true := by
  refine compOpsB_bind ?_ (by ops_rfl)
  simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, pqMFOpB, h1, h2, h3]

private theorem compOpsB_shcrLiftLegArmK_pqMF (S : Setup) {A : Ty pqAtomicSig}
    {P : Ty pqSig} {payE : Expr pqAtomicOps [A, _, _] (embedTy P)}
    {leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [_, P] _}
    (hp : sExprOpsB pqMFOpB payE = true) (hl : sCompOpsB legacyLitMFB leg = true) :
    sCompOpsB pqMFOpB (shcrLiftLegArmK S payE leg) = true :=
  compOpsB_bind (compOpsB_runAt2 rfl hp (compOpsB_mapComp_tlPrimKeyInd_pqMF leg hl)) rfl

private theorem compOpsB_shcrRoArmK_pqMF (S : Setup) (capRo : Nat) :
    sCompOpsB pqMFOpB (shcrRoArmK S capRo) = true := by
  unfold shcrRoArmK
  refine compOpsB_bind
    (compOpsB_roShadowQueryC_prim_pqMF _ (exprOpsB_shcrRoListAtomicE_pqMF _ rfl) rfl rfl) ?_
  exact compOpsB_bind (compOpsB_runAt3 rfl rfl rfl
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by ops_rfl))) rfl

private theorem compOpsB_shcrInitArmPostKH_pqMF (S : Setup) (K_on capRo N_s : Nat) (opk : Bool) :
    sCompOpsB pqMFOpB (shcrInitArmPostKH S K_on capRo N_s opk) = true := by
  unfold shcrInitArmPostKH
  refine compOpsB_bind (compOpsB_runAt2 rfl (by ops_rfl)
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by cases opk <;> ops_rfl))) ?_
  refine compOpsB_caseSum rfl rfl ?_
  refine compOpsB_bind
    (compOpsB_roShadowQueryC_prim_pqMF capRo (exprOpsB_shcrRoListAtomicE_pqMF _ rfl) rfl rfl) ?_
  exact compOpsB_bind (compOpsB_runAt4 rfl rfl rfl rfl
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by ops_rfl))) rfl

private theorem compOpsB_shcrInitArmPreKH_pqMF (S : Setup) (K_on capRo N_s : Nat) (opk : Bool) :
    sCompOpsB pqMFOpB (shcrInitArmPreKH S K_on capRo N_s opk) = true := by
  unfold shcrInitArmPreKH
  refine compOpsB_bind (compOpsB_runAt2 rfl (by ops_rfl)
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by cases opk <;> ops_rfl))) ?_
  refine sCompOpsB_caseOpt rfl ?_ rfl
  exact compOpsB_bind ((compOpsB_rename _ _ wkTop3).trans
    (compOpsB_shcrInitArmPostKH_pqMF S K_on capRo N_s opk)) rfl

private theorem compOpsB_shcrAccArmPostKH_pqMF (S : Setup) (K_on capRo N_o : Nat) (opk : Bool) :
    sCompOpsB pqMFOpB (shcrAccArmPostKH S K_on capRo N_o opk) = true := by
  unfold shcrAccArmPostKH
  refine compOpsB_bind (compOpsB_runAt2 rfl (by ops_rfl)
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by cases opk <;> ops_rfl))) ?_
  refine sCompOpsB_caseOpt rfl rfl ?_
  refine compOpsB_bind
    (compOpsB_roShadowQueryC_prim_pqMF capRo (exprOpsB_shcrRoListAtomicE_pqMF _ rfl) rfl rfl) ?_
  exact compOpsB_bind (compOpsB_runAt5 rfl rfl rfl rfl (by ops_rfl)
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by cases opk <;> ops_rfl))) rfl

private theorem shcrKH_handlePre_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqMFOpB (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true := by
  show sCompOpsB pqMFOpB (shcr1KeyKindHandlePreCH S b) = true
  unfold shcr1KeyKindHandlePreCH shcrKindHandlePreCH; dsimp only [↓reduceIte]
  refine compOpsB_dispatch S rfl
    (compOpsB_bind (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) rfl)
    (compOpsB_bind (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) rfl)
    (compOpsB_bind (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) rfl)
    (compOpsB_bind (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) rfl)
    (compOpsB_shcrInitArmPreKH_pqMF S _ _ _ true)
    (compOpsB_shcrInitArmPreKH_pqMF S _ _ _ false)
    (compOpsB_bind (compOpsB_shcrAccArmPostKH_pqMF S _ _ _ true) rfl)
    (compOpsB_bind (compOpsB_shcrAccArmPostKH_pqMF S _ _ _ false) rfl)
    (compOpsB_bind (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) rfl)
    (compOpsB_bind (compOpsB_shcrRoArmK_pqMF S _) rfl)
    (compOpsB_bind (compOpsB_shcrLiftLegArmK_pqMF S rfl ?_) rfl)
    (compOpsB_bind (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) rfl)
    (compOpsB_bind (compOpsB_shcrLiftLegArmK_pqMF S rfl ?_) rfl)
    (compOpsB_bind (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) rfl)
  all_goals ops_rfl

private theorem shcrKH_handlePost_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqMFOpB (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true := by
  show sCompOpsB pqMFOpB (shcr1KeyKindHandlePostCH S b) = true
  unfold shcr1KeyKindHandlePostCH shcrKindHandlePostCH; dsimp only [↓reduceIte]
  refine compOpsB_dispatch S rfl
    (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_)
    (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_)
    (compOpsB_shcrInitArmPostKH_pqMF S _ _ _ true)
    (compOpsB_shcrInitArmPostKH_pqMF S _ _ _ false)
    (compOpsB_shcrAccArmPostKH_pqMF S _ _ _ true)
    (compOpsB_shcrAccArmPostKH_pqMF S _ _ _ false)
    (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_) (compOpsB_shcrRoArmK_pqMF S _)
    (compOpsB_shcrLiftLegArmK_pqMF S rfl ?_) (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_)
    (compOpsB_shcrLiftLegArmK_pqMF S rfl ?_) (compOpsB_shcrLiftLegArmK_pqMF S ?_ ?_)
  all_goals ops_rfl

/-- **3. `shcrKeyInd1KeyKindAtomicProgH` passes `redOps2B pqMFOpB`.** -/
theorem shcrKH_pqMFOpB (S : Setup) (b : QueryBudget) :
    redOps2B pqMFOpB (shcrKeyInd1KeyKindAtomicProgH S b) = true := by
  refine redOps2B_of_sites ?_ (shcrKH_handlePre_pqMF S b) (by ops_rfl) ?_
    (shcrKH_handlePost_pqMF S b) (by ops_rfl)
  · simp only [shcrKeyInd1KeyKindAtomicProgH, shcr1KeyKindInitC, shcr1KeyKindBaseInit]
    split <;> ops_rfl
  · show sCompOpsB pqMFOpB (shcr1KeyKindResumeCH S b) = true
    unfold shcr1KeyKindResumeCH shcrKindResumeCH; dsimp only
    refine compOpsB_bind (compOpsB_runAt3 rfl rfl rfl
      (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by ops_rfl))) ?_
    refine compOpsB_bind
      (compOpsB_roShadowQueryC_prim_pqMF _ (exprOpsB_shcrRoListAtomicE_pqMF _ rfl) rfl rfl) ?_
    exact compOpsB_bind (compOpsB_runAt6 rfl rfl rfl rfl rfl rfl
      (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by ops_rfl))) rfl

end LegacyLiftHelpers

/-! ## 4. Closed `redOpsB pqAuthMFOpB` / `redOps2B pqAuthMFOpB` for hoisted `Auth` programs -/

section AuthPrograms

private theorem compOpsB_liftCs1_pqAuthMF {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [a] out}
    {argE : Expr pqAtomicOps Γ (embedTy a)}
    (ha : sExprOpsB pqAuthMFOpB argE = true) (hc : sCompOpsB legacyLitMFB c = true) :
    sCompOpsB pqAuthMFOpB (liftCs1 c argE) = true :=
  compOpsB_bind ha
    ((compOpsB_rename pqAuthMFOpB (mapComp tlAuthSigDdh c) _).trans
      (compOpsB_mapComp_tlAuthSigDdh_pqAuthMF c hc))

private theorem compOpsB_liftGdh1_pqAuthMF {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface [a] out}
    {argE : Expr pqAtomicOps Γ (embedTy a)}
    (ha : sExprOpsB pqAuthMFOpB argE = true) (hc : sCompOpsB legacyLitMFB c = true) :
    sCompOpsB pqAuthMFOpB (liftGdh1 c argE) = true :=
  compOpsB_liftCs1_pqAuthMF ha ((compOpsB_liftGdhComp_legacy c).trans hc)

private theorem compOpsB_liftGdh0_pqAuthMF {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface [] out}
    (hc : sCompOpsB legacyLitMFB c = true) :
    sCompOpsB pqAuthMFOpB (liftGdh0 (Γ := Γ) c) = true :=
  (compOpsB_rename pqAuthMFOpB (mapComp tlAuthSigDdh
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c)) _).trans
    (compOpsB_mapComp_tlAuthSigDdh_pqAuthMF _ ((compOpsB_liftGdhComp_legacy c).trans hc))

private theorem exprOpsB_a1gHaltGuard2E_pqAuthMF (K : Nat) {Γ : List (Ty pqAtomicSig)}
    {paE : Expr pqAtomicOps Γ _} {simE : Expr pqAtomicOps Γ _}
    (hpa : sExprOpsB pqAuthMFOpB paE = true) (hsim : sExprOpsB pqAuthMFOpB simE = true) :
    sExprOpsB pqAuthMFOpB (a1gHaltGuard2E K paE simE) = true := by
  unfold a1gHaltGuard2E liftExpr2
  simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename,
    exprOpsB_mapExpr_pqAuthMF, hpa, hsim]
  ops_rfl

private theorem compOpsB_a1gWrapCoreArm_pqAuthMF (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {stE : Expr pqAtomicOps Γ _} {core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ _}
    (hst : sExprOpsB pqAuthMFOpB stE = true) (hc : sCompOpsB pqAuthMFOpB core = true) :
    sCompOpsB pqAuthMFOpB (a1gWrapCoreArm F stE core) = true := by
  unfold a1gWrapCoreArm
  refine compOpsB_iteD (exprOpsB_a1gHaltGuard2E_pqAuthMF F.K_on
      (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hst])
      (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hst]))
    (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hst]; rfl) ?_
  refine compOpsB_bind
    (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hst])
    (compOpsB_bind ((compOpsB_rename pqAuthMFOpB core _).trans hc) rfl)

private theorem compOpsB_a1sDelegateCoreArm_pqAuthMF (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {stE : Expr pqAtomicOps Γ _} {core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ _}
    (hst : sExprOpsB pqAuthMFOpB stE = true) (hc : sCompOpsB pqAuthMFOpB core = true) :
    sCompOpsB pqAuthMFOpB (a1sDelegateCoreArm F stE core) = true := by
  unfold a1sDelegateCoreArm
  have hpa : sExprOpsB pqAuthMFOpB (a1sCaseAPa2AtomicE (.fst stE)) = true := by
    unfold a1sCaseAPa2AtomicE liftExpr1
    simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename,
      exprOpsB_mapExpr_pqAuthMF, hst]
  have hsim : sExprOpsB pqAuthMFOpB (a1sSimAtomicE (.fst stE)) = true := by
    simp [a1sSimAtomicE, Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hst]
  refine compOpsB_iteD (exprOpsB_a1gHaltGuard2E_pqAuthMF F.K_on hpa hsim)
    (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hst]; rfl) ?_
  refine compOpsB_bind
    (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hst])
    (compOpsB_bind ((compOpsB_rename pqAuthMFOpB core _).trans hc) ?_)
  unfold a1sPutSimSigBE liftExpr2
  simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename,
    exprOpsB_mapExpr_pqAuthMF, Expr.v0, Expr.v1]

private theorem compOpsB_a1sWrapNonSendArm_pqAuthMF (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {stE : Expr pqAtomicOps Γ _} {core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ _}
    (hst : sExprOpsB pqAuthMFOpB stE = true) (hc : sCompOpsB pqAuthMFOpB core = true) :
    sCompOpsB pqAuthMFOpB (a1sWrapNonSendArm F stE core) = true := by
  unfold a1sWrapNonSendArm
  refine compOpsB_iteD ?_
    (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hst]; rfl)
    (compOpsB_a1sDelegateCoreArm_pqAuthMF F hst hc)
  unfold a1sIsFrozenE liftExpr1
  simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename,
    exprOpsB_mapExpr_pqAuthMF, hst]
  ops_rfl

private theorem compOpsB_fgCoreArm_initPrin_pqAuthMF (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {paE : Expr pqAtomicOps Γ _} {simE : Expr pqAtomicOps Γ _}
    {sigBE : Expr pqAtomicOps Γ _} {auxE : Expr pqAtomicOps Γ _} {uE : Expr pqAtomicOps Γ _}
    (hpa : sExprOpsB pqAuthMFOpB paE = true) (hsim : sExprOpsB pqAuthMFOpB simE = true)
    (hsig : sExprOpsB pqAuthMFOpB sigBE = true) (haux : sExprOpsB pqAuthMFOpB auxE = true)
    (hu : sExprOpsB pqAuthMFOpB uE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_initPrin F paE simE sigBE auxE uE) = true := by
  unfold fgCoreArm_initPrin
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hsig, haux]) ?_
  refine compOpsB_bind (compOpsB_liftGdh1_pqAuthMF (by simp [
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename, hpa, hsim, hu])
    (by ops_rfl)) rfl

private theorem compOpsB_fgCoreArm_corrupt_pqAuthMF (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {simE : Expr pqAtomicOps Γ _} {sigBE : Expr pqAtomicOps Γ _}
    {auxE : Expr pqAtomicOps Γ _} {uE : Expr pqAtomicOps Γ _}
    (hsim : sExprOpsB pqAuthMFOpB simE = true) (hsig : sExprOpsB pqAuthMFOpB sigBE = true)
    (haux : sExprOpsB pqAuthMFOpB auxE = true) (hu : sExprOpsB pqAuthMFOpB uE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_corrupt F simE sigBE auxE uE) = true := by
  unfold fgCoreArm_corrupt
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hsig, haux]) ?_
  refine compOpsB_bind (compOpsB_liftGdh1_pqAuthMF (by simp [
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename, hsim, hu])
    (by ops_rfl)) rfl

private theorem compOpsB_fgCoreArm_genSPKH_pqAuthMF (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {paE : Expr pqAtomicOps Γ _} {simE : Expr pqAtomicOps Γ _}
    {sigBE : Expr pqAtomicOps Γ _} {auxE : Expr pqAtomicOps Γ _} {xE : Expr pqAtomicOps Γ _}
    (hpa : sExprOpsB pqAuthMFOpB paE = true) (hsim : sExprOpsB pqAuthMFOpB simE = true)
    (hsig : sExprOpsB pqAuthMFOpB sigBE = true) (haux : sExprOpsB pqAuthMFOpB auxE = true)
    (hx : sExprOpsB pqAuthMFOpB xE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_genSPKH F paE simE sigBE auxE xE) = true := by
  unfold fgCoreArm_genSPKH
  refine compOpsB_bind haux ?_
  refine compOpsB_bind (compOpsB_liftCs1_pqAuthMF (by simp [
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename, hpa, hsim, hsig, hx]) ?_) rfl
  unfold a1gGenSpk2LegCH _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
  refine compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl ?_)))
  refine compOpsB_iteD (by ops_rfl) (by ops_rfl) ?_
  exact compOpsB_bind ((compOpsB_liftGdhComp_legacy _).trans (by ops_rfl)) rfl

private theorem compOpsB_fgCoreArm_genOPK_pqAuthMF (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {simE : Expr pqAtomicOps Γ _} {sigBE : Expr pqAtomicOps Γ _}
    {auxE : Expr pqAtomicOps Γ _} {xE : Expr pqAtomicOps Γ _}
    (hsim : sExprOpsB pqAuthMFOpB simE = true) (hsig : sExprOpsB pqAuthMFOpB sigBE = true)
    (haux : sExprOpsB pqAuthMFOpB auxE = true) (hx : sExprOpsB pqAuthMFOpB xE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_genOPK F simE sigBE auxE xE) = true := by
  unfold fgCoreArm_genOPK
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hsig, haux]) ?_
  refine compOpsB_bind (compOpsB_liftGdh1_pqAuthMF (by simp [
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename, hsim, hx])
    (by ops_rfl)) rfl

private theorem compOpsB_fgSend2ShadowCH_legacy (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sCompOpsB legacyLitMFB (fgSend2ShadowCH S F opk) = true := by
  cases opk <;> ops_rfl

private theorem compOpsB_fgCoreArm_sendH_pqAuthMF (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    {paE : Expr pqAtomicOps Γ _} {simE : Expr pqAtomicOps Γ _}
    {sigBE : Expr pqAtomicOps Γ _} {auxE : Expr pqAtomicOps Γ _} {xE : Expr pqAtomicOps Γ _}
    (hpa : sExprOpsB pqAuthMFOpB paE = true) (hsim : sExprOpsB pqAuthMFOpB simE = true)
    (hsig : sExprOpsB pqAuthMFOpB sigBE = true) (haux : sExprOpsB pqAuthMFOpB auxE = true)
    (hx : sExprOpsB pqAuthMFOpB xE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_sendH S F opk paE simE sigBE auxE xE) = true := by
  unfold fgCoreArm_sendH
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hsig, haux]) ?_
  refine compOpsB_bind (compOpsB_liftGdh1_pqAuthMF (by simp [
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename,
    auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, Expr.v0,
    hpa, hsim, hx]) (compOpsB_fgSend2ShadowCH_legacy S F opk)) (by ops_rfl)

private theorem compOpsB_fgRecvShadowB_legacy (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sCompOpsB legacyLitMFB (fgRecvShadowB S F opk) = true := by
  cases opk <;> ops_rfl

private theorem compOpsB_fgCoreArm_recv_pqAuthMF (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    {simE : Expr pqAtomicOps Γ _} {sigBE : Expr pqAtomicOps Γ _}
    {auxE : Expr pqAtomicOps Γ _} {xE : Expr pqAtomicOps Γ _}
    (hsim : sExprOpsB pqAuthMFOpB simE = true) (hsig : sExprOpsB pqAuthMFOpB sigBE = true)
    (haux : sExprOpsB pqAuthMFOpB auxE = true) (hx : sExprOpsB pqAuthMFOpB xE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_recv S F opk simE sigBE auxE xE) = true := by
  unfold fgCoreArm_recv
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hsig, haux]) ?_
  refine compOpsB_bind (compOpsB_liftGdh1_pqAuthMF (by simp [
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename,
    auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, Expr.v0,
    hsim, hx]) (compOpsB_fgRecvShadowB_legacy S F opk)) (by ops_rfl)

private theorem compOpsB_fgCoreArm_roQuery_pqAuthMF (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {simE : Expr pqAtomicOps Γ _} {sigBE : Expr pqAtomicOps Γ _}
    {auxE : Expr pqAtomicOps Γ _} {secE : Expr pqAtomicOps Γ _}
    (hsim : sExprOpsB pqAuthMFOpB simE = true) (hsig : sExprOpsB pqAuthMFOpB sigBE = true)
    (haux : sExprOpsB pqAuthMFOpB auxE = true) (hsec : sExprOpsB pqAuthMFOpB secE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_roQuery F simE sigBE auxE secE) = true := by
  unfold fgCoreArm_roQuery
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, pqAuthMFOpB, pqMFOpB,
    hsim, hsig, haux, hsec]) ?_
  refine compOpsB_bind (compOpsB_liftGdh1_pqAuthMF rfl (by ops_rfl)) ?_
  refine sCompOpsB_caseOpt rfl ?_ ?_
  · refine compOpsB_bind (compOpsB_avlSearchB192C F.K_cap rfl rfl rfl rfl) ?_
    refine sCompOpsB_caseOpt rfl ?_ (by ops_rfl)
    refine compOpsB_bind (compOpsB_liftGdh0_pqAuthMF rfl) ?_
    exact compOpsB_bind (compOpsB_avlInsertAtPathC F.K_cap rfl rfl rfl rfl)
      (by ops_rfl)
  · refine compOpsB_bind (compOpsB_avlSearchB192C F.K_cap rfl rfl rfl rfl) ?_
    refine compOpsB_bind (compOpsB_liftGdh1_pqAuthMF rfl (by ops_rfl)) ?_
    refine sCompOpsB_caseOpt rfl ?_ (by ops_rfl)
    refine sCompOpsB_caseOpt rfl ?_ (by ops_rfl)
    refine compOpsB_bind (compOpsB_liftGdh0_pqAuthMF rfl) ?_
    exact compOpsB_bind (compOpsB_avlInsertAtPathC F.K_cap rfl rfl rfl rfl)
      (by ops_rfl)

private theorem compOpsB_fgCoreArm_roRootQueryH_pqAuthMF (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    {simE : Expr pqAtomicOps Γ _} {sigBE : Expr pqAtomicOps Γ _}
    {auxE : Expr pqAtomicOps Γ _} {inpE : Expr pqAtomicOps Γ _}
    (hsim : sExprOpsB pqAuthMFOpB simE = true) (hsig : sExprOpsB pqAuthMFOpB sigBE = true)
    (haux : sExprOpsB pqAuthMFOpB auxE = true) (hinp : sExprOpsB pqAuthMFOpB inpE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_roRootQueryH F simE sigBE auxE inpE) = true := by
  unfold fgCoreArm_roRootQueryH
  refine compOpsB_bind (by
    simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
      Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, pqAuthMFOpB, pqMFOpB,
      Expr.v0, hsim, hsig, haux, hinp]) ?_
  refine compOpsB_bind (compOpsB_iteD rfl
    (compOpsB_liftGdh1_pqAuthMF rfl (by ops_rfl)) rfl) ?_
  refine compOpsB_bind (compOpsB_avlSearchPair32C F.K_cap rfl rfl rfl rfl) ?_
  refine compOpsB_bind (compOpsB_iteD rfl
    (compOpsB_liftGdh1_pqAuthMF rfl (by ops_rfl)) rfl) ?_
  refine sCompOpsB_caseOpt rfl ?_ (by ops_rfl)
  refine sCompOpsB_caseOpt rfl ?_ (by ops_rfl)
  refine compOpsB_bind (compOpsB_liftGdh0_pqAuthMF (by ops_rfl)) ?_
  exact compOpsB_bind (compOpsB_avlInsertAtPathC F.K_cap rfl rfl rfl rfl)
    (by ops_rfl)

private theorem compOpsB_fgCoreArm_revealDh_pqAuthMF {Γ : List (Ty pqAtomicSig)}
    {simE : Expr pqAtomicOps Γ _} {sigBE : Expr pqAtomicOps Γ _} {auxE : Expr pqAtomicOps Γ _}
    (hsim : sExprOpsB pqAuthMFOpB simE = true) (hsig : sExprOpsB pqAuthMFOpB sigBE = true)
    (haux : sExprOpsB pqAuthMFOpB auxE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_revealDh simE sigBE auxE) = true := by
  simp [fgCoreArm_revealDh, Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hsim, hsig, haux]
  rfl

private theorem compOpsB_fgCoreArm_registerKey_pqAuthMF {Γ : List (Ty pqAtomicSig)}
    {simE : Expr pqAtomicOps Γ _} {sigBE : Expr pqAtomicOps Γ _}
    {auxE : Expr pqAtomicOps Γ _} {skE : Expr pqAtomicOps Γ _}
    (hsim : sExprOpsB pqAuthMFOpB simE = true) (hsig : sExprOpsB pqAuthMFOpB sigBE = true)
    (haux : sExprOpsB pqAuthMFOpB auxE = true) (hsk : sExprOpsB pqAuthMFOpB skE = true) :
    sCompOpsB pqAuthMFOpB (fgCoreArm_registerKey simE sigBE auxE skE) = true := by
  unfold fgCoreArm_registerKey
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, hsig, haux]) ?_
  refine compOpsB_bind (compOpsB_liftGdh1_pqAuthMF (by simp [
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename, hsim, hsk])
    (by ops_rfl)) rfl

private theorem a1sCaseAPa2AtomicE_pqAuthMF {Γ : List (Ty pqAtomicSig)}
    {sE : Expr pqAtomicOps Γ _} (hs : sExprOpsB pqAuthMFOpB sE = true) :
    sExprOpsB pqAuthMFOpB (a1sCaseAPa2AtomicE sE) = true := by
  unfold a1sCaseAPa2AtomicE liftExpr1
  simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, exprOpsB_rename,
    exprOpsB_mapExpr_pqAuthMF, hs]

/-- **4. `a1s2KindProgH` passes `redOpsB pqAuthMFOpB`.** -/
theorem a1s2H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (a1s2KindProgH S b) = true := by
  refine redOpsB_of_sites (by ops_rfl) ?_ (by ops_rfl)
  show sCompOpsB pqAuthMFOpB (a1s2KindHandleH S b) = true
  unfold a1s2KindHandleH; dsimp only
  refine compOpsB_dispatchAuthQ rfl
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_initPrin_pqAuthMF _ (a1sCaseAPa2AtomicE_pqAuthMF rfl) rfl rfl rfl rfl))
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_corrupt_pqAuthMF _ rfl rfl rfl rfl))
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_genSPKH_pqAuthMF _ (a1sCaseAPa2AtomicE_pqAuthMF rfl) rfl rfl rfl rfl))
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_genOPK_pqAuthMF _ rfl rfl rfl rfl))
    ?_ ?_
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_recv_pqAuthMF S _ true rfl rfl rfl rfl))
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_recv_pqAuthMF S _ false rfl rfl rfl rfl))
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_roQuery_pqAuthMF _ rfl rfl rfl rfl))
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_roRootQueryH_pqAuthMF _ rfl rfl rfl rfl))
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_revealDh_pqAuthMF rfl rfl rfl))
    (compOpsB_a1sWrapNonSendArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_registerKey_pqAuthMF rfl rfl rfl rfl))
  · unfold a1sArm_sendH
    refine compOpsB_iteD (by ops_rfl) rfl ?_
    refine compOpsB_bind (compOpsB_liftCs1_pqAuthMF rfl (by ops_rfl)) ?_
    exact compOpsB_caseSum rfl rfl (compOpsB_a1sDelegateCoreArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_sendH_pqAuthMF S _ true (a1sCaseAPa2AtomicE_pqAuthMF rfl) rfl rfl rfl rfl))
  · unfold a1sArm_sendH
    refine compOpsB_iteD (by ops_rfl) rfl ?_
    refine compOpsB_bind (compOpsB_liftCs1_pqAuthMF rfl (by ops_rfl)) ?_
    exact compOpsB_caseSum rfl rfl (compOpsB_a1sDelegateCoreArm_pqAuthMF _ rfl
      (compOpsB_fgCoreArm_sendH_pqAuthMF S _ false (a1sCaseAPa2AtomicE_pqAuthMF rfl) rfl rfl rfl rfl))

/-- **5. `a1g2KindProgH` passes `redOpsB pqAuthMFOpB`.** -/
theorem a1g2H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (a1g2KindProgH S b) = true := by
  refine redOpsB_of_sites ?_ ?_ (by
    show sCompOpsB pqAuthMFOpB
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1g2KindFinish S b) = true
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.a1g2KindFinish
    exact compOpsB_liftGdh1_pqAuthMF rfl (by ops_rfl))
  · show sCompOpsB pqAuthMFOpB (a1g2KindInit S b) = true
    unfold a1g2KindInit
    refine compOpsB_bind (compOpsB_mapComp_tlAuthSigDdh_pqAuthMF _ ?_) (by ops_rfl)
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
    repeat' split
    all_goals ops_rfl
  · show sCompOpsB pqAuthMFOpB (a1g2KindHandleH S b) = true
    unfold a1g2KindHandleH; dsimp only
    exact compOpsB_dispatchAuthQ rfl
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_initPrin_pqAuthMF _ rfl rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_corrupt_pqAuthMF _ rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_genSPKH_pqAuthMF _ rfl rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_genOPK_pqAuthMF _ rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_sendH_pqAuthMF S _ true rfl rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_sendH_pqAuthMF S _ false rfl rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_recv_pqAuthMF S _ true rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_recv_pqAuthMF S _ false rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_roQuery_pqAuthMF _ rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_roRootQueryH_pqAuthMF _ rfl rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_revealDh_pqAuthMF rfl rfl rfl))
      (compOpsB_a1gWrapCoreArm_pqAuthMF _ rfl
        (compOpsB_fgCoreArm_registerKey_pqAuthMF rfl rfl rfl rfl))

private theorem compOpsB_liftAuthPrim1_pqAuthMF {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : sExprOpsB pqAuthMFOpB e = true) (hc : sCompOpsB legacyLitMFB c = true) :
    sCompOpsB pqAuthMFOpB (liftAuthPrim1 c e) = true :=
  compOpsB_bind he
    ((compOpsB_rename pqAuthMFOpB (mapComp tlAuthPrim c) _).trans
      (compOpsB_mapComp_tlAuthPrim_pqAuthMF c hc))

private theorem compOpsB_syncShcrShadowRespC_pqAuthMF (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    {scsE : Expr pqAtomicOps Γ _} {roBothE : Expr pqAtomicOps Γ _}
    (h1 : sExprOpsB pqAuthMFOpB scsE = true) (h2 : sExprOpsB pqAuthMFOpB roBothE = true) :
    sCompOpsB pqAuthMFOpB (syncShcrShadowRespC cap scsE roBothE) = true := by
  unfold syncShcrShadowRespC
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, h1, h2]) ?_
  refine compOpsB_bind ?_ rfl
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoBothC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoHeadB192C
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoHeadPair32C
  refine compOpsB_bind (by ops_rfl)
    (compOpsB_bind ?_ (compOpsB_bind ?_ rfl))
  · refine compOpsB_bind rfl (sCompOpsB_caseOpt rfl rfl ?_)
    refine compOpsB_bind rfl (compOpsB_bind (compOpsB_avlSearchB192C cap rfl rfl rfl rfl) ?_)
    exact sCompOpsB_caseOpt rfl (compOpsB_avlInsertAtPathC cap rfl rfl rfl rfl) rfl
  · refine compOpsB_bind rfl (sCompOpsB_caseOpt rfl rfl ?_)
    refine compOpsB_bind rfl (compOpsB_bind (compOpsB_avlSearchPair32C cap rfl rfl rfl rfl) ?_)
    exact sCompOpsB_caseOpt rfl (compOpsB_avlInsertAtPathC cap rfl rfl rfl rfl) rfl

private theorem compOpsB_roBaseShadowArmC_pqAuthMF (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    {sE : Expr pqAtomicOps Γ _} {secE : Expr pqAtomicOps Γ _}
    (h1 : sExprOpsB pqAuthMFOpB sE = true) (h2 : sExprOpsB pqAuthMFOpB secE = true) :
    sCompOpsB pqAuthMFOpB (roBaseShadowArmC
      Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthPrim cap sE secE) = true := by
  unfold roBaseShadowArmC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roShadowStepC
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, h1, h2]) ?_
  refine compOpsB_bind ?_ (by ops_rfl)
  refine compOpsB_bind (by ops_rfl) ?_
  refine compOpsB_bind (compOpsB_avlSearchB192C cap rfl rfl rfl rfl) ?_
  refine sCompOpsB_caseOpt rfl ?_ rfl
  exact compOpsB_bind rfl (compOpsB_bind (compOpsB_avlInsertAtPathC cap rfl rfl rfl rfl) rfl)

private theorem compOpsB_roRootBaseShadowArmC_pqAuthMF (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    {sE : Expr pqAtomicOps Γ _} {inpE : Expr pqAtomicOps Γ _}
    (h1 : sExprOpsB pqAuthMFOpB sE = true) (h2 : sExprOpsB pqAuthMFOpB inpE = true) :
    sCompOpsB pqAuthMFOpB (roRootBaseShadowArmC
      Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthPrim cap sE inpE) = true := by
  unfold roRootBaseShadowArmC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootShadowStepC
  refine compOpsB_bind (by simp [Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB,
    Computational.Proofs.WordRAM.Compile.SitesBudgetV.exprOpsB, h1, h2]) ?_
  refine compOpsB_bind ?_ (by ops_rfl)
  refine compOpsB_bind (by ops_rfl) ?_
  refine compOpsB_bind (compOpsB_avlSearchPair32C cap rfl rfl rfl rfl) ?_
  refine sCompOpsB_caseOpt rfl ?_ rfl
  exact compOpsB_bind (by ops_rfl)
    (compOpsB_bind (compOpsB_avlInsertAtPathC cap rfl rfl rfl rfl) rfl)

private theorem shcrAH_sendLeg_legacy (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    sCompOpsB legacyLitMFB
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
        (Γ := [.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy])
        (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.shcrSendKC
         S K_on K_ro opk s x) = true := by
  cases opk <;> ops_rfl

private theorem shcrAH_baseArms_pqMF (S : Setup) (F : AuthKindFuels) :
    let Q := [(_root_.SignalPqxdh.Costed.authCodec S).Q]
    let St := Ty.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy)
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy
    sCompOpsB pqAuthMFOpB (shcrBaseArmC (S := S) (Γ := Q) (fun st u =>
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.initPrin1KeyKB F st u)) = true ∧
    sCompOpsB pqAuthMFOpB (shcrBaseArmC (S := S) (Γ := Q) (fun st u =>
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.corruptKB F st u)) = true ∧
    sCompOpsB pqAuthMFOpB (.bind (Γ := .prod .nat .nat :: St :: Q) (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S F.K_on s x)
      (.pair (.fst .v1) .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))) = true ∧
    sCompOpsB pqAuthMFOpB (shcrBaseArmC (S := S) (Γ := Q) (fun st x =>
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.genOpkKB F st x)) = true ∧
    (∀ opk, sCompOpsB pqAuthMFOpB (.bind
      (Γ := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy :: St :: Q)
      (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.shcrSendKC
           S F.K_on F.K_ro opk s x)
        (.pair (.fst .v1) .v0))
      (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))) = true) ∧
    (∀ opk, sCompOpsB pqAuthMFOpB (.bind
      (Γ := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy :: St :: Q)
      (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.shcrAcceptKB
           S F.K_on F.K_ro opk s x)
        (.pair (.fst .v1) .v0))
      (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))) = true) ∧
    sCompOpsB pqAuthMFOpB (shcrBaseArmC (S := S) (Γ := Q) (fun st sk =>
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.registerKB st sk)) = true := by
  refine ⟨compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (by ops_rfl)) rfl,
    compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (by ops_rfl)) rfl,
    compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (by ops_rfl)) rfl,
    compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (by ops_rfl)) rfl,
    fun opk => compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (shcrAH_sendLeg_legacy S F.K_on F.K_ro opk))
      (compOpsB_syncShcrShadowRespC_pqAuthMF _ rfl rfl),
    fun opk => compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (by cases opk <;> ops_rfl))
      (compOpsB_syncShcrShadowRespC_pqAuthMF _ rfl rfl),
    compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (by ops_rfl)) rfl⟩

private theorem shcrAH_handlePre_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqAuthMFOpB (shcrAuth1KeyKindProgH S b).handlePre = true := by
  have h := shcrAH_baseArms_pqMF S (AuthKindFuels.ofBudget S b)
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePreC]
  exact compOpsB_dispatchAuthQ rfl
    (compOpsB_bind h.1 rfl) (compOpsB_bind h.2.1 rfl)
    (compOpsB_bind h.2.2.1 rfl) (compOpsB_bind h.2.2.2.1 rfl)
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (by ops_rfl))
      (sCompOpsB_caseOpt rfl
        (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (shcrAH_sendLeg_legacy S _ _ true))
          (compOpsB_syncShcrShadowRespC_pqAuthMF _ rfl rfl)) rfl) rfl))
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (by ops_rfl))
      (sCompOpsB_caseOpt rfl
        (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl (shcrAH_sendLeg_legacy S _ _ false))
          (compOpsB_syncShcrShadowRespC_pqAuthMF _ rfl rfl)) rfl) rfl))
    (compOpsB_bind (h.2.2.2.2.2.1 true) rfl) (compOpsB_bind (h.2.2.2.2.2.1 false) rfl)
    (compOpsB_bind (compOpsB_bind (compOpsB_roBaseShadowArmC_pqAuthMF _ rfl rfl) rfl) rfl)
    (compOpsB_bind (compOpsB_bind (compOpsB_roRootBaseShadowArmC_pqAuthMF _ rfl rfl) rfl) rfl)
    rfl (compOpsB_bind h.2.2.2.2.2.2 rfl)

private theorem shcrAH_handlePost_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqAuthMFOpB (shcrAuth1KeyKindProgH S b).handlePost = true := by
  have h := shcrAH_baseArms_pqMF S (AuthKindFuels.ofBudget S b)
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC]
  exact compOpsB_dispatchAuthQ rfl
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 (h.2.2.2.2.1 true) (h.2.2.2.2.1 false)
    (h.2.2.2.2.2.1 true) (h.2.2.2.2.2.1 false)
    (compOpsB_bind (compOpsB_roBaseShadowArmC_pqAuthMF _ rfl rfl) rfl)
    (compOpsB_bind (compOpsB_roRootBaseShadowArmC_pqAuthMF _ rfl rfl) rfl)
    rfl h.2.2.2.2.2.2

/-- **6. `shcrAuth1KeyKindProgH` passes `redOps2B pqAuthMFOpB`.** -/
theorem shcrAH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOps2B pqAuthMFOpB (shcrAuth1KeyKindProgH S b) = true := by
  refine redOps2B_of_sites ?_ (shcrAH_handlePre_pqMF S b) (by ops_rfl) ?_
    (shcrAH_handlePost_pqMF S b) (by ops_rfl)
  · simp only [shcrAuth1KeyKindProgH, shcrKindInitC]
    refine compOpsB_bind (compOpsB_mapComp_tlAuthPrim_pqAuthMF _ ?_) (by ops_rfl)
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC]
    split <;> ops_rfl
  · simp only [shcrAuth1KeyKindProgH, shcrKindResumeC]
    exact compOpsB_bind
      (compOpsB_liftAuthPrim1_pqAuthMF rfl (by ops_rfl))
      (compOpsB_syncShcrShadowRespC_pqAuthMF _ rfl rfl)

end AuthPrograms

/-! ## 5. `canon*` normalizer invariance for `pqAuthMFOpB` and `canonKiShcrHR2` -/

section CanonInvariance

private theorem widenPBE_exprOpsB_pqAuthMFOpB (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) :
    exprOpsB pqAuthMFOpB (widenPBE k M e) = exprOpsB pqAuthMFOpB e := by
  unfold widenPBE
  split_ifs with h hlt
  · exact castPB_exprOpsB pqAuthMFOpB h e
  · rw [castPB_exprOpsB]; simp [exprOpsB, pqAuthMFOpB, pqMFOpB]
  · simp [exprOpsB, pqAuthMFOpB, pqMFOpB]

private theorem canonSaltE_exprOpsB_pqAuthMFOpB (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) :
    exprOpsB pqAuthMFOpB (canonSaltE s M e) = exprOpsB pqAuthMFOpB e := by
  unfold canonSaltE; dsimp only [exprOpsB]
  rw [widenPBE_exprOpsB_pqAuthMFOpB, widenPBE_exprOpsB_pqAuthMFOpB]
  exact Bool.and_true _

private theorem widenSigDom_pqAuthMFOpB (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    exprOpsB pqAuthMFOpB (widenSigDom m M e) = exprOpsB pqAuthMFOpB e := by
  unfold widenSigDom; split_ifs with h
  · cases h; rfl
  · simp [exprOpsB, widenPBE_exprOpsB_pqAuthMFOpB]

private theorem widenSpqrRecvDom_pqAuthMFOpB (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    exprOpsB pqAuthMFOpB (widenSpqrRecvDom c M e) = exprOpsB pqAuthMFOpB e := by
  unfold widenSpqrRecvDom; split_ifs with h
  · cases h; rfl
  · simp [exprOpsB, widenPBE_exprOpsB_pqAuthMFOpB]

private theorem widenDmkDom_pqAuthMFOpB (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    exprOpsB pqAuthMFOpB (widenDmkDom s M e) = exprOpsB pqAuthMFOpB e := by
  unfold widenDmkDom; split_ifs with h
  · cases h; rfl
  · simp [exprOpsB, widenPBE_exprOpsB_pqAuthMFOpB]

private theorem widenAeadDom_pqAuthMFOpB (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    exprOpsB pqAuthMFOpB (widenAeadDom a b A B e) = exprOpsB pqAuthMFOpB e := by
  unfold widenAeadDom; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp [exprOpsB, widenPBE_exprOpsB_pqAuthMFOpB]

private theorem canonAuthPTagQuery_pqAuthMFOpB {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, compOpsB pqAuthMFOpB (inj t e) = exprOpsB pqAuthMFOpB e)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    compOpsB pqAuthMFOpB (canonAuthPTagQuery W inj t e) = exprOpsB pqAuthMFOpB e := by
  rcases t with t | t
  · cases t with
    | sigSign _ | sigVerify _ => simp [canonAuthPTagQuery, hinj, widenSigDom_pqAuthMFOpB]
    | hkdfDerive96 _ => simp [canonAuthPTagQuery, hinj, widenPBE_exprOpsB_pqAuthMFOpB]
    | _ => exact hinj _ _
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hinj _ _
    | deriveMsgKeys _ => simp [canonAuthPTagQuery, hinj, widenDmkDom_pqAuthMFOpB]
    | spqrInitSend _ _ =>
      dsimp only [canonAuthPTagQuery]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact hinj _ _
      · simp [compOpsB, exprOpsB, hinj, widenPBE_exprOpsB_pqAuthMFOpB]
    | spqrInitRecv _ _ =>
      dsimp only [canonAuthPTagQuery]; split_ifs with hp0
      · subst hp0; simp [hinj, widenSpqrRecvDom_pqAuthMFOpB]
      · simp [compOpsB, exprOpsB, hinj, widenSpqrRecvDom_pqAuthMFOpB, widenPBE_exprOpsB_pqAuthMFOpB]
    | aeadEnc _ _ _ | aeadDec _ _ _ =>
      dsimp only [canonAuthPTagQuery]; split_ifs with hc0
      · subst hc0; simp [hinj, widenAeadDom_pqAuthMFOpB]
      · simp [compOpsB, exprOpsB, hinj, widenAeadDom_pqAuthMFOpB, widenPBE_exprOpsB_pqAuthMFOpB]

@[simp] theorem canonAuthPrimC_pqAuthMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compOpsB pqAuthMFOpB (canonAuthPrimC W c) = compOpsB pqAuthMFOpB c :=
  mapQueryComp_compOpsB _ (fun g e =>
    canonAuthPTagQuery_pqAuthMFOpB W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      (fun _ _ => rfl) g e) c

@[simp] theorem canonAuthSigDdhC_pqAuthMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB pqAuthMFOpB (canonAuthSigDdhC W c) = compOpsB pqAuthMFOpB c :=
  mapQueryComp_compOpsB _ (fun g e => by
    rcases g with t0 | (m | ⟨⟩)
    · exact canonAuthPTagQuery_pqAuthMFOpB W
        (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e') (fun _ _ => rfl) t0 e
    · exact widenPBE_exprOpsB_pqAuthMFOpB m W.sig e
    · rfl) c

@[simp] theorem canonPrfMkC_pqAuthMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    compOpsB pqAuthMFOpB (canonPrfMkC W c) = compOpsB pqAuthMFOpB c :=
  mapQueryComp_compOpsB _ (fun g e => by
    rcases g with t0 | s
    · exact canonAuthPTagQuery_pqAuthMFOpB W
        (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ => rfl) t0 e
    · exact canonSaltE_exprOpsB_pqAuthMFOpB s W.prfMk e) c

@[simp] theorem canonPrfHmacC_pqAuthMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    compOpsB pqAuthMFOpB (canonPrfHmacC W c) = compOpsB pqAuthMFOpB c :=
  mapQueryComp_compOpsB _ (fun g e => by
    rcases g with t0 | m
    · exact canonAuthPTagQuery_pqAuthMFOpB W
        (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e') (fun _ _ => rfl) t0 e
    · exact widenPBE_exprOpsB_pqAuthMFOpB m W.hmac e) c

@[simp] theorem redOpsB_canonAuthPrimR_pqAuthMFOpB {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut out) :
    redOpsB pqAuthMFOpB (canonAuthPrimR W R) = redOpsB pqAuthMFOpB R := by
  dsimp only [redOpsB, canonAuthPrimR, CanonComp.mapQueryRed]
  rw [← canonAuthPrimC_pqAuthMFOpB W R.init, ← canonAuthPrimC_pqAuthMFOpB W R.handle,
    ← canonAuthPrimC_pqAuthMFOpB W R.finish]
  rfl

@[simp] theorem redOps2B_canonAuthPrimR2_pqAuthMFOpB {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (W : CanonWidths)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B pqAuthMFOpB (canonAuthPrimR2 W R) = redOps2B pqAuthMFOpB R := by
  dsimp only [redOps2B, canonAuthPrimR2, CanonComp.mapQueryRed2]
  rw [← canonAuthPrimC_pqAuthMFOpB W R.init, ← canonAuthPrimC_pqAuthMFOpB W R.handlePre,
    ← canonAuthPrimC_pqAuthMFOpB W R.chDone, ← canonAuthPrimC_pqAuthMFOpB W R.resume,
    ← canonAuthPrimC_pqAuthMFOpB W R.handlePost, ← canonAuthPrimC_pqAuthMFOpB W R.finish]
  rfl

@[simp] theorem redOpsB_canonPrfMkR_pqAuthMFOpB {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqPrfMkIface G Cd rIn aIn aOut out) :
    redOpsB pqAuthMFOpB (canonPrfMkR W R) = redOpsB pqAuthMFOpB R := by
  dsimp only [redOpsB, canonPrfMkR, CanonComp.mapQueryRed]
  rw [← canonPrfMkC_pqAuthMFOpB W R.init, ← canonPrfMkC_pqAuthMFOpB W R.handle,
    ← canonPrfMkC_pqAuthMFOpB W R.finish]
  rfl

@[simp] theorem redOpsB_canonPrfHmacR_pqAuthMFOpB {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out) :
    redOpsB pqAuthMFOpB (canonPrfHmacR W R) = redOpsB pqAuthMFOpB R := by
  dsimp only [redOpsB, canonPrfHmacR, CanonComp.mapQueryRed]
  rw [← canonPrfHmacC_pqAuthMFOpB W R.init, ← canonPrfHmacC_pqAuthMFOpB W R.handle,
    ← canonPrfHmacC_pqAuthMFOpB W R.finish]
  rfl

/-- Canonicalized re-sampled **hoisted** `KeyInd` `shcr` reduction at `tightWidths`. -/
@[expose] def canonKiShcrHR2 (S : Setup) (b : QueryBudget) (w : Nat) (hw : 0 < w) :=
  reSampR2 (pqBaseSampFn w hw)
    (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))

end CanonInvariance

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
