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
  tlPrimKeyInd tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt2 runAt3
  runAt4 runAt5 runAt6 shcrLiftLegArmK shcrRoArmK roShadowQueryC shcrRoListAtomicE wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrAccArmPostKH shcrInitArmPostKH shcrInitArmPreKH shcrKindHandlePostCH shcrKindHandlePreCH
   shcrKindResumeCH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (gdh1KeyKindInitC initParams1KeyKindC liftSigDdhNoFgArm liftSigDdhSessArm
   shcr1KeyKindBaseInit shcr1KeyKindInitC sig1KeyKindBaseInit sig1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindFinishCH gdh1KeyKindHandleCH
   shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcrKeyInd1KeyKindAtomicProgH sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (liftAuthPrim1 shcrAuth1KeyKindProgH shcrBaseArmC shcrKindHandlePostC shcrKindHandlePreC
   shcrKindInitC shcrKindResumeC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindHandleH a1g2KindProgH a1s2KindHandleH a1s2KindProgH)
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
       simp; try rfl)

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

/-! ## 3. Closed `redOpsB pqMFOpB` / `redOps2B pqMFOpB` for the 3 hoisted `KeyInd` programs -/

private theorem sigKH_handle_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqMFOpB (sigKeyInd1KeyKindAtomicProgH S b).handle = true := by
  show sCompOpsB pqMFOpB (sig1KeyKindHandleCH S b) = true
  refine compOpsB_dispatch S rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

/-- **1. `sigKeyInd1KeyKindAtomicProgH` passes `redOpsB pqMFOpB`.** -/
theorem sigKH_pqMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqMFOpB (sigKeyInd1KeyKindAtomicProgH S b) = true := by
  refine redOpsB_of_sites ?_ (sigKH_handle_pqMF S b) (by as_aux_lemma => kernel_rfl)
  show sCompOpsB pqMFOpB (sig1KeyKindInitC S b) = true
  simp only [sig1KeyKindInitC, sig1KeyKindBaseInit,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV]
  split <;> as_aux_lemma => kernel_rfl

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
    all_goals as_aux_lemma => kernel_rfl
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
    · as_aux_lemma => kernel_rfl
    refine hChoose _ _ _ _ ?_ ?_ <;> intros <;> refine hChoose _ _ _ _ ?_ ?_ <;>
      intros <;> (split <;> as_aux_lemma => kernel_rfl)
  show sCompOpsB pqMFOpB (gdh1KeyKindInitC S b) = true
  unfold gdh1KeyKindInitC
    Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.gdh1KeyKindBaseInit
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  simp only [mapComp]
  refine compOpsB_bind
    (compOpsB_bind rfl (compOpsB_bind (hParams _) (by as_aux_lemma => kernel_rfl)))
    (by as_aux_lemma => kernel_rfl)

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

private theorem gdhKH_handle_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqMFOpB (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle = true := by
  show sCompOpsB pqMFOpB (gdh1KeyKindHandleCH S b) = true
  unfold gdh1KeyKindHandleCH; dsimp only
  refine compOpsB_dispatch S rfl
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_liftNoFg_pqMF S ?_ ?_)
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_liftNoFg_pqMF S ?_ ?_)
    (gdhKH_liftSess_pqMF S ?_ ?_) (gdhKH_liftSess_pqMF S ?_ ?_)
    (gdhKH_liftSess_pqMF S ?_ ?_) (gdhKH_liftSess_pqMF S ?_ ?_)
    (gdhKH_liftNoFg_pqMF S ?_ ?_) ?_ rfl
    (gdhKH_liftNoFg_pqMF S ?_ ?_) (gdhKH_liftNoFg_pqMF S rfl ?_)
    (gdhKH_liftNoFg_pqMF S ?_ ?_)
  all_goals as_aux_lemma => kernel_rfl

/-- **2. `fgKeyInd1KeyGapDhKindAtomicProgH` passes `redOpsB pqMFOpB`.** -/
theorem gdhKH_pqMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqMFOpB (fgKeyInd1KeyGapDhKindAtomicProgH S b) = true := by
  refine redOpsB_of_sites (gdhKH_init_pqMF S b) (gdhKH_handle_pqMF S b) ?_
  show sCompOpsB pqMFOpB (gdh1KeyKindFinishCH S b) = true
  unfold gdh1KeyKindFinishCH; dsimp only
  refine compOpsB_runAt2 rfl rfl ?_
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.liftGdhAtomic
  exact compOpsB_mapComp_tlSigDdhKeyInd_pqMF _ (by as_aux_lemma => kernel_rfl)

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
  refine compOpsB_bind ?_ (by as_aux_lemma => kernel_rfl)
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
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by as_aux_lemma => kernel_rfl))) rfl

private theorem compOpsB_shcrInitArmPostKH_pqMF (S : Setup) (K_on capRo N_s : Nat) (opk : Bool) :
    sCompOpsB pqMFOpB (shcrInitArmPostKH S K_on capRo N_s opk) = true := by
  unfold shcrInitArmPostKH
  refine compOpsB_bind (compOpsB_runAt2 rfl (by as_aux_lemma => kernel_rfl)
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by cases opk <;> as_aux_lemma => kernel_rfl))) ?_
  refine compOpsB_caseSum rfl rfl ?_
  refine compOpsB_bind
    (compOpsB_roShadowQueryC_prim_pqMF capRo (exprOpsB_shcrRoListAtomicE_pqMF _ rfl) rfl rfl) ?_
  exact compOpsB_bind (compOpsB_runAt4 rfl rfl rfl rfl
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by as_aux_lemma => kernel_rfl))) rfl

private theorem compOpsB_shcrInitArmPreKH_pqMF (S : Setup) (K_on capRo N_s : Nat) (opk : Bool) :
    sCompOpsB pqMFOpB (shcrInitArmPreKH S K_on capRo N_s opk) = true := by
  unfold shcrInitArmPreKH
  refine compOpsB_bind (compOpsB_runAt2 rfl (by as_aux_lemma => kernel_rfl)
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by cases opk <;> as_aux_lemma => kernel_rfl))) ?_
  refine sCompOpsB_caseOpt rfl ?_ rfl
  exact compOpsB_bind ((compOpsB_rename _ _ wkTop3).trans
    (compOpsB_shcrInitArmPostKH_pqMF S K_on capRo N_s opk)) rfl

private theorem compOpsB_shcrAccArmPostKH_pqMF (S : Setup) (K_on capRo N_o : Nat) (opk : Bool) :
    sCompOpsB pqMFOpB (shcrAccArmPostKH S K_on capRo N_o opk) = true := by
  unfold shcrAccArmPostKH
  refine compOpsB_bind (compOpsB_runAt2 rfl (by as_aux_lemma => kernel_rfl)
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by cases opk <;> as_aux_lemma => kernel_rfl))) ?_
  refine sCompOpsB_caseOpt rfl rfl ?_
  refine compOpsB_bind
    (compOpsB_roShadowQueryC_prim_pqMF capRo (exprOpsB_shcrRoListAtomicE_pqMF _ rfl) rfl rfl) ?_
  exact compOpsB_bind (compOpsB_runAt5 rfl rfl rfl rfl (by as_aux_lemma => kernel_rfl)
    (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by cases opk <;> as_aux_lemma => kernel_rfl))) rfl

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
  all_goals as_aux_lemma => kernel_rfl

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
  all_goals as_aux_lemma => kernel_rfl

/-- **3. `shcrKeyInd1KeyKindAtomicProgH` passes `redOps2B pqMFOpB`.** -/
theorem shcrKH_pqMFOpB (S : Setup) (b : QueryBudget) :
    redOps2B pqMFOpB (shcrKeyInd1KeyKindAtomicProgH S b) = true := by
  refine redOps2B_of_sites ?_ (shcrKH_handlePre_pqMF S b) (by as_aux_lemma => kernel_rfl) ?_
    (shcrKH_handlePost_pqMF S b) (by as_aux_lemma => kernel_rfl)
  · simp only [shcrKeyInd1KeyKindAtomicProgH, shcr1KeyKindInitC, shcr1KeyKindBaseInit]
    split <;> as_aux_lemma => kernel_rfl
  · show sCompOpsB pqMFOpB (shcr1KeyKindResumeCH S b) = true
    unfold shcr1KeyKindResumeCH shcrKindResumeCH; dsimp only
    refine compOpsB_bind (compOpsB_runAt3 rfl rfl rfl
      (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by as_aux_lemma => kernel_rfl))) ?_
    refine compOpsB_bind
      (compOpsB_roShadowQueryC_prim_pqMF _ (exprOpsB_shcrRoListAtomicE_pqMF _ rfl) rfl rfl) ?_
    exact compOpsB_bind (compOpsB_runAt6 rfl rfl rfl rfl rfl rfl
      (compOpsB_mapComp_tlPrimKeyInd_pqMF _ (by as_aux_lemma => kernel_rfl))) rfl

end LegacyLiftHelpers

/-! ## 4. Closed `redOpsB pqAuthMFOpB` / `redOps2B pqAuthMFOpB` for hoisted `Auth` programs -/

section AuthPrograms

/-- **4. `a1s2KindProgH` passes `redOpsB pqAuthMFOpB`.** -/
theorem a1s2H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (a1s2KindProgH S b) = true := by
  refine redOpsB_of_sites (by as_aux_lemma => kernel_rfl) ?_ (by as_aux_lemma => kernel_rfl)
  show sCompOpsB pqAuthMFOpB (a1s2KindHandleH S b) = true
  refine compOpsB_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

/-- **5. `a1g2KindProgH` passes `redOpsB pqAuthMFOpB`.** -/
theorem a1g2H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (a1g2KindProgH S b) = true := by
  refine redOpsB_of_sites ?_ ?_ (by as_aux_lemma => kernel_rfl)
  · simp only [a1g2KindProgH, a1g2KindInit,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
    repeat' split
    all_goals as_aux_lemma => kernel_rfl
  · show sCompOpsB pqAuthMFOpB (a1g2KindHandleH S b) = true
    refine compOpsB_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals as_aux_lemma => kernel_rfl

private theorem compOpsB_liftAuthPrim1_pqAuthMF {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : sExprOpsB pqAuthMFOpB e = true) (hc : sCompOpsB legacyLitMFB c = true) :
    sCompOpsB pqAuthMFOpB (liftAuthPrim1 c e) = true :=
  compOpsB_bind he
    ((compOpsB_rename pqAuthMFOpB (mapComp tlAuthPrim c) _).trans
      (compOpsB_mapComp_tlAuthPrim_pqAuthMF c hc))

private theorem shcrAH_handlePre_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqAuthMFOpB (shcrAuth1KeyKindProgH S b).handlePre = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePreC, shcrBaseArmC]
  refine compOpsB_dispatchAuthQ rfl
    (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl) rfl)
    (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl) rfl)
    (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl) rfl)
    (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl) rfl)
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_)
      (sCompOpsB_caseOpt rfl
        (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) ?_) rfl) rfl))
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_)
      (sCompOpsB_caseOpt rfl
        (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) ?_) rfl) rfl))
    (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) ?_) rfl)
    (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) ?_) rfl)
    ?_ ?_ ?_
    (compOpsB_bind (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl) rfl)
  all_goals as_aux_lemma => kernel_rfl

private theorem shcrAH_handlePost_pqMF (S : Setup) (b : QueryBudget) :
    sCompOpsB pqAuthMFOpB (shcrAuth1KeyKindProgH S b).handlePost = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC, shcrBaseArmC]
  refine compOpsB_dispatchAuthQ rfl
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl)
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl)
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl)
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl)
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) ?_)
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) ?_)
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) ?_)
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) ?_)
    ?_ ?_ ?_
    (compOpsB_bind (compOpsB_liftAuthPrim1_pqAuthMF rfl ?_) rfl)
  all_goals as_aux_lemma => kernel_rfl

/-- **6. `shcrAuth1KeyKindProgH` passes `redOps2B pqAuthMFOpB`.** -/
theorem shcrAH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOps2B pqAuthMFOpB (shcrAuth1KeyKindProgH S b) = true := by
  refine redOps2B_of_sites ?_ (shcrAH_handlePre_pqMF S b) (by as_aux_lemma => kernel_rfl) ?_
    (shcrAH_handlePost_pqMF S b) (by as_aux_lemma => kernel_rfl)
  · simp only [shcrAuth1KeyKindProgH, shcrKindInitC]
    refine compOpsB_bind (compOpsB_mapComp_tlAuthPrim_pqAuthMF _ ?_) (by as_aux_lemma => kernel_rfl)
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC]
    split <;> as_aux_lemma => kernel_rfl
  · simp only [shcrAuth1KeyKindProgH, shcrKindResumeC]
    exact compOpsB_bind
      (compOpsB_liftAuthPrim1_pqAuthMF rfl (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)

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
