/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Guard-Refining `eraseLoopsC` + `decide +kernel` DX Engine (`KiV2SigGdhDXBase`)
-/

public section

set_option autoImplicit false

open scoped ReductionDsl
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedTy exprRename mapComp
  mapExpr mapOpExpr tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (gdh1KeyActiveStateTy
  sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  fgSessCtrTy fgShadowAtomicTy)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll
  gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (AvoidsDhSecrets EnvAvoidsDh
  compNoDhB compNoDhB_sound exprNoDhB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp BShpOK CompHooks
  DXRes EnvBShp EnvBShpOK FuelPoly LoopCapTag compLoopCaps evalCompDXG evalExprDXG
  exprLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (layFlat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK CompHooksOK
  OpHookOK evalCompDXG_sound evalExprDXG_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths castPB mapQueryComp
  tightWidths widenPBE widenPBE_eval widenSigDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_foldML_mono
  gsupp_iterM_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncQuery
  truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (authDeclAns declLe_truncVal
  truncE_eval_eq_truncVal truncVal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (gsupp_mapQueryComp_subset_in)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthSigDdhArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts (bcapQKi bcapQKi_ok kiOpH
  kiOpH_ok kiRawAns kiRawAns_finite kiRawBitsQ kiRawSiteD kiSOut kiSOut_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (bytesBot compLoopCapsP
  eraseLoopsC eraseLoopsC_compRename eraseLoopsE evalCompDXG_eraseLoopsC
  evalExprDXG_eraseLoopsE exprLoopCapsP polyLe polyLe_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (pqEMF_opX_pbytesTakeK
  pqEMF_opX_pbytesWiden)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr Iface Ty Var foldML iterM
  pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open Set (image preimage)
open SignalPqxdh (Setup)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.LegacyCosted (pqGapDhIface pqxdhOps)
open SignalPqxdh.Security.ReductionDsl.KeyInd (accQTy initQTy keyIndRespTy keyIndStateTy
  liftGdhToSigDdh paramsTy simTy)
open SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase

open OracleComp OracleSpec
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (gdhLift1Key
  roParsedPostPosShadowAtomicC roParsedShadowAtomicC roRawFallbackShadowAtomicC)
open SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open PqCanonKiShcrCerts (kiS0)
open AuthMkSimDynXHooks (FuelPoly.lin)

export PqCanonKiShcrCerts (eraseLoopsE eraseLoopsC compLoopCapsP kiS0)
export PqCanonKiShcrCerts (polyLe polyLe_eval)

private abbrev AIf := pqAuthSigAndDdhIface
local notation "TyA" => Ty pqAtomicSig
local notation "LegS" => _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
local notation "AE" => Expr pqAtomicOps
local notation "AC" => Comp pqAtomicOps pqAuthSigAndDdhIface
local notation "TrC" => canonKiTruncC tightWidths

/-! ## §1. Polymorphic `eraseLoopsC` & `compLoopCapsP` Bridges -/

@[expose] def mapL {Γ t} (c : Comp pqxdhOps LegS Γ t) := pqSigDdhToAuthC (mapComp tlSigDdhKeyInd c)
@[expose] def mapG {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) := mapL (liftGdhToSigDdh c)

private theorem exprNoDhB_eraseLoopsE {Γ t} (e : AE Γ t) : exprNoDhB (eraseLoopsE e) = exprNoDhB e := by
  induction e <;> simp only [eraseLoopsE, exprNoDhB, *]
private theorem compNoDhB_eraseLoopsC {ι T} {I : Iface (ι := ι) pqAtomicSig T} {Γ t}
    (c : Comp pqAtomicOps I Γ t) : compNoDhB (eraseLoopsC c) = compNoDhB c := by
  induction c <;> simp only [eraseLoopsC, compNoDhB, exprNoDhB_eraseLoopsE, *]

private theorem eraseLoopsE_mapExpr {Γ t} (e : Expr pqxdhOps Γ t) :
    eraseLoopsE (mapExpr e) = mapExpr (eraseLoopsE e) := by
  induction e with
  | op o _ ih => rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> exact congrArg _ ih
  | _ => simp only [eraseLoopsE, mapExpr, *]

theorem eraseLoopsC_mapComp {Γ t} (c : Comp pqxdhOps LegS Γ t) :
    eraseLoopsC (mapComp tlSigDdhKeyInd c) = mapComp tlSigDdhKeyInd (eraseLoopsC c) := by
  induction c with
  | sample s _ => cases s <;> rfl
  | query g e =>
    rcases g with pt | (_ | ⟨⟩)
    · cases pt <;> first | exact congrArg _ (eraseLoopsE_mapExpr e) | rfl
    · exact congrArg _ (eraseLoopsE_mapExpr e)
    · exact congrArg _ (eraseLoopsE_mapExpr e)
  | _ => simp only [eraseLoopsC, mapComp, eraseLoopsE_mapExpr, *]

theorem liftGdhComp_eq_liftGdhToSigDdh {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    liftGdhComp c = liftGdhToSigDdh c := by
  induction c with | sample _ _ => rfl | query g _ => rcases g with _ | ⟨⟩ <;> rfl | _ => simp only [liftGdhComp, liftGdhToSigDdh, *]

theorem eraseLoopsC_liftGdhComp {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    eraseLoopsC (liftGdhComp c) = liftGdhComp (eraseLoopsC c) := by
  induction c with | sample _ _ => rfl | query g _ => rcases g with _ | ⟨⟩ <;> rfl | _ => simp only [eraseLoopsC, liftGdhComp, *]

theorem eraseLoopsC_toAuth {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    eraseLoopsC (pqSigDdhToAuthC c) = pqSigDdhToAuthC (eraseLoopsC c) := by
  induction c with | query g _ => rcases g with _ | (_ | ⟨⟩) <;> rfl | _ => simp only [eraseLoopsC, pqSigDdhToAuthC, *]

theorem eraseLoopsC_rename {ι T} {I : Iface (ι := ι) pqAtomicSig T} {Γ Δ t}
    (r : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t) :
    eraseLoopsC (compRename r c) = compRename r (eraseLoopsC c) :=
  eraseLoopsC_compRename r c

private theorem exprLoopCapsP_eq {Γ t} (e : AE Γ t) : exprLoopCaps e = exprLoopCapsP e := by
  induction e <;> simp only [exprLoopCaps, exprLoopCapsP, *]

theorem compLoopCapsP_eq {ι T} {I : Iface (ι := ι) pqAtomicSig T} {Γ t} (c : Comp pqAtomicOps I Γ t) :
    compLoopCaps c = compLoopCapsP c := by
  induction c <;> simp only [compLoopCaps, compLoopCapsP, exprLoopCapsP_eq, *]

private theorem exprLoopCapsP_mapExpr {Γ t} (e : Expr pqxdhOps Γ t) :
    exprLoopCapsP (mapExpr e) = exprLoopCapsP e := by
  induction e with
  | op o _ ih => rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> (simp only [mapExpr, mapOpExpr, aop, exprLoopCapsP]; exact ih)
  | _ => simp only [mapExpr, exprLoopCapsP, *]

@[expose] def noUnsupB : {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} →
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} → Comp pqxdhOps LegS Γ t → Bool
  | _, _, .ret _ => true | _, _, .sample _ a => (exprLoopCapsP a).isEmpty
  | _, _, .query g _ => match g with
    | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
    | .inl (.sigSign _) | .inl (.sigVerify _) | .inl .kemKeyGen | .inl .kemEncaps
    | .inl .kemDecaps | .inl (.hkdfDerive96 _) | .inr _ => true | .inl _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => noUnsupB c && noUnsupB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noUnsupB b

private theorem exprLoopCapsP_erase_len {Γ t} (e : Expr pqxdhOps Γ t) :
    (exprLoopCapsP (eraseLoopsE e)).length = (exprLoopCapsP e).length := by
  induction e <;> simp [eraseLoopsE, exprLoopCapsP, *]

private theorem noUnsupB_erase {Γ t} (c : Comp pqxdhOps LegS Γ t) :
    noUnsupB (eraseLoopsC c) = noUnsupB c := by
  induction c with
  | sample _ a =>
    simp only [eraseLoopsC, noUnsupB]
    exact Bool.eq_iff_iff.mpr (by rw [List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, exprLoopCapsP_erase_len])
  | query g _ =>
    rcases g with pt | _
    · cases pt <;> rfl
    · rfl
  | _ => simp only [eraseLoopsC, noUnsupB, *]

theorem noUnsupB_of_erase {Γ t} {c c0 : Comp pqxdhOps LegS Γ t}
    (h : eraseLoopsC c = eraseLoopsC c0) (h0 : noUnsupB c0 = true) : noUnsupB c = true := by
  rwa [← noUnsupB_erase c, h, noUnsupB_erase c0]

theorem compLoopCapsP_mapComp {Γ t} (c : Comp pqxdhOps LegS Γ t) (hU : noUnsupB c = true) :
    compLoopCapsP (mapComp tlSigDdhKeyInd c) = compLoopCapsP c := by
  induction c with
  | ret _ => exact exprLoopCapsP_mapExpr _
  | sample s a => have ha := List.isEmpty_iff.mp hU; cases s <;> exact ha.symm
  | query g e =>
    rcases g with pt | (_ | ⟨⟩)
    · cases pt <;> (try exact absurd hU Bool.false_ne_true) <;> exact exprLoopCapsP_mapExpr e
    · exact exprLoopCapsP_mapExpr e
    · exact exprLoopCapsP_mapExpr e
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
    dsimp only [noUnsupB] at hU; rw [Bool.and_eq_true] at hU
    simp only [mapComp, compLoopCapsP, exprLoopCapsP_mapExpr, ihc hU.1, ihk hU.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [noUnsupB] at hU; simp only [mapComp, compLoopCapsP, exprLoopCapsP_mapExpr, ih hU]

theorem compLoopCapsP_liftGdhComp {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLoopCapsP (liftGdhComp c) = compLoopCapsP c := by
  induction c with | sample _ _ => rfl | query g _ => rcases g with _ | ⟨⟩ <;> rfl | _ => simp only [liftGdhComp, compLoopCapsP, *]

theorem compLoopCapsP_toAuth {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    compLoopCapsP (pqSigDdhToAuthC c) = compLoopCapsP c := by
  induction c with | query g _ => rcases g with _ | (_ | ⟨⟩) <;> rfl | _ => simp only [pqSigDdhToAuthC, compLoopCapsP, *]

private theorem exprLoopCapsP_rename {Γ Δ t} (r : ∀ {a}, Var Γ a → Var Δ a) (e : AE Γ t) :
    exprLoopCapsP (exprRename r e) = exprLoopCapsP e := by
  induction e generalizing Δ <;> simp only [exprRename, exprLoopCapsP, *]

theorem compLoopCapsP_rename {ι T} {I : Iface (ι := ι) pqAtomicSig T} {Γ Δ t}
    (r : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t) :
    compLoopCapsP (compRename r c) = compLoopCapsP c := by
  induction c generalizing Δ <;> simp only [compRename, compLoopCapsP, exprLoopCapsP_rename, *]

theorem compLoopCaps_mapL {Γ t} (c : Comp pqxdhOps LegS Γ t) (hU : noUnsupB c = true) :
    compLoopCaps (mapL c) = compLoopCapsP c := by
  rw [compLoopCapsP_eq, mapL, compLoopCapsP_toAuth]; exact compLoopCapsP_mapComp c hU

theorem compLoopCaps_mapG {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t)
    (hU : noUnsupB (liftGdhToSigDdh c) = true) : compLoopCaps (mapG c) = compLoopCapsP c := by
  rw [mapG, compLoopCaps_mapL _ hU, ← liftGdhComp_eq_liftGdhToSigDdh, compLoopCapsP_liftGdhComp]

/-! ## §2. `kiTruncCH` Direct-AST Truncation Bridge -/

private noncomputable def kiCanonTag (W : CanonWidths) : AIf.Tag → AIf.Tag
  | .inl (.inl (.sigSign _)) => .inl (.inl (.sigSign W.sig))
  | .inl (.inl (.sigVerify _)) => .inl (.inl (.sigVerify W.sig))
  | .inl (.inl (.hkdfDerive96 _)) => .inl (.inl (.hkdfDerive96 W.hkdf))
  | .inr (.inl _) => .inr (.inl W.sig)
  | g => g

@[expose] def kiTagInRangeB : Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf.Tag → Bool
  | .inl (.inl (.sigSign m)) | .inl (.inl (.sigVerify m)) | .inr (.inl m) => m.val.ble tightWidths.sig.val
  | .inl (.inl (.hkdfDerive96 m)) => m.val.ble tightWidths.hkdf.val
  | .inl (.inl _) | .inr (.inr ()) => true
  | .inl (.inr _) => false

@[expose] def compInRangeB : {Γ : List TyA} → {t : TyA} → AC Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => kiTagInRangeB g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => compInRangeB c && compInRangeB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compInRangeB b

private theorem compInRangeB_eraseLoopsC {Γ t} (c : AC Γ t) : compInRangeB (eraseLoopsC c) = compInRangeB c := by
  induction c <;> simp only [eraseLoopsC, compInRangeB, *]

private noncomputable def kiCastDom (g : AIf.Tag) : (AIf.dom g).denote → (AIf.dom (kiCanonTag tightWidths g)).denote :=
  match g with
  | .inl (.inl pt) => by cases pt <;> exact id | .inl (.inr fm) => by cases fm <;> exact id
  | .inr (.inl _) | .inr (.inr _) => id

private noncomputable def kiCastCod (g : AIf.Tag) : (AIf.cod (kiCanonTag tightWidths g)).denote → (AIf.cod g).denote :=
  match g with
  | .inl (.inl pt) => by cases pt <;> exact id | .inl (.inr fm) => by cases fm <;> exact id
  | .inr (.inl _) | .inr (.inr _) => id

private noncomputable def kiTruncTagB : AIf.Tag → Bool | .inr (.inr ()) => false | _ => true

private def kiTruncAns : AnsPred AIf :=
  fun g x y => kiTagInRangeB g = true ∧
    ∃ y₀, kiRawAns (kiCanonTag tightWidths g) (kiCastDom g x) y₀ ∧
      y = if kiTruncTagB g then truncVal (AIf.cod g) (kiCastCod g y₀) else kiCastCod g y₀

private theorem gsuppFiniteAll_kiTruncAns : GsuppFiniteAll AIf kiTruncAns :=
  gsupp_finite_of_ansFinite kiTruncAns fun g x => by
    by_cases hr : kiTagInRangeB g = true
    · exact ((kiRawAns_finite (kiCanonTag tightWidths g) (kiCastDom g x)).image
        (fun y₀ => if kiTruncTagB g then truncVal (AIf.cod g) (kiCastCod g y₀) else kiCastCod g y₀)).subset
        fun _ ⟨_, y₀, hy₀, h⟩ => ⟨y₀, hy₀, h.symm⟩
    · have hempty : { y | kiTruncAns g x y } = ∅ :=
        Set.ext fun y => by simp [kiTruncAns, hr]
      rw [hempty]
      exact Set.finite_empty

private noncomputable def kiTruncSiteD (w : ℕ) : SiteD pqAtomicOps AIf :=
  ⟨(pqEMF w).opX, fun _ _ => 6, fun g x => kiRawBitsQ w (kiCanonTag tightWidths g) (kiCastDom g x) + 600_040⟩

@[expose] def declShpExact : (t : TyA) → BShp t
  | .base (.pbytes m) | .base (.bytes m) => ⟨m.val, 0⟩
  | .base _ => ⟨0, 0⟩ | .nat => none | .unit | .bool => ()
  | .opt t | .list t | .tbl t => declShpExact t
  | .prod t u | .sum t u => (declShpExact t, declShpExact u)

private def truncCodB : TyA → Bool
  | .base (.bytes _) | .sum _ _ | .list _ | .tbl _ => false
  | .prod a b => truncCodB a && truncCodB b | .opt a => truncCodB a | _ => true

private theorem declShpExact_ok (L : ℕ) : ∀ (t : TyA), truncCodB t = true →
    ∀ (v : t.denote), DeclLe t v → BShpOK L t (declShpExact t) v
  | .base b, hb, _, h => by
    cases b with | pbytes _ => exact h.trans (by simp [declShpExact, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval]) | bytes _ => simp [truncCodB] at hb | _ => trivial
  | .prod a b, hb, v, ⟨h1, h2⟩ => by
    simp only [truncCodB, Bool.and_eq_true] at hb
    exact ⟨declShpExact_ok L a hb.1 v.1 h1, declShpExact_ok L b hb.2 v.2 h2⟩
  | .opt a, hb, _, h => fun x hx => declShpExact_ok L a hb x (h x hx)
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ => trivial
  | .sum _ _, hb, _, _ | .list _, hb, _, _ | .tbl _, hb, _, _ => by simp [truncCodB] at hb

@[expose] def argLenShpOK : (g : Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf.Tag) → BShp (Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf.dom g) → Bool
  | .inl (.inl (.sigSign _)), sh | .inl (.inl (.sigVerify _)), sh => sh.2.1.c.ble (2 ^ 32)
  | .inl (.inl (.hkdfDerive96 _)), sh | .inr (.inl _), sh => sh.c.ble (2 ^ 32)
  | _, _ => true

private theorem argLenShpOK_sound (g : AIf.Tag) (sh : BShp (AIf.dom g)) (x : (AIf.dom g).denote)
    (hr : kiTagInRangeB g = true) (ha : argLenShpOK g sh = true) (hx : BShpOK 0 (AIf.dom g) sh x) :
    AuthSigDdhArgLen (2 ^ 32) g x := by
  rcases g with (pt | _) | (_ | ⟨⟩)
  · cases pt with
    | sigSign _ | sigVerify _ => exact (hx.2.1.trans (by simp [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval])).trans (Nat.ble_eq.mp ha)
    | hkdfDerive96 _ => exact (hx.trans (by simp [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval])).trans (Nat.ble_eq.mp ha)
    | _ => trivial
  · cases hr
  · exact (hx.trans (by simp [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval])).trans (Nat.ble_eq.mp ha)
  · trivial

@[expose] def kiTruncQOut (g : Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf.Tag) (sh : BShp (Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf.dom g)) : Option (FuelPoly × BShp (Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf.cod g)) :=
  if kiTagInRangeB g && layFlat (pqAuthSigDdhAnsBridge.codLay g) && argLenShpOK g sh then
    let cap := auSigDdhCapG (2 ^ 15) g
    (bcapQKi g sh).map fun a => (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks.FuelPoly.lin (49 * a.c + 68 * cap + 614_538) (49 * a.kq), declShpExact (Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf.cod g))
  else none

@[expose] def kiTruncCH : CompHooks Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf := ⟨kiSOut, kiTruncQOut⟩

private theorem declShpExact_cod_ok (L : ℕ) (g : AIf.Tag) (hr : kiTagInRangeB g = true)
    (y : (AIf.cod g).denote) (hd : g ≠ .inr (.inr ()) → DeclLe (AIf.cod g) y) :
    BShpOK L (AIf.cod g) (declShpExact (AIf.cod g)) y := by
  rcases g with (pt | _) | (_ | ⟨⟩)
  · cases pt <;> exact declShpExact_ok L _ rfl y (hd nofun)
  · cases hr
  · exact declShpExact_ok L _ rfl y (hd nofun)
  · trivial

private theorem kiTruncCH_ok (F : AuthKindFuels) (M L : ℕ) {w : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) :
    CompHooksOK F M L kiTruncAns (kiTruncSiteD w) kiTruncCH := by
  refine ⟨kiSOut_ok F M L, fun g sh r hr x hx => ?_⟩
  simp only [kiTruncCH, kiTruncQOut] at hr; split at hr
  · rename_i hfl; simp only [Bool.and_eq_true, Option.map_eq_some_iff] at hfl hr
    obtain ⟨a, ha, rfl⟩ := hr; have hE := bcapQKi_ok hw0 L g sh a x ha hx
    have hqEq : kiRawBitsQ w (kiCanonTag tightWidths g) (kiCastDom g x) = kiRawBitsQ w g x := by
      rcases g with (pt | _) | (_ | ⟨⟩) <;> first | (cases pt <;> rfl) | rfl | cases hfl.1.1
    refine ⟨?_, fun y ⟨_, _, _, hy⟩ => declShpExact_cod_ok L g hfl.1.1 y fun hne => by
      have htb : kiTruncTagB g = true := by
        rcases g with (_ | _) | (_ | ⟨⟩) <;> first | rfl | exact (hne rfl).elim
      rw [hy, ite_eq_left htb]; exact declLe_truncVal _ _⟩
    dsimp only [kiTruncSiteD]; rw [hqEq]
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks.FuelPoly.lin, kiRawBitsQ, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval] at hE ⊢
    generalize (MainSecurity.BitCodec.encode (pqAuthSigDdhAnsBridge.toQ g x)).length = E at hE ⊢
    rw [Nat.mul_assoc]; omega
  · cases hr

private def laySimpleB : {t : TyA} → Lay t → Bool
  | _, .base (b : AtomicSort) _ => match b with | .pbytes _ => true | _ => false
  | _, .bool => true | _, .prod L₁ L₂ => laySimpleB L₁ && laySimpleB L₂ | _, .opt L₁ => laySimpleB L₁ | _, _ => false

private def layLeaves : {t : TyA} → Lay t → ℕ
  | _, .base _ _ => 1 | _, .prod L₁ L₂ => layLeaves L₁ + layLeaves L₂ | _, .opt L₁ => layLeaves L₁ | _, _ => 0

private noncomputable def argLenSiteD (B : ℕ) : SiteD pqAtomicOps AIf :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun g x => by classical exact if AuthSigDdhArgLen (2 ^ 32) g x then 0 else B + 1⟩

private theorem kiTruncCH_ok_argLen (F : AuthKindFuels) (M B : ℕ) :
    CompHooksOK F M 0 authDeclAns (argLenSiteD B) kiTruncCH := by
  refine ⟨fun s sh r hr x hx => ⟨Nat.zero_le _, (kiSOut_ok F M 0 s sh r hr x hx).2⟩, fun g sh r hr x hx => ?_⟩
  simp only [kiTruncCH, kiTruncQOut] at hr; split at hr
  · rename_i hfl; simp only [Bool.and_eq_true, Option.map_eq_some_iff] at hfl hr
    obtain ⟨_, _, rfl⟩ := hr
    exact ⟨by simp only [argLenSiteD, argLenShpOK_sound g sh x hfl.1.1 hfl.2 hx, ↓reduceIte]; exact Nat.zero_le _,
      fun y hd => declShpExact_cod_ok 0 g hfl.1.1 y fun hne => hd (by
        rcases g with (_ | _) | (_ | ⟨⟩)
        · trivial
        · cases hfl.1.1
        · trivial
        · exact (hne rfl).elim)⟩
  · cases hr

private theorem exprWork_widenPBE_le {w Γ} {k M : ℕ+} (hk : k.val ≤ M.val) (e : AE Γ (.base (.pbytes k))) (ρ : Env Γ) :
    exprWork (pqEMF w).opX (widenPBE k M e) ρ ≤ exprWork (pqEMF w).opX e ρ + 10 := by
  have hCast : ∀ {a b : ℕ+} (h : a = b) (e' : AE Γ (.base (.pbytes a))),
      exprWork (pqEMF w).opX (castPB h e') ρ = exprWork (pqEMF w).opX e' ρ := by rintro _ _ rfl _; rfl
  unfold widenPBE; split_ifs with h1 h2
  · rw [hCast]; omega
  · rw [hCast, exprWork, pqEMF_opX_pbytesWiden]; omega
  · exact absurd (Nat.lt_of_le_of_ne hk fun he => h1 (Subtype.ext he)) h2

private theorem widenSigDom_props {w Γ} {m M : ℕ+} (hm : m.val ≤ M.val)
    (e : AE Γ (.prod (.base (.pbytes 32)) (.prod (.base (.pbytes m)) (.base (.pbytes 64))))) (ρ : Env Γ) :
    exprWork (pqEMF w).opX (widenSigDom m M e) ρ ≤ exprWork (pqEMF w).opX e ρ + 10 ∧
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom
  by_cases h : m = M
  · subst h; simp
  · simp only [h, ↓reduceDIte, exprWork, ReductionDsl.Expr.eval, ReductionDsl.Env.get]
    have h1 := exprWork_widenPBE_le (w := w) hm (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    have h2 := widenPBE_eval hm (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    simp only [exprWork, ReductionDsl.Expr.eval, ReductionDsl.Env.get] at h1 h2
    exact ⟨by omega, by rw [h2]⟩

private theorem exprWork_truncE_of_lay (w : ℕ) :
    ∀ {t : TyA} (L : Lay t) (_ : laySimpleB L = true) {Γ} (e : AE Γ t) (ρ : Env Γ),
      exprWork (pqEMF w).opX e ρ = 0 →
      9 * exprWork (pqEMF w).opX (truncE t e) ρ ≤ 38 * (layEnc sEnc L (e.eval ρ)).length + 600 * layLeaves L
  | _, .base b _, hs, _, e, ρ, he => by
    cases b with
    | pbytes k =>
      change 9 * (exprWork (pqEMF w).opX e ρ + (pqEMF w).opX (.pbytesTakeK k k) (e.eval ρ)) ≤ _
      rw [he, Nat.zero_add, pqEMF_opX_pbytesTakeK]; simp only [layEnc, layLeaves, Form1.ByteRange.sEnc_pbytes_length]; omega
    | _ => cases hs
  | _, .bool, _, _, e, ρ, he => by change 9 * exprWork (pqEMF w).opX e ρ ≤ _; rw [he]; exact Nat.zero_le _
  | _, .prod L₁ L₂, hs, _, e, ρ, he => by
    simp only [laySimpleB, Bool.and_eq_true] at hs
    have h1 := exprWork_truncE_of_lay w L₁ hs.1 (.fst e) ρ (by simpa [exprWork] using he)
    have h2 := exprWork_truncE_of_lay w L₂ hs.2 (.snd e) ρ (by simpa [exprWork] using he)
    change 9 * (exprWork (pqEMF w).opX (truncE _ (.fst e)) ρ + exprWork (pqEMF w).opX (truncE _ (.snd e)) ρ) ≤ _
    simp only [ReductionDsl.Expr.eval, layEnc, List.length_append, layLeaves] at h1 h2 ⊢; omega
  | _, .opt L₁, hs, _, e, ρ, he => by
    simp only [truncE, exprWork, he, Nat.zero_add, layLeaves]
    cases hv : e.eval ρ with
    | none => exact Nat.zero_le _
    | some a =>
      have h1 := exprWork_truncE_of_lay w L₁ hs (.var .zero) (.cons a ρ) rfl
      simp only [ReductionDsl.Expr.eval, ReductionDsl.Env.get, layEnc, List.length_cons, Option.elim_some] at h1 ⊢; omega
  | _, .unit, hs, _, _, _, _ | _, .nat, hs, _, _, _, _ | _, .natFix _, hs, _, _, _, _
  | _, .sum _ _, hs, _, _, _, _ | _, .list _, hs, _, _, _, _ | _, .tag _, hs, _, _, _, _ => by cases hs

private theorem exprWork_truncE_cod_le (w : ℕ) (g : AIf.Tag) {Γ}
    (x : (AIf.dom (kiCanonTag tightWidths g)).denote) (y : (AIf.cod (kiCanonTag tightWidths g)).denote)
    (hy : kiRawAns (kiCanonTag tightWidths g) x y) (ρ : Env Γ) :
    exprWork (pqEMF w).opX (truncE (AIf.cod (kiCanonTag tightWidths g)) (.var .zero)) (.cons y ρ) ≤ 600_000 := by
  generalize kiCanonTag tightWidths g = g' at x y hy ⊢
  obtain ⟨hLay1, hLay2, hLay3⟩ : laySimpleB (pqAuthSigDdhAnsBridge.codLay g') = true ∧
      layLeaves (pqAuthSigDdhAnsBridge.codLay g') ≤ 3 ∧
      (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g') y).length ≤ 131072 := by
    rcases g' with (pt | _) | (_ | ⟨⟩)
    · exact ⟨by cases pt <;> rfl, by cases pt <;> exact Nat.ble_eq.mp rfl, hy.2⟩
    · exact hy.1.elim
    · exact ⟨rfl, Nat.ble_eq.mp rfl, hy.2⟩
    · exact ⟨rfl, Nat.ble_eq.mp rfl, hy.2⟩
  have htr := exprWork_truncE_of_lay w (pqAuthSigDdhAnsBridge.codLay g') hLay1 (.var .zero) (.cons y ρ) rfl
  change 9 * exprWork (pqEMF w).opX (truncE (AIf.cod g') (.var .zero)) (.cons y ρ) ≤
    38 * (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g') y).length +
    600 * layLeaves (pqAuthSigDdhAnsBridge.codLay g') at htr
  omega

private theorem dynX_canonKiTruncQuery_le (w : ℕ) {Γ} (g : AIf.Tag) (e : AE Γ (AIf.dom g))
    (hr : kiTagInRangeB g = true) (ρ : Env Γ) :
    dynX kiRawAns (kiRawSiteD w) (canonKiTruncQuery tightWidths g e) ρ ≤ dynX kiTruncAns (kiTruncSiteD w) (.query g e) ρ ∧
    gsupp AIf kiRawAns (wireEval (canonKiTruncQuery tightWidths g e) ρ) ⊆ gsupp AIf kiTruncAns (wireEval (.query g e) ρ) := by
  have hTQ : ∀ (e' : AE Γ (AIf.dom (kiCanonTag tightWidths g)))
      (_ : exprWork (pqEMF w).opX e' ρ ≤ exprWork (pqEMF w).opX e ρ + 10)
      (_ : e'.eval ρ = kiCastDom g (e.eval ρ)) (_ : kiTruncTagB g = true),
      dynX kiRawAns (kiRawSiteD w) (truncQ (.query (I := AIf) (kiCanonTag tightWidths g) e')) ρ ≤
        dynX kiTruncAns (kiTruncSiteD w) (.query g e) ρ ∧
      gsupp AIf kiRawAns (wireEval (truncQ (.query (I := AIf) (kiCanonTag tightWidths g) e')) ρ) ⊆
        (fun y => kiCastCod g y) ⁻¹' gsupp AIf kiTruncAns (wireEval (.query g e) ρ) := fun e' heW heE ht => by
    refine ⟨?_, fun y hy => ?_⟩
    · have hSup : sSup ((fun y => dynX kiRawAns (kiRawSiteD w)
            (.ret (truncE (AIf.cod (kiCanonTag tightWidths g)) (.var .zero))) (.cons y ρ)) ''
          gsupp AIf kiRawAns (wireEval (.query (kiCanonTag tightWidths g) e') ρ)) ≤ 600_000 :=
        csSup_le' fun _ ⟨y, hy, hEq⟩ => hEq ▸ exprWork_truncE_cod_le w g _ y (heE ▸ gsupp_query_inr_subset kiRawAns _ _ hy) ρ
      change exprWork (pqEMF w).opX e' ρ + kiRawBitsQ w (kiCanonTag tightWidths g) (e'.eval ρ) +
          sSup ((fun y => dynX kiRawAns (kiRawSiteD w)
            (.ret (truncE (AIf.cod (kiCanonTag tightWidths g)) (.var .zero))) (.cons y ρ)) ''
            gsupp AIf kiRawAns (wireEval (.query (kiCanonTag tightWidths g) e') ρ)) ≤
        exprWork (pqEMF w).opX e ρ + (kiRawBitsQ w (kiCanonTag tightWidths g) (kiCastDom g (e.eval ρ)) + 600_040)
      rw [heE]; omega
    · obtain ⟨y₀, hy₀, hret⟩ := mem_gsupp_bind hy
      have hyeq : y = truncVal (AIf.cod (kiCanonTag tightWidths g)) y₀ := by
        rw [mem_gsupp_pure hret, truncE_eval_eq_truncVal]; rfl
      refine mem_gsupp_query kiTruncAns g (e.eval ρ) _ ⟨hr, y₀, heE ▸ gsupp_query_inr_subset kiRawAns _ _ hy₀, ?_⟩
      simp only [ht, ↓reduceIte, hyeq]
      rcases g with (pt | _) | (_ | ⟨⟩) <;> first | (cases pt <;> rfl) | rfl | cases hr
  rcases g with (pt | _) | (_ | ⟨⟩)
  · cases pt with
    | sigSign _ | sigVerify _ => have hw := widenSigDom_props (w := w) (Nat.ble_eq.mp hr) e ρ; exact hTQ _ hw.1 hw.2 rfl
    | hkdfDerive96 _ => have hm := Nat.ble_eq.mp hr; exact hTQ _ (exprWork_widenPBE_le hm e ρ) (widenPBE_eval hm e ρ) rfl
    | _ => exact hTQ e (Nat.le_add_right _ _) rfl rfl
  · cases hr
  · have hm := Nat.ble_eq.mp hr; exact hTQ _ (exprWork_widenPBE_le hm e ρ) (widenPBE_eval hm e ρ) rfl
  · exact ⟨Nat.add_le_add_left (Nat.le_add_right _ _) _,
      fun y hy => mem_gsupp_query kiTruncAns (.inr (.inr ())) (e.eval ρ) y
        ⟨rfl, y, gsupp_query_inr_subset kiRawAns _ _ hy, rfl⟩⟩

private theorem queriesIn_of_compInRangeB : ∀ {Γ t} (c : AC Γ t),
    compInRangeB c = true → QueriesIn (fun g => kiTagInRangeB g = true) c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, h => h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
    simp only [compInRangeB, Bool.and_eq_true] at h
    exact ⟨queriesIn_of_compInRangeB c h.1, queriesIn_of_compInRangeB k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => queriesIn_of_compInRangeB b h

private theorem gsupp_canonKiTruncC_sub {Γ t} (c : AC Γ t) (hr : compInRangeB c = true) (ρ : Env Γ) :
    gsupp AIf kiRawAns (wireEval (TrC c) ρ) ⊆ gsupp AIf kiTruncAns (wireEval c ρ) :=
  gsupp_mapQueryComp_subset_in (canonKiTruncQuery tightWidths) (fun g => kiTagInRangeB g = true) kiTruncAns kiRawAns
    (fun g hg e ρ' => (dynX_canonKiTruncQuery_le 64 g e hg ρ').2) c (queriesIn_of_compInRangeB c hr) ρ

private theorem bddAbove_iter {A : AnsPred AIf} (hF : GsuppFiniteAll AIf A) {α : Type} (n : ℕ)
    (f : α → OracleComp (unifSpec + wireSpec AIf) α) (a0 : α) (val : α → ℕ) :
    BddAbove { v | ∃ k < n, ∃ a ∈ gsupp AIf A (iterM f k a0), v = val a } :=
  (((Set.finite_Iio n).biUnion fun k _ => (hF _).image val).bddAbove).mono
    (by rintro _ ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩)

private theorem bddAbove_fold {A : AnsPred AIf} (hF : GsuppFiniteAll AIf A) {α β : Type} (K : ℕ) (xs : List α)
    (f : α → β → OracleComp (unifSpec + wireSpec AIf) β) (z0 : β) (val : α → β → ℕ) :
    BddAbove { v | ∃ k < K, ∃ x ∈ xs.take K, ∃ acc ∈ gsupp AIf A (foldML f z0 (xs.take k)), v = val x acc } :=
  (((Set.finite_Iio K).biUnion fun k _ => (List.finite_toSet _).biUnion fun x _ => (hF _).image (val x)).bddAbove).mono
    (by rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩))

private theorem dynX_canonKiTruncC_le (w : ℕ) :
    ∀ {Γ t} (c : AC Γ t), compInRangeB c = true →
      ∀ ρ, dynX kiRawAns (kiRawSiteD w) (TrC c) ρ ≤ dynX kiTruncAns (kiTruncSiteD w) c ρ := by
  have hf : (kiRawSiteD w).f = (kiTruncSiteD w).f := rfl
  have hs : (kiRawSiteD w).s = (kiTruncSiteD w).s := rfl
  intro Γ t c; induction c with
  | ret _ => intro _ _; dsimp only [canonKiTruncC, mapQueryComp, dynX]; rw [hf]
  | sample _ _ => intro _ _; dsimp only [canonKiTruncC, mapQueryComp, dynX]; rw [hf, hs]
  | query g e => intro hr ρ; exact (dynX_canonKiTruncQuery_le w g e hr ρ).1
  | bind c k ihc ihk =>
    intro hr ρ; simp only [compInRangeB, Bool.and_eq_true] at hr
    exact Nat.add_le_add (ihc hr.1 ρ) (csSup_le' fun _ ⟨x, hx, hEq⟩ => hEq ▸
      (ihk hr.2 (.cons x ρ)).trans (le_csSup ((gsuppFiniteAll_kiTruncAns _).image _).bddAbove
        ⟨x, gsupp_canonKiTruncC_sub c hr.1 ρ hx, rfl⟩))
  | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
    intro hr ρ; simp only [compInRangeB, Bool.and_eq_true] at hr; dsimp only [canonKiTruncC, mapQueryComp, dynX]; rw [hf]
    cases e.eval ρ <;> exact Nat.add_le_add_left (by first | exact i2 hr.2 _ | exact i1 hr.1 _) _
  | iter n e body ih =>
    intro hr ρ; dsimp only [compInRangeB, canonKiTruncC, mapQueryComp, dynX] at hr ⊢; rw [hf]
    refine Nat.add_le_add_left (Nat.mul_le_mul_left n (csSup_le' ?_)) _; rintro _ ⟨k, hk, a, ha, rfl⟩
    exact (ih hr (.cons a ρ)).trans (le_csSup (bddAbove_iter gsuppFiniteAll_kiTruncAns n _ _ _)
      ⟨k, hk, a, gsupp_iterM_mono kiTruncAns kiRawAns (fun x => gsupp_canonKiTruncC_sub body hr (.cons x ρ)) k _ ha, rfl⟩)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    intro hr ρ; dsimp only [canonKiTruncC, mapQueryComp, dynX]; rw [hf]
    exact Nat.add_le_add_left (List.sum_le_sum fun x _ => ih hr (.cons x ρ)) _
  | consumeFirstM _ _ _ _ ih =>
    intro hr ρ; dsimp only [canonKiTruncC, mapQueryComp, dynX]; rw [hf]
    exact Nat.add_le_add_left (List.sum_le_sum fun x _ => Nat.add_le_add_right (ih hr (.cons x ρ)) _) _
  | foldM K l z f ih =>
    intro hr ρ; dsimp only [compInRangeB, canonKiTruncC, mapQueryComp, dynX] at hr ⊢; rw [hf]
    refine Nat.add_le_add_left (Nat.mul_le_mul_left K (csSup_le' ?_)) _; rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
    exact (ih hr (.cons x (.cons acc ρ))).trans (le_csSup (bddAbove_fold gsuppFiniteAll_kiTruncAns K _ _ _ _)
      ⟨k, hk, x, hx, acc, gsupp_foldML_mono kiTruncAns kiRawAns (fun u v => gsupp_canonKiTruncC_sub f hr (.cons u (.cons v ρ))) _ _ ha, rfl⟩)

/-! ## §3. Path-Sensitive `refineEnv`, `evalGuardedDXG`, `kiCertOK_sound`, & Shapes -/

@[expose] def mapVarShp : {Γ : List TyA} → {t : TyA} → Var Γ t → (BShp t → BShp t) → EnvBShp Γ → EnvBShp Γ
  | _, _, .zero, f, .cons s sh => .cons (f s) sh
  | _, _, .succ v, f, .cons s sh => .cons s (mapVarShp v f sh)

@[expose] def mapPathShp : {Γ : List TyA} → {t : TyA} → AE Γ t → (BShp t → BShp t) → EnvBShp Γ → EnvBShp Γ
  | _, _, .var v, f, sh => mapVarShp v f sh
  | _, _, .fst e, f, sh => mapPathShp e (fun s => (f s.1, s.2)) sh
  | _, _, .snd e, f, sh => mapPathShp e (fun s => (s.1, f s.2)) sh
  | _, _, _, _, sh => sh

private theorem mapPathShp_eraseLoopsE {Γ t} (e : AE Γ t) :
    ∀ (f : BShp t → BShp t) (sh : EnvBShp Γ), mapPathShp (eraseLoopsE e) f sh = mapPathShp e f sh := by
  induction e with | fst _ ih | snd _ ih => intro f sh; exact ih _ sh | _ => intros; rfl

private theorem mapVarShp_ok {L : ℕ} : ∀ {Γ t} (v : Var Γ t) (f : BShp t → BShp t)
    (sh : EnvBShp Γ) (ρ : Env Γ), EnvBShpOK L sh ρ →
    BShpOK L t (f (sh.get v)) (ρ.get v) → EnvBShpOK L (mapVarShp v f sh) ρ
  | _, _, .zero, _, .cons _ _, .cons _ _, h, hf => ⟨hf, h.2⟩
  | _, _, .succ v, f, .cons _ sh, .cons _ ρ, h, hf => ⟨h.1, mapVarShp_ok v f sh ρ h.2 hf⟩

private theorem mapPathShp_ok {L : ℕ} {Γ t} (e : AE Γ t) :
    ∀ (f : BShp t → BShp t) (sh : EnvBShp Γ) (ρ : Env Γ), EnvBShpOK L sh ρ →
    (∀ s, BShpOK L t s (e.eval ρ) → BShpOK L t (f s) (e.eval ρ)) → EnvBShpOK L (mapPathShp e f sh) ρ := by
  induction e with
  | var v => intro f sh ρ hρ hf; exact mapVarShp_ok v f sh ρ hρ (hf _ (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.EnvBShpOK.get L sh ρ v hρ))
  | fst _ ih => intro f sh ρ hρ hf; exact ih _ sh ρ hρ fun s ⟨h1, h2⟩ => ⟨hf s.1 h1, h2⟩
  | snd _ ih => intro f sh ρ hρ hf; exact ih _ sh ρ hρ fun s ⟨h1, h2⟩ => ⟨h1, hf s.2 h2⟩
  | _ => intro _ _ _ hρ _; exact hρ

section Refine

@[expose] def refineEqNOp {Γ : List TyA} (k : ℕ) (sh : EnvBShp Γ) :
    (o : AtomicPureOp) → AE Γ (pqAtomicOps.dom o) → EnvBShp Γ
  | .pbytesLen _, a => mapPathShp a (fun _ => (⟨k, 0⟩ : BLin)) sh
  | _, _ => sh

@[expose] def refineEqN {Γ : List TyA} (k : ℕ) (sh : EnvBShp Γ) : ∀ {t : TyA}, AE Γ t → EnvBShp Γ
  | _, .op o a => refineEqNOp k sh o a
  | _, _ => sh

@[expose] def asBoolLit : ∀ {Γ : List TyA} {t : TyA}, AE Γ t → Option Bool
  | _, _, .bool b => some b
  | _, _, _ => none

@[expose] def asNatLit : ∀ {Γ : List TyA} {t : TyA}, AE Γ t → Option ℕ
  | _, _, .nat k => some k
  | _, _, _ => none

private theorem asBoolLit_erase {Γ t} (e : AE Γ t) : asBoolLit (eraseLoopsE e) = asBoolLit e := by
  cases e <;> rfl

private theorem asNatLit_erase {Γ t} (e : AE Γ t) : asNatLit (eraseLoopsE e) = asNatLit e := by
  cases e <;> rfl

private theorem asBoolLit_eval {Γ t} (e : AE Γ t) {b : Bool} (h : asBoolLit e = some b)
    (ht : t = .bool) (ρ : Env Γ) : (ht ▸ e : AE Γ .bool).eval ρ = b := by
  cases e with
  | bool b' => cases ht; cases h; rfl
  | _ => cases h

private theorem asNatLit_eval {Γ t} (e : AE Γ t) {k : ℕ} (h : asNatLit e = some k)
    (ht : t = .nat) (ρ : Env Γ) : (ht ▸ e : AE Γ .nat).eval ρ = k := by
  cases e with
  | nat k' => cases ht; cases h; rfl
  | _ => cases h

@[expose] def refineNotOpt {Γ : List TyA} (sh : EnvBShp Γ) : ∀ {t : TyA}, AE Γ t → EnvBShp Γ
  | _, .caseOpt e0 n s =>
      if asBoolLit n == some false && asBoolLit s == some true then mapPathShp e0 (fun _ => declShpExact _) sh else sh
  | _, _ => sh

@[expose] def refineTrueAux : ∀ {Γ : List TyA} {t : TyA}, AE Γ t → EnvBShp Γ → EnvBShp Γ
  | _, _, .and a b, sh => refineTrueAux b (refineTrueAux a sh)
  | _, _, .eqN x y, sh => match asNatLit y with | some k => refineEqN k sh x | none => sh
  | _, _, .caseOpt e0 n s, sh =>
      if asBoolLit n == some false then
        mapPathShp e0 (fun s0 => match refineTrueAux s (.cons s0 sh) with | .cons s0' _ => s0') sh
      else sh
  | _, _, .not e, sh => refineNotOpt sh e
  | _, _, _, sh => sh

@[expose] def refineEnvAux : ∀ {Γ : List TyA} {t : TyA}, AE Γ t → EnvBShp Γ → EnvBShp Γ × EnvBShp Γ
  | _, _, .not e, sh => (sh, refineTrueAux e sh)
  | _, _, e, sh => (refineTrueAux e sh, sh)

private theorem refineEqN_erase {Γ t} (k : ℕ) (sh : EnvBShp Γ) (x : AE Γ t) :
    refineEqN k sh (eraseLoopsE x) = refineEqN k sh x := by
  cases x with
  | op o a => cases o <;> first | rfl | exact mapPathShp_eraseLoopsE a _ sh
  | _ => rfl

private theorem refineNotOpt_erase {Γ t} (sh : EnvBShp Γ) (e : AE Γ t) :
    refineNotOpt sh (eraseLoopsE e) = refineNotOpt sh e := by
  cases e with
  | caseOpt e0 n s =>
    simp only [eraseLoopsE, refineNotOpt, asBoolLit_erase]
    split_ifs <;> first | exact mapPathShp_eraseLoopsE e0 _ sh | rfl
  | _ => rfl

private theorem refineTrueAux_erase {Γ t} (e : AE Γ t) :
    ∀ sh : EnvBShp Γ, refineTrueAux (eraseLoopsE e) sh = refineTrueAux e sh := by
  induction e with
  | and _ _ iha ihb => intro sh; simp only [eraseLoopsE, refineTrueAux, iha, ihb]
  | eqN x y =>
    intro sh; simp only [eraseLoopsE, refineTrueAux, asNatLit_erase]
    cases asNatLit y with | none => rfl | some k => exact refineEqN_erase k sh x
  | caseOpt e0 n s _ _ ihs =>
    intro sh
    simp only [eraseLoopsE, refineTrueAux, asBoolLit_erase,
      show refineTrueAux (eraseLoopsE s) = refineTrueAux s from funext ihs]
    split_ifs <;> first | exact mapPathShp_eraseLoopsE e0 _ sh | rfl
  | not e => intro sh; exact refineNotOpt_erase sh e
  | _ => intro _; rfl

private theorem refineEnvAux_erase {Γ t} (e : AE Γ t) (sh : EnvBShp Γ) :
    refineEnvAux (eraseLoopsE e) sh = refineEnvAux e sh := by
  have he := refineTrueAux_erase e sh
  cases e with
  | not e' => exact Prod.ext rfl (refineTrueAux_erase e' sh)
  | _ => exact Prod.ext he rfl

private theorem refineEqN_ok {L : ℕ} {Γ : List TyA} (k : ℕ) (ρ : Env Γ) (sh : EnvBShp Γ)
    (hρ : EnvBShpOK L sh ρ) {t : TyA} (x : AE Γ t) (ht : t = .nat)
    (hEv : ((ht ▸ x : AE Γ .nat).eval ρ == k) = true) : EnvBShpOK L (refineEqN k sh x) ρ := by
  cases x with
  | op o a =>
    cases o with
    | pbytesLen _ => cases ht; exact mapPathShp_ok a _ sh ρ hρ fun _ _ => (of_decide_eq_true hEv).le.trans (Nat.le_add_right _ _)
    | _ => exact hρ
  | _ => exact hρ

private theorem refineNotOpt_ok {L : ℕ} {Γ : List TyA} (ρ : Env Γ) (sh : EnvBShp Γ)
    (hρ : EnvBShpOK L sh ρ) {t : TyA} (e : AE Γ t) (ht : t = .bool)
    (hEv : (!(ht ▸ e : AE Γ .bool).eval ρ) = true) : EnvBShpOK L (refineNotOpt sh e) ρ := by
  cases e with
  | caseOpt e0 n s =>
    cases ht; simp only [refineNotOpt]; split_ifs with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact mapPathShp_ok e0 _ sh ρ hρ fun _ _ _ hq => by
        cases he0 : e0.eval ρ with
        | none => rw [he0] at hq; cases hq
        | some q =>
          have hs := asBoolLit_eval s hc.2 rfl (.cons q ρ)
          simp [ReductionDsl.Expr.eval, he0, hs] at hEv
    · exact hρ
  | _ => exact hρ

private theorem refineTrueAux_ok {L : ℕ} {Γ : List TyA} {t : TyA} (e : AE Γ t)
    {ρ : Env Γ} {sh : EnvBShp Γ} (ht : t = .bool)
    (hρ : EnvBShpOK L sh ρ) (hEv : (ht ▸ e : AE Γ .bool).eval ρ = true) : EnvBShpOK L (refineTrueAux e sh) ρ := by
  induction e with
  | and _ _ iha ihb =>
    cases ht; simp only [ReductionDsl.Expr.eval, Bool.and_eq_true] at hEv
    exact ihb rfl (iha rfl hρ hEv.1) hEv.2
  | eqN x y =>
    cases ht; simp only [refineTrueAux]
    cases hy : asNatLit y with
    | none => exact hρ
    | some k => exact refineEqN_ok k ρ sh hρ x rfl (by simpa [ReductionDsl.Expr.eval, asNatLit_eval y hy rfl ρ] using hEv)
  | caseOpt e0 n s _ _ ihs =>
    cases ht; simp only [refineTrueAux]; split_ifs with hc
    · simp only [beq_iff_eq] at hc
      refine mapPathShp_ok e0 _ sh ρ hρ fun s0 hs0 => ?_
      cases he0 : e0.eval ρ with
      | none => simp [ReductionDsl.Expr.eval, he0, asBoolLit_eval n hc rfl ρ] at hEv
      | some q =>
        rintro _ ⟨rfl⟩
        have hok := ihs rfl (ρ := .cons q ρ) (sh := .cons s0 sh) ⟨hs0 q he0, hρ⟩ (by simpa [ReductionDsl.Expr.eval, he0] using hEv)
        generalize refineTrueAux s (.cons s0 sh) = sh' at hok ⊢
        cases sh'; exact hok.1
    · exact hρ
  | not e => cases ht; exact refineNotOpt_ok ρ sh hρ e rfl hEv
  | _ => exact hρ

private theorem refineEnvAux_ok {L : ℕ} {Γ : List TyA} (sh : EnvBShp Γ) (ρ : Env Γ)
    (hρ : EnvBShpOK L sh ρ) {t : TyA} (e : AE Γ t) (ht : t = .bool) :
    ((ht ▸ e : AE Γ .bool).eval ρ = true → EnvBShpOK L (refineEnvAux e sh).1 ρ) ∧
    ((ht ▸ e : AE Γ .bool).eval ρ = false → EnvBShpOK L (refineEnvAux e sh).2 ρ) := by
  cases e with
  | not e' => cases ht; exact ⟨fun _ => hρ, fun hf => refineTrueAux_ok e' rfl hρ (by simpa [ReductionDsl.Expr.eval] using hf)⟩
  | _ => exact ⟨fun h => refineTrueAux_ok _ ht hρ h, fun _ => hρ⟩

end Refine

@[expose] def evalGuardedDXG {Γ : List TyA} {t : TyA}
    (cs : List LoopCapTag) (sh : EnvBShp Γ) : AC Γ t → Option (DXRes t)
  | .bind c k =>
      (evalGuardedDXG cs sh c).bind fun rc =>
        (evalGuardedDXG rc.2.2 (.cons rc.2.1 sh) k).map fun rk => (rc.1.add rk.1, rk.2.1, rk.2.2)
  | .ite b ct cf =>
      (evalExprDXG kiOpH cs sh b).bind fun rb =>
        let p := refineEnvAux b sh
        (evalGuardedDXG rb.2.2 p.1 ct).bind fun rt =>
          (evalGuardedDXG rt.2.2 p.2 cf).map fun rf =>
            (rb.1.add (rt.1.max rf.1), Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BShp.join t rt.2.1 rf.2.1, rf.2.2)
  | c => evalCompDXG kiOpH kiTruncCH cs sh c

private theorem evalGuardedDXG_eraseLoopsC {Γ t} (c : AC Γ t) :
    ∀ cs sh, evalGuardedDXG cs sh (eraseLoopsC c) = evalGuardedDXG cs sh c := by
  induction c with
  | bind _ _ ihc ihk => intro cs sh; simp only [eraseLoopsC, evalGuardedDXG, ihc, ihk]
  | ite _ _ _ iht ihf => intro cs sh; simp only [eraseLoopsC, evalGuardedDXG, evalExprDXG_eraseLoopsE, refineEnvAux_erase, iht, ihf]
  | _ => intro cs sh; exact evalCompDXG_eraseLoopsC kiOpH kiTruncCH cs sh _

private theorem exprWork_zero {Γ t} (e : AE Γ t) : ∀ ρ, exprWork (fun _ _ => 0) e ρ = 0 := by
  induction e with
  | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 =>
    intro ρ; dsimp only [exprWork, ReductionDsl.CostAlg.Work.loopX]
    rw [i1, Nat.zero_add, List.sum_eq_zero]
    rintro _ h; obtain ⟨x, _, rfl⟩ := List.mem_map.mp h; exact i2 (.cons x ρ)
  | foldrB K a z f i1 i2 i3 =>
    intro ρ; dsimp only [exprWork]; rw [i1, i2, Nat.zero_add]
    generalize (a.eval ρ).take K = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => dsimp only [ReductionDsl.CostAlg.Work.foldrX]; rw [i3, ih]
  | caseOpt b _ _ _ _ _ | caseSum b _ _ _ _ _ => intro ρ; cases _ : b.eval ρ <;> simp [exprWork, *]
  | _ => intro ρ; simp [exprWork, *]

private theorem dynX_argLen_le (B : ℕ) :
    ∀ {Γ t} (c : AC Γ t) (ρ : Env Γ), dynX authDeclAns (argLenSiteD B) c ρ ≤ c.queries (fun _ => B + 1) (fun _ => 0) := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro ρ; simp only [dynX, argLenSiteD, exprWork_zero, ReductionDsl.Comp.queries, Nat.add_zero, le_rfl]
  | query _ _ => intro ρ; simp only [dynX, argLenSiteD, exprWork_zero, ReductionDsl.Comp.queries, Nat.zero_add]; split_ifs <;> omega
  | bind _ _ ihc ihk => intro ρ; exact Nat.add_le_add (ihc ρ) (csSup_le' fun _ ⟨x, _, hEq⟩ => hEq ▸ ihk (.cons x ρ))
  | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
    intro ρ; simp only [dynX, argLenSiteD, exprWork_zero, ReductionDsl.Comp.queries, Nat.zero_add]
    cases e.eval ρ <;> first | exact (i1 _).trans (le_max_left _ _) | exact (i2 _).trans (le_max_right _ _)
  | iter n _ _ ih =>
    intro ρ; simp only [dynX, argLenSiteD, exprWork_zero, ReductionDsl.Comp.queries, Nat.zero_add]
    exact Nat.mul_le_mul_left n (csSup_le' fun _ ⟨_, _, a, _, hEq⟩ => hEq ▸ ih (.cons a ρ))
  | foldM n _ _ _ ih =>
    intro ρ; simp only [dynX, argLenSiteD, exprWork_zero, ReductionDsl.Comp.queries, Nat.zero_add]
    exact Nat.mul_le_mul_left n (csSup_le' fun _ ⟨_, _, x, _, a, _, hEq⟩ => hEq ▸ ih (.cons x (.cons a ρ)))
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih | consumeFirstM K l _ _ ih =>
    intro ρ
    simp only [dynX, argLenSiteD, exprWork_zero, ReductionDsl.Comp.queries, Nat.zero_add, Nat.add_zero, Compile.ExprCompile.loopX]
    refine (List.sum_le_sum fun x _ => ih (.cons x ρ)).trans ?_
    rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_take]
    exact Nat.mul_le_mul_right _ (Nat.min_le_left K (l.eval ρ).length)

private theorem compQFit_of_dynX_argLen (B : ℕ) :
    ∀ {Γ t} (c : AC Γ t) (ρ : Env Γ),
      dynX authDeclAns (argLenSiteD B) c ρ ≤ B → compQFit authDeclAns (AuthSigDdhArgLen (2 ^ 32)) c ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intros; trivial
  | query _ _ => intro ρ h; dsimp only [dynX, argLenSiteD] at h; split_ifs at h with hp; exact hp; omega
  | bind c k ihc ihk =>
    intro ρ h; dsimp only [dynX] at h
    refine ⟨ihc ρ ((Nat.le_add_right _ _).trans h), fun x hx => ihk (.cons x ρ) ?_⟩
    refine le_trans ?_ ((Nat.le_add_left _ _).trans h)
    exact le_csSup ⟨_, by rintro _ ⟨u, _, rfl⟩; exact dynX_argLen_le B k (.cons u ρ)⟩ ⟨x, hx, rfl⟩
  | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
    intro ρ h; dsimp only [dynX, compQFit] at h ⊢
    cases he : e.eval ρ <;>
      first | exact i1 _ ((Nat.le_add_left _ _).trans (by simpa [he] using h))
            | exact i2 _ ((Nat.le_add_left _ _).trans (by simpa [he] using h))
  | iter n _ body ih =>
    intro ρ h j hj a ha; dsimp only [dynX] at h
    refine ih (.cons a ρ) (le_trans ?_ ((Nat.le_mul_of_pos_left _ (by omega : 0 < n)).trans ((Nat.le_add_left _ _).trans h)))
    exact le_csSup ⟨_, by rintro _ ⟨_, _, u, _, rfl⟩; exact dynX_argLen_le B body (.cons u ρ)⟩ ⟨j, hj, a, ha, rfl⟩
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    intro ρ h x hx; dsimp only [dynX, Compile.ExprCompile.loopX] at h
    exact ih (.cons x ρ) ((List.le_sum_of_mem (List.mem_map_of_mem hx)).trans ((Nat.le_add_left _ _).trans h))
  | consumeFirstM _ _ _ _ ih =>
    intro ρ h x hx; dsimp only [dynX, Compile.ExprCompile.loopX] at h
    exact ih (.cons x ρ) ((Nat.le_add_right _ _).trans ((List.le_sum_of_mem (List.mem_map_of_mem hx)).trans
      ((Nat.le_add_left _ _).trans h)))
  | foldM K l _ f ih =>
    intro ρ h j hj x hx acc ha; dsimp only [dynX] at h
    have hxT : x ∈ (l.eval ρ).take K := by
      rw [List.mem_iff_getElem?]; exact ⟨j, by rw [List.getElem?_take_of_lt hj]; exact hx⟩
    refine ih (.cons x (.cons acc ρ))
      (le_trans ?_ ((Nat.le_mul_of_pos_left _ (by omega : 0 < K)).trans ((Nat.le_add_left _ _).trans h)))
    exact le_csSup ⟨_, by rintro _ ⟨_, _, u, _, w, _, rfl⟩; exact dynX_argLen_le B f (.cons u (.cons w ρ))⟩
      ⟨j, hj, x, hxT, acc, ha, rfl⟩

private theorem evalGuardedDXG_sound (F : AuthKindFuels) (M L : ℕ) (A : AnsPred AIf) (W : SiteD pqAtomicOps AIf)
    (hOp : OpHookOK F M L W.f kiOpH) (hCH : CompHooksOK F M L A W kiTruncCH) {Γ t} (c : AC Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (r : DXRes t) (h : evalGuardedDXG cs sh c = some r)
    (Ks : List ℕ) (hc : CapsOK F M (compLoopCaps c ++ Ks) cs) :
    CapsOK F M Ks r.2.2 ∧ ∀ ρ, EnvBShpOK L sh ρ →
      dynX A W c ρ ≤ r.1.eval F M L ∧ ∀ y ∈ gsupp AIf A (wireEval c ρ), BShpOK L t r.2.1 y := by
  induction c generalizing cs Ks with
  | bind c k ihc ihk =>
    simp only [evalGuardedDXG, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rc, hrc, rk, hrk, rfl⟩ := h; simp only [compLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sc⟩ := ihc cs sh rc hrc _ hc; obtain ⟨hc2, sk⟩ := ihk _ _ rk hrk _ hc1
    refine ⟨hc2, fun ρ hρ => ?_⟩; obtain ⟨wc, vc⟩ := sc ρ hρ
    have hS : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp AIf A (wireEval c ρ)) ≤ rk.1.eval F M L :=
      csSup_le' fun _ ⟨x, hx, hEq⟩ => hEq ▸ (sk (.cons x ρ) ⟨vc x hx, hρ⟩).1
    refine ⟨by simp only [dynX, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.FuelPoly.eval_add]; omega, fun y hy => ?_⟩
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy; exact (sk (.cons x ρ) ⟨vc x hx, hρ⟩).2 y hy
  | ite b ct cf ihct ihcf =>
    simp only [evalGuardedDXG, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rb, hrb, rt, hrt, rf, hrf, rfl⟩ := h; simp only [compLoopCaps, List.append_assoc] at hc
    obtain ⟨hc1, sb⟩ := evalExprDXG_sound F M L W.f kiOpH hOp b cs sh rb hrb _ hc
    obtain ⟨hc2, st⟩ := ihct _ _ rt hrt _ hc1; obtain ⟨hc3, sf⟩ := ihcf _ _ rf hrf _ hc2
    refine ⟨hc3, fun ρ hρ => ?_⟩; obtain ⟨hRT, hRF⟩ := refineEnvAux_ok sh ρ hρ b rfl
    have hwb := (sb ρ hρ).1
    cases hb : b.eval ρ
    · obtain ⟨wF, vF⟩ := sf ρ (hRF hb)
      have := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.FuelPoly.eval_le_max_right (F := F) (M := M) (L := L) rt.1 rf.1
      exact ⟨by simp only [dynX, hb, Bool.false_eq_true, ↓reduceIte, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.FuelPoly.eval_add]; omega,
        fun y hy => Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.BShp.join_ok_right L _ _ _ y (vF y (by simpa [wireEval, hb] using hy))⟩
    · obtain ⟨wT, vT⟩ := st ρ (hRT hb)
      have := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.FuelPoly.eval_le_max_left (F := F) (M := M) (L := L) rt.1 rf.1
      exact ⟨by simp only [dynX, hb, ↓reduceIte, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.FuelPoly.eval_add]; omega,
        fun y hy => Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.BShp.join_ok_left L _ _ _ y (vT y (by simpa [wireEval, hb] using hy))⟩
  | _ => exact evalCompDXG_sound F M L A W kiOpH hOp kiTruncCH hCH _ cs sh r h Ks hc

@[expose] def kiCertOK (guard : Bool) {Γ : List TyA} {t : TyA}
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (out : BShp t) (fp : FuelPoly) (c : AC Γ t) : Bool :=
  match (if guard then evalGuardedDXG cs sh c else evalCompDXG kiOpH kiTruncCH cs sh c) with
  | some r => r.2.2.isEmpty && Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BShp.le t r.2.1 out && polyLe r.1 fp && compNoDhB c && compInRangeB c
  | none => false

abbrev KiArmCert {Γ t} (sh : EnvBShp Γ) (out : BShp t) (fp : FuelPoly) (F : AuthKindFuels) (M : ℕ) (c : AC Γ t) : Prop :=
  ∀ L {w}, 64 ≤ w → w ≤ 192 → ∀ ρ, EnvBShpOK L sh ρ → EnvAvoidsDh ρ →
    dynX kiRawAns (kiRawSiteD w) (TrC c) ρ ≤ fp.eval F M L ∧
    (∀ y ∈ gsupp Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf kiRawAns (wireEval (TrC c) ρ), BShpOK L t out y ∧ AvoidsDhSecrets t y) ∧
    (L = 0 → compQFit authDeclAns (AuthSigDdhArgLen (2 ^ 32)) c ρ)

theorem kiCertOK_of_erase (guard : Bool) {Γ t} {cs sh out fp} {c c0 : AC Γ t}
    (her : eraseLoopsC c = eraseLoopsC c0) (h0 : kiCertOK guard cs sh out fp c0 = true) :
    kiCertOK guard cs sh out fp c = true := by
  have heq : (if guard then evalGuardedDXG cs sh c else evalCompDXG kiOpH kiTruncCH cs sh c) =
      (if guard then evalGuardedDXG cs sh c0 else evalCompDXG kiOpH kiTruncCH cs sh c0) := by
    cases guard <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← evalCompDXG_eraseLoopsC kiOpH kiTruncCH cs sh c, her, evalCompDXG_eraseLoopsC kiOpH kiTruncCH cs sh c0]
    · rw [← evalGuardedDXG_eraseLoopsC c, her, evalGuardedDXG_eraseLoopsC c0]
  unfold kiCertOK at h0 ⊢
  rw [heq, ← compNoDhB_eraseLoopsC c, her, compNoDhB_eraseLoopsC c0,
    ← compInRangeB_eraseLoopsC c, her, compInRangeB_eraseLoopsC c0]
  exact h0

theorem kiCertOK_mapL (guard : Bool) {Γ t} {cs sh out fp} {c c0 : Comp pqxdhOps LegS Γ t}
    (her : eraseLoopsC c = eraseLoopsC c0) (h0 : kiCertOK guard cs sh out fp (mapL c0) = true) :
    kiCertOK guard cs sh out fp (mapL c) = true :=
  kiCertOK_of_erase guard (by
    dsimp only [mapL]; rw [eraseLoopsC_toAuth, eraseLoopsC_toAuth, eraseLoopsC_mapComp c, eraseLoopsC_mapComp c0, her]) h0

theorem kiCertOK_mapG (guard : Bool) {Γ t} {cs sh out fp} {c c0 : Comp pqxdhOps pqGapDhIface Γ t}
    (her : eraseLoopsC c = eraseLoopsC c0) (h0 : kiCertOK guard cs sh out fp (mapG c0) = true) :
    kiCertOK guard cs sh out fp (mapG c) = true :=
  kiCertOK_mapL guard (by
    rw [← liftGdhComp_eq_liftGdhToSigDdh, ← liftGdhComp_eq_liftGdhToSigDdh,
      eraseLoopsC_liftGdhComp, eraseLoopsC_liftGdhComp, her]) h0

theorem kiCertOK_sound {guard : Bool} {Γ t} {cs sh out fp} {c : AC Γ t}
    (hcert : kiCertOK guard cs sh out fp c = true) (F : AuthKindFuels) (M L : ℕ)
    {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hk : CapsOK F M (compLoopCaps c) cs)
    (ρ : Env Γ) (hρ : EnvBShpOK L sh ρ) (hnd : EnvAvoidsDh ρ) :
    dynX kiRawAns (kiRawSiteD w) (TrC c) ρ ≤ fp.eval F M L ∧
    (∀ y ∈ gsupp Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts.AIf kiRawAns (wireEval (TrC c) ρ), BShpOK L t out y ∧ AvoidsDhSecrets t y) ∧
    (L = 0 → compQFit authDeclAns (AuthSigDdhArgLen (2 ^ 32)) c ρ) := by
  unfold kiCertOK at hcert
  cases he : (if guard then evalGuardedDXG cs sh c else evalCompDXG kiOpH kiTruncCH cs sh c) with
  | none => simp [he] at hcert
  | some r =>
    simp only [he, Bool.and_eq_true] at hcert
    obtain ⟨⟨⟨⟨_, hle⟩, hfp⟩, hndc⟩, hrng⟩ := hcert
    have hRun : ∀ (L' : ℕ) (A : AnsPred AIf) (W : SiteD pqAtomicOps AIf),
        OpHookOK F M L' W.f kiOpH → CompHooksOK F M L' A W kiTruncCH → EnvBShpOK L' sh ρ →
        dynX A W c ρ ≤ r.1.eval F M L' ∧ ∀ y ∈ gsupp AIf A (wireEval c ρ), BShpOK L' t r.2.1 y := by
      intro L' A W hOp hCH hρ'
      cases guard
      · simp only [Bool.false_eq_true, ↓reduceIte] at he
        exact (evalCompDXG_sound F M L' A W kiOpH hOp kiTruncCH hCH c cs sh r he [] (by simpa using hk)).2 ρ hρ'
      · simp only [↓reduceIte] at he
        exact (evalGuardedDXG_sound F M L' A W hOp hCH c cs sh r he [] (by simpa using hk)).2 ρ hρ'
    have hCore := hRun L kiTruncAns (kiTruncSiteD w) (kiOpH_ok F M L hw64) (kiTruncCH_ok F M L (by omega) hw192) hρ
    refine ⟨(dynX_canonKiTruncC_le w c hrng ρ).trans (hCore.1.trans (polyLe_eval hfp F M L)), fun y hy => ?_, fun hL0 => ?_⟩
    · have hy' := gsupp_canonKiTruncC_sub c hrng ρ hy
      exact ⟨Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.BShp.le_ok L t r.2.1 out y hle (hCore.2 y hy'),
        compNoDhB_sound (fun s => by cases s <;> rfl)
          (fun g => by rcases g with (pt | fm) | (_ | ⟨⟩) <;> first | (cases pt <;> rfl) | (cases fm <;> rfl) | rfl)
          kiTruncAns c ρ hnd hndc y hy'⟩
    · subst hL0
      exact compQFit_of_dynX_argLen (r.1.eval F M 0) c ρ
        (hRun 0 authDeclAns (argLenSiteD (r.1.eval F M 0))
          (fun o s r hr x hx => ⟨Nat.zero_le _, (kiOpH_ok F M 0 le_rfl o s r hr x hx).2⟩)
          (kiTruncCH_ok_argLen F M _) hρ).1

theorem kiArmCert_mk {guard : Bool} {Γ t} (cs : List LoopCapTag) {sh out fp F M} {c : AC Γ t}
    (hcert : kiCertOK guard cs sh out fp c = true) (hk : CapsOK F M (compLoopCaps c) cs) :
    KiArmCert sh out fp F M c :=
  fun L _ hw64 hw192 ρ hρ hnd => kiCertOK_sound hcert F M L hw64 hw192 hk ρ hρ hnd

@[expose] def declShp (ro kem : ℕ) : (t : TyA) → BShp t
  | .base (.pbytes m) | .base (.bytes m) => ⟨if m.val = 192 then ro else if m.val = 1568 then kem else m.val, 0⟩
  | .base _ => ⟨0, 0⟩ | .nat => none | .unit | .bool => ()
  | .opt t | .list t | .tbl t => declShp ro kem t
  | .prod t u | .sum t u => (declShp ro kem t, declShp ro kem u)

abbrev allBytesShp (B : ℕ) (t : TyA) : BShp t := bytesBot ⟨B, 0⟩ t

abbrev d116 (t : TyA) : BShp t := declShp 116508 1568 t

@[expose] def baseStShp : BShp (embedTy keyIndStateTy) :=
  ((), (d116 _, (d116 _, (d116 _, (d116 _, (declShp 116508 116508 _, (d116 _,
    (d116 _, (d116 _, (d116 _, d116 _))))))))))

@[expose] def simShp : BShp (embedTy simTy) := (baseStShp, d116 _)
@[expose] def sig1Shp : BShp (embedTy sig1KeyActiveStTy) :=
  (none, (simShp, (none, (⟨32, 0⟩, (none, (⟨1569, 0⟩, ⟨64, 0⟩))))))
@[expose] def gdh1Shp : BShp (embedTy gdh1KeyActiveStateTy) := (((d116 _, simShp), none), (none, none))
@[expose] def shAuxShp : BShp fgShadowAtomicTy := d116 _
@[expose] def sigStShp : BShp sig1KeyActiveKindStTy := (sig1Shp, shAuxShp)
@[expose] def gdhStShp : BShp gdh1KeyActiveKindStateTy := (gdh1Shp, shAuxShp)
@[expose] def respShp : BShp (embedTy keyIndRespTy) := declShp 32 1568 _
@[expose] def fgShp : BShp (embedTy fgSessCtrTy) := declShp 32 1568 _
@[expose] def paShp : BShp (embedTy paramsTy) := declShp 32 1568 _
@[expose] def initQRawShp : BShp (embedTy initQTy) := allBytesShp 116508 _
@[expose] def accQRawShp : BShp (embedTy accQTy) := allBytesShp 116508 _
@[expose] def polyOn : FuelPoly := ⟨320_000_000, 220_000_000, 0, 0, 0, 3_000_000, 0, 0, 0, 0, 0⟩
@[expose] def polyRo : FuelPoly := ⟨90_000_000, 3_000_000, 0, 0, 0, 0, 7_500_000, 0, 0, 0, 0⟩
@[expose] def polyFin : FuelPoly := ⟨10_000_000, 40_000_000, 1_000_000, 12_000_000, 0, 0, 0, 0, 0, 0, 0⟩
@[expose] def kiF0 : KeyIndKFuels := ⟨0, 0, 0, 0, 0⟩

private def shpBaseFitsB : (t : TyA) → BShp t → Bool
  | .base (.pbytes _), sh | .base (.bytes _), sh => sh.c.ble 116508
  | .base .pu32, _ | .base .u8, _ | .base .u32, _ | .base .u64, _ | .base .bv128, _
  | .base .bv256, _ | .base .bv512, _ | .base .pk, _ | .base .idKey, _ | .base .plain, _ | .base .pt, _ => true
  | .base _, _ => false | .unit, _ | .bool, _ | .nat, _ => true
  | .opt t, sh | .list t, sh | .tbl t, sh => shpBaseFitsB t sh
  | .prod t u, sh | .sum t u, sh => shpBaseFitsB t sh.1 && shpBaseFitsB u sh.2

private theorem baseFits_of_bshp :
    ∀ (t : TyA) (sh : BShp t), shpBaseFitsB t sh = true → ∀ (v : t.denote), BShpOK 0 t sh v → t.BaseFits 116508 v
  | .base b, sh, hb, v, hv => by
    cases b with
    | pbytes m =>
      exact (_root_.ReductionDsl.fits_pbytes_iff 0 Empty m 116508 v).mpr
        ((hv.trans (by simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval] using Nat.ble_eq.mp hb)).trans (Nat.le_mul_of_pos_right _ m.pos))
    | bytes m =>
      exact (_root_.ReductionDsl.blocks_bytes_le_iff 0 Empty m v 116508).mpr
        ((hv.trans (by simpa [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval] using Nat.ble_eq.mp hb)).trans (Nat.le_mul_of_pos_right _ m.pos))
    | fin _ | ghostSt | binSt => cases hb
    | _ => dsimp only [ReductionDsl.Ty.BaseFits, _root_.ReductionDsl.AtomicSort.blocks]; decide
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ | .opt _, _, _, .none, _ => trivial
  | .opt t, sh, hb, .some a, hv => baseFits_of_bshp t sh hb a (hv a rfl)
  | .prod t u, sh, hb, v, hv =>
    let ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hb
    ⟨baseFits_of_bshp t sh.1 h1 v.1 hv.1, baseFits_of_bshp u sh.2 h2 v.2 hv.2⟩
  | .sum t _, sh, hb, .inl a, hv => baseFits_of_bshp t sh.1 (Bool.and_eq_true _ _ |>.mp hb).1 a (hv.1 a rfl)
  | .sum _ u, sh, hb, .inr b, hv => baseFits_of_bshp u sh.2 (Bool.and_eq_true _ _ |>.mp hb).2 b (hv.2 b rfl)
  | .list t, sh, hb, _, hv => fun x hx => baseFits_of_bshp t sh hb x (hv x hx)
  | .tbl t, sh, hb, _, hv => fun i => baseFits_of_bshp t sh hb _ (hv i)

theorem sigStShp_baseFits {B : ℕ} (hB : 116508 ≤ B) {st : sig1KeyActiveKindStTy.denote}
    (hst : BShpOK 0 sig1KeyActiveKindStTy sigStShp st) : sig1KeyActiveKindStTy.BaseFits B st :=
  ReductionDsl.Ty.baseFits_mono hB _ _ (baseFits_of_bshp _ sigStShp (by decide +kernel) st hst)

theorem gdhStShp_baseFits {B : ℕ} (hB : 116508 ≤ B) {st : gdh1KeyActiveKindStateTy.denote}
    (hst : BShpOK 0 gdh1KeyActiveKindStateTy gdhStShp st) : gdh1KeyActiveKindStateTy.BaseFits B st :=
  ReductionDsl.Ty.baseFits_mono hB _ _ (baseFits_of_bshp _ gdhStShp (by decide +kernel) st hst)

abbrev capsAccOpkL (S : Setup) (f : SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.KeyIndKFuels) : List ℕ :=
  let d := min f.kOn S.N_dh
  [f.kOn, d, f.kOn, f.kOn, f.kOn, f.kOn, f.kOn, f.kFg, f.kOn, d, d, f.kFg, f.kOn, d, d]

abbrev capsAccNoOpkL (S : Setup) (f : SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.KeyIndKFuels) : List ℕ :=
  let d := min f.kOn S.N_dh
  [f.kOn, d, f.kOn, f.kOn, f.kOn, f.kOn, f.kFg, d, d]

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase
