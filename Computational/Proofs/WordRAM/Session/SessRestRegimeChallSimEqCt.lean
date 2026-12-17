/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import primTagXQCap_XQ_le and sLayPtK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim  -- proof-setup: allow-public-import MirrorReach, SmSrcSig, SrcInv, SrcPost appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import ProofLib.Solvers

/-!
# Shared `mInTransitE` / `smEqCtExpr` & `ptEq` / `lctEqBody` Bounds (`SessRestRegimeChallSimEqCt`)

**Not trusted.** Interface-parametric `SrcOK` certificate for `.caseOpt (mInTransitE Kc s q c)`
together with unified `ptEq` query weight bounds, `lctEqBody` work bounds, and word-fit lemmas.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C)
open CryptoGames.SM (SMOp boolEq gsEnc mInTransitE mTrans mirrorEnc mirrorTy posSender recCt recEnc
  recPos recTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (AtomicGroupOp AtomicPureOp Comp Env Expr Iface Ops PtT Sig Ty Var
  atomicFig8Ops atomicPureOps atomicSessionOps atomicSig fig8CtT liftRen)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimEqCt

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lctEqBody opGrp opPure optPtEqExpr smEqCtExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapEnvAux mapTy toVal)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smOpMacro)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (encode_listBitVec8_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (grpCod_adm)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst grpOpDomSer
  grpOpDomSer_bits prefixedFlatSer_time_le regQ_ge13 sessDomSer sessDomTy sessDom_tyFlat
  sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE
  isSamplePt noSamp noSamplePt_liftC ptStbl sessBaseIface sessBaseWireBij sessPtIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree SrcOK liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl
  exprFitsW_renameM exprWork_renameM)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (primTagXQCap)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE liftReE_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (primTagXQCap_XQ_le sLayPtK)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim (MirrorReach SmAuxT SmSrcSig
  SrcInv SrcPost fits_mono' qFree_inl2_renameM)

/-! ## §1. Interface-Parametric `mInTransitE` / `smEqCtExpr` -/

section EqCtAndWeights

@[expose, reducible] def ptEqTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag :=
  .inl ⟨.inl (.inl (.inr AtomicGroupOp.ptEq)), by
    simp [sessTblL, Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum]⟩

@[expose] def LctEqOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hw0 : 0 < w)
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (c1 c2 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) (Blct : ℕ) : Prop :=
  let b1 := c1.2.2.1.1; let b2 := c2.2.2.1.1
  let F := atomicFig8Ops ℓ Pt C Dh encPt encT lam
  Fits w (opFitsK * w * (F.ioW (.inl (.inl (.bytesEq 32 32))) (b1, b2) + 1)) ∧
    Fits w (opFitsK * w * (F.ioW (.inl (.inl .u64Eq)) (c1.2.2.1.2, c2.2.2.1.2) + 1)) ∧
    Fits w (opFitsK * w * (F.ioW (.inl (.inl .bv256Eq)) (c1.2.2.2, c2.2.2.2) + 1)) ∧
    Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (b1, b2) +
      Wd.f (.inl (.inl (.inl (.inl .u64Eq)))) (c1.2.2.1.2, c2.2.2.1.2) +
      Wd.f (.inl (.inl (.inl (.inl .bv256Eq)))) (c1.2.2.2, c2.2.2.2) ≤ Blct

section LiftReHelpers

private theorem dropSamplePtC_renameM' {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | query _ _ => intros; rfl
  | sample s _ => intro h _; rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _ => intro h h'; dsimp only [Comp.renameM, dropSamplePtC]; congr 1 <;> solve_by_elim

private theorem reSampC_renameM' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | query _ _ | sample _ _ => rfl
  | _ => dsimp only [Comp.renameM, reSampC]; congr 1 <;> solve_by_elim

private theorem dropSamplePtC_congr {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp O (withAtomicSmp J) Γ t}
    (h : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by subst h; rfl

private theorem sessOK_wk1_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Wd : SiteD O I} {b : Ty S} {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} {c : Comp O I Γ t} {B : ℕ} (hc : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ : Env (b :: Γ) => P (envTl ρ)) c.wk1 (fun ρ y => Q (envTl ρ) y) B :=
  hc.renameM (fun _ v => .succ v) fun ρ' h hρ' => by
    cases ρ' with | cons _ rest => exact ⟨rest, h, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩

private theorem sessOK_renameM_drop2_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Wd : SiteD O I} {a b : Ty S} {Γ : List (Ty S)} {t : Ty S} {P : Env (a :: Γ) → Prop}
    {Q : Env (a :: Γ) → t.denote → Prop} {c : Comp O I (a :: Γ) t} {B : ℕ}
    (hc : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: b :: Γ) => P (.cons (envHd ρ) (envTl (envTl ρ))))
      (c.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      (fun ρ y => Q (.cons (envHd ρ) (envTl (envTl ρ))) y) B :=
  hc.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ' h hρ' => by
    rcases ρ' with _ | ⟨x, _ | ⟨_, rest⟩⟩
    exact ⟨.cons x rest, h, ⟨hρ'.1, hρ'.2.2⟩, fun _ v => by cases v <;> rfl, fun _ hy => hy⟩

end LiftReHelpers

section EqCtProofs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "STbl" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "LReC" => liftReC C K Dh encPt encT decT lam I hw0
local notation "LReE" => liftReE C K Dh encPt encT decT lam I hw0
local notation "LcLift" c:max =>
  liftC (withAtomicSmp I) (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W) STbl
    (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c))
local notation "LeLift" e:max =>
  liftE (withAtomicSmp I) (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W) STbl
    (ptStbl ℓ Pt W I) (inlOpsE (inlOpsE e))
local notation "PtEqT" =>
  ptEqTag (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I := I)
local notation "PtIface" => sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "ToVal" =>
  toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)

private theorem reSamp_drop_ren {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp FOps (withAtomicSmp I) Γ t)
    (h' : noSamp isSamplePt ((LcLift c).renameM ξ) = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (dropSamplePtC (J := PtIface) ((LcLift c).renameM ξ) h') = (LReC c).renameM ξ :=
  (congrArg (reSampC _) (dropSamplePtC_renameM' (J := PtIface) ξ (LcLift c)
    (noSamplePt_liftC W I _ _) h')).trans (reSampC_renameM' _ _ _)

private theorem liftReC_of_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp FOps (withAtomicSmp I) Γ t} {c' : Comp _ (withAtomicSmp PtIface) Γ t}
    (hL : LcLift c = c') :
    LReC c = reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (dropSamplePtC (J := PtIface) c'
        (hL ▸ noSamplePt_liftC W I STbl (inlOpsC (inlOpsC c)))) := by
  simp only [liftReC]; rw [dropSamplePtC_congr (J := PtIface) hL (noSamplePt_liftC W I _ _) _]

private theorem liftReE_and_neg {Γ : List (Ty (atomicSig ℓ Pt))} (a b : Expr FOps Γ .bool)
    (hq : qFree STbl (inlOpsE (inlOpsE (.and a b))) = false) :
    LReE (.and a b) = .bind (LReE a) (.bind (LReE b).wk1 (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
  have hL : LcLift (.ret (.and a b)) =
      .bind (LeLift a) (.bind (LeLift b).wk1 (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
    simp only [inlOpsC, liftC, inlOpsE, liftE, guardQ] at hq ⊢; rw [hq]; rfl
  rw [liftReE, liftReC_of_eq hL]; dsimp only [dropSamplePtC, reSampC, Comp.wk1]
  exact congrArg (Comp.bind _) (congrArg (fun x => Comp.bind x _)
    (reSamp_drop_ren (fun ⦃_⦄ v => .succ v) (.ret b) _))

private theorem liftReE_caseOpt_neg {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps Γ (.opt a)) (n : Expr FOps Γ t) (s : Expr FOps (a :: Γ) t)
    (hq : qFree STbl (inlOpsE (inlOpsE (.caseOpt e n s))) = false) :
    LReE (.caseOpt e n s) =
      .bind (LReE e) (.caseOpt (.var .zero) (LReE n).wk1
        ((LReE s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hL : LcLift (.ret (.caseOpt e n s)) =
      .bind (LeLift e) (.caseOpt (.var .zero) (LeLift n).wk1
        ((LeLift s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    simp only [inlOpsC, liftC, inlOpsE, liftE, guardQ] at hq ⊢; rw [hq]; rfl
  rw [liftReE, liftReC_of_eq hL]; dsimp only [dropSamplePtC, reSampC, Comp.wk1]
  exact congrArg (Comp.bind _) (congrArg₂ (Comp.caseOpt (.var .zero))
    (reSamp_drop_ren (fun ⦃_⦄ v => .succ v) (.ret n) _)
    (reSamp_drop_ren (liftRen (fun ⦃_⦄ v => .succ v)) (.ret s) _))

private theorem liftReE_letE_neg {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps Γ a) (b : Expr FOps (a :: Γ) t)
    (hq : qFree STbl (inlOpsE (inlOpsE (.letE e b))) = false) :
    LReE (.letE e b) = .bind (LReE e) (LReE b) := by
  have hL : LcLift (.ret (.letE e b)) = .bind (LeLift e) (LeLift b) := by
    simp only [inlOpsC, liftC, inlOpsE, liftE, guardQ] at hq ⊢; rw [hq]; rfl
  exact liftReC_of_eq hL

private theorem liftReE_findB_neg {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (Kc : ℕ) (l : Expr FOps Γ (.list a)) (p : Expr FOps (a :: Γ) .bool)
    (hq : qFree STbl (inlOpsE (inlOpsE (.findB Kc l p))) = false) :
    LReE (.findB Kc l p) =
      .bind (LReE l) (.findM Kc (.var .zero) ((LReE p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hL : LcLift (.ret (.findB Kc l p)) =
      .bind (LeLift l) (.findM Kc (.var .zero) ((LeLift p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    simp only [inlOpsC, liftC, inlOpsE, liftE, guardQ] at hq ⊢; rw [hq]; rfl
  rw [liftReE, liftReC_of_eq hL]; dsimp only [dropSamplePtC, reSampC]
  exact congrArg (Comp.bind _) (congrArg (Comp.findM Kc (.var .zero))
    (reSamp_drop_ren (liftRen (fun ⦃_⦄ v => .succ v)) (.ret p) _))

private theorem liftReC_caseOpt_neg {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps Γ (.opt a)) (n : Comp FOps (withAtomicSmp I) Γ t)
    (s : Comp FOps (withAtomicSmp I) (a :: Γ) t)
    (hq : qFree STbl (inlOpsE (inlOpsE e)) = false) :
    LReC (.caseOpt e n s) =
      .bind (LReE e) (.caseOpt (.var .zero) (LReC n).wk1
        ((LReC s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hL : LcLift (.caseOpt e n s) =
      .bind (LeLift e) (.caseOpt (.var .zero) (LcLift n).wk1
        ((LcLift s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    simp only [inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte]
  rw [liftReC_of_eq hL]; dsimp only [dropSamplePtC, reSampC, Comp.wk1]
  exact congrArg (Comp.bind _) (congrArg₂ (Comp.caseOpt (.var .zero))
    (reSamp_drop_ren (fun ⦃_⦄ v => .succ v) n _)
    (reSamp_drop_ren (liftRen (fun ⦃_⦄ v => .succ v)) s _))

private theorem sessOK_liftReE_callPureMacroAux {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) (Γ : List (Ty S₁)) {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps [a, auxT] t) {P : a.denote → Prop} {B : ℕ}
    (hc : SessOK w enc A Wd (fun ρ => P (envHd ρ)) (LReE e) (fun _ _ => True) B) :
    SessOK w enc A Wd (fun ρ : Env (a :: mapCtx f auxT Γ) => P (envHd ρ))
      (LReE (callPureMacroAux f auxT Γ e)) (fun _ _ => True) B := by
  dsimp only [callPureMacroAux]; rw [liftReE_renameM]
  exact hc.renameM _ fun ρ' h hρ' => by
    cases ρ' with
    | cons p rest =>
      exact ⟨.cons p (.cons (rest.get (auxVar f auxT Γ)) .nil), h,
        ⟨hρ'.1, envFitsW_get w enc rest (auxVar f auxT Γ) hρ'.2, trivial⟩,
        fun _ v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ _ => trivial⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_ptEq_op {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr FOps Γ (.prod PtT PtT)) :
    qFree STbl (inlOpsE (inlOpsE (opGrp ℓ Pt C Dh encPt encT lam .ptEq a))) = false := by
  simp [opGrp, inlOpsE, qFree, sessTblL, Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum]

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_optPtEq {Γ : List (Ty (atomicSig ℓ Pt))} (x y : Expr FOps Γ (.opt PtT)) :
    qFree STbl (inlOpsE (inlOpsE (optPtEqExpr ℓ Pt C Dh encPt encT lam x y))) = false := by
  simp [optPtEqExpr, inlOpsE, qFree, qFree_ptEq_op]

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_smEqCt :
    qFree STbl (inlOpsE (inlOpsE (smEqCtExpr ℓ Pt C Dh encPt encT lam))) = false := by
  simp [smEqCtExpr, inlOpsE, qFree, qFree_optPtEq]

private theorem sessOK_and_chain {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a b : Expr FOps Γ .bool} {Ba Bb : ℕ}
    (hq : qFree STbl (inlOpsE (inlOpsE (.and a b))) = false)
    (ha : SessOK w enc A Wd P (LReE a) (fun _ _ => True) Ba)
    (hb : SessOK w enc A Wd P (LReE b) (fun _ _ => True) Bb) :
    SessOK w enc A Wd P (LReE (.and a b)) (fun _ _ => True) (Ba + Bb) := by
  rw [liftReE_and_neg a b hq]
  exact (SessOK.bind (Qb := fun _ _ => True) ha
    (SessOK.bind (Qb := fun _ _ => True)
      ((sessOK_wk1_gen (b := .bool) hb).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
      (SessOK.ret (B := 0) A Wd (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial)
        (fun _ _ _ => by simp [exprWork])))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem sessOK_liftReE_ptEq (Γ : List (Ty (atomicSig ℓ Pt))) {BptEq : ℕ}
    (hPtEq : ∀ x : Pt × Pt, Wd.q PtEqT x ≤ BptEq) :
    SessOK w enc A Wd (fun _ : Env (PtT :: PtT :: Γ) => True)
      (LReE (opGrp ℓ Pt C Dh encPt encT lam .ptEq (.pair (.var (.succ .zero)) (.var .zero))))
      (fun _ _ => True) BptEq :=
  (SessOK.bind (Qb := fun _ _ => True)
    (SessOK.ret (B := 0) (Q := fun _ _ => True) A Wd (e := .pair (.var (.succ .zero)) (.var .zero))
      (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork]))
    (SessOK.bind (Qb := fun _ _ => True)
      ((SessOK.query (w := w) (enc := enc) (A := A) (W := Wd) (Be := 0) (Bq := BptEq)
        PtEqT (.var .zero)
        (fun ρ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], by simpa [Expr.eval] using hPtEq (ρ.get .zero)⟩)
        (fun _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)
      (SessOK.ret (B := 0) (Q := fun _ _ => True) A Wd (e := .var .zero)
        (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork])))).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (by omega)

private theorem sessOK_liftReE_optPtEq_pure {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr FOps Γ (.opt PtT))
    (hqx : LiftQFree (W := W) C K Dh encPt encT decT lam x)
    (hqy : LiftQFree (W := W) C K Dh encPt encT decT lam y)
    (hfx : ∀ ρ, exprFitsW w enc x ρ) (hfy : ∀ ρ, exprFitsW w enc y ρ)
    (hwx : ∀ ρ, exprWork (fun o v => Wd.f (.inl (.inl o)) v) x ρ = 0)
    (hwy : ∀ ρ, exprWork (fun o v => Wd.f (.inl (.inl o)) v) y ρ = 0)
    {BptEq : ℕ} (hPtEq : ∀ p : Pt × Pt, Wd.q PtEqT p ≤ BptEq) :
    SessOK w enc A Wd (fun _ : Env Γ => True)
      (LReE (optPtEqExpr ℓ Pt C Dh encPt encT lam x y)) (fun _ _ => True) BptEq := by
  have hx := Fig8LiftReSOK.SessOK.liftRe_ret (A := A) (Wd := Wd) (enc := enc) (P := fun _ => True)
    (Q := fun _ _ => True) x hqx (fun ρ _ _ => hfx ρ) (fun _ _ _ => trivial) (fun ρ _ _ => (hwx ρ).le)
  have hNoneY : SessOK w enc A Wd (fun _ : Env Γ => True)
      (LReE (.caseOpt y (.bool true) (.bool false))) (fun _ _ => True) BptEq :=
    (Fig8LiftReSOK.SessOK.liftRe_ret (A := A) (Wd := Wd) (enc := enc) (P := fun _ => True)
      (Q := fun _ _ => True) (.caseOpt y (.bool true) (.bool false))
      (by simpa [LiftQFree, liftReX, inlOpsE, qFree] using hqy)
      (fun ρ _ _ => ⟨hfy ρ, by cases y.eval ρ <;> exact trivial⟩) (fun _ _ _ => trivial)
      (fun ρ _ _ => by dsimp only [exprWork]; rw [hwy ρ]; cases y.eval ρ <;> exact le_rfl)).conseq
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le BptEq)
  have hy1 : SessOK w enc A Wd (fun _ : Env (PtT :: Γ) => True)
      (LReE (Expr.renameM (Δ := PtT :: Γ) (fun _ v => Var.succ v) y)) (fun _ _ => True) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret (A := A) (Wd := Wd) (enc := enc)
      (Expr.renameM (Δ := PtT :: Γ) (fun _ v => Var.succ v) y)
      (by rw [LiftQFree, liftReX, qFree_inl2_renameM]; exact hqy)
      (fun ρ _ _ => by cases ρ with | cons a rest => exact (exprFitsW_renameM w enc y _ rest (.cons a rest) (fun _ _ => rfl)).mpr (hfy rest))
      (fun _ _ _ => trivial)
      (fun ρ _ _ => by cases ρ with | cons a rest => exact (exprWork_renameM _ y _ rest (.cons a rest) (fun _ _ => rfl)).trans_le (hwy rest).le)
  have hSome : SessOK w enc A Wd (fun _ : Env (PtT :: Γ) => True)
      (LReE (.caseOpt (Expr.renameM (Δ := PtT :: Γ) (fun _ v => Var.succ v) y) (.bool false)
        (opGrp ℓ Pt C Dh encPt encT lam .ptEq (.pair (.var (.succ .zero)) (.var .zero)))))
      (fun _ _ => True) BptEq := by
    rw [liftReE_caseOpt_neg (hq := by simp [inlOpsE, qFree, qFree_ptEq_op])]
    exact (SessOK.bind (Qb := fun _ _ => True) hy1
      ((SessOK.caseOpt (w := w) (enc := enc) (A := A) (W := Wd) (Qa := fun _ _ => True)
        (Q := fun _ _ => True) (e := .var .zero) (Be := 0) (Bbody := BptEq)
        (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], fun _ _ => trivial⟩)
        ((SessOK.ret (P := fun _ : Env (.opt PtT :: PtT :: Γ) => True) (e := .bool false)
          (Q := fun _ _ => True) A Wd (fun _ _ _ => trivial) (fun _ _ _ => trivial)
          (fun _ _ _ => Nat.zero_le BptEq)).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
        ((sessOK_renameM_drop2_gen (b := .opt PtT)
          (sessOK_liftReE_ptEq (A := A) (Wd := Wd) (enc := enc) Γ hPtEq)).conseq
          (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) (by omega)
  change SessOK w enc A Wd _ (LReE (.caseOpt x _ _)) _ _
  rw [liftReE_caseOpt_neg (hq := qFree_optPtEq (W := W) x y)]
  exact (SessOK.bind (Qb := fun _ _ => True) hx
    ((SessOK.caseOpt (w := w) (enc := enc) (A := A) (W := Wd) (Qa := fun _ _ => True)
      (e := .var .zero) (Be := 0) (Bbody := BptEq)
      (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], fun _ _ => trivial⟩)
      ((sessOK_wk1_gen (b := .opt PtT) hNoneY).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
      ((sessOK_renameM_drop2_gen (b := .opt PtT) hSome).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (by omega)

private theorem sessOK_liftReE_smEqCtExpr {BptEq Blct : ℕ}
    (hPtEq : ∀ x : Pt × Pt, Wd.q PtEqT x ≤ BptEq) :
    SessOK w enc A Wd
      (fun ρ : Env [.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) fig8CtT, SmAuxT ℓ Pt] =>
        LctEqOK hw0 Wd (envHd ρ).1 (envHd ρ).2 Blct)
      (LReE (smEqCtExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True) (BptEq + Blct) := by
  let Γ₀ : List (Ty (atomicSig ℓ Pt)) := [.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) fig8CtT, SmAuxT ℓ Pt]
  have h1 := Fig8LiftReSOK.SessOK.liftRe_ret (A := A) (Wd := Wd) (enc := enc) (B := 0)
    (P := fun ρ : Env Γ₀ => LctEqOK hw0 Wd (envHd ρ).1 (envHd ρ).2 Blct) (Q := fun _ _ => True)
    (.eqN (.fst (.fst (.fst (.var .zero)))) (.fst (.fst (.snd (.var .zero))))) rfl
    (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork])
  have hOpt0 := (sessOK_liftReE_optPtEq_pure (A := A) (Wd := Wd) (enc := enc) (Γ := Γ₀)
    (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero)))) rfl rfl
    (fun _ => by simp [exprFitsW]) (fun _ => by simp [exprFitsW])
    (fun _ => by simp [exprWork]) (fun _ => by simp [exprWork]) hPtEq).conseq
    (P' := fun ρ : Env Γ₀ => LctEqOK hw0 Wd (envHd ρ).1 (envHd ρ).2 Blct)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  have hLct0 := Fig8LiftReSOK.SessOK.liftRe_ret (A := A) (Wd := Wd) (enc := enc) (B := Blct)
    (P := fun ρ : Env Γ₀ => LctEqOK hw0 Wd (envHd ρ).1 (envHd ρ).2 Blct) (Q := fun _ _ => True)
    (lctEqBody ℓ Pt C Dh encPt encT lam (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))))
    (show qFree STbl (inlOpsE (inlOpsE (Γ := Γ₀) _)) = true from rfl)
    (fun ρ h _ => by
      dsimp only [Γ₀] at ρ; rcases ρ with _ | ⟨⟨c1, c2⟩, _ | ⟨aux, _⟩⟩
      simp only [lctEqBody, opPure, exprFitsW, Expr.eval, Env.get_cons_zero]
      exact ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial, h.1⟩,
        ⟨⟨⟨trivial, trivial⟩, trivial, h.2.1⟩, ⟨⟨trivial, trivial⟩, trivial, h.2.2.1⟩⟩⟩⟩)
    (fun _ _ _ => trivial)
    (fun ρ h _ => by
      dsimp only [Γ₀] at ρ; rcases ρ with _ | ⟨⟨c1, c2⟩, _ | ⟨aux, _⟩⟩
      have hle := h.2.2.2; simp only [envHd] at hle
      simp only [lctEqBody, opPure, exprWork, Expr.eval, Env.get_cons_zero, zero_add, add_zero]; omega)
  exact (sessOK_and_chain (qFree_smEqCt (W := W)) h1
    (sessOK_and_chain (by simp [inlOpsE, qFree, qFree_optPtEq]) hOpt0 hLct0)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

/-- Reducible bundle builder so `(smBundle sampMacro queryMacro).fSort` is definitionally
`fSortSM ℓ Pt`. -/
@[expose, reducible] def smBundle {I₁ : Iface (SmSrcSig ℓ Pt) (unifSpec + W)}
    (sampMacro : (s : I₁.smp.Samp) →
      Comp FOps (withAtomicSmp I) [mapTy (fSortSM ℓ Pt) (I₁.smp.sDom s), SmAuxT ℓ Pt]
        (mapTy (fSortSM ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp FOps (withAtomicSmp I) [mapTy (fSortSM ℓ Pt) (I₁.dom g), SmAuxT ℓ Pt]
        (mapTy (fSortSM ℓ Pt) (I₁.cod g))) :
    PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps
      I₁ (withAtomicSmp I) (SmAuxT ℓ Pt) :=
  ⟨fSortSM ℓ Pt, smOpMacro ℓ Pt C Dh encPt encT lam, sampMacro, queryMacro⟩

local notation "SmB" sm:max qm:max =>
  smBundle (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (I := I) sm qm

private theorem sessOK_mInTransitE {I₁ : Iface (SmSrcSig ℓ Pt) (unifSpec + W)}
    (sm : (s : I₁.smp.Samp) → Comp FOps (withAtomicSmp I)
      [mapTy (fSortSM ℓ Pt) (I₁.smp.sDom s), SmAuxT ℓ Pt] (mapTy (fSortSM ℓ Pt) (I₁.smp.sTy s)))
    (qm : (g : I₁.Tag) → Comp FOps (withAtomicSmp I)
      [mapTy (fSortSM ℓ Pt) (I₁.dom g), SmAuxT ℓ Pt] (mapTy (fSortSM ℓ Pt) (I₁.cod g)))
    {Γ : List (Ty (SmSrcSig ℓ Pt))} {Kc M_len BptEq Blct B₀ qep qFuel k : ℕ}
    (s : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (qParty : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool) (c : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base .ct))
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    (stOf : Env Γ → CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hKc : Fits w Kc) (hPtEq : ∀ x : Pt × Pt, Wd.q PtEqT x ≤ BptEq)
    (hqs : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr (SmB sm qm) s))
    (hqp : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr (SmB sm qm) qParty))
    (hqc : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr (SmB sm qm) c))
    (hS : ∀ aux ρs, R aux ρs →
      let M := SmB sm qm; let ρ := mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs
      (compilePureAuxExpr M s).eval ρ = ToVal mirrorTy (mirrorEnc (stOf ρs)) ∧
      exprFitsW w enc (compilePureAuxExpr M s) ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) (compilePureAuxExpr M s) ρ = 0 ∧
      exprFitsW w enc (compilePureAuxExpr M qParty) ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) (compilePureAuxExpr M qParty) ρ = 0 ∧
      exprFitsW w enc (compilePureAuxExpr M c) ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) (compilePureAuxExpr M c) ρ = 0 ∧
      MirrorReach MsgOK CtOK B₀ qep qFuel k (stOf ρs) ∧
      ((stOf ρs).trans.take Kc).length ≤ M_len ∧
      ∀ r₀ ∈ (stOf ρs).trans, LctEqOK hw0 Wd (toDenSM ℓ Pt .ct r₀.ct) ((compilePureAuxExpr M c).eval ρ) Blct) :
    qFree STbl (inlOpsE (inlOpsE (compilePureAuxExpr (SmB sm qm) (mInTransitE Kc s qParty c)))) = false ∧
    SessOK w enc A Wd (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (LReE (compilePureAuxExpr (SmB sm qm) (mInTransitE Kc s qParty c)))
      (fun ρ y => ∀ r, y = some r → ∃ aux ρs r₀,
        ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        r₀ ∈ (stOf ρs).trans ∧ r = ToVal recTy (recEnc r₀))
      (M_len * (BptEq + Blct)) := by
  let M := SmB sm qm
  let pairT : Ty (SmSrcSig ℓ Pt) := .prod mirrorTy (.prod .bool (.base .ct))
  let pairE : Expr (fig8SmOpsShallow ℓ Pt) Γ pairT := .pair s (.pair qParty c)
  let eqE : Expr (fig8SmOpsShallow ℓ Pt) (recTy :: pairT :: Γ) .bool :=
    .op (O := fig8SmOpsShallow ℓ Pt) SMOp.eqCt (.pair (recCt (O' := fig8SmOpsShallow ℓ Pt) .v0) (.snd (.snd .v1)))
  let predE : Expr (fig8SmOpsShallow ℓ Pt) (recTy :: pairT :: Γ) .bool :=
    .and (boolEq (posSender (recPos .v0)) (.fst (.snd .v1))) eqE
  have hqEqE : qFree STbl (inlOpsE (inlOpsE (compilePureAuxExpr M eqE))) = false := by
    simp only [eqE, compilePureAuxExpr, M, smOpMacro, callPureMacroAux, inlOpsE, qFree]
    rw [qFree_inl2_renameM, qFree_smEqCt, Bool.and_false]
  have hqPred : qFree STbl (inlOpsE (inlOpsE (compilePureAuxExpr M predE))) = false := by
    simp only [predE, compilePureAuxExpr, inlOpsE, qFree, hqEqE, Bool.and_false]
  have hqFind : qFree STbl (inlOpsE (inlOpsE (compilePureAuxExpr M (.findB Kc (mTrans (.fst .v0)) predE)))) = false := by
    simp only [compilePureAuxExpr, inlOpsE, qFree, hqPred, Bool.and_false]
  have hqInT : qFree STbl (inlOpsE (inlOpsE (compilePureAuxExpr M (mInTransitE Kc s qParty c)))) = false := by
    simp only [mInTransitE, compilePureAuxExpr, inlOpsE, qFree]; exact Bool.and_eq_false_iff.mpr (Or.inr hqFind)
  refine ⟨hqInT, ?_⟩
  have hqPair : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M pairE) := by
    simp only [LiftQFree, liftReX, pairE, compilePureAuxExpr, inlOpsE, qFree]
    rw [show qFree _ (inlOpsE (inlOpsE (compilePureAuxExpr M s))) = true from hqs,
      show qFree _ (inlOpsE (inlOpsE (compilePureAuxExpr M qParty))) = true from hqp,
      show qFree _ (inlOpsE (inlOpsE (compilePureAuxExpr M c))) = true from hqc]; rfl
  have hPair : SessOK w enc A Wd (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (LReE (compilePureAuxExpr M pairE))
      (fun ρ (v : (mapTy (fSortSM ℓ Pt) mirrorTy).denote × (Bool × (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        ∃ aux ρs, ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
          v.1 = ToVal mirrorTy (mirrorEnc (stOf ρs)) ∧ v.2.2 = (compilePureAuxExpr M c).eval ρ) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret _ hqPair
      (fun ρ ⟨aux, ρs, heq, hR⟩ _ => by subst heq; have h0 := hS aux ρs hR; exact ⟨h0.2.1, h0.2.2.2.1, h0.2.2.2.2.2.1⟩)
      (fun ρ ⟨aux, ρs, heq, hR⟩ _ => by subst heq; exact ⟨aux, ρs, rfl, hR, (hS aux ρs hR).1, rfl⟩)
      (fun ρ ⟨aux, ρs, heq, hR⟩ _ => by
        subst heq; have h0 := hS aux ρs hR
        change exprWork _ (compilePureAuxExpr M s) _ +
          (exprWork _ (compilePureAuxExpr M qParty) _ + exprWork _ (compilePureAuxExpr M c) _) ≤ 0
        rw [h0.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.2.1])
  let Ppred : Env (mapCtx (fSortSM ℓ Pt) (SmAuxT ℓ Pt) (recTy :: pairT :: Γ)) → Prop := fun ρ =>
    ∃ aux ρs r₀, envTl (envTl ρ) = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
      r₀ ∈ (stOf ρs).trans ∧ envHd ρ = ToVal recTy (recEnc r₀) ∧
      (envHd (envTl ρ)).2.2 = (compilePureAuxExpr M c).eval (envTl (envTl ρ))
  have hBool : SessOK w enc A Wd Ppred
      (LReE (compilePureAuxExpr M (boolEq (posSender (recPos .v0)) (.fst (.snd .v1))))) (fun _ _ => True) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret _ rfl
      (fun _ _ _ => ⟨trivial, by dsimp only [boolEq, posSender, recPos, Expr.v0, Expr.v1, compilePureAuxExpr, exprFitsW]; exact ite_self True |>.mpr trivial⟩)
      (fun _ _ _ => trivial)
      (fun _ _ _ => by simp [boolEq, posSender, recPos, Expr.v0, Expr.v1, compilePureAuxExpr, exprWork])
  have hEqE : SessOK w enc A Wd Ppred (LReE (compilePureAuxExpr M eqE)) (fun _ _ => True) (BptEq + Blct) := by
    change SessOK w enc A Wd Ppred (LReE (.letE _ _)) _ _
    rw [liftReE_letE_neg (hq := hqEqE)]
    have hPairCt : SessOK w enc A Wd Ppred
        (LReE (compilePureAuxExpr M (.pair (recCt (O' := fig8SmOpsShallow ℓ Pt) .v0) (.snd (.snd .v1)))))
        (fun _ p => LctEqOK hw0 Wd p.1 p.2 Blct) 0 :=
      Fig8LiftReSOK.SessOK.liftRe_ret _ rfl
        (fun _ _ _ => by simp [recCt, Expr.v0, Expr.v1, compilePureAuxExpr, exprFitsW])
        (fun ρ ⟨aux, ρs, r₀, heq, hR, hmem, hhd, hc2⟩ _ => by
          rcases ρ with _ | ⟨r, _ | ⟨pr, rest⟩⟩
          change rest = _ at heq; change r = _ at hhd; change pr.2.2 = _ at hc2
          have h1 : r.2.2 = toDenSM ℓ Pt .ct r₀.ct := by rw [hhd]; rfl
          have h2 : pr.2.2 = (compilePureAuxExpr M c).eval (mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs) := by rw [hc2, heq]; rfl
          change LctEqOK hw0 Wd r.2.2 pr.2.2 Blct; rw [h1, h2]; exact (hS aux ρs hR).2.2.2.2.2.2.2.2.2 r₀ hmem)
        (fun _ _ _ => by simp [recCt, Expr.v0, Expr.v1, compilePureAuxExpr, exprWork])
    exact (SessOK.bind (Qb := fun _ _ => True) hPairCt
      ((sessOK_liftReE_callPureMacroAux (A := A) (Wd := Wd) (enc := enc)
        (P := fun p => LctEqOK hw0 Wd p.1 p.2 Blct) (fSortSM ℓ Pt) (SmAuxT ℓ Pt)
        (recTy :: pairT :: Γ) (smEqCtExpr ℓ Pt C Dh encPt encT lam)
        (sessOK_liftReE_smEqCtExpr (A := A) (Wd := Wd) (enc := enc) (Blct := Blct) hPtEq)).conseq
        (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hPredBase : SessOK w enc A Wd Ppred (LReE (compilePureAuxExpr M predE)) (fun _ _ => True) (BptEq + Blct) :=
    (sessOK_and_chain hqPred hBool hEqE).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  let transE : Expr (fig8SmOpsShallow ℓ Pt) (pairT :: Γ) (.list recTy) := mTrans (.fst .v0)
  have hList := Fig8LiftReSOK.SessOK.liftRe_ret (A := A) (Wd := Wd) (enc := enc) (B := 0)
    (P := fun ρ : Env (mapTy (fSortSM ℓ Pt) pairT :: mapCtx (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ) =>
      ∃ aux ρs, envTl ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        (envHd ρ).1 = ToVal mirrorTy (mirrorEnc (stOf ρs)) ∧
        (envHd ρ).2.2 = (compilePureAuxExpr M c).eval (envTl ρ))
    (Q := fun ρ l => ∃ aux ρs, envTl ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
      l = (stOf ρs).trans.map (fun r₀ => ToVal recTy (recEnc r₀)) ∧
      (envHd ρ).2.2 = (compilePureAuxExpr M c).eval (envTl ρ))
    (compilePureAuxExpr M transE) rfl
    (fun _ _ _ => by simp [transE, mTrans, Expr.v0, compilePureAuxExpr, exprFitsW])
    (fun ρ ⟨aux, ρs, heq, hR, hst, hc2⟩ _ => by
      cases ρ with | cons pr rest =>
        refine ⟨aux, ρs, heq, hR, ?_, hc2⟩
        change pr.1.2.2.2.2.2.2.1 = _; change pr.1 = _ at hst
        rw [hst]; simp [mirrorEnc, gsEnc, toVal, List.map_map, Function.comp_def])
    (fun _ _ _ => by simp [transE, mTrans, Expr.v0, compilePureAuxExpr, exprWork])
  have hFind := (SessOK.findM (w := w) (A := A) (W := Wd) (enc := enc) Kc M_len (.var .zero) _
    (Bl := 0) (Bp := BptEq + Blct)
    (P := fun ρ : Env (.list (mapTy (fSortSM ℓ Pt) recTy) :: mapTy (fSortSM ℓ Pt) pairT ::
        mapCtx (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ) =>
      ∃ aux ρs, envTl (envTl ρ) = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        envHd ρ = (stOf ρs).trans.map (fun r₀ => ToVal recTy (recEnc r₀)) ∧
        (envHd (envTl ρ)).2.2 = (compilePureAuxExpr M c).eval (envTl (envTl ρ)))
    (ElemOK := fun ρ r => ∃ aux ρs r₀,
      envTl (envTl ρ) = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
      r₀ ∈ (stOf ρs).trans ∧ r = ToVal recTy (recEnc r₀) ∧
      (envHd (envTl ρ)).2.2 = (compilePureAuxExpr M c).eval (envTl (envTl ρ))) hKc
    (fun ρ ⟨aux, ρs, heq, hR, hhd, hc2⟩ _ => by
      refine ⟨by simp [exprFitsW], by simp [exprWork], ?_, ?_⟩
      · cases ρ with | cons l _ =>
          change (l.take Kc).length ≤ M_len; change l = _ at hhd
          rw [hhd, List.length_take, List.length_map]
          simpa only [List.length_take] using (hS aux ρs hR).2.2.2.2.2.2.2.2.1
      · intro r hr; cases ρ with | cons l _ =>
          change r ∈ l.take Kc at hr; change l = _ at hhd; rw [hhd] at hr
          obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hr)
          exact ⟨aux, ρs, r₀, heq, hR, hr₀, rfl, hc2⟩)
    ((sessOK_renameM_drop2_gen (b := .list (mapTy (fSortSM ℓ Pt) (recTy : Ty (SmSrcSig ℓ Pt))))
      hPredBase).conseq (fun ρ' h => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.2)
      (fun _ _ _ _ => trivial) le_rfl)).conseq
    (Q' := fun ρ y => ∀ r, y = some r → ∃ aux ρs r₀,
      envTl (envTl ρ) = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
      r₀ ∈ (stOf ρs).trans ∧ r = ToVal recTy (recEnc r₀))
    (fun _ h => h)
    (fun _ _ _ hy r hr => let ⟨aux, ρs, r₀, h1, h2, h3, h4, _⟩ := hy r hr; ⟨aux, ρs, r₀, h1, h2, h3, h4⟩)
    (Nat.zero_add _).le
  change SessOK w enc A Wd _
    (LReE (.letE (compilePureAuxExpr M pairE) (compilePureAuxExpr M (.findB Kc transE predE)))) _ _
  rw [(liftReE_letE_neg (compilePureAuxExpr M pairE) (compilePureAuxExpr M (.findB Kc transE predE)) hqInT).trans
    (congrArg (Comp.bind _) (liftReE_findB_neg Kc (compilePureAuxExpr M transE) (compilePureAuxExpr M predE) hqFind))]
  exact (SessOK.bind hPair
    (SessOK.bind (hList.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
      (hFind.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`SrcOK` for `.caseOpt (mInTransitE Kc s qParty c) n someB`**, parametric in `I` and `M`. -/
theorem srcOK_caseOpt_mInTransitE {I₁ : Iface (SmSrcSig ℓ Pt) (unifSpec + W)}
    (sampMacro : (s : I₁.smp.Samp) → Comp FOps (withAtomicSmp I)
      [mapTy (fSortSM ℓ Pt) (I₁.smp.sDom s), SmAuxT ℓ Pt] (mapTy (fSortSM ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) → Comp FOps (withAtomicSmp I)
      [mapTy (fSortSM ℓ Pt) (I₁.dom g), SmAuxT ℓ Pt] (mapTy (fSortSM ℓ Pt) (I₁.cod g)))
    {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)} {Kc M_len BptEq Blct Bb : ℕ}
    (s : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy) (qParty : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool)
    (c : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base .ct)) (n : Comp (fig8SmOpsShallow ℓ Pt) I₁ Γ t)
    (someB : Comp (fig8SmOpsShallow ℓ Pt) I₁ (recTy :: Γ) t)
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {S : (SmAuxT ℓ Pt).denote → Env Γ → t.denote → Prop}
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
    {B₀ qep qFuel k : ℕ}
    (stOf : Env Γ → CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hKc : Fits w Kc) (hPtEq : ∀ x : Pt × Pt, Wd.q PtEqT x ≤ BptEq)
    (hqs : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr (SmB sampMacro queryMacro) s))
    (hqp : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr (SmB sampMacro queryMacro) qParty))
    (hqc : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr (SmB sampMacro queryMacro) c))
    (hS : ∀ aux ρs, R aux ρs →
      let M := SmB sampMacro queryMacro; let ρ := mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs
      (compilePureAuxExpr M s).eval ρ = ToVal mirrorTy (mirrorEnc (stOf ρs)) ∧
      exprFitsW w enc (compilePureAuxExpr M s) ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) (compilePureAuxExpr M s) ρ = 0 ∧
      exprFitsW w enc (compilePureAuxExpr M qParty) ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) (compilePureAuxExpr M qParty) ρ = 0 ∧
      exprFitsW w enc (compilePureAuxExpr M c) ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) (compilePureAuxExpr M c) ρ = 0 ∧
      MirrorReach MsgOK CtOK B₀ qep qFuel k (stOf ρs) ∧
      ((stOf ρs).trans.take Kc).length ≤ M_len ∧
      ∀ r₀ ∈ (stOf ρs).trans, LctEqOK hw0 Wd (toDenSM ℓ Pt .ct r₀.ct) ((compilePureAuxExpr M c).eval ρ) Blct)
    (hn : SrcOK K decT hw0 enc A Wd (SmB sampMacro queryMacro)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) n (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) Bb)
    (hs : SrcOK K decT hw0 enc A Wd (SmB sampMacro queryMacro)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux ρs' => R aux (envTl ρs') ∧ ∃ r₀ ∈ (stOf (envTl ρs')).trans, envHd ρs' = recEnc r₀))
      someB
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux ρs' => R aux (envTl ρs') ∧ ∃ r₀ ∈ (stOf (envTl ρs')).trans, envHd ρs' = recEnc r₀)
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb) :
    SrcOK K decT hw0 enc A Wd (SmB sampMacro queryMacro) (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (.caseOpt (mInTransitE Kc s qParty c) n someB)
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) (M_len * (BptEq + Blct) + Bb) := by
  obtain ⟨hqInT, hInT⟩ := sessOK_mInTransitE sampMacro queryMacro s qParty c stOf hKc hPtEq hqs hqp hqc hS
  let M := SmB sampMacro queryMacro
  refine .lifted ?_
  have hsW := (sessOK_renameM_drop2_gen (b := .opt (mapTy (fSortSM ℓ Pt) (recTy : Ty (SmSrcSig ℓ Pt))))
    hs.sessOK).conseq
    (P' := fun ρ' => ∃ aux ρs r₀, envTl (envTl ρ') = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧
      R aux ρs ∧ r₀ ∈ (stOf ρs).trans ∧ envHd ρ' = ToVal (recTy : Ty (SmSrcSig ℓ Pt)) (recEnc r₀))
    (Q' := fun ρ' y => SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S (envTl (envTl ρ')) y)
    (fun ρ' ⟨aux, ρs, r₀, heq, hR, hmem, hhd⟩ => by
      rcases ρ' with _ | ⟨r, _ | ⟨o, rest⟩⟩; change rest = _ at heq; change r = _ at hhd
      exact ⟨aux, .cons (recEnc r₀) ρs, by rw [hhd, heq]; rfl, hR, r₀, hmem, rfl⟩)
    (fun ρ' y _ ⟨aux', ρs', v, h1, hR', hv, hS'⟩ => by
      rcases ρ' with _ | ⟨r, _ | ⟨o, rest⟩⟩
      cases ρs' with | cons _ ρs'' => exact ⟨aux', ρs'', v, congrArg envTl h1, hR'.1, hv, hS'⟩) le_rfl
  change SessOK w enc A Wd _
    (LReC (.caseOpt (compilePureAuxExpr M (mInTransitE Kc s qParty c))
      (compilePureAuxComp M n) (compilePureAuxComp M someB))) _ _
  rw [liftReC_caseOpt_neg (compilePureAuxExpr M (mInTransitE Kc s qParty c))
    (compilePureAuxComp M n) (compilePureAuxComp M someB) hqInT]
  exact (SessOK.bind hInT
    ((SessOK.caseOpt (w := w) (A := A) (W := Wd) (enc := enc) (e := .var .zero) (Be := 0) (Bbody := Bb)
      (Qa := fun ρ r => ∃ aux ρs r₀, envTl ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧
        R aux ρs ∧ r₀ ∈ (stOf ρs).trans ∧ r = ToVal recTy (recEnc r₀))
      (fun ρ h _ => ⟨by simp [exprFitsW], by simp [exprWork], fun r hr => by cases ρ; exact h.2 r hr⟩)
      ((sessOK_wk1_gen (b := .opt (mapTy (fSortSM ℓ Pt) (recTy : Ty (SmSrcSig ℓ Pt))))
        hn.sessOK).conseq (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl)
      (hsW.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le)).conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl

end EqCtProofs

/-! ## §2. Shared `ptEq` & `lctEqBody` Weight Bounds (Both Fig8 and DF) -/

@[expose] def deliverPtEqBound (ptBits capPrim w : ℕ) : ℕ :=
  194 * ptBits + 27 * capPrim + w + 3273

@[expose] def deliverLctEqBound (capCt w : ℕ) : ℕ :=
  1377 * ((capCt / 9) / w + 1) + 1377 * 76

private theorem encode_sessOp_ptEq_len :
    (BitCodec.encode (SessionPrim.SessOp.grp .ptEq)).length ≤ 31 := by
  have h1 := encode_nat_length_le 1; have h2 := encode_nat_length_le 4
  have hb1 : ReductionDsl.bits 1 ≤ 2 := by decide
  have hb4 : ReductionDsl.bits 4 ≤ 4 := by decide
  have hidx : SessionPrim.grpOpList.idxOf AtomicGroupOp.ptEq = 4 := by decide
  have heq : (BitCodec.encode (SessionPrim.SessOp.grp .ptEq)).length =
      (BitCodec.encode (1 : ℕ)).length +
        (BitCodec.encode (SessionPrim.grpOpList.idxOf AtomicGroupOp.ptEq)).length := by
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf AtomicGroupOp.ptEq)).length = _
    rw [List.length_append]
  rw [heq, hidx]; omega

section WeightBounds

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

theorem tightW_q_ptEq_le [Inhabited Pt] [BitCodec W.Domain] (hI : WireBij W I)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (Mm : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {capPrim ptMax : ℕ} (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptMax) (p₁ p₂ : Pt)
    (hptEqQC : qc.XQ (ptEqTag (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I)) (p₁, p₂) ≤
      primTagXQCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (g := .inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) hI w capPrim
        (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq) trivial (p₁, p₂)) :
    (sessDynKit hw64 hw192 Mm hfin qc).W.q
      (ptEqTag (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I)) (p₁, p₂) ≤ deliverPtEqBound ptMax capPrim w := by
  have hser : (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq).time (p₁, p₂) ≤
      48 * (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
        (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂))).length + 40 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([false] ++ sessOpTagBits (.grp .ptEq)) (sessDomTy ℓ Pt (.grp .ptEq))
      (sessDom_tyFlat (.grp .ptEq) rfl) (p₁, p₂)
    have hfl : flatTimeConst (sessDomTy ℓ Pt (.grp .ptEq)) [] ≤ 40 := by
      have h1 := navCode_length_le [false]; have h2 := navCode_length_le [true]
      simp only [sessDomTy, flatTimeConst, List.nil_append, List.length_singleton] at *; omega
    have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp .ptEq) rfl).bits (p₁, p₂) =
        BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
          (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂)) :=
      grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq (p₁, p₂)
    change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp .ptEq) rfl).time (p₁, p₂) ≤ _
    rw [← hb]; exact ht.trans (Nat.add_le_add_left hfl _)
  have hxq := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI (cap := capPrim) (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩)
    (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq) (grpCod_adm .ptEq) (p₁, p₂)
    (K_cod := 25) (C_ser := 40) (M_q := 48) (by decide)
    (by change sLayPtK (ℓ := ℓ) (Pt := Pt) .bool ≤ 25; simp only [sLayPtK]; exact le_rfl) hser
  have hlen : (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
      (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂))).length ≤
      (BitCodec.encode p₁).length + (BitCodec.encode p₂).length + 32 := by
    have hop := encode_sessOp_ptEq_len
    change (false :: (BitCodec.encode (SessionPrim.SessOp.grp .ptEq) ++
      (BitCodec.encode p₁ ++ BitCodec.encode p₂))).length ≤ _
    simp only [List.length_cons, List.length_append]; omega
  have hp1 := hPt p₁; have hp2 := hPt p₂
  change qc.XQ (ptEqTag (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I := I)) (p₁, p₂) + 6 ≤ deliverPtEqBound ptMax capPrim w
  dsimp only [deliverPtEqBound]
  have hxq' := Nat.add_le_add_right hptEqQC 6
  omega

theorem exprWork_lctEqBody_sessDynKit_le {hw64 : 64 ≤ w} {hw192 : w ≤ 192} (Mm : RAMMacros)
    {A' : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) A')
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (c₁ c₂ : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) (aux : (SmAuxT ℓ Pt).denote)
    {Lbytes : ℕ} (hL : c₁.2.2.1.1.length ≤ Lbytes) :
    exprWork (sessDynKit hw64 hw192 Mm hfin qc).W.f
      (liftReX C K Dh encPt encT decT lam
        (lctEqBody ℓ Pt C Dh encPt encT lam
          (Γ := [.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)), SmAuxT ℓ Pt])
          (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
      (.cons (c₁, c₂) (.cons aux .nil)) ≤ 1377 * (Lbytes / w + 1) + 1377 * 76 := by
  let fW := (sessDynKit hw64 hw192 Mm hfin qc).W.f
  have hf_eq : ∀ (o : AtomicPureOp) (v : ((atomicPureOps ℓ Pt).dom o).denote),
      fW (.inl (.inl (.inl (.inl o)))) v = 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v :=
    fun _ _ => rfl
  have hstep : exprWork fW (liftReX C K Dh encPt encT decT lam
        (lctEqBody ℓ Pt C Dh encPt encT lam
          (Γ := [.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)), SmAuxT ℓ Pt])
          (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
      (.cons (c₁, c₂) (.cons aux .nil)) =
      0 + (fW (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (c₁.2.2.1.1, c₂.2.2.1.1) +
        (fW (.inl (.inl (.inl (.inl .u64Eq)))) (c₁.2.2.1.2, c₂.2.2.1.2) +
          fW (.inl (.inl (.inl (.inl .bv256Eq)))) (c₁.2.2.2, c₂.2.2.2))) := by
    simp only [liftReX, lctEqBody, opPure, inlOpsE, exprWork, Expr.eval, Env.get, Nat.add_zero, Nat.zero_add]
  change exprWork fW _ _ ≤ _; rw [hstep, hf_eq, hf_eq, hf_eq]
  have hm : min c₁.2.2.1.1.length c₂.2.2.1.1.length / w ≤ Lbytes / w :=
    Nat.div_le_div_right ((Nat.min_le_left _ _).trans hL)
  change 0 + (1377 * 64 + 1377 * (min c₁.2.2.1.1.length c₂.2.2.1.1.length / w + 1) +
    (1377 * 2 + 1377 * 4 + (1377 * 2 + 1377 * 4))) ≤ _
  bound_solve

end WeightBounds

theorem fig8Ct_bytes_len_le_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (c : Fig8C Pt) :
    9 * (toDenSM ℓ Pt .ct c).2.2.1.1.length + 1 ≤ (BitCodec.encode c).length := by
  rcases c with ⟨hdr, n, ⟨body, tag⟩, salt⟩
  change 9 * body.length + 1 ≤ (BitCodec.encode (hdr, n, (body, tag), salt)).length
  have hbv := encode_listBitVec8_length body
  simp only [BitCodec.encode, List.length_append] at *; omega

theorem deliverEqCtBudget_le_pow30 {w ℓ ptBits capPrim capCt : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hpt : ptBits ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hprim : capPrim ≤ 18 * ℓ + 2 ^ 23) (hct : capCt ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    deliverPtEqBound ptBits capPrim w + deliverLctEqBound capCt w ≤ 2 ^ 30 := by
  dsimp only [deliverPtEqBound, deliverLctEqBound] at *
  have hd1 : (capCt / 9) / w ≤ (capCt / 9) / 64 := Nat.div_le_div_left hw64 (by decide)
  have hd2 : (capCt / 9) / 64 ≤ ((48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9) / 64 :=
    Nat.div_le_div_right (Nat.div_le_div_right (by omega))
  bound_solve

theorem deliverFitIO_of_fits {w capCt Lq : ℕ} (hw192 : w ≤ 192)
    (hfit : Fits w (11 * (capCt + Lq) + 21504)) :
    Fits w (16 * w * ((capCt / 9 + 31) / 32 + (Lq / 9 + 31) / 32 + 5)) := by
  have hm1 : 16 * w * ((capCt / 9 + 31) / 32 + (Lq / 9 + 31) / 32 + 5) ≤
      3072 * (capCt / 288 + Lq / 288 + 7) := by
    have hw : 16 * w ≤ 3072 := by omega
    have hsum : (capCt / 9 + 31) / 32 + (Lq / 9 + 31) / 32 + 5 ≤ capCt / 288 + Lq / 288 + 7 := by omega
    exact Nat.mul_le_mul hw hsum
  exact fits_mono' (hm1.trans (by omega)) hfit

end EqCtAndWeights

end Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimEqCt
