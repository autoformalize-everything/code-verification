/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simHaltedT, simFig8HaltedStepSendC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import sessFig8QPred appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fig8SmWireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8AnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess, RAMWordWindow appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase  -- proof-setup: allow-public-import spqrSiteD1600 appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift  -- proof-setup: allow-public-import liftSessReC, liftSessReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8Reach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap, sessOpAnsCap appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import ProofLib.Solvers

/-!
# Unified `#51` / `#52` `sessChalQPred` & `liftSessReC` `compQFit` Combinators (`SessRestRegimeSimQPred`, `#22`)

**Not trusted.** Provides `sessChalQPred`, generic `liftSessReC` `compQFit` / `QueriesIn` / `qFree`
combinators shared by `#51` (`SimFig8QPred51`) and `#52` (`SimDelivForgeQPred52`), and the `#51`
send/corrupt `compQFit` arms.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 BV512 Comp Env Expr Iface Ops PK PlainT SMTag Sig Ty U32 Var
  atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec fig8SmIface liftRen lpubT smQT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface liftCompEmpty
  renComp spqrRecvAtomicC wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (mkPubAtomicC parseRecvAtomicC
  parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (liftCoinToFig8C
  simFig8HaltedSendHookC simFig8HaltedStepSendC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simBaseT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet findChainIdxE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (simSendQueryC unpackSendQE)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CanonQueries (compQFit_of_queriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (fig8QueryFit sessFig8QPred
  sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (f8CryptoQuerySuite_opCap
  mkPubAtomicC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (layEnc_len_le_tyDomBits
  outerPrimCap spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_ite_qFree liftSessReC_query_qFree liftSessReC_renameM
  liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach
  f8SessQueryCodeAll_opCap_suite)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (sat_bv256 sat_plain)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr (MkPubF8SessOK exprNoOpArithCons
  sessOK_liftSessReE_noOpArithCons simFig8HaltedStepSendC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8AnsCap)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap
  fig8ChalAnsA_opCap sessOpAnsCap)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeSimQPred

/-! ## §1. `sessChalQPred` & Generic `compQFit` / `QueriesIn` / `liftSessReC` Combinators -/

@[expose] def sessChalQPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (qPredOut : W.Domain → Prop) :
    ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop
  | .inr (.inr g₀), x => qPredOut (hI.toQ g₀ x)
  | _, _ => True

section GenericComb

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem env_liftRen {Γ Δ : List (Ty S)} {a : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

theorem compQFit_congr {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} {c₁ c₂ : Comp O I Γ t} (h : c₁ = c₂) {ρ : Env Γ}
    (hq : compQFit A Q c₂ ρ) : compQFit A Q c₁ ρ := h ▸ hq

theorem compQFit_mono {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hImp : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ cm ρ → compQFit A Q₂ cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hImp g (e.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_mono hImp c ρ h.1, fun x hx => compQFit_mono hImp k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite _ c d, ρ, h => by
      dsimp only [compQFit] at h ⊢; split_ifs at h ⊢ <;> exact compQFit_mono hImp _ ρ h
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢; cases hx : e.eval ρ <;> rw [hx] at h <;>
        exact compQFit_mono hImp _ _ h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢; cases hx : e.eval ρ <;> rw [hx] at h <;>
        exact compQFit_mono hImp _ _ h
  | _, _, .iter _ _ body, ρ, h =>
      fun j hj a ha => compQFit_mono hImp body (.cons a ρ) (h j hj a ha)
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h | _, _, .mapM _ _ p, ρ, h
  | _, _, .consumeFirstM _ _ p _, ρ, h => fun x hx => compQFit_mono hImp p (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ f, ρ, h =>
      fun j hj x hx acc hacc => compQFit_mono hImp f (.cons x (.cons acc ρ)) (h j hj x hx acc hacc)

theorem compQFit_renameM (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compQFit A Q (cm.renameM ξ) ρ' ↔ compQFit A Q cm ρ)
  | _, _, .ret _, _, _, _, _, _ | _, _, .sample _ _, _, _, _, _, _ => Iff.rfl
  | _, _, .query _ e, _, _, _, _, hξ => by
      dsimp only [Comp.renameM, compQFit]; rw [Expr.renameM_eval e hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, wireEval_renameM c ξ ρ ρ' hξ,
        compQFit_renameM A Q c ξ ρ ρ' hξ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        compQFit_renameM A Q k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval b hξ]; split_ifs <;>
        exact compQFit_renameM A Q _ ξ ρ ρ' hξ
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]; cases e.eval ρ with
      | none => exact compQFit_renameM A Q n ξ ρ ρ' hξ
      | some x => exact compQFit_renameM A Q s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]; cases e.eval ρ with
      | inl x => exact compQFit_renameM A Q l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      | inr y => exact compQFit_renameM A Q r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hbW : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ, hbW]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        compQFit_renameM A Q body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM _ l p, _, ξ, ρ, ρ', hξ | _, _, .consumeFirstM _ l p _, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ]
      exact forall₂_congr fun x _ =>
        compQFit_renameM A Q p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hfW : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hfW]
      exact forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall₂_congr fun acc _ => compQFit_renameM A Q f (liftRen (liftRen ξ))
          (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)

theorem queriesIn_renameM_loc (U : I.Tag → Prop) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (cm : Comp O I Γ t) :
    QueriesIn U (cm.renameM ξ) ↔ QueriesIn U cm := by
  induction cm generalizing Δ <;> simp only [Comp.renameM, QueriesIn] <;>
    first | exact Iff.rfl | exact and_congr (by solve_by_elim) (by solve_by_elim) | solve_by_elim

theorem queriesIn_renComp_loc (U : I.Tag → Prop) {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    {ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u} {c : Comp O I Γ₁ t} (hc : QueriesIn U c) :
    QueriesIn U (renComp ξ c) := by
  rw [renComp_eq_renameM]; exact (queriesIn_renameM_loc U _ c).mpr hc

private theorem noSamp_renameM_loc (bad : I.smp.Samp → Bool) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    noSamp bad (c.renameM ξ) = noSamp bad c := by
  induction c generalizing Δ <;> simp only [Comp.renameM, noSamp] <;>
    first | rfl | (congr 1 <;> solve_by_elim) | solve_by_elim

private theorem reSampC_renameM_loc
    (f : (s : I.smp.Samp) → (I.smp.sDom s).denote → ProbComp (I.smp.sTy s).denote)
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ := by
  induction c generalizing Δ <;> simp only [Comp.renameM, reSampC] <;>
    try (congr 1 <;> solve_by_elim)

private def isChalPredTag {α β γ : Type} (V : γ → Prop) : α ⊕ β ⊕ γ → Prop
  | .inr (.inr g) => V g
  | _ => True

private theorem queriesIn_guardQ_loc {ι' : Type} {T' : OracleSpec ι'}
    {U : I.Tag → Prop} (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) {c : Comp O I Γ t} (hc : QueriesIn U c) : QueriesIn U (guardQ tbl e c) := by
  unfold guardQ; split_ifs <;> [exact trivial; exact hc]

private theorem queriesIn_liftE_chal {ι' : Type} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (V : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      QueriesIn (I := withOpQ I Emb tbl stbl) (isChalPredTag V) (liftE I Emb tbl stbl e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => trivial
  | _, _, .op _ a => by
      dsimp only [liftE]; split_ifs
      · exact ⟨queriesIn_liftE_chal I Emb tbl stbl V a, trivial, trivial⟩
      · exact queriesIn_guardQ_loc tbl _ ⟨queriesIn_liftE_chal I Emb tbl stbl V a, trivial⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      queriesIn_guardQ_loc tbl _ ⟨queriesIn_liftE_chal I Emb tbl stbl V a, trivial⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b =>
      queriesIn_guardQ_loc tbl _ ⟨queriesIn_liftE_chal I Emb tbl stbl V a,
        (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V b), trivial⟩
  | _, _, .letE a b =>
      queriesIn_guardQ_loc tbl _
        ⟨queriesIn_liftE_chal I Emb tbl stbl V a, queriesIn_liftE_chal I Emb tbl stbl V b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
      queriesIn_guardQ_loc tbl _ ⟨queriesIn_liftE_chal I Emb tbl stbl V a,
        (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V b),
        (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V c)⟩
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      queriesIn_guardQ_loc tbl _ ⟨queriesIn_liftE_chal I Emb tbl stbl V l,
        (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V p)⟩
  | _, _, .foldrB _ l z f =>
      queriesIn_guardQ_loc tbl _ ⟨queriesIn_liftE_chal I Emb tbl stbl V l, trivial,
        (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V z),
        (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V f)⟩
  | _, _, .tset m i a =>
      queriesIn_guardQ_loc tbl _ ⟨queriesIn_liftE_chal I Emb tbl stbl V m,
        (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V i),
        (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V a), trivial⟩

private theorem queriesIn_liftC_chal {ι' : Type} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (V : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn V cm →
      QueriesIn (I := withOpQ I Emb tbl stbl) (isChalPredTag V) (liftC I Emb tbl stbl cm)
  | _, _, .ret e, _ => queriesIn_liftE_chal I Emb tbl stbl V e
  | _, _, .query _ e, hg => by
      dsimp only [liftC]; cases qFree tbl e <;>
        [exact ⟨queriesIn_liftE_chal I Emb tbl stbl V e, hg⟩; exact hg]
  | _, _, .sample _ e, _ => by
      dsimp only [liftC]; split_ifs <;>
        (cases qFree tbl e <;> [exact ⟨queriesIn_liftE_chal I Emb tbl stbl V e, trivial⟩; trivial])
  | _, _, .bind c k, h =>
      ⟨queriesIn_liftC_chal I Emb tbl stbl V c h.1, queriesIn_liftC_chal I Emb tbl stbl V k h.2⟩
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      dsimp only [liftC]; split_ifs
      · exact ⟨queriesIn_liftC_chal I Emb tbl stbl V c h.1,
          queriesIn_liftC_chal I Emb tbl stbl V d h.2⟩
      · exact ⟨queriesIn_liftE_chal I Emb tbl stbl V _,
          (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftC_chal I Emb tbl stbl V c h.1),
          (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftC_chal I Emb tbl stbl V d h.2)⟩
  | _, _, .iter _ _ body, hb | _, _, .findM _ _ body, hb | _, _, .anyM _ _ body, hb
  | _, _, .mapM _ _ body, hb => by
      dsimp only [liftC]; split_ifs
      · exact queriesIn_liftC_chal I Emb tbl stbl V body hb
      · exact ⟨queriesIn_liftE_chal I Emb tbl stbl V _,
          (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftC_chal I Emb tbl stbl V body hb)⟩
  | _, _, .consumeFirstM _ _ p mk, hp => by
      dsimp only [liftC]; split_ifs
      · exact queriesIn_liftC_chal I Emb tbl stbl V p hp
      · exact ⟨queriesIn_liftE_chal I Emb tbl stbl V _,
          ⟨(queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V mk), trivial⟩,
          ⟨trivial, (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftC_chal I Emb tbl stbl V p hp)⟩,
          trivial⟩
  | _, _, .foldM _ l z f, hf => by
      dsimp only [liftC]; split_ifs
      · exact queriesIn_liftC_chal I Emb tbl stbl V f hf
      · exact ⟨queriesIn_liftE_chal I Emb tbl stbl V l,
          (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftE_chal I Emb tbl stbl V z),
          (queriesIn_renameM_loc _ _ _).mpr (queriesIn_liftC_chal I Emb tbl stbl V f hf)⟩

end GenericComb

section DropSamplePt

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
  {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}

private theorem queriesIn_dropSamplePtC_loc (U : J.Tag → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) :
    QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h) ↔ QueriesIn (I := withAtomicSmp J) U c := by
  induction c with
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Iff.rfl | exact nomatch h
  | ret _ | query _ _ => exact Iff.rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact and_congr (ih1 _) (ih2 _)
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => exact ih _

private theorem dropSamplePtC_eq_loc {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp O (withAtomicSmp J) Γ t} (hc : c₁ = c₂)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by subst hc; rfl

private theorem dropSamplePtC_renameM_loc {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  induction c generalizing Δ with
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _ => simp only [Comp.renameM, dropSamplePtC]; try (congr 1 <;> solve_by_elim)

end DropSamplePt

section SessComb

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

include ℓ w Pt ιW W C K Dh encPt encT decT lam I

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SBase" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "SJ" hw0:max => reSampI SBase (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
local notation "SCQd" hI:max qPredOut:max =>
  sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) hI qPredOut
local notation "LReC" hw0:max c:max => liftSessReC C K Dh encPt encT decT lam I hw0 c
local notation "LReE" hw0:max e:max => liftSessReE C K Dh encPt encT decT lam I hw0 e
local notation "STbl" => sessTblL ℓ Pt W C K Dh encPt encT decT lam

theorem liftSessReC_qpred_of_queriesIn (hI : WireBij W I) (qPredOut : W.Domain → Prop) {hw0 : 0 < w}
    (A : AnsPred (SJ hw0)) (V : I.Tag → Prop) (hV : ∀ g, V g → ∀ x, qPredOut (hI.toQ g x))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp AOps (withAtomicSmp I) Γ t) (hno : QueriesIn (I := withAtomicSmp I) V cm) (ρ : Env Γ) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 cm) ρ := by
  have hL : QueriesIn (isChalPredTag V) (LReC hw0 cm) := by
    dsimp only [liftSessReC, sessBaseIface]
    exact (queriesIn_reSampC _ _ _).mpr
      ((queriesIn_dropSamplePtC_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (isChalPredTag V) _ _).mpr (queriesIn_liftC_chal (withAtomicSmp I)
        (TEmbed.mid (sessPrimSpec ℓ Pt) W) STbl (ptStbl ℓ Pt W I) V cm hno))
  refine compQFit_mono ?_ _ ρ (compQFit_of_queriesIn (SJ hw0) _ ρ hL)
  rintro (g | g | g) x hg <;> [exact trivial; exact trivial; exact hV g hg x]

theorem liftSessReC_qpred_of_queriesIn_false (hI : WireBij W I) {qPredOut : W.Domain → Prop}
    {hw0 : 0 < w} (A : AnsPred (SJ hw0)) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp AOps (withAtomicSmp I) Γ t) (hno : QueriesIn (fun _ => False) cm) (ρ : Env Γ) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 cm) ρ :=
  liftSessReC_qpred_of_queriesIn hI qPredOut A (fun _ => False) (fun _ h => nomatch h) cm hno ρ

theorem liftSessReE_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    (A : AnsPred (SJ hw0)) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr AOps Γ t) (ρ : Env Γ) :
    compQFit A (SCQd hI qPredOut) (LReE hw0 e) ρ :=
  liftSessReC_qpred_of_queriesIn_false hI A (.ret e) trivial ρ

omit [BitCodec W.Domain] in
theorem sessOK_qFree_with_eq {hw0 : 0 < w} {A : AnsPred (SJ hw0)} {WD : SiteD AOps (SJ hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop} {B : ℕ} {e : Expr AOps Γ a}
    (hqf : qFree STbl e = true) (h : SessOK w (aEnc ℓ Pt) A WD P (LReE hw0 e) Q B) :
    SessOK w (aEnc ℓ Pt) A WD P (LReE hw0 e) (fun ρ v => Q ρ v ∧ v = e.eval ρ) B where
  fits := h.fits
  post ρ hp hρ v hv := by
    refine ⟨h.post ρ hp hρ v hv, ?_⟩
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hqf] at hv
    cases mem_gsupp_pure hv; rfl
  dyn := h.dyn

theorem liftSessReC_bind_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (SJ hw0)} {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp AOps (withAtomicSmp I) Γ a} {k : Comp AOps (withAtomicSmp I) (a :: Γ) t} {ρ : Env Γ}
    (hc : compQFit A (SCQd hI qPredOut) (LReC hw0 c) ρ)
    (hk : ∀ x ∈ gsupp (SJ hw0) A (wireEval (LReC hw0 c) ρ),
      compQFit A (SCQd hI qPredOut) (LReC hw0 k) (.cons x ρ)) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (.bind c k)) ρ :=
  compQFit_congr (liftSessReC_bind C K Dh encPt encT decT lam I hw0 c k) ⟨hc, hk⟩

theorem liftSessReC_bind_uncond_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (SJ hw0)} {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp AOps (withAtomicSmp I) Γ a} {k : Comp AOps (withAtomicSmp I) (a :: Γ) t} {ρ : Env Γ}
    (hc : compQFit A (SCQd hI qPredOut) (LReC hw0 c) ρ)
    (hk : ∀ x : a.denote, compQFit A (SCQd hI qPredOut) (LReC hw0 k) (.cons x ρ)) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (.bind c k)) ρ :=
  liftSessReC_bind_qpred hI hc (fun x _ => hk x)

theorem liftSessReC_bind_sessOK_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (SJ hw0)} {WD : SiteD AOps (SJ hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Bc : ℕ}
    {c : Comp AOps (withAtomicSmp I) Γ a} {k : Comp AOps (withAtomicSmp I) (a :: Γ) t}
    (hc_ok : SessOK w (aEnc ℓ Pt) A WD P (LReC hw0 c) Qa Bc) {ρ : Env Γ} (hp : P ρ)
    (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) (hc_qf : compQFit A (SCQd hI qPredOut) (LReC hw0 c) ρ)
    (hk : ∀ x : a.denote, Qa ρ x → ValFitsW w (aEnc ℓ Pt) a x →
      compQFit A (SCQd hI qPredOut) (LReC hw0 k) (.cons x ρ)) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (.bind c k)) ρ :=
  liftSessReC_bind_qpred hI hc_qf fun x hx =>
    hk x (hc_ok.post ρ hp hρ x hx) (hc_ok.valFitsW hp hρ hx)

theorem liftSessReC_ret_bind_qFree_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop}
    {hw0 : 0 < w} {A : AnsPred (SJ hw0)} {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr AOps Γ a} {k : Comp AOps (withAtomicSmp I) (a :: Γ) t}
    (hqf : qFree STbl e = true) {ρ : Env Γ}
    (hk : compQFit A (SCQd hI qPredOut) (LReC hw0 k) (.cons (e.eval ρ) ρ)) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (.bind (.ret e) k)) ρ := by
  refine liftSessReC_bind_qpred hI (liftSessReE_qpred hI A e ρ) fun v hv => ?_
  have heq : LReC hw0 (.ret e) = .ret e := liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hqf
  rw [heq] at hv; cases mem_gsupp_pure hv; exact hk

theorem liftSessReC_caseOpt_qFree_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop}
    {hw0 : 0 < w} {A : AnsPred (SJ hw0)} {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr AOps Γ (.opt a)} {n : Comp AOps (withAtomicSmp I) Γ t}
    {s : Comp AOps (withAtomicSmp I) (a :: Γ) t} (hqf : qFree STbl e = true) {ρ : Env Γ}
    (hn : e.eval ρ = none → compQFit A (SCQd hI qPredOut) (LReC hw0 n) ρ)
    (hs : ∀ x, e.eval ρ = some x → compQFit A (SCQd hI qPredOut) (LReC hw0 s) (.cons x ρ)) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (.caseOpt e n s)) ρ := by
  refine compQFit_congr (liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam I hw0 e n s hqf) ?_
  dsimp only [compQFit]; cases hx : e.eval ρ with | none => exact hn hx | some x => exact hs x hx

omit [BitCodec W.Domain] in
private theorem liftSessReC_rename_step {hw0 : 0 < w} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp AOps (withAtomicSmp I) Γ t)
    (hns : noSamp isSamplePt ((liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      STbl (ptStbl ℓ Pt W I) c).renameM ξ) = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (dropSamplePtC ((liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        STbl (ptStbl ℓ Pt W I) c).renameM ξ) hns) = (LReC hw0 c).renameM ξ :=
  (congrArg _ (dropSamplePtC_renameM_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    ξ _ (noSamplePt_liftC W I STbl c) hns)).trans (reSampC_renameM_loc _ _ _)

theorem liftSessReC_ite_qpred_uncond (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (SJ hw0)} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {b : Expr AOps Γ .bool} {c d : Comp AOps (withAtomicSmp I) Γ t} {ρ : Env Γ}
    (hc : compQFit A (SCQd hI qPredOut) (LReC hw0 c) ρ)
    (hd : compQFit A (SCQd hI qPredOut) (LReC hw0 d) ρ) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (.ite b c d)) ρ := by
  by_cases hq : qFree STbl b = true
  · refine compQFit_congr (liftSessReC_ite_qFree C K Dh encPt encT decT lam I hw0 b c d hq) ?_
    dsimp only [compQFit]; split_ifs <;> assumption
  · have hqf : qFree STbl b = false := Bool.eq_false_iff.mpr hq
    let ξ : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    have heq : LReC hw0 (.ite b c d) =
        .bind (LReE hw0 b) (.ite (.var .zero) ((LReC hw0 c).renameM ξ) ((LReC hw0 d).renameM ξ)) := by
      dsimp only [liftSessReE, liftSessReC]
      let L := fun {Γ' t'} (x : Comp _ _ Γ' t') =>
        liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) STbl (ptStbl ℓ Pt W I) x
      have h1 := dropSamplePtC_eq_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (c₂ := .bind (L (.ret b)) (.ite (.var .zero) ((L c).renameM ξ) ((L d).renameM ξ)))
        (by dsimp only [L, liftC, Comp.wk1, ξ]; rw [hqf]; rfl) (noSamplePt_liftC W I STbl (.ite b c d))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I STbl (.ret b), Bool.and_eq_true_iff.mpr
          ⟨(noSamp_renameM_loc isSamplePt ξ (L c)).trans (noSamplePt_liftC W I STbl c),
           (noSamp_renameM_loc isSamplePt ξ (L d)).trans (noSamplePt_liftC W I STbl d)⟩⟩)
      rw [h1]; dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1 <;>
        exact liftSessReC_rename_step ξ _ _
    refine compQFit_congr heq ⟨liftSessReE_qpred hI A b ρ, fun v _ => ?_⟩
    dsimp only [compQFit]; split_ifs <;>
      exact (compQFit_renameM A (SCQd hI qPredOut) _ ξ ρ (.cons v ρ) (fun _ _ => rfl)).mpr ‹_›

theorem liftSessReC_caseOpt_gsupp_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop}
    {hw0 : 0 < w} (A : AnsPred (SJ hw0)) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a t : Ty (atomicSig ℓ Pt)} {e : Expr AOps Γ (.opt a)}
    {n : Comp AOps (withAtomicSmp I) Γ t} {s : Comp AOps (withAtomicSmp I) (a :: Γ) t}
    {ρ : Env Γ} (hn : compQFit A (SCQd hI qPredOut) (LReC hw0 n) ρ)
    (hs : ∀ x : a.denote, some x ∈ gsupp (SJ hw0) A (wireEval (LReE hw0 e) ρ) →
      compQFit A (SCQd hI qPredOut) (LReC hw0 s) (.cons x ρ)) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (.caseOpt e n s)) ρ := by
  by_cases hq : qFree STbl e = true
  · refine compQFit_congr (liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam I hw0 e n s hq) ?_
    dsimp only [compQFit]; cases hx : e.eval ρ with
    | none => exact hn
    | some x =>
        refine hs x ?_
        rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hq]
        dsimp only [wireEval]; rw [hx]; simp [gsupp]
  · have hqf : qFree STbl e = false := Bool.eq_false_iff.mpr hq
    let ξ : ∀ ⦃u⦄, Var Γ u → Var (.opt a :: Γ) u := fun ⦃_⦄ v => .succ v
    have heq : LReC hw0 (.caseOpt e n s) =
        .bind (LReE hw0 e) (.caseOpt (.var .zero) ((LReC hw0 n).renameM ξ)
          ((LReC hw0 s).renameM (liftRen ξ))) := by
      dsimp only [liftSessReE, liftSessReC]
      let L := fun {Γ' t'} (x : Comp _ _ Γ' t') =>
        liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) STbl (ptStbl ℓ Pt W I) x
      have h1 := dropSamplePtC_eq_loc (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (c₂ := .bind (L (.ret e)) (.caseOpt (.var .zero) ((L n).renameM ξ) ((L s).renameM (liftRen ξ))))
        (by dsimp only [L, liftC, Comp.wk1, ξ]; rw [hqf]; rfl) (noSamplePt_liftC W I STbl (.caseOpt e n s))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I STbl (.ret e), Bool.and_eq_true_iff.mpr
          ⟨(noSamp_renameM_loc isSamplePt ξ (L n)).trans (noSamplePt_liftC W I STbl n),
           (noSamp_renameM_loc isSamplePt (liftRen ξ) (L s)).trans (noSamplePt_liftC W I STbl s)⟩⟩)
      rw [h1]; dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1 <;>
        exact liftSessReC_rename_step _ _ _
    refine compQFit_congr heq ⟨liftSessReE_qpred hI A e ρ, fun opt hopt => ?_⟩
    dsimp only [compQFit]; cases opt with
    | none => exact (compQFit_renameM A (SCQd hI qPredOut) _ ξ ρ (.cons none ρ) (fun _ _ => rfl)).mpr hn
    | some x =>
        exact (compQFit_renameM A (SCQd hI qPredOut) _ (liftRen ξ) (.cons x ρ)
          (.cons x (.cons (some x) ρ)) (fun _ v => by cases v <;> rfl)).mpr (hs x hopt)

theorem liftSessReC_caseOpt_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (SJ hw0)} {WD : SiteD AOps (SJ hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr AOps Γ (.opt a)} {n : Comp AOps (withAtomicSmp I) Γ t}
    {s : Comp AOps (withAtomicSmp I) (a :: Γ) t} {Qa : Env Γ → a.denote → Prop} {Be : ℕ}
    (he : SessOK w (aEnc ℓ Pt) A WD P (LReE hw0 e) (fun ρ y => ∀ x, y = some x → Qa ρ x) Be)
    (hn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → compQFit A (SCQd hI qPredOut) (LReC hw0 n) ρ)
    (hs : ∀ ρ', P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ') → EnvFitsW w (aEnc ℓ Pt) ρ' →
      compQFit A (SCQd hI qPredOut) (LReC hw0 s) ρ')
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (.caseOpt e n s)) ρ :=
  liftSessReC_caseOpt_gsupp_qpred hI A (hn ρ hp hρ) fun x hx =>
    hs (.cons x ρ) ⟨hp, he.post ρ hp hρ (some x) hx x rfl⟩ ⟨he.valFitsW hp hρ hx, hρ⟩

theorem liftSessReC_query_qFree_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (SJ hw0)} {Γ : List (Ty (atomicSig ℓ Pt))} {g₀ : I.Tag}
    {e : Expr AOps Γ (I.dom g₀)} (hqf : qFree STbl e = true) {ρ : Env Γ}
    (hqd : qPredOut (hI.toQ g₀ (e.eval ρ))) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (Comp.query (I := withAtomicSmp I) g₀ e)) ρ :=
  compQFit_congr (liftSessReC_query_qFree C K Dh encPt encT decT lam I hw0 g₀ e hqf) hqd

theorem callSub1C_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (SJ hw0)} {WD : SiteD AOps (SJ hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {Pa : a.denote → Prop} {Barg : ℕ} {c : Comp AOps (withAtomicSmp I) [a] t}
    {argE : Expr AOps Γ a}
    (harg : SessOK w (aEnc ℓ Pt) A WD P (LReE hw0 argE) (fun _ va => Pa va) Barg)
    (hc : ∀ ρ₀ : Env [a], Pa (envHd ρ₀) → EnvFitsW w (aEnc ℓ Pt) ρ₀ →
      compQFit A (SCQd hI qPredOut) (LReC hw0 c) ρ₀)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (callSub1C c argE)) ρ := by
  dsimp only [callSub1C, wkTop1Comp]
  refine compQFit_congr ((liftSessReC_bind C K Dh encPt encT decT lam I hw0 (.ret argE) _).trans
    (congrArg (Comp.bind (LReE hw0 argE)) (liftSessReC_renameM C K Dh encPt encT decT lam I hw0 _ c)))
    ⟨liftSessReE_qpred hI A argE ρ, fun va hva => ?_⟩
  exact (compQFit_renameM A (SCQd hI qPredOut) _ _ (.cons va .nil) (.cons va ρ)
    (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr
    (hc (.cons va .nil) (harg.post ρ hp hρ va hva) ⟨harg.valFitsW hp hρ hva, trivial⟩)

theorem callSub1C_qFree_qpred (hI : WireBij W I) {qPredOut : W.Domain → Prop} {hw0 : 0 < w}
    {A : AnsPred (SJ hw0)} {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c : Comp AOps (withAtomicSmp I) [a] t} {argE : Expr AOps Γ a} (hqf : qFree STbl argE = true)
    {ρ : Env Γ} {v : a.denote} (hv : argE.eval ρ = v)
    (hc : compQFit A (SCQd hI qPredOut) (LReC hw0 c) (.cons v .nil)) :
    compQFit A (SCQd hI qPredOut) (LReC hw0 (callSub1C c argE)) ρ := by
  dsimp only [callSub1C, wkTop1Comp]
  refine liftSessReC_ret_bind_qFree_qpred hI hqf ?_
  cases hv; refine compQFit_congr (liftSessReC_renameM C K Dh encPt encT decT lam I hw0 _ c) ?_
  exact (compQFit_renameM A (SCQd hI qPredOut) _ _ (.cons (argE.eval ρ) .nil)
    (.cons (argE.eval ρ) ρ) (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr hc

end SessComb

section SharedSubroutineFacts

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem queriesIn_liftCompEmpty_loc {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (U : I'.Tag → Prop) {Γ t} (c : Comp _ (emptyE2EIface I') Γ t) :
    QueriesIn U (liftCompEmpty (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I' := I') c) := by
  induction c with
  | ret _ => trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1, ih2⟩
  | sample s _ => exact s.elim
  | query g _ => exact g.elim
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => exact ih

theorem queriesIn_parseRecvAtomicC {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (U : I'.Tag → Prop) (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (pqE wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)) :
    QueriesIn U (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' idA idB Bc qBE pqE wE) := by
  dsimp only [parseRecvAtomicC, parseRecvRawAtomicC, spqrRecvAtomicC, wk1Comp, QueriesIn]
  exact ⟨trivial, trivial, trivial, trivial,
    ⟨trivial, queriesIn_renComp_loc U (queriesIn_liftCompEmpty_loc U _)⟩, trivial⟩

theorem qFree_findChainIdxE {ιW : Type} {W : OracleSpec ιW} {Γ : List (Ty (atomicSig ℓ Pt))}
    {csE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (ghostChainT ℓ Pt))}
    {rkE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (PK (ℓ := ℓ) (Pt := Pt))}
    (hcs : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) csE = true)
    (hrk : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) rkE = true) :
    qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) csE rkE) = true := by
  dsimp only [findChainIdxE, eLet, qFree]; rw [hcs, hrk]; rfl

end SharedSubroutineFacts

/-! ## §2. `#51` Send (`.tr`/`.ch`) & Corrupt (`.cr`) Arms under `sessFig8QPred ℓ n` -/

section Fig8SendCorr

private theorem qfitW_bind {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {Γ : List (Ty S)} {a b : Ty S}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ}
    (hF : compFitsW w enc A (.bind c k) ρ) (hc : compQFit A Q c ρ)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), ValFitsW w enc a x →
      compFitsW w enc A k (.cons x ρ) → compQFit A Q k (.cons x ρ)) :
    compQFit A Q (.bind c k) ρ :=
  ⟨hc, fun x hx => hk x hx (hF.2 x hx).1 (hF.2 x hx).2⟩

private theorem qfitW_ite {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {Γ : List (Ty S)} {t : Ty S}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hF : compFitsW w enc A (.ite b c d) ρ)
    (hc : b.eval ρ = true → compFitsW w enc A c ρ → compQFit A Q c ρ)
    (hd : b.eval ρ = false → compFitsW w enc A d ρ → compQFit A Q d ρ) :
    compQFit A Q (.ite b c d) ρ := by
  have h2 := hF.2; unfold compQFit; cases hb : b.eval ρ <;>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
  · exact hd hb h2
  · exact hc hb h2

private theorem qfitW_caseOpt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {Γ : List (Ty S)} {a t : Ty S}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t} {ρ : Env Γ}
    (hE : EnvFitsW w enc ρ) (hF : compFitsW w enc A (.caseOpt e n s) ρ)
    (hn : e.eval ρ = none → compFitsW w enc A n ρ → compQFit A Q n ρ)
    (hs : ∀ x, e.eval ρ = some x → ValFitsW w enc a x →
      compFitsW w enc A s (.cons x ρ) → compQFit A Q s (.cons x ρ)) :
    compQFit A Q (.caseOpt e n s) ρ := by
  have hv := exprFitsW_val w enc e ρ hE hF.1; have h2 := hF.2; unfold compQFit
  cases hx : e.eval ρ <;> rw [hx] at hv h2
  · exact hn hx h2
  · exact hs _ hx hv h2

private theorem fig8ToQ_encode_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (g₀ : SMTag) (sh : Shp ((fig8SmIface ℓ Pt).dom g₀))
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (hx : Sat (aEnc ℓ Pt) _ sh x) :
    (BitCodec.encode (fig8ToQ ℓ Pt g₀ x)).length ≤ 24 + tyDomBits _ sh := by
  have hlay := layEnc_len_le_tyDomBits ((fig8SmIface ℓ Pt).dom g₀)
    (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀)) sh x hx
  have hb := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x
  have hl : ((fig8SmChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x).length ≤
      24 + (layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).dom g₀) (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀))) x).length := by
    rw [fig8SmChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
    exact Nat.add_le_add_right (by cases g₀ <;> decide : ([true] ++ fig8SmChalPrefix g₀).length ≤ 24) _
  have hsum : (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length =
      (BitCodec.encode (fig8ToQ ℓ Pt g₀ x)).length + 1 := rfl
  rw [hb, hsum] at hl; omega

private theorem queriesIn_liftCoinToFig8C {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O' : Ops (atomicSig ℓ Pt)} (U : (fig8SmIface ℓ Pt).Tag → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (c : Comp O' (coinOnlyIface ℓ Pt) Γ τ) : QueriesIn U (liftCoinToFig8C c) := by
  induction c with
  | query g _ => exact nomatch g
  | ret _ | sample _ _ => trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1, ih2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => exact ih

local macro "noq_tac" : tactic => `(tactic| first | trivial | ((dsimp only [QueriesIn]) <;> trivial))

section Fig8SendPriv

variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "F8Ops" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "F8Base" => sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "F8J" hw0:max =>
  reSampI F8Base (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
local notation "F8Qd" =>
  sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n)
local notation "F8LReC" hw0:max c:max => liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 c
local notation "F8Tbl" => sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam

private theorem simSendQueryC_qpred (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr F8Ops Γ .bool) (pubVE : Expr F8Ops Γ (lpubT (ℓ := ℓ) (Pt := Pt)))
    (m0E : Expr F8Ops Γ PlainT) (chalE : Expr F8Ops Γ (.opt PlainT))
    (rcOptE : Expr F8Ops Γ (.opt BV256))
    (hqB : qFree F8Tbl qBE = true) (hqPub : qFree F8Tbl pubVE = true)
    (hqM0 : qFree F8Tbl m0E = true) (hqChal : qFree F8Tbl chalE = true)
    (hqRc : qFree F8Tbl rcOptE = true) (A : AnsPred (F8J hw0)) (ρ : Env Γ)
    (hpub : Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) (pubVE.eval ρ))
    (hm0 : Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) (m0E.eval ρ))
    (hchal : Sat (aEnc ℓ Pt) (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) (chalE.eval ρ)) :
    compQFit A F8Qd (F8LReC hw0 (simSendQueryC qBE pubVE m0E chalE rcOptE)) ρ := by
  have hret : ∀ {Γ' t} (e : Expr F8Ops Γ' t), qFree F8Tbl e = true → F8LReC hw0 (.ret e) = .ret e :=
    fun e he => liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 e he
  unfold simSendQueryC
  rw [liftSessReC_bind, hret _ (by simp only [qFree, hqB, hqPub, hqM0, hqChal, hqRc, Bool.and_self]),
    liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ _ _ rfl,
    liftSessReC_query_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ _ rfl,
    liftSessReC_query_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ _ rfl]
  refine ⟨trivial, fun x hx => ?_⟩; cases mem_gsupp_pure hx
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  have hrc : Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (rcOptE.eval ρ) := by
    rcases rcOptE.eval ρ with _ | r <;> [trivial; exact sat_bv256 r]
  rcases hc : chalE.eval ρ with _ | m1
  · let shTr : Shp ((fig8SmIface ℓ Pt).dom .tr) := ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)))
    simp only [compQFit, Expr.eval, Expr.v0, Env.get, hc, sessChalQPred]
    have hl := fig8ToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) .tr shTr
      (qBE.eval ρ, ((pubVE.eval ρ, m0E.eval ρ), rcOptE.eval ρ)) ⟨trivial, ⟨hpub, hm0⟩, hrc⟩
    have htb : tyDomBits ((fig8SmIface ℓ Pt).dom .tr) shTr =
        1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256)) := rfl
    rw [htb] at hl; exact ⟨hl.trans (by dsimp only [sessSendMaxF8]; bound_solve), trivial, trivial⟩
  · let shCh : Shp ((fig8SmIface ℓ Pt).dom .ch) :=
      ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))))
    rw [hc] at hchal; simp only [compQFit, Expr.eval, Expr.v0, Expr.v1, Env.get, hc, sessChalQPred]
    have hl := fig8ToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) .ch shCh
      (qBE.eval ρ, ((pubVE.eval ρ, m0E.eval ρ), ((pubVE.eval ρ, m1), rcOptE.eval ρ)))
      ⟨trivial, ⟨hpub, hm0⟩, ⟨hpub, hchal⟩, hrc⟩
    have htb : tyDomBits ((fig8SmIface ℓ Pt).dom .ch) shCh =
        1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) +
          (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256))) := rfl
    rw [htb] at hl; exact ⟨hl.trans (by dsimp only [sessSendMaxF8]; bound_solve), rfl, trivial⟩

private theorem qpred_mkPub_bind (hw0 : 0 < w) (h10 : Fits w 10) (idA idB : IdentityKey)
    (A : AnsPred (F8J hw0)) (qc : QueryCode F8Base)
    (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w hw0 A qc)
    {Γ' : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (sb : Expr F8Ops Γ' (simBaseT ℓ Pt)) (qb : Expr F8Ops Γ' .bool)
    (rq : Expr F8Ops Γ' BV512) (pn : Expr F8Ops Γ' U32)
    (k : Comp F8Ops (fig8SmIface ℓ Pt) (.opt (.prod (B 32) lpubT) :: Γ') t)
    (ρ' : Env Γ') (hE : EnvFitsW w (aEnc ℓ Pt) ρ')
    (hF : compFitsW w (aEnc ℓ Pt) A
      (F8LReC hw0 (.bind (mkPubAtomicC (fig8SmIface ℓ Pt) idA idB sb qb rq pn) k)) ρ')
    (hsbN : exprNoOpArithCons 10 sb) (hqbN : exprNoOpArithCons 10 qb)
    (hrqN : exprNoOpArithCons 10 rq) (hpnN : exprNoOpArithCons 10 pn)
    (hin : (sb.eval ρ').2.1.1.length ≤ 3000000 ∧ (sb.eval ρ').2.1.2.length ≤ 3000000)
    (hk : ∀ y, (∀ out, y = some out →
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2) →
      ValFitsW w (aEnc ℓ Pt) (.opt (.prod (B 32) lpubT)) y →
      compFitsW w (aEnc ℓ Pt) A (F8LReC hw0 k) (.cons y ρ') →
      compQFit A F8Qd (F8LReC hw0 k) (.cons y ρ')) :
    compQFit A F8Qd (F8LReC hw0 (.bind (mkPubAtomicC (fig8SmIface ℓ Pt) idA idB sb qb rq pn) k)) ρ' := by
  rw [liftSessReC_bind] at hF ⊢
  refine qfitW_bind hF (liftSessReC_qpred_of_queriesIn_false (fig8SmWireBij ℓ Pt) A
    (mkPubAtomicC (fig8SmIface ℓ Pt) idA idB sb qb rq pn)
    ⟨trivial, ⟨trivial, by
      dsimp only [wk1Comp]; exact queriesIn_renComp_loc _ (queriesIn_liftCompEmpty_loc _ _)⟩,
      trivial⟩ ρ') (fun y hy hvy hF' => hk y ?_ hvy hF')
  exact (hMkPub (P := fun ρ'' => ρ'' = ρ') sb qb rq pn
    (sessOK_liftSessReE_noOpArithCons A _ _ h10 hsbN fun _ h _ => by subst h; exact hin)
    (sessOK_liftSessReE_noOpArithCons A _ _ h10 hqbN fun _ _ _ => trivial)
    (sessOK_liftSessReE_noOpArithCons A _ _ h10 hrqN fun _ _ _ => trivial)
    (sessOK_liftSessReE_noOpArithCons A _ _ h10 hpnN fun _ _ _ => trivial)).post ρ' rfl hE y hy

private theorem simFig8HaltedSendHookC_qpred {qep q k : ℕ} (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (hℓ : ℓ < 10 ^ 6) (idA idB : IdentityKey) (A : AnsPred (F8J hw0)) (qc : QueryCode F8Base)
    (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w hw0 A qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} (stE : Expr F8Ops Γ (simHaltedT ℓ Pt))
    (qBE : Expr F8Ops Γ .bool) (m0E : Expr F8Ops Γ PlainT)
    (chalE : Expr F8Ops Γ (.opt PlainT)) (rE : Expr F8Ops Γ (.opt BV512))
    (hqTup : qFree F8Tbl (Expr.pair stE (.pair qBE (.pair m0E (.pair chalE rE)))) = true)
    (ρ : Env Γ) (hE : EnvFitsW w (aEnc ℓ Pt) ρ)
    (hF : compFitsW w (aEnc ℓ Pt) A (F8LReC hw0 (simFig8HaltedSendHookC idA idB qep q stE qBE m0E chalE rE)) ρ)
    (hReach : F8Reach ℓ q k (stE.eval ρ))
    (hm0 : Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) (m0E.eval ρ))
    (hchal : Sat (aEnc ℓ Pt) (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) (chalE.eval ρ)) :
    compQFit A F8Qd (F8LReC hw0 (simFig8HaltedSendHookC idA idB qep q stE qBE m0E chalE rE)) ρ := by
  have h10 : Fits w 10 := by change 10 < 2 ^ w; bound_solve
  have blen : ∀ {bs : Bytes}, Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) bs →
      bs.length ≤ 3000000 := fun {bs} hs => by
    dsimp only [B, Sat] at hs; have h := hs.2; rw [aEnc_bytes_length] at h
    dsimp only [outerPrimCap] at h; omega
  have noQ : ∀ {Γ' t} (c : Comp F8Ops (withAtomicSmp (fig8SmIface ℓ Pt)) Γ' t),
      QueriesIn (fun _ => False) c → ∀ ρ' : Env Γ', compQFit A F8Qd (F8LReC hw0 c) ρ' :=
    fun c hc ρ' => liftSessReC_qpred_of_queriesIn_false (fig8SmWireBij ℓ Pt) A c hc ρ'
  have hret : F8LReC hw0 (.ret (Expr.pair stE (.pair qBE (.pair m0E (.pair chalE rE))))) =
      .ret (Expr.pair stE (.pair qBE (.pair m0E (.pair chalE rE)))) :=
    liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ hqTup
  dsimp only [simFig8HaltedSendHookC] at hF ⊢
  rw [liftSessReC_bind, hret] at hF ⊢
  refine qfitW_bind hF trivial fun x hx hvx hF1 => ?_
  have hxe := mem_gsupp_pure hx
  have hx1 : F8Reach ℓ q k x.1 := hxe ▸ hReach
  have hxm : Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) x.2.2.1 := hxe ▸ hm0
  have hxc : Sat (aEnc ℓ Pt) (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) x.2.2.2.1 := hxe ▸ hchal
  clear hxe hx
  rw [liftSessReC_ite_qFree] at hF1 ⊢ <;> try rfl
  refine qfitW_ite hF1 (fun _ _ => noQ _ (by noq_tac) _) fun _ hF2 => ?_
  rw [liftSessReC_caseOpt_qFree] at hF2 ⊢ <;> try rfl
  refine qfitW_caseOpt ⟨hvx, hE⟩ hF2 (fun _ _ => noQ _ (by noq_tac) _) fun mep _ hvm hF3 => ?_
  rw [liftSessReC_ite_qFree] at hF3 ⊢ <;> try rfl
  refine qfitW_ite hF3 (fun _ _ => noQ _ (by noq_tac) _) fun _ hF4 => ?_
  rw [liftSessReC_bind] at hF4 ⊢
  refine qfitW_bind hF4 (noQ _ (by noq_tac) _) fun r _ hvr hF5 => ?_
  rw [liftSessReC_bind] at hF5 ⊢
  refine qfitW_bind hF5 (noQ _ (queriesIn_liftCoinToFig8C (fun _ => False) _) _) fun kout _ hvk hF6 => ?_
  rw [liftSessReC_ite_qFree] at hF6 ⊢ <;> try rfl
  refine qfitW_ite hF6 (fun _ _ => noQ _ (by noq_tac) _) fun _ hF7 => ?_
  rw [liftSessReC_bind] at hF7 ⊢
  refine qfitW_bind hF7 (noQ _ (by noq_tac) _) fun rc _ hvrc hF8 => ?_
  rw [liftSessReC_bind] at hF8 ⊢
  refine qfitW_bind hF8 (noQ _ (by noq_tac) _) fun pn _ hvpn hF9 => ?_
  refine qpred_mkPub_bind C K Dh encPt encT decT lam hw0 h10 idA idB A qc hMkPub _ _ _ _ _ _
    ⟨hvpn, hvrc, hvk, hvr, hvm, hvx, hE⟩ hF9 (by trivial) (by trivial) (by trivial) (by trivial)
    ⟨blen hx1.1.1.1.2.1.1, blen hx1.1.1.1.2.1.2⟩ fun y hpost hvy hF10 => ?_
  rw [liftSessReC_caseOpt_qFree] at hF10 ⊢ <;> try rfl
  refine qfitW_caseOpt ⟨hvy, hvpn, hvrc, hvk, hvr, hvm, hvx, hE⟩ hF10
    (fun _ _ => noQ _ (by noq_tac) _) fun out hout _ _ => ?_
  rw [liftSessReC_bind]
  exact ⟨simSendQueryC_qpred C K Dh encPt encT decT lam hw0 _ _ _ _ _ rfl rfl rfl rfl rfl A _
    (hpost out hout).2 hxm hxc, fun _ _ => noQ _ (by noq_tac) _⟩

end Fig8SendPriv

theorem simFig8HaltedStepSendC_qpred {ℓ w n qep qep_eff q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep_eff + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (_hQ : Q_sess ℓ n inp)
    {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → F8Reach ℓ q k (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
    let A : AnsPred J := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let Qd := sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n)
    ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      compQFit (I := J) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
          (simFig8HaltedStepSendC idA idB qep_eff q)) ρ := by
  intro hw0 J A Qd ρ hp hE
  let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
  have hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w hw0 A qc := by
    intro Γ P' sBaseE qBE rqE pnE hsb hqb hrq hpn
    exact (mkPubAtomicC_sessOK hWin.1 hWin.2 hPt hℓ idA idB A qc
      (f8CryptoQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 (fig8AnsCap ℓ q n))
      sBaseE qBE rqE pnE (hsb.conseq (fun _ h => h)
        (fun _ _ _ h => ⟨h.1.trans (by decide), h.2.trans (by decide)⟩) le_rfl)
      hqb hrq hpn).conseq (fun _ h => h) (fun _ _ _ hy out hout => ⟨(hy out hout).2.1,
        (hy out hout).2.2.2.2⟩) (by have hw192 := hWin.2; bound_solve)
  have hSOK := simFig8HaltedStepSendC_sessOK hWin.1 hWin.2 hPt hℓ hq32 hk0 hkq
    (fits_mono (Nat.le_succ qep_eff) hqep) idA idB (fig8AnsCap ℓ q n)
    (fits_fig8AnsCap hWin hℓ hq32 hW) ⟨le_rfl, le_rfl⟩ A qc
    (f8SessQueryCodeAll_opCap_suite (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hWin.2 (fig8AnsCap ℓ q n))
    hMkPub inp (P := P) (fun ρ' hp' => (hP ρ' hp').1)
  have hF := hSOK.fits ρ hp hE; have hR := hP ρ hp
  have noQ : ∀ {Γ' t} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) Γ' t), QueriesIn (fun _ => False) c → ∀ ρ' : Env Γ',
      compQFit A Qd (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 c) ρ' :=
    fun c hc ρ' => liftSessReC_qpred_of_queriesIn_false (fig8SmWireBij ℓ Pt) A c hc ρ'
  rcases ρ with _ | ⟨st, _ | ⟨qv, ρ0⟩⟩
  dsimp only [simFig8HaltedStepSendC] at hF ⊢
  rw [liftSessReC_caseOpt_qFree] at hF ⊢ <;> try rfl
  refine qfitW_caseOpt hE hF (fun _ _ => noQ _ (by noq_tac) _) fun y hy hvy hFy => ?_
  have ⟨hm0, hchal⟩ : Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) y.2.1 ∧
      Sat (aEnc ℓ Pt) (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) y.2.2.1 := by
    rcases qv with ⟨_, m, _⟩ | ⟨_, m0, m1, _⟩ | _ <;> cases hy
    · exact ⟨sat_plain m, trivial⟩
    · exact ⟨sat_plain m0, sat_plain m1⟩
  rw [liftSessReC_bind] at hFy ⊢
  exact qfitW_bind hFy
    (simFig8HaltedSendHookC_qpred C K Dh encPt encT decT lam hw0 hWin.1 hℓ idA idB A qc hMkPub
      _ _ _ _ _ rfl _ ⟨hvy, hE⟩ hFy.1 hR.1 hm0 hchal)
    (fun _ _ _ _ => noQ _ (by noq_tac) _)

theorem simFig8StepCorrC_qpred {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) Γ t)
    (hcr : QueriesIn (fun g => g = SMTag.cr) cm)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (ρ : Env Γ) :
    compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 cm) ρ := by
  have _ := q
  refine liftSessReC_qpred_of_queriesIn (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n) A
    (fun g => g = SMTag.cr) ?_ cm hcr ρ
  rintro g rfl x; refine ⟨?_, trivial, trivial⟩
  have h2 : (BitCodec.encode ((fig8SmWireBij ℓ Pt).toQ SMTag.cr x)).length = 2 := by cases x <;> rfl
  dsimp only [fig8SmWireBij, fig8ToQ, fig8QueryFit, sessQueryMaxF8] at h2 ⊢; omega

end Fig8SendCorr

end Computational.Proofs.WordRAM.Session.SessRestRegimeSimQPred
