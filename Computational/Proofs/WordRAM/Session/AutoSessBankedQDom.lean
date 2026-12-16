/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.Work  -- proof-setup: allow-public-import ExprOps appears in exported signatures
public import Computational.Proofs.ReductionDsl.MacroLift  -- proof-setup: allow-public-import dummyRed, guardRed, mapCtx, and mapTy appear in exported signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import OpQTbl, SampQTbl, TEmbed, WireBij, liftE, liftC, and qFree appear in exported signatures
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle, compilePureAuxComp, and compilePureAuxExpr appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.BundlesAdapters  -- proof-setup: allow-public-import fSortCKA, adaptRDFVal, and fig8SrcRDFT appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import fig8CkaOpsShallow and fsPureAuxBundle appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import fsMultiPureAuxBundle, routerQueryMacro, routerStTy, substQueryComp, liftEnv1, liftEnvFst, evalEnvMap, and exprWk1 appear in exported signatures
public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import clampDFRed and dummyFig8SmDFRed appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import WireQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import QueriesIn appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import SiteD appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, EnvFitsW, ValFitsW, exprFitsW, gsupp, wireEval, and wireSpec appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn, reSampC, and reSampI appear in exported signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import sessFig8DFAnsCap, sessFig8DFQPred, sessFsQPred, sessQueryMaxCka, sessQueryMaxF8, sessQueryMaxFs, and sessQueryMaxPrng appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore  -- proof-setup: allow-public-import DynOuterDFTightExtra and sessChalQDomWhere appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import elimDynRed, instDynRed, and pureOpLiftFig8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynFig8SingleRed appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSinglePair appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import dropSamplePtC, inlOpsC, inlOpsE, isSamplePt, liftSessBaseRed, noSamp, ptStbl, sessBaseIface, sessReSampFn, and withAtomicSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import LiftQFree appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK, envHd, and envTl appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import fig8SmRTSer appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import ckaWireBij, fsaeadHeaderWireBij, lctOfV, lpubOfV, lpubV, and prngWireBij appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReC and liftReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters  -- proof-setup: allow-public-import adaptRDFVal appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsAdapters  -- proof-setup: allow-public-import prngSigAt and toFsMultiDom appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsRecvMsgOK, FsSendCtOK, and FsSendMsgOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK  -- proof-setup: allow-public-import fsMultiHdrIface appears in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly and noOpExpr appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstSrcOK appears in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst

/-!
# Shared `GsuppQDom`, `IdOuterDFTightExtra`, & `SubstGsuppQDom` Engine (`AutoSessBankedQDom`)

**Not trusted.** Unified shard-internal engine for `#22` Session slice `s4` `DynOuterDFTightExtra`
closers across `#53–#59`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWordWindow)
open ReductionDsl (AtomicBaseUnif CKATag Comp CostedReduction Env Expr FSAEADTag GameCodec IdKey
  Iface OTCCATag Ops PRNGTag PlainT Sig Ty UniformSamplerTag Var atomicBaseSamplers atomicFig8Ops
  atomicFsOps atomicSamplers atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface
  coinOnlyBaseIface fig8SmCodecDF fsRecvStOfV fsRecvStT fsRrDec fsSendStOfV fsSendStT
  fsaeadHeaderIface lctOfV lctT lctV liftRen lpubOfV lpubT lpubV prngTargetIface
  slotOtccaTargetIface wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessBankedQDom

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux dummyRed guardRed guardRed_pos
  mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA fig8SrcRDFT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp ensureSessInit
  evalEnvMap exprWk1 fsMultiPureAuxBundle fsaeadMultiAtomicIface hybSessStTy initRealSessComp
  initSlotSessComp liftBaseSamp liftEnv1 liftEnv2 liftEnvFst liftFsCoinComp liftNoQuerySlotComp
  liftSlotHybStep realChStep realCrStep realCsStep realDlStep realIjStep realTrStep renId2
  routerQueryMacro routerStTy runLazyPubSess slotChStep slotCrStep slotCsStep slotDlStep slotIjStep
  slotOtccaImpl slotTrStep substExpr substExpr_eval substNoQueryComp substQueryComp toFsTag)
open Computational.Proofs.SessionCostedHalt (clampDFRed dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_option_some_len
  encode_plain_len encode_prod_len encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine (reSampC_renameM)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom compQFit_of_queriesIn
  wireQDom_bind_iff wireQDom_mono wireQDom_of_compQFit wireQDom_of_queriesIn wireQDom_pure
  wireQDom_true)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (fig8DFQueryFit fsNatFit60 fsQueryFit
  sessFig8DFAnsCap sessFig8DFAnsCap_pos sessFig8DFQPred sessFsQPred sessQueryMaxCka sessQueryMaxF8
  sessQueryMaxFs sessQueryMaxPrng sessSendMaxF8 sessSendMaxFs)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore (DynOuterDFTightExtra
  sessChalQDomWhere sessFig8DFQPred_to_outerDFQinOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv dynExtOps dynInTy elimDynComp
  elimDynExpr elimDynRed instDynComp instDynExpr instDynRed pureOpLiftFig8 pureOpLiftSession ren2
  ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (auxTailRen dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSinglePair)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (reSampC_elimDynComp
  reSampC_instDynComp wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (pureOpEmbSession
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC fig8ToSessOps inlOpsC inlOpsE
  inlOpsE_eval inlOpsRed isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl sessBaseIface
  sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_caseOpt_of_qFree
  liftReC_caseSum_of_qFree liftReC_ite_of_qFree liftReC_ret_of_qFree liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons envTl_cons
  wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmRTSer fig8SmRTSer_bits_arm1
  fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaToQ ckaWireBij fsHdrToQ
  fsaeadHeaderWireBij lctOfV_lctV lpubOfV_lpubV prngToQ prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReC_renameM liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptRDFVal encode_ckaStOfV_len_le
  encode_lctOfV_len_eq encode_lpubOfV_len_eq encode_nat_len_le_124 encode_nat_len_le_of_lt_pow
  encode_opt_pt_len_le encode_vrTbl_len_le_of_skippedSum fig8SmRTSer_bits_arm0_some_le_of_lct
  fig8SmRTSer_bits_arm1_accepted_eq_fsRr fig8SmRTSer_bits_arm2_some_eq fig8SmRTSer_bits_arm2_some_le)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
  (valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (SessOK.liftReE_substExpr_wire prngSigAt
  toFsMultiDom)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsRecvMsgOK FsSendCtOK FsSendMsgOK
  compilePureAuxExpr_fsMulti_eq_fsPure)
open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (fsMultiHdrIface)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (exprOps_false_of_noOpExpr)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf_hQin)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly isWireOnly_liftEnv1
  isWireOnly_renameM noOpExpr noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)

/-! ## §1. `GsuppQDom` Combinators & `WireQDom` Basics -/

section GsuppQDomEngine

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

set_option quotPrecheck false in
local notation "QPred" J:max => ∀ g : (J).Tag, ((J).dom g).denote → Prop

theorem pure_mem_gsupp (A : AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by simp [gsupp]

theorem wireQDom_query {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)}
    (g : I.Tag) (e : Expr O Γ (I.dom g)) (ρ : Env Γ) (hq : Q g (e.eval ρ)) :
    WireQDom I A Q (wireEval (.query g e : Comp O I Γ (I.cod g)) ρ) := by
  change WireQDom I A Q (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure)
  simp only [WireQDom, OracleComp.construct_query_bind]; exact ⟨hq, fun _ _ => trivial⟩

theorem wireQDom_of_eq (J : Iface S T) (A : AnsPred J) (Q : QPred J) {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + wireSpec J) α} (hEq : oa₁ = oa₂)
    (h₂ : WireQDom J A Q oa₂) : WireQDom J A Q oa₁ := hEq ▸ h₂

theorem mem_gsupp_of_eq (J : Iface S T) (A : AnsPred J) {α : Type} {v : α}
    {oa₁ oa₂ : OracleComp (unifSpec + wireSpec J) α} (hEq : oa₁ = oa₂)
    (hv : v ∈ gsupp J A oa₁) : v ∈ gsupp J A oa₂ := hEq ▸ hv

/-- Guarded-support postcondition bundled with `WireQDom` (zero `exprFitsW` / `dynX` obligations). -/
@[expose] def GsuppQDom (Ans : AnsPred I) (Q_dom : QPred I) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (c : Comp O I Γ t) (Post : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → WireQDom I Ans Q_dom (wireEval c ρ) ∧ ∀ y ∈ gsupp I Ans (wireEval c ρ), Post ρ y

theorem GsuppQDom.conseqQ {A : AnsPred I} {Q₁ Q₂ : QPred I} {Γ : List (Ty S)} {t : Ty S}
    {P₁ P₂ : Env Γ → Prop} {c : Comp O I Γ t} {Post₁ Post₂ : Env Γ → t.denote → Prop}
    (h : GsuppQDom A Q₁ P₁ c Post₁) (hP : ∀ ρ, P₂ ρ → P₁ ρ) (hQ : ∀ g x, Q₁ g x → Q₂ g x)
    (hPost : ∀ ρ y, P₂ ρ → Post₁ ρ y → Post₂ ρ y) : GsuppQDom A Q₂ P₂ c Post₂ := fun ρ hp =>
  let ⟨hq, hpost⟩ := h ρ (hP ρ hp)
  ⟨wireQDom_mono I hQ hq, fun y hy => hPost ρ y hp (hpost y hy)⟩

theorem GsuppQDom.conseq {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)} {t : Ty S}
    {P₁ P₂ : Env Γ → Prop} {c : Comp O I Γ t} {Post₁ Post₂ : Env Γ → t.denote → Prop}
    (h : GsuppQDom A Q P₁ c Post₁) (hP : ∀ ρ, P₂ ρ → P₁ ρ)
    (hPost : ∀ ρ y, P₂ ρ → Post₁ ρ y → Post₂ ρ y) : GsuppQDom A Q P₂ c Post₂ :=
  h.conseqQ hP (fun _ _ h => h) hPost

theorem GsuppQDom.of_eq {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {c₁ c₂ : Comp O I Γ t} {Post : Env Γ → t.denote → Prop}
    (hEq : c₁ = c₂) (h : GsuppQDom A Q P c₂ Post) : GsuppQDom A Q P c₁ Post := hEq ▸ h

theorem GsuppQDom.of_false {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} (c : Comp O I Γ t) {Post : Env Γ → t.denote → Prop}
    (hf : ∀ ρ, P ρ → False) : GsuppQDom A Q P c Post := fun ρ hp => (hf ρ hp).elim

theorem GsuppQDom.of_sessOK_and_qDom {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Q : QPred I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {c : Comp O I Γ t} {Post : Env Γ → t.denote → Prop}
    (hS : SessOK w enc A Wd P c Post B) (hEnv : ∀ ρ, P ρ → EnvFitsW w enc ρ)
    (hW : ∀ ρ, P ρ → WireQDom I A Q (wireEval c ρ)) : GsuppQDom A Q P c Post :=
  fun ρ hp => ⟨hW ρ hp, fun y hy => hS.post ρ hp (hEnv ρ hp) y hy⟩

private theorem GsuppQDom.of_sessOK_fits_and_qDom {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Q : QPred I} {Γ : List (Ty S)} {t : Ty S}
    {P P₀ : Env Γ → Prop} {c : Comp O I Γ t} {Post : Env Γ → t.denote → Prop}
    (hS : SessOK w enc A Wd P₀ c Post B) (hPre : ∀ ρ, P ρ → P₀ ρ) (hEnv : ∀ ρ, P ρ → EnvFitsW w enc ρ)
    (hW : ∀ ρ, P ρ → WireQDom I A Q (wireEval c ρ)) :
    GsuppQDom A Q P c (fun ρ v => Post ρ v ∧ ValFitsW w enc t v) :=
  fun ρ hp => ⟨hW ρ hp, fun v hv => ⟨hS.post ρ (hPre ρ hp) (hEnv ρ hp) v hv, hS.valFitsW (hPre ρ hp) (hEnv ρ hp) hv⟩⟩

theorem GsuppQDom.ret {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} (e : Expr O Γ t) {Post : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) : GsuppQDom A Q P (.ret e) Post :=
  fun ρ hp => ⟨trivial, fun y hy => by cases mem_gsupp_pure hy; exact h ρ hp⟩

theorem GsuppQDom.query {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)} {P : Env Γ → Prop}
    (g : I.Tag) (e : Expr O Γ (I.dom g)) {Post : Env Γ → (I.cod g).denote → Prop}
    (hq : ∀ ρ, P ρ → Q g (e.eval ρ)) (ha : ∀ ρ y, P ρ → A g (e.eval ρ) y → Post ρ y) :
    GsuppQDom A Q P (.query g e) Post :=
  fun ρ hp => ⟨wireQDom_query g e ρ (hq ρ hp), fun y hy => ha ρ y hp (gsupp_query_inr_subset A g (e.eval ρ) hy)⟩

theorem GsuppQDom.bind {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)} {a b : Ty S}
    {P : Env Γ → Prop} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GsuppQDom A Q P c Qa)
    (hk : GsuppQDom A Q (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k (fun ρ' y => Qb (envTl ρ') y)) :
    GsuppQDom A Q P (.bind c k) Qb := fun ρ hp => by
  obtain ⟨hqc, hpc⟩ := hc ρ hp
  refine ⟨(wireQDom_bind_iff I (wireEval c ρ) _).2 ⟨hqc, fun x hx => (hk (.cons x ρ) ⟨hp, hpc x hx⟩).1⟩,
    fun y hy => let ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; (hk (.cons x ρ) ⟨hp, hpc x hx⟩).2 y hyk⟩

theorem GsuppQDom.ite {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {Post : Env Γ → t.denote → Prop}
    (hc : GsuppQDom A Q (fun ρ => P ρ ∧ b.eval ρ = true) c Post)
    (hd : GsuppQDom A Q (fun ρ => P ρ ∧ b.eval ρ = false) d Post) :
    GsuppQDom A Q P (.ite b c d) Post := fun ρ hp => by
  dsimp only [wireEval]; cases hb : b.eval ρ
  · exact hd ρ ⟨hp, hb⟩
  · exact hc ρ ⟨hp, hb⟩

theorem GsuppQDom.caseOpt {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)} {a t : Ty S}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (he : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GsuppQDom A Q (fun ρ => P ρ ∧ e.eval ρ = none) n Post)
    (hs : GsuppQDom A Q (fun ρ' => (P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom A Q P (.caseOpt e n s) Post := fun ρ hp => by
  dsimp only [wireEval]; cases hx : e.eval ρ with
  | none => exact hn ρ ⟨hp, hx⟩ | some x => exact hs (.cons x ρ) ⟨⟨hp, hx⟩, he ρ x hp hx⟩

theorem GsuppQDom.caseSum {A : AnsPred I} {Q : QPred I} {Γ : List (Ty S)} {a b t : Ty S}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    (hl : GsuppQDom A Q (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l (fun ρ' y => Post (envTl ρ') y))
    (hr : GsuppQDom A Q (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom A Q P (.caseSum e l r) Post := fun ρ hp => by
  dsimp only [wireEval]; cases hx : e.eval ρ with
  | inl x => exact hl (.cons x ρ) ⟨hp, hx⟩ | inr y => exact hr (.cons y ρ) ⟨hp, hx⟩

theorem GsuppQDom.renameM {A : AnsPred I} {Q : QPred I} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (pull : Env Δ → Env Γ)
    (hpull : ∀ (ρ' : Env Δ) ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pull ρ').get v)
    {P₁ : Env Γ → Prop} {P₂ : Env Δ → Prop} {c : Comp O I Γ t}
    {Post₁ : Env Γ → t.denote → Prop} {Post₂ : Env Δ → t.denote → Prop}
    (hc : GsuppQDom A Q P₁ c Post₁) (hP : ∀ ρ', P₂ ρ' → P₁ (pull ρ'))
    (hPost : ∀ ρ' y, P₂ ρ' → Post₁ (pull ρ') y → Post₂ ρ' y) :
    GsuppQDom A Q P₂ (c.renameM ξ) Post₂ := fun ρ' hp' => by
  rw [wireEval_renameM c ξ (pull ρ') ρ' (hpull ρ')]
  obtain ⟨hq, hpost⟩ := hc (pull ρ') (hP ρ' hp')
  exact ⟨hq, fun y hy => hPost ρ' y hp' (hpost y hy)⟩

theorem wireQDom_of_queriesIn_imp (Ans : AnsPred I) {Q : QPred I} {U : I.Tag → Prop}
    (hU : ∀ g x, U g → Q g x) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (h : QueriesIn U c) (ρ : Env Γ) : WireQDom I Ans Q (wireEval c ρ) :=
  wireQDom_mono I hU (wireQDom_of_compQFit I c ρ (compQFit_of_queriesIn I c ρ h))

end GsuppQDomEngine

/-! ## §2. Syntactic `compQTagsB`, `QueriesIn`, `liftReC` Combinators, & Unconditional CKA/PRNG `WireQDom` -/

section QueriesAndLiftRe

/-- Decidable syntactic check that every `Comp.query g _` node in `c` satisfies `ok g = true`. -/
@[expose] def compQTagsB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (ok : I.Tag → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => ok g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compQTagsB ok c && compQTagsB ok k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQTagsB ok b

theorem queriesIn_of_compQTagsB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {ok : I.Tag → Bool} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQTagsB ok c = true → QueriesIn (fun g => ok g = true) c := by
  intro Γ t c; induction c <;> simp_all [compQTagsB, QueriesIn]

theorem compQTagsB_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (ok : I.Tag → Bool) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compQTagsB ok (c.renameM ξ) = compQTagsB ok c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp [Comp.renameM, compQTagsB, *]

theorem compQTagsB_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (ok : I.Tag → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compQTagsB ok (inlOpsC (O₂ := O₂) c) = compQTagsB ok c := by
  intro Γ t c; induction c <;> simp [inlOpsC, compQTagsB, *]

theorem compQTagsB_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compQTagsB (fun _ => true) c = true := by
  intro Γ t c; induction c <;> simp [compQTagsB, *]

theorem compQTagsB_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (ok₁ : I₁.Tag → Bool) (ok₂ : I₂.Tag → Bool)
    (hSamp : ∀ s, compQTagsB ok₂ (M.sampMacro s) = true)
    (hQuery : ∀ g, ok₁ g = true → compQTagsB ok₂ (M.queryMacro g) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQTagsB ok₁ c = true → compQTagsB ok₂ (compilePureAuxComp M c) = true := by
  intro Γ t c; induction c <;> simp_all [compilePureAuxComp, callMacroAux, compQTagsB, compQTagsB_renameM]

theorem compQTagsB_substNoQueryComp {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (ok₂ : I₂.Tag → Bool)
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      compQTagsB ok₂ (mapSamp s e) = true) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (c : Comp O I₁ Γ t) (hno : c.queries (fun _ => 1) (fun _ => 0) = 0),
      compQTagsB ok₂ (substNoQueryComp mapSamp envMap c hno) = true := by
  intro Γ Δ t envMap c; induction c generalizing Δ with
  | ret _ => intro _; rfl
  | sample s _ => intro _; exact hSamp s _
  | query _ _ => intro hno; simp [Comp.queries] at hno
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
      cases n <;> intro hno
      · rfl
      · exact ih _ _
  | _ => intro hno; simp_all [substNoQueryComp, compQTagsB]

theorem compQTagsB_substQueryComp {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (ok₁ : I₁.Tag → Bool) (ok₂ : I₂.Tag → Bool)
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      compQTagsB ok₂ (mapSamp s e) = true)
    (hQuery : ∀ g, ok₁ g = true → compQTagsB ok₂ (qImpl g) = true) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (rExpr : Expr O Δ rStTy) (c : Comp O I₁ Γ t),
      compQTagsB ok₁ c = true → compQTagsB ok₂ (substQueryComp mapSamp qImpl envMap rExpr c) = true := by
  intro Γ Δ t envMap rExpr c; induction c generalizing Δ with
  | ret _ => intro _; rfl
  | sample s _ => intro _; simp [substQueryComp, compQTagsB, hSamp s _]
  | query g _ => intro h; simp [substQueryComp, callBinaryComp, compQTagsB, compQTagsB_renameM, hQuery g h]
  | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih | consumeFirstM K _ _ _ ih =>
      cases K with
      | zero => intro _; rfl
      | succ K =>
          intro h; dsimp only [substQueryComp]; split_ifs with hno
          · dsimp only [compQTagsB]; rw [compQTagsB_substNoQueryComp mapSamp ok₂ hSamp envMap _ hno]; rfl
          · dsimp only [compQTagsB]; rw [ih _ _ h]; rfl
  | _ => intro h; simp_all [substQueryComp, compQTagsB]

theorem queriesIn_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      QueriesIn U (c.renameM ξ) ↔ QueriesIn U c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp [Comp.renameM, QueriesIn, *]

theorem queriesIn_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      QueriesIn U (inlOpsC (O₂ := O₂) c) ↔ QueriesIn U c := by
  intro Γ t c; induction c <;> simp [inlOpsC, QueriesIn, *]

theorem queriesIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c → QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h)
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample s _, _, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> trivial
  | _, _, .query _ _, _, hq => hq
  | _, _, .bind c k, _, hq | _, _, .ite _ c k, _, hq
  | _, _, .caseOpt _ c k, _, hq | _, _, .caseSum _ c k, _, hq =>
      ⟨queriesIn_dropSamplePtC c _ hq.1, queriesIn_dropSamplePtC k _ hq.2⟩
  | _, _, .iter _ _ b, _, hq | _, _, .findM _ _ b, _, hq | _, _, .anyM _ _ b, _, hq
  | _, _, .mapM _ _ b, _, hq | _, _, .consumeFirstM _ _ b _, _, hq
  | _, _, .foldM _ _ _ b, _, hq => queriesIn_dropSamplePtC b _ hq

theorem queriesIn_guardQ {S : Sig} {O : Ops S} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'} {I' : Iface S T₀} {tbl : OpQTbl O T'}
    {U : I'.Tag → Prop} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t)
    (hc : QueriesIn U c) : QueriesIn U (guardQ tbl e c) := by
  dsimp only [guardQ]; split_ifs <;> [exact trivial; exact hc]

@[expose] def nonChalTag {α β γ : Type} : α ⊕ (β ⊕ γ) → Prop :=
  Sum.elim (fun _ => True) (Sum.elim (fun _ => True) (fun _ => False))

theorem queriesIn_liftE_nonChal {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      QueriesIn (I := withOpQ I E tbl stbl) nonChalTag (liftE I E tbl stbl e) := by
  have hren := @queriesIn_renameM_iff S O _ _ (withOpQ I E tbl stbl) nonChalTag
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact trivial
  | op o _ ih =>
      dsimp only [liftE]; by_cases ho : (tbl o).isSome
      · simp only [ho, ↓reduceDIte]; exact ⟨ih, trivial, trivial⟩
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]; exact queriesIn_guardQ _ _ ⟨ih, trivial⟩
  | _ => dsimp only [liftE, Comp.wk1, Comp.wk2]; exact queriesIn_guardQ _ _ (by simp only [QueriesIn, and_self, *])

theorem queriesIn_liftC_of_noQuery {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      QueriesIn (fun _ => False) c →
      QueriesIn (I := withOpQ I E tbl stbl) nonChalTag (liftC I E tbl stbl c) := by
  have hren := @queriesIn_renameM_iff S O _ _ (withOpQ I E tbl stbl) nonChalTag
  intro Γ t c; induction c with
  | ret e => intro _; exact queriesIn_liftE_nonChal I E tbl stbl e
  | query _ _ => intro h; exact h.elim
  | bind _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | sample s e =>
      intro _; dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true <;>
        (simp only [hs, ↓reduceDIte]
         by_cases hq : qFree tbl e = true <;>
           first | (simp only [hq, ↓reduceIte, QueriesIn, nonChalTag]; trivial)
                 | (simp only [hq, nonChalTag]; exact ⟨queriesIn_liftE_nonChal I E tbl stbl e, trivial⟩))
  | _ => intro h; dsimp only [liftC, Comp.wk1]; split_ifs <;> simp_all only [QueriesIn, queriesIn_liftE_nonChal, and_self]

private theorem compOps_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (P : O.Op → Prop) (hP : ∀ o, P o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps P c := by
  have he : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps P e := by
    intro Γ t e; induction e <;> simp_all only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps, and_self]
  intro Γ t c; induction c <;> simp_all only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps, and_self]

theorem queriesIn_liftReC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (ok : I.Tag → Bool) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (hc : compQTagsB (I := withAtomicSmp I) ok c = true) :
    QueriesIn (Sum.elim (fun _ => True) (Sum.elim (fun _ => True) (fun g => ok g = true)))
      (liftReC C K Dh encPt encT decT lam I hw0 c) := by
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun _ => True) (fun g => ok g = true))
  change QueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) U
    (reSampC f (dropSamplePtC (J := J) _ _))
  refine (queriesIn_reSampC f U _).2 (queriesIn_dropSamplePtC (J := J) _ _
    (queriesIn_liftC (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I) (U := U)
      (fun _ _ => trivial) (inlOpsC (inlOpsC c))
      (compOps_true (fun o => ∀ h, U (.inl ⟨o, h⟩)) (fun _ _ => trivial) _)
      (queriesIn_of_compQTagsB _ (by rw [compQTagsB_inlOpsC, compQTagsB_inlOpsC]; exact hc))))

theorem liftReC_gsuppQDom_of_noQuery {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qPredOut : W.Domain → Prop) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (hc : QueriesIn (fun _ => False) c) :
    GsuppQDom Ans
      (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      P (liftReC C K Dh encPt encT decT lam I hw0 c) (fun _ _ => True) := fun ρ _ => by
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
  have hqIn : QueriesIn (I := J_re) nonChalTag (liftReC C K Dh encPt encT decT lam I hw0 c) :=
    (queriesIn_reSampC _ _ _).2 (queriesIn_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _
      (noSamplePt_liftC W I _ (inlOpsC (inlOpsC c)))
      (queriesIn_liftC_of_noQuery (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c))
        ((queriesIn_inlOpsC _).2 ((queriesIn_inlOpsC _).2 hc))))
  exact ⟨wireQDom_mono J_re (fun g _ hg => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact hg.elim])
    (wireQDom_of_queriesIn J_re (A := Ans) _ ρ hqIn), fun _ _ => trivial⟩

theorem liftReE_gsuppQDom_true {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qPredOut : W.Domain → Prop) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop) (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    GsuppQDom Ans
      (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      P (liftReE C K Dh encPt encT decT lam I hw0 e) (fun _ _ => True) :=
  liftReC_gsuppQDom_of_noQuery hI hw0 Ans qPredOut P (.ret e) trivial

theorem dropSamplePtC_renameM_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  intro Γ Δ t ξ c; induction c generalizing Δ with
  | ret _ | query _ _ => intros; rfl
  | sample s _ => intro h _; rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | (solve | cases h)
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h h'; simp only [Comp.renameM, noSamp, Bool.and_eq_true] at h h'
      dsimp only [Comp.renameM, dropSamplePtC]; rw [ih1 _ h.1 h'.1, ih2 _ h.2 h'.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      intro h h'; dsimp only [Comp.renameM, dropSamplePtC]; rw [ih _ h h']

theorem reSampC_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ :=
  fun ξ c => reSampC_renameM f ξ c

private theorem reSamp_dropSamplePt_renameM_lift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (hno : noSamp isSamplePt ((liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c))).renameM ξ) = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        ((liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c))).renameM ξ) hno) =
      (liftReC C K Dh encPt encT decT lam I hw0 c).renameM ξ :=
  (congrArg (reSampC _) (dropSamplePtC_renameM_local
    (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ _
    (noSamplePt_liftC W I _ (inlOpsC (inlOpsC c))) hno)).trans (reSampC_renameM_local _ ξ _)

theorem liftReC_caseOpt_nonFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    (n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
        (.caseOpt (.var .zero)
          ((liftReC C K Dh encPt encT decT lam I hw0 n).renameM (fun ⦃_⦄ v => .succ v))
          ((liftReC C K Dh encPt encT decT lam I hw0 s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) = false := Bool.eq_false_iff.2 hq
  dsimp only [liftReC, liftReE, inlOpsC, liftC, LiftQFree, Comp.wk1] at hqf ⊢
  simp only [hqf, Bool.false_eq_true, ↓reduceIte, dropSamplePtC, reSampC]
  congr 2 <;> exact reSamp_dropSamplePt_renameM_lift C K Dh encPt encT decT lam I hw0 _ _ _

theorem liftReC_ite_nonFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    (c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam b) :
    liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 b)
        (.ite (.var .zero)
          ((liftReC C K Dh encPt encT decT lam I hw0 c).renameM (fun ⦃_⦄ v => .succ v))
          ((liftReC C K Dh encPt encT decT lam I hw0 d).renameM (fun ⦃_⦄ v => .succ v))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam b) = false := Bool.eq_false_iff.2 hq
  dsimp only [liftReC, liftReE, inlOpsC, liftC, LiftQFree, Comp.wk1] at hqf ⊢
  simp only [hqf, Bool.false_eq_true, ↓reduceIte, dropSamplePtC, reSampC]
  congr 2 <;> exact reSamp_dropSamplePt_renameM_lift C K Dh encPt encT decT lam I hw0 _ _ _

theorem liftReC_ret_pair_nonFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e₁ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (e₂ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ b)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam (.pair e₁ e₂)) :
    liftReC C K Dh encPt encT decT lam I hw0 (.ret (.pair e₁ e₂)) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e₁)
        (.bind ((liftReE C K Dh encPt encT decT lam I hw0 e₂).renameM (fun ⦃_⦄ v => .succ v))
          (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.pair e₁ e₂)) = false := Bool.eq_false_iff.2 hq
  dsimp only [liftReC, liftReE, inlOpsC, inlOpsE, liftC, liftE, guardQ, LiftQFree, liftReX, Comp.wk1] at hqf ⊢
  simp only [hqf, Bool.false_eq_true, ↓reduceIte, dropSamplePtC, reSampC]
  congr 2; exact reSamp_dropSamplePt_renameM_lift C K Dh encPt encT decT lam I hw0 _ (.ret e₂) _

theorem GsuppQDom.liftRe_caseOpt_triv {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qPredOut : W.Domain → Prop) {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    (n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t)
    (hn : GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      P (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      (fun ρ' => P (envTl ρ')) (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · rw [liftReC_caseOpt_of_qFree C K Dh encPt encT decT lam I hw0 e n s hq]
    exact GsuppQDom.caseOpt (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      (hn.conseq (fun _ h => h.1) (fun _ _ _ hp => hp)) (hs.conseq (fun _ h => h.1.1) (fun _ _ _ hp => hp))
  · rw [liftReC_caseOpt_nonFree C K Dh encPt encT decT lam I hw0 e n s hq]
    refine GsuppQDom.bind (liftReE_gsuppQDom_true (n_out := n_out) hI hw0 Ans qPredOut P e) ?_
    exact GsuppQDom.caseOpt (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      (GsuppQDom.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl)
        hn (fun _ h => h.1.1) (fun _ _ _ hp => hp))
      (GsuppQDom.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ' => .cons (envHd ρ') (envTl (envTl ρ')))
        (fun ρ' _ v => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; cases v <;> rfl)
        hs (fun _ h => h.1.1.1) (fun _ _ _ hp => hp))

private theorem GsuppQDom.liftRe_caseOpt_sessOK {ℓ w n_out B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (qPredOut : W.Domain → Prop) {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P P₀ : Env Γ → Prop} {Qe₀ : Env Γ → Option a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    (n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t)
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (h0 : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam I hw0 e) Qe₀ B)
    (hPre : ∀ ρ, P ρ → P₀ ρ)
    (hn : GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      (fun ρ => P ρ ∧ Qe₀ ρ none) (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ Qe₀ (envTl ρ') (some (envHd ρ')) ∧ ValFitsW w (aEnc ℓ Pt) a (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · rw [liftReC_caseOpt_of_qFree C K Dh encPt encT decT lam I hw0 e n s hq]
    have hPostE : ∀ ρ, P ρ → Qe₀ ρ ((liftReX C K Dh encPt encT decT lam e).eval ρ) ∧
        ValFitsW w (aEnc ℓ Pt) (.opt a) ((liftReX C K Dh encPt encT decT lam e).eval ρ) := fun ρ hp =>
      have hmem : (liftReX C K Dh encPt encT decT lam e).eval ρ ∈
          gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 e) ρ) := by
        dsimp only [liftReE]; rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq]; exact pure_mem_gsupp _ _
      ⟨h0.post ρ (hPre ρ hp) (hEnv ρ hp) _ hmem, h0.valFitsW (hPre ρ hp) (hEnv ρ hp) hmem⟩
    exact GsuppQDom.caseOpt (Qa := fun ρ x => Qe₀ ρ (some x) ∧ ValFitsW w (aEnc ℓ Pt) a x)
      (fun ρ x hp hsEq => by obtain ⟨hqe, hvf⟩ := hPostE ρ hp; erw [hsEq] at hqe hvf; exact ⟨hqe, hvf⟩)
      (hn.conseq (fun ρ ⟨hp, hnEq⟩ => by obtain ⟨hqe, _⟩ := hPostE ρ hp; erw [hnEq] at hqe; exact ⟨hp, hqe⟩) (fun _ _ _ hp => hp))
      (hs.conseq (fun _ ⟨⟨hp, _⟩, hqa⟩ => ⟨hp, hqa⟩) (fun _ _ _ hp => hp))
  · rw [liftReC_caseOpt_nonFree C K Dh encPt encT decT lam I hw0 e n s hq]
    refine GsuppQDom.bind (Qa := fun ρ v => Qe₀ ρ v ∧ ValFitsW w (aEnc ℓ Pt) (.opt a) v)
      (GsuppQDom.of_sessOK_fits_and_qDom h0 hPre hEnv fun ρ hp =>
        (liftReE_gsuppQDom_true (n_out := n_out) hI hw0 Ans qPredOut P e ρ hp).1) ?_
    refine GsuppQDom.caseOpt (a := a) (Qa := fun ρ' x => Qe₀ (envTl ρ') (some x) ∧ ValFitsW w (aEnc ℓ Pt) a x) ?_ ?_ ?_
    · rintro ρ' x ⟨_, hqe, hvf⟩ hsEq
      rcases ρ' with _ | ⟨v0, ρ⟩; simp only [Expr.eval, envHd_cons, envTl_cons] at hsEq hqe hvf ⊢
      change v0 = some x at hsEq; erw [hsEq] at hqe hvf; exact ⟨hqe, hvf⟩
    · exact GsuppQDom.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl) hn
        (fun ρ' ⟨⟨hp, hqe, _⟩, hnEq⟩ => by
          rcases ρ' with _ | ⟨v0, ρ⟩; simp only [Expr.eval, envHd_cons, envTl_cons] at hnEq hp hqe ⊢
          change v0 = none at hnEq; erw [hnEq] at hqe; exact ⟨hp, hqe⟩)
        (fun _ _ _ hp => hp)
    · exact GsuppQDom.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' => .cons (envHd ρ'') (envTl (envTl ρ'')))
        (fun ρ'' _ v => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; cases v <;> rfl) hs
        (fun _ ⟨⟨⟨hp, _⟩, _⟩, hqa⟩ => ⟨hp, hqa⟩) (fun _ _ _ hp => by simp only [envTl_cons] at hp; exact hp)

theorem GsuppQDom.liftRe_ite_triv {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qPredOut : W.Domain → Prop) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    (c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (hc : GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut) P (liftReC C K Dh encPt encT decT lam I hw0 c) Post)
    (hd : GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut) P (liftReC C K Dh encPt encT decT lam I hw0 d) Post) :
    GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam b
  · rw [liftReC_ite_of_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
    exact GsuppQDom.ite (hc.conseq (fun _ h => h.1) (fun _ _ _ hp => hp))
      (hd.conseq (fun _ h => h.1) (fun _ _ _ hp => hp))
  · rw [liftReC_ite_nonFree C K Dh encPt encT decT lam I hw0 b c d hq]
    refine GsuppQDom.bind (liftReE_gsuppQDom_true (n_out := n_out) hI hw0 Ans qPredOut P b) ?_
    exact GsuppQDom.ite
      (GsuppQDom.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl) hc (fun _ h => h.1.1) (fun _ _ _ hp => hp))
      (GsuppQDom.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl) hd (fun _ h => h.1.1) (fun _ _ _ hp => hp))

theorem GsuppQDom.liftRe_ret_pair_fst {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qPredOut : W.Domain → Prop) {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → a.denote → Prop}
    (e₁ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (e₂ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ b)
    (hq₁ : LiftQFree (W := W) C K Dh encPt encT decT lam e₁)
    (he₁ : ∀ ρ, P ρ → Post ρ (e₁.eval ρ)) :
    GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      P (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.pair e₁ e₂))) (fun ρ y => Post ρ y.1) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.pair e₁ e₂)
  · rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.pair e₁ e₂) hq]
    exact GsuppQDom.ret _ fun ρ hp => by rw [liftReX_eval]; exact he₁ ρ hp
  · rw [liftReC_ret_pair_nonFree C K Dh encPt encT decT lam I hw0 e₁ e₂ hq]
    refine GsuppQDom.bind (Qa := fun ρ x₁ => Post ρ x₁)
      (GsuppQDom.of_eq (liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e₁ hq₁)
        (GsuppQDom.ret _ fun ρ hp => by rw [liftReX_eval]; exact he₁ ρ hp)) ?_
    refine GsuppQDom.bind (Qa := fun _ _ => True)
      (GsuppQDom.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl)
        (liftReE_gsuppQDom_true (n_out := n_out) hI hw0 Ans qPredOut P e₂) (fun _ h => h.1) (fun _ _ _ _ => trivial)) ?_
    exact GsuppQDom.ret _ fun ρ'' h => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1.2

theorem qFree_of_exprOps_false {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (tbl : OpQTbl O T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps (fun _ => False) e → qFree tbl e = true := by
  intro Γ t e; induction e <;> simp_all [qFree, ExprOps]

theorem exprOps_inlOpsE_false {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      ExprOps (fun _ => False) e → ExprOps (fun _ => False) (inlOpsE (O₂ := O₂) e) := by
  intro Γ t e; induction e <;> simp_all [inlOpsE, ExprOps]

theorem exprOps_renameM_false {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      ExprOps (fun _ => False) e → ExprOps (fun _ => False) (e.renameM ξ) := by
  intro Γ Δ t ξ e; induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact trivial
  | op _ _ => intro h; exact h.1.elim
  | _ => intro h; simp_all only [Expr.renameM, ExprOps, and_self]

theorem exprOps_compilePureAuxExpr_false {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      ExprOps (fun _ => False) e → ExprOps (fun _ => False) (compilePureAuxExpr M e) := by
  intro Γ t e; induction e <;> simp_all [compilePureAuxExpr, ExprOps]

theorem liftQFree_of_exprOps_false {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (h : ExprOps (fun _ => False) e) :
    LiftQFree (W := W) C K Dh encPt encT decT lam e :=
  qFree_of_exprOps_false _ _ (exprOps_inlOpsE_false _ (exprOps_inlOpsE_false _ h))

theorem qFree_of_noOpExpr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (tbl : OpQTbl O T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noOpExpr e = true → qFree tbl e = true := by
  intro Γ t e; induction e <;> simp_all [qFree, noOpExpr]

theorem noOpExpr_inlOpsE {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      noOpExpr e = true → noOpExpr (inlOpsE (O₂ := O₂) e) = true := by
  intro Γ t e; induction e <;> simp_all [inlOpsE, noOpExpr]

theorem isWireOnly_liftEnv2 {S : Sig} {O : Ops S} {a b : Ty S} {Γ Δ : List (Ty S)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), isWireOnly (liftEnv2 envMap v) = true
  | _, .zero | _, .succ .zero => rfl
  | _, .succ (.succ v) => by
      change isWireOnly (Expr.renameM _ (Expr.renameM _ (envMap v))) = true
      rw [isWireOnly_renameM, isWireOnly_renameM]; exact hwEnv v

theorem noOpExpr_subst_compile {ℓ qep' qR B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    ∀ {t : Ty (prngSigAt ℓ Pt)}
      (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t),
      noOpExpr e = true →
      noOpExpr (substExpr envMap (compilePureAuxExpr
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e)) = true
  | _, .var _, _ => noOpExpr_of_isWireOnly _ (hwEnv _)
  | _, .unit, _ | _, .bool _, _ | _, .nat _, _ | _, .none, _ | _, .nil, _ => rfl
  | _, .op _ _, h => nomatch h
  | _, .mulK _ a, h | _, .divK _ a, h | _, .modK _ a, h | _, .not a, h
  | _, .fst a, h | _, .snd a, h | _, .inl a, h | _, .inr a, h
  | _, .some a, h | _, .len a, h | _, .tconst a, h => noOpExpr_subst_compile hwEnv a h
  | _, .add a b, h | _, .sub a b, h | _, .lt a b, h | _, .eqN a b, h
  | _, .and a b, h | _, .pair a b, h | _, .cons a b, h | _, .take a b, h
  | _, .appendL _ a b, h | _, .tget a b, h =>
      Bool.and_eq_true_iff.2 ⟨noOpExpr_subst_compile hwEnv a (Bool.and_eq_true_iff.1 h).1,
        noOpExpr_subst_compile hwEnv b (Bool.and_eq_true_iff.1 h).2⟩
  | _, .letE a b, h | _, .findB _ a b, h | _, .anyB _ a b, h | _, .mapB _ a b, h =>
      Bool.and_eq_true_iff.2 ⟨noOpExpr_subst_compile hwEnv a (Bool.and_eq_true_iff.1 h).1,
        noOpExpr_subst_compile (isWireOnly_liftEnv1 hwEnv) b (Bool.and_eq_true_iff.1 h).2⟩
  | _, .ite a b c, h | _, .tset a b c, h =>
      let ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h; let ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨noOpExpr_subst_compile hwEnv a h1, noOpExpr_subst_compile hwEnv b h2⟩, noOpExpr_subst_compile hwEnv c h3⟩
  | _, .caseOpt a b c, h =>
      let ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h; let ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨noOpExpr_subst_compile hwEnv a h1, noOpExpr_subst_compile hwEnv b h2⟩, noOpExpr_subst_compile (isWireOnly_liftEnv1 hwEnv) c h3⟩
  | _, .caseSum a b c, h =>
      let ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h; let ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨noOpExpr_subst_compile hwEnv a h1, noOpExpr_subst_compile (isWireOnly_liftEnv1 hwEnv) b h2⟩, noOpExpr_subst_compile (isWireOnly_liftEnv1 hwEnv) c h3⟩
  | _, .foldrB _ a b c, h =>
      let ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h; let ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨noOpExpr_subst_compile hwEnv a h1, noOpExpr_subst_compile hwEnv b h2⟩, noOpExpr_subst_compile (isWireOnly_liftEnv2 hwEnv) c h3⟩

theorem liftQFree_of_noOp_fs {ℓ qep' qR B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t) (he : noOpExpr e = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (substExpr envMap (compilePureAuxExpr
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e)) :=
  qFree_of_noOpExpr _ _ (noOpExpr_inlOpsE _ (noOpExpr_inlOpsE _ (noOpExpr_subst_compile hwEnv e he)))

theorem wireQDom_cka_uncond {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)))
    {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))) α) :
    WireQDom _ Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (ckaWireBij ℓ Pt) sessQueryMaxCka (fun _ => True)) oa :=
  wireQDom_mono _ (fun g x _ => by
    rcases g with _ | (_ | g₀)
    · exact trivial
    · exact trivial
    · refine ⟨?_, trivial⟩
      have hpLen : ∀ b : Party, (BitCodec.encode b).length = 1 := by rintro (_ | _) <;> rfl
      dsimp only [sessQueryMaxCka, ckaWireBij]
      cases g₀ <;>
        (try (change Bool × BitVec 256 at x; rcases x with ⟨_, _⟩)) <;>
        simp only [ckaToQ, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, hpLen, encode_bitvec_len] <;> omega)
    (wireQDom_true _ oa)

theorem wireQDom_prng_uncond {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (Ans : AnsPred (reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)))
    {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))) α) :
    WireQDom _ Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (prngWireBij ℓ Pt) sessQueryMaxPrng (fun _ => True)) oa :=
  wireQDom_mono _ (fun g x _ => by
    rcases g with _ | (_ | g₀)
    · exact trivial
    · exact trivial
    · refine ⟨?_, trivial⟩
      dsimp only [sessQueryMaxPrng, prngWireBij]
      cases g₀ with
      | process | challPrng =>
          change Option Pt at x; dsimp only [prngToQ]
          simp only [encode_sum_inl_len, encode_sum_inr_len]; have := encode_opt_pt_len_le hPt x; omega
      | challPrf =>
          change Pt at x; dsimp only [prngToQ]
          simp only [encode_sum_inl_len, encode_sum_inr_len]; have := hPt x; omega
      | corr => cases x; dsimp only [prngToQ]; rw [encode_sum_inr_len, encode_unit_length]; omega)
    (wireQDom_true _ oa)

end QueriesAndLiftRe

/-! ## §3. Tight 3-Arm `Fig8DFTightOut` Bounds & `FsG` `sessChalQDomWhere` Certificates -/

section TightCapsAndFsQDom

/-- Tight 3-arm per-tag output bit-length predicate matching `sessFig8DFAnsCap ℓ q n`. -/
@[expose] def Fig8DFTightOut {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    (fig8SmCodecDF ℓ Pt).R.denote → Prop
  | .inl ct? => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .inr (.inl rr?) => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .inr (.inr st?) => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr st?))).length ≤
      2 ^ 28 * (q + 2)

private theorem le_sessFig8DFAnsCap_of_le2 {ℓ q n k : ℕ} {Pt : Type}
    (hk : k ≤ 2) (tq : (Fig8DFG Pt ℓ).Domain) : k ≤ sessFig8DFAnsCap ℓ q n tq := by
  rcases tq with ((((_ | _) | _) | _) | _) | _ <;> (dsimp only [sessFig8DFAnsCap]; omega)

theorem fig8TightDFArm0_none {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] (tq : (Fig8DFG Pt ℓ).Domain) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl none)).length ≤ sessFig8DFAnsCap ℓ q n tq := by
  rw [fig8SmRTSer_bits_inl_none]; exact le_sessFig8DFAnsCap_of_le2 (by decide) tq

theorem fig8TightDFArm1_none {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] (tq : (Fig8DFG Pt ℓ).Domain) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl none))).length ≤ sessFig8DFAnsCap ℓ q n tq :=
  le_sessFig8DFAnsCap_of_le2 (by change ([false] : List Bool).length ≤ 2; decide) tq

theorem fig8TightDFArm2_none {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] (tq : (Fig8DFG Pt ℓ).Domain) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr none))).length ≤ sessFig8DFAnsCap ℓ q n tq :=
  le_sessFig8DFAnsCap_of_le2 (by change ([false] : List Bool).length ≤ 2; decide) tq

theorem fig8TightDFArm1_rejected {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] (tq : (Fig8DFG Pt ℓ).Domain) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inl ()))))).length ≤ sessFig8DFAnsCap ℓ q n tq := by
  rw [fig8SmRTSer_bits_arm1]; exact le_sessFig8DFAnsCap_of_le2 (by change ([true, false] : List Bool).length ≤ 2; decide) tq

theorem fig8DFTightOut_arm0_none {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] :
    Fig8DFTightOut (ℓ := ℓ) (Pt := Pt) w n q (.inl none) := by
  dsimp only [Fig8DFTightOut]; rw [fig8SmRTSer_bits_inl_none]; dsimp only [List.length]; omega

theorem fig8DFTightOut_arm1_none {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] :
    Fig8DFTightOut (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl none)) := by
  dsimp only [Fig8DFTightOut]; change ([false] : List Bool).length ≤ _; dsimp only [List.length]; omega

theorem fig8DFTightOut_arm1_rejected {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] :
    Fig8DFTightOut (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inl ())))) := by
  dsimp only [Fig8DFTightOut]; rw [fig8SmRTSer_bits_arm1]; change ([true, false] : List Bool).length ≤ _; dsimp only [List.length]; omega

theorem fig8DFTightOut_arm2_none {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] :
    Fig8DFTightOut (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr none)) := by
  dsimp only [Fig8DFTightOut]; change ([false] : List Bool).length ≤ _; dsimp only [List.length]; omega

theorem ansCap_arm0_of_ctLen {ℓ w ep i : ℕ} {Pt : Type} [BitCodec Pt]
    (t? : Option Pt) {ct : Bytes} {tag : BitVec 64} {salt : BitVec 256}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hct : 9 * ct.length + 1083 ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some ((ep, t?), (i, ((ct, tag), salt)))))).length ≤
      48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  have hlc : (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((ct, tag), salt)))).length ≤ (9 * ct.length + 1) + 444 := by
    rw [encode_lctOfV_len_eq]; have := encode_nat_len_le_124 hi; omega
  exact (fig8SmRTSer_bits_arm0_some_le_of_lct w t? hep hPt hlc).trans (by omega)

theorem ansCap_arm1_rejected {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n : ℕ) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inl ()))))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := fig8DFTightOut_arm1_rejected (q := 0)

theorem ansCap_arm1_accepted_none {ℓ w n ep i : ℕ} {Pt : Type} [BitCodec Pt]
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr (ep, (i, none))))))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  rw [fig8SmRTSer_bits_arm1]
  change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++ [false]))).length ≤ _
  simp only [List.length_cons, List.length_append, List.length_nil]
  have := encode_nat_len_le_124 hep; have := encode_nat_len_le_124 hi; omega

theorem ansCap_arm1_accepted_some {ℓ w n ep i : ℕ} {Pt : Type} [BitCodec Pt]
    {pn : BitVec 32} {pqmsg : Bytes} {salt : BitVec 256} {addrs? : Option Bytes} {m : Plain ℓ}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60)
    (hbytes : 9 * pqmsg.length + (match addrs? with | none => 0 | some ad => 9 * ad.length + 1) ≤
      2 * n + 40 * ℓ + 2 ^ 25) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
      (.inr (.inl (some (.inr (ep, (i, some ((pn, (pqmsg, (salt, addrs?))), m)))))))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  rw [fig8SmRTSer_bits_arm1]
  change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++
      (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pqmsg, (salt, addrs?)))) ++ BitCodec.encode m))))).length ≤ _
  rw [List.length_cons, List.length_cons, List.length_append, List.length_append,
    List.length_cons, List.length_append, encode_lpubOfV_len_eq, encode_plain_len]
  have := encode_nat_len_le_124 hep; have := encode_nat_len_le_124 hi
  cases addrs? <;> (dsimp only at hbytes ⊢; omega)

theorem ansCap_arm2_of_skippedSum {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    {p : Bool} {rk : BitVec 256} {vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {γv : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {cur? : Option Pt} {tc : ℕ}
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hvs : ∀ ss, vs? = some ss → ss.2 < 2 ^ 60) (htcBound : tc ≤ 2 * q + 4) (htc60 : tc < 2 ^ 60)
    (hNat : ∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) → ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60)
    (hSkSum : ((List.range (tc + 1)).map fun k => match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ (q + 2) * 50000) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))))).length ≤
      2 ^ 28 * (q + 2) := by
  have hvr := encode_vrTbl_len_le_of_skippedSum (ℓ := ℓ) (Pt := Pt) vrTbl tc hNat
  have hbase := fig8SmRTSer_bits_arm2_some_le w p rk vs? vrTbl γv cur? tc hPt hvs htc60 hvr
  have h1 : 383 * (tc + 1) ≤ 383 * (2 * q + 5) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 381 * ((List.range (tc + 1)).map fun k => match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ 381 * ((q + 2) * 50000) := Nat.mul_le_mul_left _ hSkSum
  exact hbase.trans (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h1 1) h2) 1800) (by omega))

theorem fig8TightDFArm0_of_fsSendCtOK {ℓ w n q ep : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (t? : Option Pt) {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hep : ep < 2 ^ 60) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hct : FsSendCtOK ℓ q n Pt ct) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some ((ep, t?), ct)))).length ≤
      48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  rcases ct with ⟨i, ⟨bytes, tag⟩, salt⟩
  rcases hct.2 with ⟨hi, hlen⟩ | hans
  · exact ansCap_arm0_of_ctLen t? hep hi hPt (by dsimp only at hi hlen; omega)
  · dsimp only [fsAnsCap] at hans
    have hlc' : (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((bytes, tag), salt)))).length ≤ 48 * ℓ + 2 ^ 25 := by
      change (true :: BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((bytes, tag), salt)))).length ≤ _ at hans
      simp only [List.length_cons] at hans; omega
    have := fig8SmRTSer_bits_arm0_some_le_of_lct w t? hep hPt hlc'; omega

theorem fig8TightDFArm1_of_fsRecvMsgOK {ℓ w n ep i : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {msg? : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 192) (hm : ∀ m, msg? = some m → FsRecvMsgOK ℓ n Pt m) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr (ep, (i, msg?))))))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  rw [fig8SmRTSer_bits_arm1_accepted_eq_fsRr]
  have := encode_nat_len_le_124 hep; have := encode_nat_len_le_of_lt_pow hi
  cases msg? with
  | none =>
      change (BitCodec.encode ep).length + (true :: true :: (BitCodec.encode i ++ [false])).length ≤ _
      simp only [List.length_cons, List.length_append, List.length_nil]; omega
  | some m =>
      have : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := hm m rfl
      change (BitCodec.encode ep).length + (true :: true :: (BitCodec.encode i ++ (true :: BitCodec.encode (lpubOfV m.1, m.2)))).length ≤ _
      simp only [List.length_cons, List.length_append]; omega

theorem fig8TightDFArm2_fs {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {p : Bool} {rk : BitVec 256} {vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {γv : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {cur? : Option Pt} {tc : ℕ}
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 4096)
    (htcBound : tc ≤ 2 * q + 6) (htc60 : tc < 2 ^ 60)
    (hNat : ∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) → ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60)
    (hSkSum : ((List.range (tc + 1)).map fun k => match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ (q + 2) * 50000) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))))).length ≤
      2 ^ 28 * (q + 2) := by
  rw [fig8SmRTSer_bits_arm2_some_eq]
  have hvr : (BitCodec.encode ((List.range (tc + 1)).map vrTbl |>.map (Option.map fsRecvStOfV))).length ≤
      1 + 383 * (tc + 1) + 381 * ((List.range (tc + 1)).map fun k => match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum :=
    encode_vrTbl_len_le_of_skippedSum (ℓ := ℓ) (Pt := Pt) vrTbl tc hNat
  have hcka := (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num : _ ≤ 513)
  have hcur := encode_opt_pt_len_le hPt cur?; have htcLen := encode_nat_len_le_124 htc60
  have h1 : 383 * (tc + 1) ≤ 383 * (2 * q + 7) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 381 * ((List.range (tc + 1)).map fun k => match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
      381 * ((q + 2) * 50000) := Nat.mul_le_mul_left _ hSkSum
  omega

theorem fig8DFTightOut_adaptRDF {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote)
    (h0 : ∀ x ct?, tq = .inl (.inl (.inl (.inl (.inl x)))) → r₂ = .inl (.inl (.inl (.inl (.inl ct?)))) → Fig8DFTightOut w n q (.inl ct?))
    (h1 : ∀ x ct?, tq = .inl (.inl (.inl (.inl (.inr x)))) → r₂ = .inl (.inl (.inl (.inl (.inr ct?)))) → Fig8DFTightOut w n q (.inl ct?))
    (h2 : ∀ x rr?, tq = .inl (.inl (.inl (.inr x))) → r₂ = .inl (.inl (.inl (.inr rr?))) → Fig8DFTightOut w n q (.inr (.inl rr?)))
    (h3 : ∀ x rr?, tq = .inl (.inl (.inr x)) → r₂ = .inl (.inl (.inr rr?)) → Fig8DFTightOut w n q (.inr (.inl rr?)))
    (h4 : ∀ x st?, tq = .inl (.inr x) → r₂ = .inl (.inr st?) → Fig8DFTightOut w n q (.inr (.inr st?)))
    (h5 : ∀ x rr?, tq = .inr x → r₂ = .inr rr? → Fig8DFTightOut w n q (.inr (.inl rr?))) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤
      sessFig8DFAnsCap ℓ q n tq := by
  rcases tq with (((((x0 | x1) | x2) | x3) | x4) | x5)
  · rcases r₂ with (((((c | _) | _) | _) | _) | _); · exact h0 x0 c rfl rfl
    all_goals exact fig8TightDFArm0_none (q := q) (n := n) _
  · rcases r₂ with (((((_ | c) | _) | _) | _) | _); · exact fig8TightDFArm0_none (q := q) (n := n) _
    · exact h1 x1 c rfl rfl
    all_goals exact fig8TightDFArm0_none (q := q) (n := n) _
  · rcases r₂ with (((((_ | _) | c) | _) | _) | _)
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact h2 x2 c rfl rfl
    all_goals exact fig8TightDFArm1_none (q := q) (n := n) _
  · rcases r₂ with (((((_ | _) | _) | c) | _) | _)
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact h3 x3 c rfl rfl
    all_goals exact fig8TightDFArm1_none (q := q) (n := n) _
  · rcases r₂ with (((((_ | _) | _) | _) | c) | _)
    · exact fig8TightDFArm2_none (q := q) (n := n) _
    · exact fig8TightDFArm2_none (q := q) (n := n) _
    · exact fig8TightDFArm2_none (q := q) (n := n) _
    · exact fig8TightDFArm2_none (q := q) (n := n) _
    · exact h4 x4 c rfl rfl
    · exact fig8TightDFArm2_none (q := q) (n := n) _
  · rcases r₂ with (((((_ | _) | _) | _) | _) | c)
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact fig8TightDFArm1_none (q := q) (n := n) _
    · exact h5 x5 c rfl rfl

theorem fig8AdaptRDF_ansCap {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (tq : (Fig8DFG Pt ℓ).Domain) (r : (fig8SrcRDFT ℓ Pt).denote)
    (htr : ∀ ct?, r = .inl (.inl (.inl (.inl (.inl (some ct?))))) → ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some ct?))).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hch : ∀ ct?, r = .inl (.inl (.inl (.inl (.inr (some ct?))))) → ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl (some ct?))).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hdl : ∀ rr?, r = .inl (.inl (.inl (.inr (some rr?)))) → ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr?)))).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hij : ∀ rr?, r = .inl (.inl (.inr (some rr?))) → ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr?)))).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hcr : ∀ st, r = .inl (.inr (some st)) → ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st)))).length ≤ 2 ^ 28 * (q + 2))
    (hdf : ∀ rr?, r = .inr (some rr?) → ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr?)))).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc tq))).length ≤ sessFig8DFAnsCap ℓ q n tq :=
  fig8DFTightOut_adaptRDF tq r
    (fun _ ct? _ hr => by cases ct? with | none => exact fig8DFTightOut_arm0_none | some c => exact htr c hr)
    (fun _ ct? _ hr => by cases ct? with | none => exact fig8DFTightOut_arm0_none | some c => exact hch c hr)
    (fun _ rr? _ hr => by cases rr? with | none => exact fig8DFTightOut_arm1_none | some c => exact hdl c hr)
    (fun _ rr? _ hr => by cases rr? with | none => exact fig8DFTightOut_arm1_none | some c => exact hij c hr)
    (fun _ st? _ hr => by cases st? with | none => exact fig8DFTightOut_arm2_none | some c => exact hcr c hr)
    (fun _ rr? _ hr => by cases rr? with | none => exact fig8DFTightOut_arm1_none | some c => exact hdf c hr)

theorem valFitsW_qenc_of_sessFig8DFQPred {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hQMax : Fits w (sessQueryMaxF8 ℓ n))
    (tq : (Fig8DFG Pt ℓ).Domain) (htq : sessFig8DFQPred ℓ n tq) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc tq) :=
  let ⟨hnf, hlen⟩ := outerDFQinOf_hQin tq (sessFig8DFQPred_to_outerDFQinOf hWin htq)
  valFitsW_qenc_of_natFieldsFit_and_fits tq hnf (lt_of_le_of_lt hlen hQMax)

theorem sessChalQDomWhere_fs_cs {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) (.inr (.inr .cs)) () := by
  dsimp only [sessChalQDomWhere, fsaeadHeaderWireBij, fsHdrToQ, sessFsQPred, fsQueryFit, fsNatFit60]
  change 4 ≤ sessQueryMaxFs ℓ n ∧ 4 ≤ sessQueryMaxFs ℓ n ∧ True
  refine ⟨?_, ?_, trivial⟩ <;> (dsimp only [sessQueryMaxFs]; omega)

theorem sessChalQDomWhere_fs_cr {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) (.inr (.inr .cr)) () := by
  dsimp only [sessChalQDomWhere, fsaeadHeaderWireBij, fsHdrToQ, sessFsQPred, fsQueryFit, fsNatFit60]
  change 3 ≤ sessQueryMaxFs ℓ n ∧ 3 ≤ sessQueryMaxFs ℓ n ∧ True
  refine ⟨?_, ?_, trivial⟩ <;> (dsimp only [sessQueryMaxFs]; omega)

theorem sessChalQDomWhere_fs_tr {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hdr : ℕ × Option Pt) (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)
    (hEp : hdr.1 < 2 ^ 60) (hm : FsSendMsgOK ℓ Pt m) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) (.inr (.inr .tr)) (hdr, m) := by
  rcases hdr with ⟨ep, t?⟩; rcases m with ⟨pv, pl⟩
  unfold FsSendMsgOK at hm; dsimp only at hEp hm
  change (false :: false :: false :: false :: false ::
      ((BitCodec.encode ep ++ BitCodec.encode t?) ++ BitCodec.encode (lpubOfV pv, pl))).length ≤ sessQueryMaxFs ℓ n ∧
    ((false :: false :: false :: false :: false ::
      ((BitCodec.encode ep ++ BitCodec.encode t?) ++ BitCodec.encode (lpubOfV pv, pl))).length ≤ sessSendMaxFs ℓ ∧ ep < 2 ^ 60)
  simp only [List.length_cons, List.length_append]
  have := encode_nat_len_le_124 hEp; have := encode_opt_pt_len_le hPt t?
  dsimp only [sessQueryMaxFs, sessSendMaxFs, sessSendMaxF8, Computational.Proofs.WordRAM.Session.LinkSlices.sessSendMaxF8] at hm ⊢
  exact ⟨by omega, by omega, hEp⟩

theorem sessChalQDomWhere_fs_dl {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hdr : ℕ × Option Pt) (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) (hEp : hdr.1 < 2 ^ 60) (hIdx : ct.1 < 2 ^ 60)
    (hLen : (BitCodec.encode (hdr, lctOfV (ℓ := ℓ) (Pt := Pt) ct)).length ≤ sessQueryMaxF8 ℓ n) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) (.inr (.inr .dl)) (hdr, ct) := by
  change (false :: true :: BitCodec.encode (hdr, lctOfV ct)).length ≤ sessQueryMaxFs ℓ n ∧
    ((false :: true :: BitCodec.encode (hdr, lctOfV ct)).length ≤ sessQueryMaxFs ℓ n ∧ hdr.1 < 2 ^ 60 ∧ ct.1 < 2 ^ 60)
  simp only [List.length_cons]; dsimp only [sessQueryMaxFs, sessQueryMaxF8] at hLen ⊢
  exact ⟨by omega, by omega, hEp, hIdx⟩

theorem sessChalQDomWhere_fs_ij {ℓ n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hdr : ℕ × Option Pt) (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) (hEp : hdr.1 < 2 ^ 60) (hIdx : ct.1 < 2 ^ 60)
    (hLen : (BitCodec.encode (hdr, lctOfV (ℓ := ℓ) (Pt := Pt) ct)).length ≤ sessQueryMaxF8 ℓ n) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n) (.inr (.inr .ij)) (hdr, ct) := by
  change (true :: BitCodec.encode (hdr, lctOfV ct)).length ≤ sessQueryMaxFs ℓ n ∧
    ((true :: BitCodec.encode (hdr, lctOfV ct)).length ≤ sessQueryMaxFs ℓ n ∧ hdr.1 < 2 ^ 60 ∧ ct.1 < 2 ^ 60)
  simp only [List.length_cons]; dsimp only [sessQueryMaxFs, sessQueryMaxF8] at hLen ⊢
  exact ⟨by omega, by omega, hEp, hIdx⟩

theorem sessFig8DFQPred_tr_msgOK {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {p : Party} {pub : LibsignalMsgPublicPart} {msg : Plain ℓ} {rOpt : Option (BitVec 256)}
    (hq : sessFig8DFQPred (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (.inl (p, (pub, msg), rOpt))))))) :
    FsSendMsgOK ℓ Pt (lpubV (ℓ := ℓ) (Pt := Pt) pub, msg) := by
  have h1 := hq.1; dsimp only [fig8DFQueryFit] at h1
  change (false :: false :: false :: false :: false ::
    (BitCodec.encode p ++ (BitCodec.encode (pub, msg) ++ BitCodec.encode rOpt))).length ≤ _ at h1
  simp only [List.length_cons, List.length_append] at h1
  unfold FsSendMsgOK; rw [lpubOfV_lpubV]
  dsimp only [sessSendMaxF8, Computational.Proofs.WordRAM.Session.LinkSlices.sessSendMaxF8] at h1 ⊢; omega

theorem sessFig8DFQPred_dl_ct {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {p : Party} {c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32)}
    (hq : sessFig8DFQPred ℓ n (.inl (.inl (.inl (.inr (p, c)))))) :
    c.1.1 < 2 ^ 60 ∧ (lctV (ℓ := ℓ) (Pt := Pt) c.2).1 < 2 ^ 60 ∧
    (BitCodec.encode ((c.1.1, c.1.2), lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c.2))).length ≤ sessQueryMaxF8 ℓ n := by
  obtain ⟨h1, hEp, hIdx⟩ := hq; dsimp only [fig8DFQueryFit] at h1; rcases c with ⟨⟨ep, t?⟩, c2⟩
  change (false :: false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode ((ep, t?), c2))).length ≤ _ at h1
  simp only [List.length_cons, List.length_append] at h1; dsimp only; rw [lctOfV_lctV]; exact ⟨hEp, hIdx, by omega⟩

theorem sessFig8DFQPred_ij_ct {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {p : Party} {c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32)}
    (hq : sessFig8DFQPred ℓ n (.inl (.inl (.inr (p, c))))) :
    c.1.1 < 2 ^ 60 ∧ (lctV (ℓ := ℓ) (Pt := Pt) c.2).1 < 2 ^ 60 ∧
    (BitCodec.encode ((c.1.1, c.1.2), lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c.2))).length ≤ sessQueryMaxF8 ℓ n := by
  obtain ⟨h1, hEp, hIdx⟩ := hq; dsimp only [fig8DFQueryFit] at h1; rcases c with ⟨⟨ep, t?⟩, c2⟩
  change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode ((ep, t?), c2))).length ≤ _ at h1
  simp only [List.length_cons, List.length_append] at h1; dsimp only; rw [lctOfV_lctV]; exact ⟨hEp, hIdx, by omega⟩

theorem sessFig8DFQPred_df_cts {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {p : Party} {c0 c1 : Header Pt × (ℕ × LibsignalCiphertextWithSalt32)}
    (hq : sessFig8DFQPred ℓ n (.inr (p, c0, c1))) :
    (c0.1.1 < 2 ^ 60 ∧ (lctV (ℓ := ℓ) (Pt := Pt) c0.2).1 < 2 ^ 60 ∧
      (BitCodec.encode ((c0.1.1, c0.1.2), lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c0.2))).length ≤ sessQueryMaxF8 ℓ n) ∧
    (c1.1.1 < 2 ^ 60 ∧ (lctV (ℓ := ℓ) (Pt := Pt) c1.2).1 < 2 ^ 60 ∧
      (BitCodec.encode ((c1.1.1, c1.1.2), lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c1.2))).length ≤ sessQueryMaxF8 ℓ n) := by
  obtain ⟨h1, ⟨hEp0, hIdx0⟩, ⟨hEp1, hIdx1⟩⟩ := hq; dsimp only [fig8DFQueryFit] at h1
  rcases c0 with ⟨⟨ep0, t0?⟩, c02⟩; rcases c1 with ⟨⟨ep1, t1?⟩, c12⟩
  change (true :: (BitCodec.encode p ++ (BitCodec.encode ((ep0, t0?), c02) ++ BitCodec.encode ((ep1, t1?), c12)))).length ≤ _ at h1
  simp only [List.length_cons, List.length_append] at h1; dsimp only; rw [lctOfV_lctV, lctOfV_lctV]
  exact ⟨⟨hEp0, hIdx0, by omega⟩, ⟨hEp1, hIdx1, by omega⟩⟩

end TightCapsAndFsQDom

/-! ## §4. Static `IdOuterDFTightExtra` & `DynSinglePair` / `elimDynRed` Transfers -/

section IdOuterDFTransfers

private theorem dummyRed_re_props {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    (J : Iface (atomicSig ℓ Pt) T) (Ans : AnsPred J) (Q_dom : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (cI : Comp O J [.unit] (.prod .unit .unit))
    (cH : Comp O J [.unit, (fig8SmCodecDF ℓ Pt).Q] (.prod (fig8SmCodecDF ℓ Pt).R .unit))
    (cF : Comp O J [.unit, .bool] .bool)
    (hcI : cI = .ret (.pair .unit .unit)) (hcH : cH = .ret (.pair (.inl .none) .unit))
    (hcF : cF = .ret (.bool false)) :
    ∃ ReachExtra : ℕ → Unit → Prop,
      (∀ v ∈ gsupp J Ans (wireEval cI (.cons () .nil)), ReachExtra q v.2) ∧
      (∀ k tq (s : Unit), k < q → sessFig8DFQPred ℓ n tq → ReachExtra (k + 1) s →
        ∀ v ∈ gsupp J Ans (wireEval cH (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧ ReachExtra k v.2) ∧
      WireQDom J Ans Q_dom (wireEval cI (.cons () .nil)) ∧
      (∀ k tq (s : Unit), k < q → sessFig8DFQPred ℓ n tq → ReachExtra (k + 1) s →
        WireQDom J Ans Q_dom (wireEval cH (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)))) ∧
      (∀ k (s : Unit) b, k ≤ q → ReachExtra k s → WireQDom J Ans Q_dom (wireEval cF (.cons s (.cons b .nil)))) := by
  subst hcI; subst hcH; subst hcF
  refine ⟨fun _ _ => True, fun _ _ => trivial, fun _ tq _ _ _ _ v hv => ?_,
    wireQDom_pure J _, fun _ _ _ _ _ _ => wireQDom_pure J _, fun _ _ _ _ _ => wireQDom_pure J _⟩
  cases mem_gsupp_pure hv; exact ⟨fig8TightDFArm0_none tq, trivial⟩

attribute [local irreducible] sessReSampFn WireQDom gsupp

/-- Static `.unit`-input counterpart of `DynOuterDFTightExtra` stated directly over `R₀.σ` and
`liftReC` so concrete `R₀` ASTs never reduce through `reSampR`. -/
structure IdOuterDFTightExtra {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool) : Prop where
  extra :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let Q_dom := sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI n_out qPredOut
    ∃ ReachExtra : ℕ → R₀.σ.denote → Prop,
      (∀ v ∈ gsupp J_re Ans (wireEval (liftReC C K Dh encPt encT decT lam I hw0 R₀.init) (.cons () .nil)), ReachExtra q v.2) ∧
      (∀ k tq (s : R₀.σ.denote), k < q → sessFig8DFQPred ℓ n tq → ReachExtra (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval (liftReC C K Dh encPt encT decT lam I hw0 R₀.handle)
            (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧ ReachExtra k v.2) ∧
      WireQDom J_re Ans Q_dom (wireEval (liftReC C K Dh encPt encT decT lam I hw0 R₀.init) (.cons () .nil)) ∧
      (∀ k tq (s : R₀.σ.denote), k < q → sessFig8DFQPred ℓ n tq → ReachExtra (k + 1) s →
        WireQDom J_re Ans Q_dom (wireEval (liftReC C K Dh encPt encT decT lam I hw0 R₀.handle)
            (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)))) ∧
      (∀ k (s : R₀.σ.denote) b, k ≤ q → ReachExtra k s →
        WireQDom J_re Ans Q_dom (wireEval (liftReC C K Dh encPt encT decT lam I hw0 R₀.finish) (.cons s (.cons b .nil))))

theorem IdOuterDFTightExtra.of_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {hWin : RAMWordWindow w} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    {n_out : ℕ} {qPredOut : W.Domain → Prop}
    {R₁ R₂ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    (hEq : R₁ = R₂)
    (h₂ : IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans n_out qPredOut R₂) :
    IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans n_out qPredOut R₁ := hEq ▸ h₂

section IdOuterDFComb

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
variable (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
variable (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
variable {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
variable (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
  (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
variable (n_out : ℕ) (qPredOut : W.Domain → Prop)

set_option quotPrecheck false in
local notation "DFRed" => CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
  (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool
local notation "IdEx" => IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans n_out qPredOut
local notation "ChalQ" => sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI n_out qPredOut
local notation "LReC" => liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)

theorem IdOuterDFTightExtra.of_stateless (R_id : DFRed)
    (hInitNoQ : QueriesIn (fun _ => False) R_id.init) (hFinNoQ : QueriesIn (fun _ => False) R_id.finish)
    (hHandleG : ∀ tq, sessFig8DFQPred ℓ n tq →
      GsuppQDom Ans ChalQ (fun ρ => envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc tq) (LReC R_id.handle)
        (fun _ v => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq)) :
    IdEx R_id :=
  ⟨⟨fun _ _ => True, fun _ _ => trivial,
    fun _ tq s _ htq _ v hv => ⟨((hHandleG tq htq) (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) rfl).2 v hv, trivial⟩,
    (liftReC_gsuppQDom_of_noQuery (n_out := n_out) hI (pos_of_ramWordWindow hWin) Ans qPredOut (fun _ => True) R_id.init hInitNoQ (.cons () .nil) trivial).1,
    fun _ tq s _ htq _ => ((hHandleG tq htq) (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) rfl).1,
    fun _ s b _ _ => (liftReC_gsuppQDom_of_noQuery (n_out := n_out) hI (pos_of_ramWordWindow hWin) Ans qPredOut (fun _ => True) R_id.finish hFinNoQ (.cons s (.cons b .nil)) trivial).1⟩⟩

theorem IdOuterDFTightExtra.of_dummyRed_inlNone : IdEx (dummyRed .unit (.inl .none) (.bool false)) :=
  ⟨dummyRed_re_props _ Ans _ _ _ _ rfl rfl rfl⟩

theorem IdOuterDFTightExtra.of_dummyFig8SmDFRed : IdEx (dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp I)) :=
  IdOuterDFTightExtra.of_dummyRed_inlNone hWin C K Dh encPt encT decT lam hI Ans n_out qPredOut

theorem IdOuterDFTightExtra.guardRed (P : Prop) [Decidable P] (R : DFRed) (hPos : P → IdEx R) :
    IdEx (ReductionDsl.MacroLift.guardRed P R .unit (.inl .none) (.bool false)) := by
  by_cases hp : P
  · exact IdOuterDFTightExtra.of_eq (guardRed_pos hp R .unit (.inl .none) (.bool false)) (hPos hp)
  · exact IdOuterDFTightExtra.of_eq (by dsimp only [ReductionDsl.MacroLift.guardRed]; simp only [hp, ↓reduceIte])
      (IdOuterDFTightExtra.of_dummyRed_inlNone hWin C K Dh encPt encT decT lam hI Ans n_out qPredOut)

theorem IdOuterDFTightExtra.clampDFRed (qepMax : ℕ) (F : Option ℕ → ℕ → DFRed) (tL : Option ℕ) (t : ℕ)
    (hAct : t < qepMax + 2 → IdEx (F tL t)) :
    IdEx (SessionCostedHalt.clampDFRed qepMax F (dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp I)) tL t) := by
  dsimp only [SessionCostedHalt.clampDFRed]; split_ifs with hlt
  · exact hAct hlt
  · exact IdOuterDFTightExtra.of_dummyFig8SmDFRed hWin C K Dh encPt encT decT lam hI Ans n_out qPredOut

theorem IdOuterDFTightExtra.of_sessOK_and_qDom (R_id : DFRed)
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (Reach : ℕ → R_id.σ.denote → Prop) {xDI xDS : ℕ}
    (hReachVal : ∀ k s, k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) R_id.σ s)
    (hQinVal : ∀ tq, sessFig8DFQPred ℓ n tq → ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc tq))
    (hInit : SessOK w (aEnc ℓ Pt) Ans Wd (fun _ => True) (LReC R_id.init) (fun _ v => Reach q v.2) xDI)
    (hStep : ∀ k tq, k < q → sessFig8DFQPred ℓ n tq →
      SessOK w (aEnc ℓ Pt) Ans Wd (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc tq)
        (LReC R_id.handle)
        (fun _ v => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧ Reach k v.2) xDS)
    (hQDInit : WireQDom _ Ans ChalQ (wireEval (LReC R_id.init) (.cons () .nil)))
    (hQDStep : ∀ k tq s, k < q → sessFig8DFQPred ℓ n tq → Reach (k + 1) s →
      WireQDom _ Ans ChalQ (wireEval (LReC R_id.handle) (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))))
    (hQDFin : ∀ k s b, k ≤ q → Reach k s → WireQDom _ Ans ChalQ (wireEval (LReC R_id.finish) (.cons s (.cons b .nil)))) :
    IdEx R_id :=
  ⟨⟨Reach, fun v hv => hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv,
    fun k tq s hk htq hs v hv =>
      (hStep k tq hk htq).post (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))
        ⟨hs, rfl⟩ ⟨hReachVal (k + 1) s (Nat.succ_le_of_lt hk) hs, hQinVal tq htq, trivial⟩ v hv,
    hQDInit, hQDStep, hQDFin⟩⟩

end IdOuterDFComb

private theorem dynSinglePair_wireEval_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool} (hp : DynSinglePair idA idB R_def R_id) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_id))
    ∃ hσ : (dynFig8SingleRed R_def).σ = R_id.σ,
      (dynFig8SingleRed R_def).handle = hσ ▸ R_id.handle ∧
      (dynFig8SingleRed R_def).finish = hσ ▸ R_id.finish ∧
      HEq (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil)) (wireEval R_id_re.init (.cons () .nil)) := by
  intro f R_dyn_re R_id_re
  cases hp with
  | splitTail σ tail hdl fin =>
      let tail_re := liftReC C K Dh encPt encT decT lam I hw0 tail
      let eA : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [.unit] IdKey :=
        inlOpsE (inlOpsE (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA))
      let eB : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [.unit] IdKey :=
        inlOpsE (inlOpsE (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB))
      refine ⟨rfl, rfl, rfl, heq_of_eq ?_⟩
      change wireEval (.bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit)
        (liftReC C K Dh encPt encT decT lam I hw0 (tail.renameM (auxTailRen (c := dynInTy .unit))))))
        (.cons ((idA, idB), ()) .nil) =
        wireEval (.bind (.ret (.pair .unit (.pair eA eB))) tail_re) (.cons () .nil)
      rw [liftReC_renameM C K Dh encPt encT decT lam I hw0 (auxTailRen (c := dynInTy .unit)) tail]
      simp only [wireEval, Expr.eval, Expr.v0, eA, eB, inlOpsE_eval, idKeyLitExpr_eval, pure_bind]
      exact wireEval_renameM tail_re (auxTailRen (c := dynInTy .unit))
        (.cons ((), (idA, idB)) (.cons () .nil)) (.cons () (.cons ((), (idA, idB)) (.cons ((idA, idB), ()) .nil)))
        (fun _ v => by rcases v with _ | ⟨_ | v⟩ <;> [rfl; rfl; nomatch v])
  | dummyRet hdl fin _ _ =>
      let c_dyn_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) [dynInTy .unit] (.prod .unit .unit) :=
        .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit))
      let c_id_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) [.unit] (.prod .unit .unit) :=
        .ret (.pair .unit .unit)
      refine ⟨rfl, rfl, rfl, heq_of_eq ?_⟩
      change wireEval c_dyn_re (.cons ((idA, idB), ()) .nil) = wireEval c_id_re (.cons () .nil)
      dsimp only [c_dyn_re, c_id_re, wireEval, Expr.eval, Expr.v0]; rw [pure_bind]

/-- Zero-walk `IdOuterDFTightExtra → DynOuterDFTightExtra` transfer across `dynFig8SingleRed`. -/
theorem DynSinglePair.to_dynOuterDFTightExtra {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    {R_def : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    {R_id : IdentityKey → IdentityKey →
      CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    (hp : ∀ idA idB, DynSinglePair idA idB R_def (R_id idA idB))
    (hId : ∀ idA idB, IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
        hI Ans n_out qPredOut (R_id idA idB)) :
    DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      hI Ans n_out qPredOut (dynFig8SingleRed R_def) := by
  refine ⟨fun idA idB => ?_⟩
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
  let Q_dom := sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI n_out qPredOut
  obtain ⟨hσ, hHdl, hFin, hWireInit⟩ := dynSinglePair_wireEval_eq hw0 (W := W) (K := K) (decT := decT) (hp idA idB)
  have hIdEx := (hId idA idB).extra
  rcases hRid : R_id idA idB with ⟨σ_id, init_id, hdl_id, fin_id⟩
  revert hσ hHdl hFin hWireInit hIdEx; rw [hRid]; intro hσ hHdl hFin hWireInit hIdEx
  dsimp only at hσ hHdl hFin; let R_dyn := dynFig8SingleRed R_def; cases hσ
  have hWI := eq_of_heq hWireInit
  have hHdlRe : (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))).handle =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).handle := by
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]; rw [hHdl]
  have hFinRe : (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))).finish =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).finish := by
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]; rw [hFin]
  obtain ⟨ReachExtra, hRI, hRS, hQDI, hQDS, hQDF⟩ := hIdEx
  exact ⟨ReachExtra, fun v hv => hRI v (mem_gsupp_of_eq J_re Ans hWI hv),
    fun k tq s hk htq hs v hv => by rw [hHdlRe] at hv; exact hRS k tq s hk htq hs v hv,
    wireQDom_of_eq J_re Ans Q_dom hWI hQDI,
    fun k tq s hk htq hs => by rw [hHdlRe]; exact hQDS k tq s hk htq hs,
    fun k s b hk hs => by rw [hFinRe]; exact hQDF k s b hk hs⟩

private def inlOpsExtE {ℓ : ℕ} {Pt : Type} {O₁ O₂ : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (dynExtOps O₁) Γ t → Expr (dynExtOps (Ops.sum O₁ O₂)) Γ t
  | _, _, .var v => .var v | _, _, .unit => .unit | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n | _, _, .none => .none | _, _, .nil => .nil
  | _, _, .mulK k a => .mulK k (inlOpsExtE a) | _, _, .divK k a => .divK k (inlOpsExtE a)
  | _, _, .modK k a => .modK k (inlOpsExtE a) | _, _, .not a => .not (inlOpsExtE a)
  | _, _, .fst a => .fst (inlOpsExtE a) | _, _, .snd a => .snd (inlOpsExtE a)
  | _, _, .inl a => .inl (inlOpsExtE a) | _, _, .inr a => .inr (inlOpsExtE a)
  | _, _, .some a => .some (inlOpsExtE a) | _, _, .len a => .len (inlOpsExtE a) | _, _, .tconst a => .tconst (inlOpsExtE a)
  | _, _, .add a b => .add (inlOpsExtE a) (inlOpsExtE b) | _, _, .sub a b => .sub (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .lt a b => .lt (inlOpsExtE a) (inlOpsExtE b) | _, _, .eqN a b => .eqN (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .and a b => .and (inlOpsExtE a) (inlOpsExtE b) | _, _, .pair a b => .pair (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .cons a b => .cons (inlOpsExtE a) (inlOpsExtE b) | _, _, .take a b => .take (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .appendL K a b => .appendL K (inlOpsExtE a) (inlOpsExtE b) | _, _, .tget a b => .tget (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .letE a b => .letE (inlOpsExtE a) (inlOpsExtE b) | _, _, .ite c a b => .ite (inlOpsExtE c) (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .caseOpt c a b => .caseOpt (inlOpsExtE c) (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .caseSum c a b => .caseSum (inlOpsExtE c) (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .tset c a b => .tset (inlOpsExtE c) (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .findB K l p => .findB K (inlOpsExtE l) (inlOpsExtE p) | _, _, .anyB K l p => .anyB K (inlOpsExtE l) (inlOpsExtE p)
  | _, _, .mapB K l f => .mapB K (inlOpsExtE l) (inlOpsExtE f)
  | _, _, .foldrB K l z f => .foldrB K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtE f)
  | _, _, .op (Sum.inl o) a => @Expr.op _ (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inl (Sum.inl o)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.idKey isB)) a => @Expr.op _ (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.idKey isB)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.lIds66 odd)) a => @Expr.op _ (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.lIds66 odd)) (inlOpsExtE a)

private def inlOpsExtC {ℓ : ℕ} {Pt : Type} {O₁ O₂ : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (dynExtOps O₁) I Γ t → Comp (dynExtOps (Ops.sum O₁ O₂)) I Γ t
  | _, _, .ret e => .ret (inlOpsExtE e) | _, _, .sample s e => .sample s (inlOpsExtE e)
  | _, _, .query g e => .query g (inlOpsExtE e) | _, _, .bind c k => .bind (inlOpsExtC c) (inlOpsExtC k)
  | _, _, .ite b c d => .ite (inlOpsExtE b) (inlOpsExtC c) (inlOpsExtC d)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsExtE e) (inlOpsExtC n) (inlOpsExtC s)
  | _, _, .caseSum e l r => .caseSum (inlOpsExtE e) (inlOpsExtC l) (inlOpsExtC r)
  | _, _, .iter n e b => .iter n (inlOpsExtE e) (inlOpsExtC b)
  | _, _, .findM K l p => .findM K (inlOpsExtE l) (inlOpsExtC p) | _, _, .anyM K l p => .anyM K (inlOpsExtE l) (inlOpsExtC p)
  | _, _, .mapM K l f => .mapM K (inlOpsExtE l) (inlOpsExtC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K (inlOpsExtE l) (inlOpsExtC p) (inlOpsExtE mk)
  | _, _, .foldM K l z f => .foldM K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtC f)

section TagFwdAux

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
variable {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

private def extPtSampFn {I₀ : Iface (atomicSig ℓ Pt) T} {J : Iface (atomicSig ℓ Pt) T'}
    (f : SampFn (withBaseSmp J)) : SampFn (withAtomicSmp I₀)
  | .bool, x => f .bool x | .index n, x => f (.index n) x
  | .base .bv128, x => f (.base .bv128) x | .base .bv256, x => f (.base .bv256) x
  | .base .bv512, x => f (.base .bv512) x | .base .pt, x => (atomicSamplers ℓ Pt).samp (.base .pt) x

private def reSampStbl {S : Sig} {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') : SampQTbl (reSampI I f) T' :=
  fun s => match stbl s with | none => none | some sq => some { q := sq.q, dec := sq.dec }

private theorem isSome_reSampStbl {S : Sig} {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') (s : I.smp.Samp) :
    (reSampStbl f stbl s).isSome = (stbl s).isSome := by dsimp only [reSampStbl]; cases stbl s <;> rfl

private def toLiftF {I₀ : Iface (atomicSig ℓ Pt) T} (fPt : SampFn (withAtomicSmp I₀))
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T') :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t →
    Comp O (withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (toLiftF fPt Emb tbl stbl c) (toLiftF fPt Emb tbl stbl k)
  | _, _, .ite b c d => .ite b (toLiftF fPt Emb tbl stbl c) (toLiftF fPt Emb tbl stbl d)
  | _, _, .caseOpt e n s => .caseOpt e (toLiftF fPt Emb tbl stbl n) (toLiftF fPt Emb tbl stbl s)
  | _, _, .caseSum e l r => .caseSum e (toLiftF fPt Emb tbl stbl l) (toLiftF fPt Emb tbl stbl r)
  | _, _, .sample s e => .sample (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) s e
  | _, _, .query (Sum.inl g) e => .query (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) (Sum.inl g) e
  | _, _, .query (Sum.inr (Sum.inl ⟨s, hs⟩)) e =>
      .query (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl))
        (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl fPt stbl s).trans hs⟩)) e
  | _, _, .query (Sum.inr (Sum.inr g)) e => .query (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) (Sum.inr (Sum.inr g)) e
  | _, _, .iter n e b => .iter n e (toLiftF fPt Emb tbl stbl b)
  | _, _, .findM K l p => .findM K l (toLiftF fPt Emb tbl stbl p)
  | _, _, .anyM K l p => .anyM K l (toLiftF fPt Emb tbl stbl p)
  | _, _, .mapM K l g => .mapM K l (toLiftF fPt Emb tbl stbl g)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (toLiftF fPt Emb tbl stbl p) mk
  | _, _, .foldM K l z g => .foldM K l z (toLiftF fPt Emb tbl stbl g)

private theorem toLiftF_renameM {I₀ : Iface (atomicSig ℓ Pt) T} (fPt : SampFn (withAtomicSmp I₀))
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T') :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty (atomicSig ℓ Pt)}
      (d : Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t),
      toLiftF fPt Emb tbl stbl (d.renameM ξ) = (toLiftF fPt Emb tbl stbl d).renameM ξ := by
  intro Γ Δ ξ t d; induction d generalizing Δ with
  | sample _ _ => rfl
  | query qg _ => rcases qg with _ | (⟨_, _⟩ | _) <;> rfl
  | _ => simp [Comp.renameM, toLiftF, *]

private theorem toLiftF_liftE {I₀ : Iface (atomicSig ℓ Pt) T} (fPt : SampFn (withAtomicSmp I₀))
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T') :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      toLiftF fPt Emb tbl stbl (liftE (withAtomicSmp I₀) Emb tbl stbl e) =
        liftE (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih => dsimp only [liftE]; split_ifs <;> [ (dsimp only [toLiftF]; rw [ih]; rfl) ; (unfold guardQ; split_ifs <;> simp [toLiftF, ih]) ]
  | _ => dsimp only [liftE, guardQ]; split_ifs <;> simp [toLiftF, Comp.wk1, Comp.wk2, toLiftF_renameM, *]

private theorem toLiftF_liftC {I₀ : Iface (atomicSig ℓ Pt) T} (fPt : SampFn (withAtomicSmp I₀))
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T') :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O (withAtomicSmp I₀) Γ t),
      toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I₀) Emb tbl stbl c) =
        liftC (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) (reSampC fPt c) := by
  intro Γ t c; induction c with
  | ret e => exact toLiftF_liftE fPt Emb tbl stbl e
  | sample s e =>
      dsimp only [reSampC, liftC, guardQ]
      have hEq := isSome_reSampStbl fPt stbl s
      by_cases hs : (stbl s).isSome = true
      · erw [dite_eq_left hs, dite_eq_left (hEq.trans hs)]
        by_cases hq : qFree tbl e = true <;> [ (erw [ite_eq_left hq, ite_eq_left hq]; rfl) ; (erw [ite_eq_right hq, ite_eq_right hq]; simp only [toLiftF, toLiftF_liftE]; rfl) ]
      · erw [dite_eq_right hs, dite_eq_right (by rwa [hEq])]
        by_cases hq : qFree tbl e = true <;> [ (erw [ite_eq_left hq, ite_eq_left hq]; rfl) ; (erw [ite_eq_right hq, ite_eq_right hq]; simp only [toLiftF, toLiftF_liftE]; rfl) ]
  | query g e =>
      dsimp only [reSampC, liftC, guardQ]
      by_cases hq : qFree tbl e = true <;> [ (erw [ite_eq_left hq, ite_eq_left hq]; rfl) ; (erw [ite_eq_right hq, ite_eq_right hq]; simp only [toLiftF, toLiftF_liftE]; rfl) ]
  | bind _ _ _ _ => simp [reSampC, liftC, toLiftF, *]
  | _ => dsimp only [reSampC, liftC, guardQ]; split_ifs <;> simp [toLiftF, Comp.wk1, toLiftF_liftE, toLiftF_renameM, *]

private def tagFwd {I₀ : Iface (atomicSig ℓ Pt) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
    {stbl : SampQTbl (withAtomicSmp I₀) T'} (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :
    QueryImpl (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
        (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)))
      (OracleComp (unifSpec + wireSpec (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))) :=
  let J := reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f
  fun
  | Sum.inl u => liftM ((unifSpec + wireSpec J).query (Sum.inl u))
  | Sum.inr ⟨Sum.inl g, x⟩ => liftM ((unifSpec + wireSpec J).query (Sum.inr ⟨Sum.inl g, x⟩))
  | Sum.inr ⟨Sum.inr (Sum.inl ⟨s, hs⟩), x⟩ => liftM ((unifSpec + wireSpec J).query
      (Sum.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩), x⟩))
  | Sum.inr ⟨Sum.inr (Sum.inr g), x⟩ => liftM ((unifSpec + wireSpec J).query (Sum.inr ⟨Sum.inr (Sum.inr g), x⟩))

private theorem wireCoins_tagFwd {I₀ : Iface (atomicSig ℓ Pt) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
    {stbl : SampQTbl (withAtomicSmp I₀) T'} (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    {α : Type} (p : ProbComp α) :
    simulateQ (wireCoins (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)) p =
      simulateQ (tagFwd (O := O) f)
        (simulateQ (wireCoins (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
          (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))) p) := by
  rw [← QueryImpl.simulateQ_compose]; congr 1

private theorem wireEval_dropSamplePt_eq_tagFwd {I₀ : Iface (atomicSig ℓ Pt) T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} {stbl : SampQTbl (withAtomicSmp I₀) T'}
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
      (hd : noSamp isSamplePt d = true) (ρ : Env Γ),
      wireEval (reSampC f (dropSamplePtC d hd)) ρ =
        simulateQ (tagFwd f) (wireEval (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ) := by
  intro Γ t d; induction d with
  | ret _ => intros; simp [dropSamplePtC, reSampC, toLiftF, wireEval]
  | query g e =>
      intro _ ρ; rcases g with g | (⟨s, hs⟩ | g)
      · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
        exact (simulateQ_HasQuery_query (impl := tagFwd f) (Sum.inr ⟨Sum.inl g, e.eval ρ⟩)).symm
      · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
        exact (simulateQ_HasQuery_query (impl := tagFwd f)
          (Sum.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl _ stbl s).trans hs⟩), e.eval ρ⟩)).symm
      · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
        exact (simulateQ_HasQuery_query (impl := tagFwd f) (Sum.inr ⟨Sum.inr (Sum.inr g), e.eval ρ⟩)).symm
  | sample s _ => intro hd _; rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact wireCoins_tagFwd f _ | (solve | cases hd)
  | bind _ _ ihc ihk => intro _ ρ; simp only [dropSamplePtC, reSampC, toLiftF, wireEval, ihc _ ρ, simulateQ_bind]; exact bind_congr fun x => ihk _ (.cons x ρ)
  | ite _ _ _ ihc ihd => intro _ ρ; simp only [dropSamplePtC, reSampC, toLiftF, wireEval]; split_ifs <;> [exact ihc _ ρ; exact ihd _ ρ]
  | caseOpt e _ _ ihn ihs => intro _ ρ; simp only [dropSamplePtC, reSampC, toLiftF, wireEval]; cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ _]
  | caseSum e _ _ ihl ihr => intro _ ρ; simp only [dropSamplePtC, reSampC, toLiftF, wireEval]; cases e.eval ρ <;> [exact ihl _ _; exact ihr _ _]
  | iter n e _ ih =>
      intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]; generalize e.eval ρ = a
      induction n generalizing a with
      | zero => simp [ReductionDsl.iterM]
      | succ n ihN => simp only [ReductionDsl.iterM, ih hd (.cons a ρ), simulateQ_bind]; exact bind_congr (ihN hd)
  | findM K l _ ih =>
      intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [ReductionDsl.findML]
      | cons x xs ihX => simp only [ReductionDsl.findML, ih hd (.cons x ρ), simulateQ_bind]; exact bind_congr fun b => by cases b <;> simp [ihX]
  | anyM K l _ ih =>
      intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [ReductionDsl.anyML]
      | cons x xs ihX => simp only [ReductionDsl.anyML, ih hd (.cons x ρ), simulateQ_bind]; exact bind_congr fun b => by cases b <;> simp [ihX]
  | mapM K l _ ih =>
      intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [ReductionDsl.mapML]
      | cons x xs ihX => simp only [ReductionDsl.mapML, ih hd (.cons x ρ), simulateQ_bind]; exact bind_congr fun _ => by simp [ihX]
  | consumeFirstM K l _ mk ih =>
      intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [ReductionDsl.consumeFirstML]
      | cons x xs ihX =>
          simp only [ReductionDsl.consumeFirstML, ih hd (.cons x ρ), simulateQ_bind]
          exact bind_congr fun b => by cases b <;> [ (simp only [Bool.false_eq_true, ↓reduceIte, ihX, simulateQ_bind]; exact bind_congr fun _ => by simp); simp ]
  | foldM K l z _ ih =>
      intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]; generalize (l.eval ρ).take K = xs; generalize z.eval ρ = z0
      induction xs generalizing z0 with
      | nil => simp [ReductionDsl.foldML]
      | cons x xs ihX => simp only [ReductionDsl.foldML, ih hd (.cons x (.cons z0 ρ)), simulateQ_bind]; exact bind_congr ihX

end TagFwdAux

theorem wireEval_liftReC_elimDynComp_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t) (ρ : Env Γ) :
    let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
    wireEval (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp LiftF c))
        (appendEnv ρ (.cons (idA, idB) .nil)) =
      wireEval (liftReC C K Dh encPt encT decT lam I hw0 (instDynComp LiftF idA idB c)) ρ := by
  intro LiftF
  have hElimE : ∀ {Γ' t'} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ' t'),
      inlOpsE (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsE (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (elimDynExpr LiftF e)) =
        elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (inlOpsExtE (inlOpsExtE e)) := by
    intro Γ' t' e; induction e with
    | op o a iha =>
        rcases o with o | (isB | odd)
        · dsimp only [inlOpsExtE, elimDynExpr, inlOpsE]; erw [iha]; rfl
        · cases isB <;> simp only [inlOpsExtE, elimDynExpr, inlOpsE, Bool.false_eq_true, ↓reduceIte, iha]
        · cases odd <;> (dsimp only [inlOpsExtE, elimDynExpr, inlOpsE]; rw [iha]; rfl)
    | _ => simp only [inlOpsExtE, elimDynExpr, inlOpsE, *]
  have hInstE : ∀ {Γ' t'} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ' t'),
      inlOpsE (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsE (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (instDynExpr LiftF idA idB e)) =
        instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (inlOpsExtE (inlOpsExtE e)) := by
    intro Γ' t' e; induction e with
    | op o a iha =>
        rcases o with o | (isB | odd)
        · dsimp only [inlOpsExtE, instDynExpr, inlOpsE]; erw [iha]; rfl
        · cases isB <;> (simp only [inlOpsExtE, instDynExpr, ← iha]; rfl)
        · cases odd <;> (simp only [inlOpsExtE, instDynExpr, ← iha]; rfl)
    | _ => simp only [inlOpsExtE, instDynExpr, inlOpsE, *]
  have hElimC : ∀ {Γ' t'} (c' : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ' t'),
      inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (elimDynComp LiftF c')) =
        elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (inlOpsExtC (inlOpsExtC c')) := by
    intro Γ' t' c'; induction c' <;> simp only [inlOpsExtC, elimDynComp, inlOpsC, *]
  have hInstC : ∀ {Γ' t'} (c' : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ' t'),
      inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (instDynComp LiftF idA idB c')) =
        instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (inlOpsExtC (inlOpsExtC c')) := by
    intro Γ' t' c'; induction c' <;> simp only [inlOpsExtC, instDynComp, inlOpsC, *]
  let emb := pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt W I
  let J := withOpQ (withAtomicSmp I) Emb tbl stbl
  let f : SampFn (withBaseSmp J) := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let fPt : SampFn (withAtomicSmp I) := extPtSampFn (I₀ := I) f
  let I_f := reSampI (withAtomicSmp I) fPt
  let c_sess := inlOpsExtC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsExtC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c)
  let c_f : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I_f Γ t := reSampC fPt c_sess
  let d_elim := liftC (withAtomicSmp I) Emb tbl stbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let hd_elim := noSamplePt_liftC W I tbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let d_inst := liftC (withAtomicSmp I) Emb tbl stbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  let hd_inst := noSamplePt_liftC W I tbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  have hc_elim : liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp LiftF c) = reSampC f (dropSamplePtC (J := J) d_elim hd_elim) := rfl
  have hc_inst : liftReC C K Dh encPt encT decT lam I hw0 (instDynComp LiftF idA idB c) = reSampC f (dropSamplePtC (J := J) d_inst hd_inst) := rfl
  rw [hc_elim, hc_inst, wireEval_dropSamplePt_eq_tagFwd f d_elim hd_elim _, wireEval_dropSamplePt_eq_tagFwd f d_inst hd_inst _]
  have hElimEq : toLiftF fPt Emb tbl stbl d_elim = liftC I_f Emb tbl (reSampStbl fPt stbl) (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) c_f) := by
    dsimp only [d_elim, c_f, c_sess]; rw [hElimC c, toLiftF_liftC, reSampC_elimDynComp]
  have hInstEq : toLiftF fPt Emb tbl stbl d_inst = liftC I_f Emb tbl (reSampStbl fPt stbl) (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB c_f) := by
    dsimp only [d_inst, c_f, c_sess]; rw [hInstC c, toLiftF_liftC, reSampC_instDynComp]
  rw [hElimEq, hInstEq]
  exact congrArg (simulateQ (tagFwd f)) (wireEval_liftC_elimDynComp_eq emb I_f Emb tbl (reSampStbl fPt stbl) (fun _ => rfl) idA idB c_f ρ)

/-- Lifts `IdOuterDFTightExtra` across `elimDynRed` from static `(idA, idB)` instantiations. -/
theorem IdOuterDFTightExtra.to_elimDynRed {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInst : ∀ idA idB : IdentityKey,
      IdOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
        hI Ans n_out qPredOut (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext)) :
    DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n) (q := q) hWin C K Dh encPt encT decT lam
      hI Ans n_out qPredOut (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext) := by
  refine ⟨fun idA idB => ?_⟩
  let hw0 := pos_of_ramWordWindow hWin
  let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
  obtain ⟨Reach₀, hInit₀, hHdl₀, hQInit₀, hQHdl₀, hQFin₀⟩ := (hInst idA idB).extra
  have hEvI : wireEval (liftReC C K Dh encPt encT decT lam I hw0 (elimDynRed LiftF R_ext).init) (.cons ((idA, idB), ()) .nil) =
      (wireEval (liftReC C K Dh encPt encT decT lam I hw0 (instDynComp LiftF idA idB R_ext.init)) (.cons () .nil) >>=
        fun v => pure (v.1, (v.2, (idA, idB)))) := by
    dsimp only [elimDynRed]
    rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM, liftReC_ret_of_qFree (hq := rfl), liftReC_ret_of_qFree (hq := rfl), liftReC_ret_of_qFree (hq := rfl)]
    simp only [wireEval, liftReX_eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, pure_bind]
    rw [wireEval_renameM_eq (ρ₁ := appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) ren2 _ (fun _ v => by rcases v with _ | ⟨_ | v⟩ <;> [rfl; rfl; exact nomatch v]), wireEval_liftReC_elimDynComp_eq]
  have hEvH : ∀ s₀ qv, wireEval (liftReC C K Dh encPt encT decT lam I hw0 (elimDynRed LiftF R_ext).handle) (.cons (s₀, (idA, idB)) (.cons qv .nil)) =
      (wireEval (liftReC C K Dh encPt encT decT lam I hw0 (instDynComp LiftF idA idB R_ext.handle)) (.cons s₀ (.cons qv .nil)) >>=
        fun v => pure (v.1, (v.2, (idA, idB)))) := by
    intro s₀ qv; dsimp only [elimDynRed]
    rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM, liftReC_ret_of_qFree (hq := rfl), liftReC_ret_of_qFree (hq := rfl), liftReC_ret_of_qFree (hq := rfl), liftReC_ret_of_qFree (hq := rfl)]
    simp only [wireEval, liftReX_eval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, pure_bind]
    rw [wireEval_renameM_eq (ρ₁ := appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)) ren3 _ (fun _ v => by rcases v with _ | ⟨_ | ⟨_ | v⟩⟩ <;> [rfl; rfl; rfl; exact nomatch v]), wireEval_liftReC_elimDynComp_eq]
  have hEvF : ∀ s₀ b, wireEval (liftReC C K Dh encPt encT decT lam I hw0 (elimDynRed LiftF R_ext).finish) (.cons (s₀, (idA, idB)) (.cons b .nil)) =
      wireEval (liftReC C K Dh encPt encT decT lam I hw0 (instDynComp LiftF idA idB R_ext.finish)) (.cons s₀ (.cons b .nil)) := by
    intro s₀ b; dsimp only [elimDynRed]
    rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM, liftReC_ret_of_qFree (hq := rfl), liftReC_ret_of_qFree (hq := rfl), liftReC_ret_of_qFree (hq := rfl)]
    simp only [wireEval, liftReX_eval, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, pure_bind]
    rw [wireEval_renameM_eq (ρ₁ := appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil)) ren3 _ (fun _ v => by rcases v with _ | ⟨_ | ⟨_ | v⟩⟩ <;> [rfl; rfl; rfl; exact nomatch v]), wireEval_liftReC_elimDynComp_eq]
  refine ⟨fun k s => s.2 = (idA, idB) ∧ Reach₀ k s.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; change v ∈ gsupp J_re Ans (wireEval (liftReC C K Dh encPt encT decT lam I hw0 _) _) at hv
    erw [hEvI] at hv; obtain ⟨v0, hv0, hvp⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hvp; exact ⟨rfl, hInit₀ v0 hv0⟩
  · rintro k tq ⟨s₀, _⟩ hk htq ⟨rfl, hR⟩ v hv
    change v ∈ gsupp J_re Ans (wireEval (liftReC C K Dh encPt encT decT lam I hw0 _) _) at hv
    erw [hEvH] at hv; obtain ⟨v0, hv0, hvp⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hvp
    obtain ⟨hCap, hR'⟩ := hHdl₀ k tq s₀ hk htq hR v0 hv0; exact ⟨hCap, rfl, hR'⟩
  · change WireQDom J_re Ans _ (wireEval (liftReC C K Dh encPt encT decT lam I hw0 _) _)
    erw [hEvI]; exact (wireQDom_bind_iff J_re _ _).2 ⟨hQInit₀, fun _ _ => wireQDom_pure J_re _⟩
  · rintro k tq ⟨s₀, _⟩ hk htq ⟨rfl, hR⟩
    change WireQDom J_re Ans _ (wireEval (liftReC C K Dh encPt encT decT lam I hw0 _) _)
    erw [hEvH]; exact (wireQDom_bind_iff J_re _ _).2 ⟨hQHdl₀ k tq s₀ hk htq hR, fun _ _ => wireQDom_pure J_re _⟩
  · rintro k ⟨s₀, _⟩ b hk ⟨rfl, hR⟩
    change WireQDom J_re Ans _ (wireEval (liftReC C K Dh encPt encT decT lam I hw0 _) _)
    erw [hEvF]; exact hQFin₀ k s₀ b hk hR

end IdOuterDFTransfers

/-! ## §5. Multi-FS Router `compQTagsB` & `SubstGsuppQDom` Engine -/

section SubstGsuppEngine

/-- Allowed `FSAEADTag` check for unconditional `.cs`/`.cr` queries (`() : Unit`). -/
@[expose] def csCrFsTagB : FSAEADTag → Bool | .cs | .cr => true | _ => false

/-- Allowed `FSHdrTag` check for unconditional `.cs`/`.cr` queries. -/
@[expose] def csCrHdrTagB : FSHdrTag → Bool | .cs | .cr => true | _ => false

private theorem compQTagsB_liftBaseSamp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (ok : FSAEADTag → Bool) (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ((atomicBaseSamplers ℓ Pt).sDom s)) :
    compQTagsB ok (liftBaseSamp s e) = true := by rcases s with _ | _ | (_ | _ | _) <;> rfl

private theorem compQTagsB_liftFsCoinComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (ok : FSAEADTag → Bool) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      compQTagsB ok (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c) = true := by
  intro Γ t c; induction c with
  | sample s _ => exact compQTagsB_liftBaseSamp ok s _
  | query g _ => exact nomatch g
  | _ => simp [liftFsCoinComp, compQTagsB, *]

private theorem compQTagsB_liftNoQuerySlotComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} (ok : FSAEADTag → Bool)
    (dflt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt wireSaltCtT))
    (dfltM : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt PlainT)) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      compQTagsB ok (liftNoQuerySlotComp dflt dfltM c) = true := by
  intro Γ t c; induction c with
  | sample s _ => exact compQTagsB_liftBaseSamp ok s _
  | query g _ => cases g <;> rfl
  | _ => simp [liftNoQuerySlotComp, compQTagsB, *]

private theorem routerQueryMacro_eq_ite {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    ∃ cElse : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
        [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt]
        (.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)),
      routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g =
        .ite (.eqN (.fst (.var .zero)) (.nat j))
          (.bind (Comp.query (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := fsaeadHeaderIface ℓ Pt) (toFsTag g) (.snd (.var .zero)))
            (.ret (.pair (.var .zero) (.var (.succ (.succ .zero)))))) cElse ∧
      ∀ ok : FSAEADTag → Bool, compQTagsB ok cElse = true := by
  dsimp only [routerQueryMacro]; refine ⟨_, rfl, fun ok => ?_⟩
  have hLazy : ∀ {sTy} (mkI : Comp _ (fsaeadHeaderIface ℓ Pt) [] sTy) trS chS csS crS dlS ijS,
      compQTagsB ok mkI = true → compQTagsB ok trS = true → compQTagsB ok chS = true →
      compQTagsB ok csS = true → compQTagsB ok crS = true → compQTagsB ok dlS = true → compQTagsB ok ijS = true →
      compQTagsB ok (runLazyPubSess ℓ Pt C Dh encPt encT lam mkI trS chS csS crS dlS ijS (toFsTag g)) = true := fun mkI trS chS csS crS dlS ijS h0 h1 h2 h3 h4 h5 h6 => by
    have hEns : compQTagsB ok (ensureSessInit ℓ Pt C Dh encPt encT lam mkI) = true := by
      dsimp only [ensureSessInit, compQTagsB]; rw [compQTagsB_renameM (I := fsaeadHeaderIface ℓ Pt) ok, h0]; rfl
    cases toFsTag g <;> simp [runLazyPubSess, compQTagsB, compQTagsB_renameM (I := fsaeadHeaderIface ℓ Pt) ok, hEns, h1, h2, h3, h4, h5, h6]
  have hSlotHyb : ∀ nf qSim {qTy rTy} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))),
      compQTagsB ok (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c) = true := fun nf qSim _ _ c => by
    dsimp only [liftSlotHybStep, compQTagsB]
    rw [compQTagsB_substQueryComp (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
      (fun _ => true) ok (fun s {_} e => compQTagsB_liftBaseSamp ok s e)
      (fun g' _ => by cases g' <;> (dsimp only [slotOtccaImpl, compQTagsB]; erw [compQTagsB_renameM, compQTagsB_liftNoQuerySlotComp]; rfl))
      _ _ _ (compQTagsB_true _)]; rfl
  have hRealStep : ∀ jPosR mSlotR qSim,
      compQTagsB ok (runLazyPubSess ℓ Pt C Dh encPt encT lam (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
        (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR) (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
        (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la) (realCrStep ℓ Pt C Dh encPt encT lam)
        (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) (toFsTag g)) = true :=
    fun _ _ _ => hLazy _ _ _ _ _ _ _ rfl (compQTagsB_liftFsCoinComp ok _) (compQTagsB_liftFsCoinComp ok _)
      (compQTagsB_liftFsCoinComp ok _) rfl (compQTagsB_liftFsCoinComp ok _) (compQTagsB_liftFsCoinComp ok _)
  have hSlotStep : ∀ qSim N,
      compQTagsB ok (runLazyPubSess ℓ Pt C Dh encPt encT lam (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
        (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N) (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la) (slotCrStep ℓ Pt C Dh encPt encT lam)
        (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) (toFsTag g)) = true :=
    fun _ _ => hLazy _ _ _ _ _ _ _ rfl (hSlotHyb _ _ _) (hSlotHyb _ _ _)
      (by dsimp only [slotCsStep, compQTagsB]; erw [compQTagsB_renameM]; unfold realCsStep; erw [compQTagsB_liftFsCoinComp ok]; rfl)
      rfl (hSlotHyb _ _ _) (hSlotHyb _ _ _)
  cases stage <;> simp only [Bool.false_eq_true, ↓reduceIte, compQTagsB,
    compQTagsB_renameM (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) ok, hRealStep, hSlotStep, Bool.and_self]

theorem compQTagsB_routerQueryMacro_csCr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) (hg : csCrHdrTagB g = true) :
    compQTagsB csCrFsTagB (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g) = true := by
  obtain ⟨cElse, hMacro, hElse⟩ := routerQueryMacro_eq_ite C Dh encPt encT idOf lam stage la j qR g
  rw [hMacro]; dsimp only [compQTagsB]; rw [hElse csCrFsTagB]; cases g <;> first | rfl | (solve | cases hg)

theorem wireQDom_liftReC_routerQueryMacro {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Q_dom : ∀ g : (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).Tag,
      ((reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).dom g).denote → Prop}
    (hPrim : ∀ g x, (match g with | .inr (.inr _) => False | _ => True) → Q_dom g x)
    (stage la : Bool) (sIdx qR : ℕ) (g : FSHdrTag)
    (ρ : Env [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt])
    (hTarget : (ρ.get .zero).1 = sIdx → Q_dom (.inr (.inr (toFsTag g))) (ρ.get .zero).2) :
    WireQDom _ Ans Q_dom (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR g)) ρ) := by
  let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
  rcases ρ with _ | ⟨⟨sIdx', payload⟩, _ | ⟨rSt, _ | ⟨⟩⟩⟩
  obtain ⟨cElse, hMacro, hElseB⟩ := routerQueryMacro_eq_ite C Dh encPt encT idOf lam stage la sIdx qR g
  have hMacro' : liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR g) =
      .ite (.eqN (.fst (.var .zero)) (.nat sIdx))
        (.bind (Comp.query (I := J_re) (.inr (.inr (toFsTag g))) (.snd (.var .zero)))
          (.ret (.pair (.var .zero) (.var (.succ (.succ .zero))))))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 cElse) := by
    rw [show (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR g :
        Comp _ (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _) = _ from hMacro]; rfl
  rw [hMacro']; change WireQDom _ Ans Q_dom (if (sIdx' == sIdx) = true then _ else _)
  cases hEq : (sIdx' == sIdx)
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    exact wireQDom_of_queriesIn_imp (I := J_re) Ans
      (fun g' x' hg' => by rcases g' with g1 | (g2 | _) <;> [exact hPrim (.inl g1) x' trivial; exact hPrim (.inr (.inl g2)) x' trivial; exact nomatch hg'])
      _ (queriesIn_liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (fun _ => false) cElse (hElseB _)) _
  · dsimp only [↓reduceIte]
    exact (wireQDom_bind_iff J_re _ _).2 ⟨wireQDom_query (I := J_re) (.inr (.inr (toFsTag g))) (.snd (.var .zero)) _ (hTarget (beq_iff_eq.mp hEq)),
      fun _ _ => wireQDom_pure J_re _⟩

/-- `GsuppQDom` specialized to `liftReC … (substQueryComp … (compilePureAuxComp M c))` against
`FsG` `sessChalQDomWhere … (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)`. -/
@[expose] def SubstGsuppQDom {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
    (P : Env Δ → Prop)
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiHdrIface ℓ Pt) Γ t)
    (Post : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop) : Prop :=
  GsuppQDom Ans (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
    P (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr (compilePureAuxComp (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) c)))
    Post

section SubstComb

variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
variable {idOf : Party → IdentityKey} {hw0 : 0 < w}
variable {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
  (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
variable {stage la : Bool} {sIdx qep' qR B0 : ℕ}

local notation "FSJ" => reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
  (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
local notation "FSOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SrcOps" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "RExprT" Δ:max => Expr FSOps Δ (routerStTy ℓ Pt)
set_option quotPrecheck false in
local notation "PostT" Δ:max t:max => Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop
local notation "SGQ" => SubstGsuppQDom (n := n) hw0 Ans stage la sIdx qep' qR B0
local notation "FsPureE" => compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
local notation "FsMultiB" => fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
local notation "FsChalQ" => sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
  (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
local notation "FsReC" => liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0

theorem SubstGsuppQDom.conseq {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ} {P₁ P₂ : Env Δ → Prop} {c : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t}
    {Post₁ Post₂ : PostT Δ t} (h : SGQ envMap rExpr P₁ c Post₁) (hP : ∀ ρ, P₂ ρ → P₁ ρ)
    (hPost : ∀ ρ y, P₂ ρ → Post₁ ρ y → Post₂ ρ y) : SGQ envMap rExpr P₂ c Post₂ := GsuppQDom.conseq h hP hPost

theorem SubstGsuppQDom.of_false {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ} {P : Env Δ → Prop} (c : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t)
    {Post : PostT Δ t} (hf : ∀ ρ, P ρ → False) : SGQ envMap rExpr P c Post := GsuppQDom.of_false _ hf

theorem wireQDom_substSrc_of_csCrB {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u) (rExpr : RExprT Δ) (c : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t)
    (hc : compQTagsB csCrHdrTagB c = true) (ρ : Env Δ) :
    WireQDom _ Ans FsChalQ (wireEval (FsReC (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        envMap rExpr (compilePureAuxComp FsMultiB c))) ρ) := by
  have hComp := compQTagsB_compilePureAuxComp FsMultiB csCrHdrTagB csCrHdrTagB (fun s => by cases s <;> rfl) (fun g hg => by cases g <;> exact hg) c hc
  have hSubst := compQTagsB_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
    csCrHdrTagB csCrFsTagB (fun _ {_} _ => rfl) (fun g hg => compQTagsB_routerQueryMacro_csCr C Dh encPt encT idOf lam stage la sIdx qR g hg)
    envMap rExpr _ hComp
  refine wireQDom_of_queriesIn_imp Ans (fun g x hg => ?_) _ (queriesIn_liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 csCrFsTagB _ hSubst) ρ
  rcases g with _ | (_ | g₀)
  · trivial
  · trivial
  · cases g₀ with | cs => cases x; exact sessChalQDomWhere_fs_cs | cr => cases x; exact sessChalQDomWhere_fs_cr | _ => exact nomatch hg

theorem SubstGsuppQDom.of_csCrB_triv {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u) (rExpr : RExprT Δ) (P : Env Δ → Prop)
    (c : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t) (hc : compQTagsB csCrHdrTagB c = true) :
    SGQ envMap rExpr P c (fun _ _ => True) :=
  fun ρ _ => ⟨wireQDom_substSrc_of_csCrB (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := B0) envMap rExpr c hc ρ, fun _ _ => trivial⟩

theorem SubstGsuppQDom.of_csCrB_and_substSrcOK {B : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) FSJ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ} {P : Env Δ → Prop}
    {c : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t} {Post : PostT Δ t}
    (hc : compQTagsB csCrHdrTagB c = true)
    (hS : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd FsMultiB (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR) envMap rExpr P c Post B)
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ) : SGQ envMap rExpr P c Post :=
  GsuppQDom.of_sessOK_and_qDom hS.sessOK hEnv fun ρ _ =>
    wireQDom_substSrc_of_csCrB (stage := stage) (la := la) (sIdx := sIdx) (qep' := qep') (qR := qR) (B0 := B0) envMap rExpr c hc ρ

theorem SubstGsuppQDom.combine_substSrcOK {B : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) FSJ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ} {P : Env Δ → Prop}
    {c : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t} {Post₁ Post₂ : PostT Δ t}
    (hQ : SGQ envMap rExpr P c Post₁)
    (hS : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd FsMultiB (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR) envMap rExpr P c Post₂ B)
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ) :
    SGQ envMap rExpr P c (fun ρ y => Post₂ ρ y ∧ Post₁ ρ y) :=
  fun ρ hp => let ⟨hw, hp1⟩ := hQ ρ hp; ⟨hw, fun y hy => ⟨hS.sessOK.post ρ hp (hEnv ρ hp) y hy, hp1 y hy⟩⟩

theorem SubstGsuppQDom.bind {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ} {P : Env Δ → Prop}
    {Qa : PostT Δ a} {Qb : PostT Δ b}
    {c : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ a} {k : Comp SrcOps (fsMultiHdrIface ℓ Pt) (a :: Γ) b}
    (hc : SGQ envMap rExpr P c Qa)
    (hk : SGQ (liftEnvFst envMap) (.snd (.var .zero)) (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k (fun ρ' y => Qb (envTl ρ') y)) :
    SGQ envMap rExpr P (.bind c k) Qb := by
  unfold SubstGsuppQDom; dsimp only [compilePureAuxComp, substQueryComp]; rw [liftReC_bind]; exact GsuppQDom.bind hc hk

theorem SubstGsuppQDom.ret_noOp {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    {P : Env Δ → Prop} (e : Expr SrcOps Γ t) (he : noOpExpr e = true) {Post : PostT Δ t}
    (hPost : ∀ ρ, P ρ → Post ρ ((FsPureE e).eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    SGQ envMap rExpr P (.ret e) Post := by
  unfold SubstGsuppQDom; dsimp only [compilePureAuxComp, substQueryComp]
  have hqf : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (.pair (substExpr envMap (compilePureAuxExpr FsMultiB e)) rExpr) :=
    Bool.and_eq_true_iff.2 ⟨liftQFree_of_noOp_fs (qep' := qep') (qR := qR) hwEnv e he,
      qFree_of_noOpExpr _ _ (noOpExpr_inlOpsE _ (noOpExpr_inlOpsE _ (noOpExpr_of_isWireOnly _ hrWire)))⟩
  erw [liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ hqf]
  refine GsuppQDom.ret _ fun ρ hp => ?_
  rw [liftReX_eval]; dsimp only [Expr.eval]; erw [compilePureAuxExpr_fsMulti_eq_fsPure, substExpr_eval]; exact hPost ρ hp

theorem SubstGsuppQDom.ret_pair_fst_noOp {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    (e₁ : Expr SrcOps Γ a) (e₂ : Expr SrcOps Γ b) (he₁ : noOpExpr e₁ = true)
    {Post : Env Δ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
    (hPost : ∀ ρ, P ρ → Post ρ ((FsPureE e₁).eval (evalEnvMap envMap ρ))) :
    SGQ envMap rExpr P (.ret (.pair e₁ e₂)) (fun ρ yr => Post ρ yr.1.1) := by
  unfold SubstGsuppQDom; dsimp only [compilePureAuxComp, substQueryComp, compilePureAuxExpr, substExpr]
  let e₁S := substExpr envMap (compilePureAuxExpr FsMultiB e₁)
  let e₂S := substExpr envMap (compilePureAuxExpr FsMultiB e₂)
  have hqf₁ : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam e₁S := liftQFree_of_noOp_fs (qep' := qep') (qR := qR) hwEnv e₁ he₁
  by_cases hqAll : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (.pair (.pair e₁S e₂S) rExpr)
  · erw [liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ hqAll]
    refine GsuppQDom.ret _ fun ρ hp => ?_
    rw [liftReX_eval]; change Post ρ (e₁S.eval ρ)
    dsimp only [e₁S]; erw [substExpr_eval, compilePureAuxExpr_fsMulti_eq_fsPure]; exact hPost ρ hp
  · erw [liftReC_ret_pair_nonFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ _ hqAll]
    refine GsuppQDom.bind (GsuppQDom.liftRe_ret_pair_fst (n_out := sessQueryMaxFs ℓ n) (Post := Post)
        (fsaeadHeaderWireBij ℓ Pt) hw0 Ans (sessFsQPred ℓ n) e₁S e₂S hqf₁
        (fun ρ hp => by dsimp only [e₁S]; erw [substExpr_eval, compilePureAuxExpr_fsMulti_eq_fsPure]; exact hPost ρ hp)) ?_
    refine GsuppQDom.bind (Qa := fun _ _ => True)
      (GsuppQDom.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl)
        (liftReE_gsuppQDom_true (n_out := sessQueryMaxFs ℓ n) (fsaeadHeaderWireBij ℓ Pt) hw0 Ans (sessFsQPred ℓ n) P rExpr)
        (fun _ h => h.1) (fun _ _ _ _ => trivial)) ?_
    exact GsuppQDom.ret _ fun ρ'' h => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1.2

theorem SubstGsuppQDom.ite_noOp {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    (b : Expr SrcOps Γ .bool) (hb : noOpExpr b = true)
    {c d : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t} {Post : PostT Δ t}
    (hc : SGQ envMap rExpr (fun ρ => P ρ ∧ (FsPureE b).eval (evalEnvMap envMap ρ) = true) c Post)
    (hd : SGQ envMap rExpr (fun ρ => P ρ ∧ (FsPureE b).eval (evalEnvMap envMap ρ) = false) d Post) :
    SGQ envMap rExpr P (.ite b c d) Post := by
  unfold SubstGsuppQDom; dsimp only [compilePureAuxComp, substQueryComp]
  erw [liftReC_ite_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ _ _
    (liftQFree_of_noOp_fs (qep' := qep') (qR := qR) hwEnv b hb)]
  exact GsuppQDom.ite
    (hc.conseq (fun ρ ⟨hp, h⟩ => ⟨hp, by rw [liftReX_eval] at h; erw [compilePureAuxExpr_fsMulti_eq_fsPure, substExpr_eval] at h; exact h⟩) (fun _ _ _ h => h))
    (hd.conseq (fun ρ ⟨hp, h⟩ => ⟨hp, by rw [liftReX_eval] at h; erw [compilePureAuxExpr_fsMulti_eq_fsPure, substExpr_eval] at h; exact h⟩) (fun _ _ _ h => h))

theorem SubstGsuppQDom.ite_triv {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ} {P : Env Δ → Prop} (b : Expr SrcOps Γ .bool)
    {c d : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t} {Post : PostT Δ t}
    (hc : SGQ envMap rExpr P c Post) (hd : SGQ envMap rExpr P d Post) :
    SGQ envMap rExpr P (.ite b c d) Post := by
  unfold SubstGsuppQDom; dsimp only [compilePureAuxComp, substQueryComp]
  exact GsuppQDom.liftRe_ite_triv (fsaeadHeaderWireBij ℓ Pt) hw0 Ans (sessFsQPred ℓ n) _ _ _ hc hd

theorem SubstGsuppQDom.caseOpt_noOp {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a t : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    (e : Expr SrcOps Γ (.opt a)) (he : noOpExpr e = true)
    {nC : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t} {sC : Comp SrcOps (fsMultiHdrIface ℓ Pt) (a :: Γ) t} {Post : PostT Δ t}
    (hn : SGQ envMap rExpr (fun ρ => P ρ ∧ (FsPureE e).eval (evalEnvMap envMap ρ) = none) nC Post)
    (hs : SGQ (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ (FsPureE e).eval (evalEnvMap envMap (envTl ρ')) = some (envHd ρ')) sC (fun ρ' y => Post (envTl ρ') y)) :
    SGQ envMap rExpr P (.caseOpt e nC sC) Post := by
  unfold SubstGsuppQDom; dsimp only [compilePureAuxComp, substQueryComp]
  erw [liftReC_caseOpt_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ _ _
    (liftQFree_of_noOp_fs (qep' := qep') (qR := qR) hwEnv e he)]
  exact GsuppQDom.caseOpt (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
    (hn.conseq (fun ρ ⟨hp, h⟩ => ⟨hp, by rw [liftReX_eval] at h; erw [compilePureAuxExpr_fsMulti_eq_fsPure, substExpr_eval] at h; exact h⟩) (fun _ _ _ h => h))
    (hs.conseq (fun ρ' ⟨⟨hp, h⟩, _⟩ => ⟨hp, by rw [liftReX_eval] at h; erw [compilePureAuxExpr_fsMulti_eq_fsPure, substExpr_eval] at h; exact h⟩) (fun _ _ _ h => h))

theorem SubstGsuppQDom.caseOpt_triv {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a t : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ} {P : Env Δ → Prop}
    (e : Expr SrcOps Γ (.opt a)) {nC : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t}
    {sC : Comp SrcOps (fsMultiHdrIface ℓ Pt) (a :: Γ) t} {Post : PostT Δ t}
    (hn : SGQ envMap rExpr P nC Post)
    (hs : SGQ (liftEnv1 envMap) (exprWk1 rExpr) (fun ρ' => P (envTl ρ')) sC (fun ρ' y => Post (envTl ρ') y)) :
    SGQ envMap rExpr P (.caseOpt e nC sC) Post := by
  unfold SubstGsuppQDom; dsimp only [compilePureAuxComp, substQueryComp]
  exact GsuppQDom.liftRe_caseOpt_triv (fsaeadHeaderWireBij ℓ Pt) hw0 Ans (sessFsQPred ℓ n) _ _ _ hn hs

theorem SubstGsuppQDom.caseOpt_fsPure {Be : ℕ}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) FSJ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ}
    {P : Env Δ → Prop} {P₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {e : Expr SrcOps Γ (.opt a)} {Qe₀ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Option (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
    {nC : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t} {sC : Comp SrcOps (fsMultiHdrIface ℓ Pt) (a :: Γ) t}
    {Post : PostT Δ t} (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ)
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (he : SessOK w (aEnc ℓ Pt) Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (FsPureE e)) Qe₀ Be)
    (hPre : ∀ ρ, P ρ → P₀ (evalEnvMap envMap ρ))
    (hn : SGQ envMap rExpr (fun ρ => P ρ ∧ Qe₀ (evalEnvMap envMap ρ) none) nC Post)
    (hs : SGQ (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) a) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) => P (envTl ρ') ∧
        Qe₀ (evalEnvMap envMap (envTl ρ')) (some (envHd ρ')) ∧ ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) a) (envHd ρ')) sC
      (fun ρ' y => Post (envTl ρ') y)) :
    SGQ envMap rExpr P (.caseOpt e nC sC) Post := by
  have h0 := SessOK.liftReE_substExpr_wire envMap hwEnv ((compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e).symm ▸ he)
  unfold SubstGsuppQDom at hn hs ⊢; dsimp only [compilePureAuxComp, substQueryComp]
  exact GsuppQDom.liftRe_caseOpt_sessOK (n_out := sessQueryMaxFs ℓ n) (fsaeadHeaderWireBij ℓ Pt) hw0 Ans (sessFsQPred ℓ n)
    _ _ _ hEnv h0 hPre hn hs

theorem SubstGsuppQDom.caseOpt_noOp_fits
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) FSJ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ} {P : Env Δ → Prop}
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ) (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (e : Expr SrcOps Γ (.opt a)) (he : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt) (FsPureE e) (evalEnvMap envMap ρ))
    {nC : Comp SrcOps (fsMultiHdrIface ℓ Pt) Γ t} {sC : Comp SrcOps (fsMultiHdrIface ℓ Pt) (a :: Γ) t}
    {Post : PostT Δ t}
    (hn : SGQ envMap rExpr (fun ρ => P ρ ∧ (FsPureE e).eval (evalEnvMap envMap ρ) = none) nC Post)
    (hs : SGQ (liftEnv1 (a := mapTy (fSortCKA ℓ Pt) a) envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) => P (envTl ρ') ∧
        (FsPureE e).eval (evalEnvMap envMap (envTl ρ')) = some (envHd ρ') ∧ ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) a) (envHd ρ')) sC
      (fun ρ' y => Post (envTl ρ') y)) :
    SGQ envMap rExpr P (.caseOpt e nC sC) Post :=
  SubstGsuppQDom.caseOpt_fsPure (Wd := Wd) hEnv hwEnv
    (pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd)
      (P := fun ρM => exprFitsW w (aEnc ℓ Pt) (FsPureE e) ρM) (Q := fun ρM y => (FsPureE e).eval ρM = y)
      _ e (exprOps_false_of_noOpExpr e he) (fun _ h _ => h) (fun _ _ _ => rfl))
    heFit hn hs

theorem SubstGsuppQDom.caseSum_noOp {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a b t : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    (e : Expr SrcOps Γ (.sum a b)) (he : noOpExpr e = true)
    {lC : Comp SrcOps (fsMultiHdrIface ℓ Pt) (a :: Γ) t} {rC : Comp SrcOps (fsMultiHdrIface ℓ Pt) (b :: Γ) t}
    {Post : PostT Δ t}
    (hl : SGQ (liftEnv1 envMap) (exprWk1 rExpr) (fun ρ' => P (envTl ρ') ∧ (FsPureE e).eval (evalEnvMap envMap (envTl ρ')) = .inl (envHd ρ')) lC (fun ρ' y => Post (envTl ρ') y))
    (hr : SGQ (liftEnv1 envMap) (exprWk1 rExpr) (fun ρ' => P (envTl ρ') ∧ (FsPureE e).eval (evalEnvMap envMap (envTl ρ')) = .inr (envHd ρ')) rC (fun ρ' y => Post (envTl ρ') y)) :
    SGQ envMap rExpr P (.caseSum e lC rC) Post := by
  unfold SubstGsuppQDom; dsimp only [compilePureAuxComp, substQueryComp]
  erw [liftReC_caseSum_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ _ _
    (liftQFree_of_noOp_fs (qep' := qep') (qR := qR) hwEnv e he)]
  exact GsuppQDom.caseSum
    (hl.conseq (fun ρ' ⟨hp, h⟩ => ⟨hp, by rw [liftReX_eval] at h; erw [compilePureAuxExpr_fsMulti_eq_fsPure, substExpr_eval] at h; exact h⟩) (fun _ _ _ h => h))
    (hr.conseq (fun ρ' ⟨hp, h⟩ => ⟨hp, by rw [liftReX_eval] at h; erw [compilePureAuxExpr_fsMulti_eq_fsPure, substExpr_eval] at h; exact h⟩) (fun _ _ _ h => h))

private theorem wireQDom_liftReC_4binds {Δ : List (Ty (atomicSig ℓ Pt))} {domT codT : Ty (atomicSig ℓ Pt)}
    (eS : Expr FSOps Δ domT) (rExpr : RExprT Δ)
    (body : Comp FSOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) [domT, routerStTy ℓ Pt] (.prod codT (routerStTy ℓ Pt)))
    (ρ : Env Δ) (hPF : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (.pair eS rExpr))
    (hBody : WireQDom _ Ans FsChalQ (wireEval (FsReC body) (.cons (eS.eval ρ) (.cons (rExpr.eval ρ) .nil)))) :
    WireQDom _ Ans FsChalQ (wireEval (FsReC
      (.bind (.ret (.pair eS rExpr))
        (.bind (.ret (.pair (.fst (.var .zero)) (.snd (.var .zero))))
          (.bind (.ret (.snd (.var .zero)))
            (.bind (.ret (.fst (.var (.succ .zero)))) (body.renameM renId2)))))) ρ) := by
  have hIdPairFree : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (.pair (.fst (.var .zero)) (.snd (.var .zero)) : Expr FSOps (.prod domT (routerStTy ℓ Pt) :: Δ) (.prod domT (routerStTy ℓ Pt))) := rfl
  have hSndFree : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (.snd (.var .zero) : Expr FSOps (.prod domT (routerStTy ℓ Pt) :: .prod domT (routerStTy ℓ Pt) :: Δ) (routerStTy ℓ Pt)) := rfl
  have hFstSuccFree : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (.fst (.var (.succ .zero)) : Expr FSOps (routerStTy ℓ Pt :: .prod domT (routerStTy ℓ Pt) :: .prod domT (routerStTy ℓ Pt) :: Δ) domT) := rfl
  erw [liftReC_bind, liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ hPF,
    liftReC_bind, liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ hIdPairFree,
    liftReC_bind, liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ hSndFree,
    liftReC_bind, liftReC_ret_of_qFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 _ hFstSuccFree,
    liftReC_renameM]
  refine (wireQDom_bind_iff _ _ _).2 ⟨wireQDom_pure _ _, fun _ h0 => by
    cases mem_gsupp_pure h0; refine (wireQDom_bind_iff _ _ _).2 ⟨wireQDom_pure _ _, fun _ h1 => by
      cases mem_gsupp_pure h1; refine (wireQDom_bind_iff _ _ _).2 ⟨wireQDom_pure _ _, fun _ h2 => by
        cases mem_gsupp_pure h2; refine (wireQDom_bind_iff _ _ _).2 ⟨wireQDom_pure _ _, fun _ h3 => by
          cases mem_gsupp_pure h3
          rw [wireEval_renameM_eq (ρ₁ := .cons (eS.eval ρ) (.cons (rExpr.eval ρ) .nil)) _ _
            (fun _ v => by rcases v with _ | ⟨_ | v⟩ <;> first | (solve | cases v) | simp only [renId2, liftReX_eval, Expr.eval, Env.get])]
          exact hBody⟩⟩⟩⟩

private theorem wireQDom_liftReC_4binds_router {Δ : List (Ty (atomicSig ℓ Pt))} (g : FSHdrTag)
    (eSub : Expr FSOps Δ (.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))))
    (rExpr : RExprT Δ) (ρ : Env Δ) (hPairFree : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (.pair eSub rExpr))
    (hTarget : (eSub.eval ρ).1 = sIdx → FsChalQ (.inr (.inr (toFsTag g))) (eSub.eval ρ).2) :
    WireQDom _ Ans FsChalQ (wireEval (FsReC
      (.bind (.ret (.pair eSub rExpr))
        (.bind (.ret (.pair (.fst (.var .zero)) (.snd (.var .zero))))
          (.bind (.ret (.snd (.var .zero)))
            (.bind (.ret (.fst (.var (.succ .zero))))
              ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR g).renameM renId2)))))) ρ) :=
  wireQDom_liftReC_4binds (n := n) eSub rExpr
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR g) ρ hPairFree
    (wireQDom_liftReC_routerQueryMacro
      (fun g' _ hg' => by rcases g' with _ | (_ | _) <;> [trivial; trivial; nomatch hg'])
      stage la sIdx qR g _ hTarget)

/-- Unified router-query `SubstGsuppQDom` rule parameterized over any `g : FSHdrTag`. -/
theorem SubstGsuppQDom.query_router_qDom {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    {P : Env Δ → Prop} (g : FSHdrTag) (e : Expr SrcOps Γ ((fsMultiHdrIface ℓ Pt).dom g)) (he : noOpExpr e = true)
    (hQDom : ∀ ρ, P ρ → let domVal := toFsMultiDom g ((FsPureE e).eval (evalEnvMap envMap ρ))
      domVal.1 = sIdx → FsChalQ (.inr (.inr (toFsTag g))) domVal.2) :
    SGQ envMap rExpr P (.query (I := fsMultiHdrIface ℓ Pt) g e) (fun _ _ => True) := by
  intro ρ hp; refine ⟨?_, fun _ _ => trivial⟩
  have hPairFree : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (.pair (substExpr envMap (compilePureAuxExpr FsMultiB e)) rExpr) :=
    Bool.and_eq_true_iff.2 ⟨liftQFree_of_noOp_fs (qep' := qep') (qR := qR) hwEnv e he,
      qFree_of_noOpExpr _ _ (noOpExpr_inlOpsE _ (noOpExpr_inlOpsE _ (noOpExpr_of_isWireOnly _ hrWire)))⟩
  have hEv : (substExpr envMap (compilePureAuxExpr FsMultiB e)).eval ρ = (FsPureE e).eval (evalEnvMap envMap ρ) :=
    (substExpr_eval envMap (compilePureAuxExpr FsMultiB e) ρ).trans
      (congrArg (fun x => Expr.eval x (evalEnvMap envMap ρ)) (compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e))
  have hQ0 := hQDom ρ hp
  cases g with
  | tr =>
      dsimp only [compilePureAuxComp]; generalize compilePureAuxExpr FsMultiB e = eC at hPairFree hEv ⊢
      rw [← hEv] at hQ0; dsimp only [toFsMultiDom] at hQ0
      dsimp only [fsMultiPureAuxBundle, callMacroAux, Comp.renameM, Expr.renameM, substQueryComp, liftEnvFst, callBinaryComp]
      exact wireQDom_liftReC_4binds_router (n := n) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (stage := stage) (la := la) (sIdx := sIdx) (qR := qR) .tr (substExpr envMap eC) rExpr ρ hPairFree hQ0
  | ch =>
      dsimp only [compilePureAuxComp]; generalize compilePureAuxExpr FsMultiB e = eC at hPairFree hEv ⊢
      rw [← hEv] at hQ0; dsimp only [toFsMultiDom] at hQ0
      dsimp only [fsMultiPureAuxBundle, callMacroAux, Comp.renameM, Expr.renameM, substQueryComp, liftEnvFst, callBinaryComp]
      exact wireQDom_liftReC_4binds_router (n := n) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (stage := stage) (la := la) (sIdx := sIdx) (qR := qR) .ch (substExpr envMap eC) rExpr ρ hPairFree hQ0
  | cs =>
      dsimp only [compilePureAuxComp]; generalize compilePureAuxExpr FsMultiB e = eC at hPairFree hEv ⊢
      rw [← hEv] at hQ0; dsimp only [toFsMultiDom] at hQ0
      dsimp only [fsMultiPureAuxBundle, callMacroAux, Comp.renameM, Expr.renameM, substQueryComp, liftEnvFst, callBinaryComp]
      exact wireQDom_liftReC_4binds_router (n := n) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (stage := stage) (la := la) (sIdx := sIdx) (qR := qR) .cs (substExpr envMap eC) rExpr ρ hPairFree hQ0
  | cr =>
      dsimp only [compilePureAuxComp]; generalize compilePureAuxExpr FsMultiB e = eC at hPairFree hEv ⊢
      rw [← hEv] at hQ0; dsimp only [toFsMultiDom] at hQ0
      dsimp only [fsMultiPureAuxBundle, callMacroAux, Comp.renameM, Expr.renameM, substQueryComp, liftEnvFst, callBinaryComp]
      exact wireQDom_liftReC_4binds_router (n := n) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (stage := stage) (la := la) (sIdx := sIdx) (qR := qR) .cr (substExpr envMap eC) rExpr ρ hPairFree hQ0
  | dl =>
      dsimp only [compilePureAuxComp]; generalize compilePureAuxExpr FsMultiB e = eC at hPairFree hEv ⊢
      rw [← hEv] at hQ0; dsimp only [toFsMultiDom] at hQ0
      dsimp only [fsMultiPureAuxBundle, callMacroAux, Comp.renameM, Expr.renameM, substQueryComp, liftEnvFst, callBinaryComp]
      exact wireQDom_liftReC_4binds_router (n := n) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (stage := stage) (la := la) (sIdx := sIdx) (qR := qR) .dl (substExpr envMap eC) rExpr ρ hPairFree hQ0
  | ij =>
      dsimp only [compilePureAuxComp]; generalize compilePureAuxExpr FsMultiB e = eC at hPairFree hEv ⊢
      rw [← hEv] at hQ0; dsimp only [toFsMultiDom] at hQ0
      dsimp only [fsMultiPureAuxBundle, callMacroAux, Comp.renameM, Expr.renameM, substQueryComp, liftEnvFst, callBinaryComp]
      exact wireQDom_liftReC_4binds_router (n := n) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (stage := stage) (la := la) (sIdx := sIdx) (qR := qR) .ij (substExpr envMap eC) rExpr ρ hPairFree hQ0

/-- One-shot 5-way left-nested `caseSum` dispatcher for `SubstGsuppQDom`. -/
theorem SubstGsuppQDom.caseSum5 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a0 a1 a2 a3 a4 t : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    (e : Expr SrcOps Γ (.sum (.sum (.sum (.sum a0 a1) a2) a3) a4)) (he : noOpExpr e = true)
    {c0 : Comp _ (fsMultiHdrIface ℓ Pt) (a0 :: .sum a0 a1 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: Γ) t}
    {c1 : Comp _ (fsMultiHdrIface ℓ Pt) (a1 :: .sum a0 a1 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: Γ) t}
    {c2 : Comp _ (fsMultiHdrIface ℓ Pt) (a2 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: Γ) t}
    {c3 : Comp _ (fsMultiHdrIface ℓ Pt) (a3 :: .sum (.sum (.sum a0 a1) a2) a3 :: Γ) t}
    {c4 : Comp _ (fsMultiHdrIface ℓ Pt) (a4 :: Γ) t} {Post : PostT Δ t}
    (h0 : SGQ (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap)))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr))))
      (fun ρ4 => P (envTl (envTl (envTl (envTl ρ4)))) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl (envTl (envTl (envTl ρ4))))) = Sum.inl (Sum.inl (Sum.inl (Sum.inl (envHd ρ4))))) c0
      (fun ρ4 y => Post (envTl (envTl (envTl (envTl ρ4)))) y))
    (h1 : SGQ (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap)))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr))))
      (fun ρ4 => P (envTl (envTl (envTl (envTl ρ4)))) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl (envTl (envTl (envTl ρ4))))) = Sum.inl (Sum.inl (Sum.inl (Sum.inr (envHd ρ4))))) c1
      (fun ρ4 y => Post (envTl (envTl (envTl (envTl ρ4)))) y))
    (h2 : SGQ (liftEnv1 (liftEnv1 (liftEnv1 envMap))) (exprWk1 (exprWk1 (exprWk1 rExpr)))
      (fun ρ3 => P (envTl (envTl (envTl ρ3))) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl (envTl (envTl ρ3)))) = Sum.inl (Sum.inl (Sum.inr (envHd ρ3)))) c2
      (fun ρ3 y => Post (envTl (envTl (envTl ρ3))) y))
    (h3 : SGQ (liftEnv1 (liftEnv1 envMap)) (exprWk1 (exprWk1 rExpr))
      (fun ρ2 => P (envTl (envTl ρ2)) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl (envTl ρ2))) = Sum.inl (Sum.inr (envHd ρ2))) c3
      (fun ρ2 y => Post (envTl (envTl ρ2)) y))
    (h4 : SGQ (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ1 => P (envTl ρ1) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl ρ1)) = Sum.inr (envHd ρ1)) c4
      (fun ρ1 y => Post (envTl ρ1) y)) :
    SGQ envMap rExpr P (.caseSum e (.caseSum .v0 (.caseSum .v0 (.caseSum .v0 c0 c1) c2) c3) c4) Post := by
  refine SubstGsuppQDom.caseSum_noOp hwEnv e he ?_ h4
  refine SubstGsuppQDom.caseSum_noOp (isWireOnly_liftEnv1 hwEnv) .v0 rfl ?_
    (h3.conseq (fun ρ2 ⟨⟨hp, h1⟩, h2⟩ => ⟨hp, by rcases ρ2 with _ | ⟨x, _ | ⟨s3, ρ⟩⟩; change s3 = Sum.inr x at h2; rw [h1, h2]; rfl⟩) (fun _ _ _ h => h))
  refine SubstGsuppQDom.caseSum_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv)) .v0 rfl ?_
    (h2.conseq (fun ρ3 ⟨⟨⟨hp, h1⟩, h2⟩, h3'⟩ => ⟨hp, by rcases ρ3 with _ | ⟨x, _ | ⟨s2, _ | ⟨s3, ρ⟩⟩⟩; change s3 = Sum.inl s2 at h2; change s2 = Sum.inr x at h3'; rw [h1, h2, h3']; rfl⟩) (fun _ _ _ h => h))
  refine SubstGsuppQDom.caseSum_noOp (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hwEnv))) .v0 rfl
    (h0.conseq (fun ρ4 ⟨⟨⟨⟨hp, h1⟩, h2⟩, h3'⟩, h4'⟩ => ⟨hp, by rcases ρ4 with _ | ⟨x, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, ρ⟩⟩⟩⟩; change s3 = Sum.inl s2 at h2; change s2 = Sum.inl s1 at h3'; change s1 = Sum.inl x at h4'; rw [h1, h2, h3', h4']; rfl⟩) (fun _ _ _ h => h))
    (h1.conseq (fun ρ4 ⟨⟨⟨⟨hp, h1⟩, h2⟩, h3'⟩, h4'⟩ => ⟨hp, by rcases ρ4 with _ | ⟨x, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, ρ⟩⟩⟩⟩; change s3 = Sum.inl s2 at h2; change s2 = Sum.inl s1 at h3'; change s1 = Sum.inr x at h4'; rw [h1, h2, h3', h4']; rfl⟩) (fun _ _ _ h => h))

/-- One-shot 6-way left-nested `caseSum` dispatcher for `SubstGsuppQDom`. -/
theorem SubstGsuppQDom.caseSum6 {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {a0 a1 a2 a3 a4 a5 t : Ty (prngSigAt ℓ Pt)} {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr FSOps Δ u} {rExpr : RExprT Δ}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop}
    (e : Expr SrcOps Γ (.sum (.sum (.sum (.sum (.sum a0 a1) a2) a3) a4) a5)) (he : noOpExpr e = true)
    {c0 : Comp _ (fsMultiHdrIface ℓ Pt) (a0 :: .sum a0 a1 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c1 : Comp _ (fsMultiHdrIface ℓ Pt) (a1 :: .sum a0 a1 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c2 : Comp _ (fsMultiHdrIface ℓ Pt) (a2 :: .sum (.sum a0 a1) a2 :: .sum (.sum (.sum a0 a1) a2) a3 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c3 : Comp _ (fsMultiHdrIface ℓ Pt) (a3 :: .sum (.sum (.sum a0 a1) a2) a3 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c4 : Comp _ (fsMultiHdrIface ℓ Pt) (a4 :: .sum (.sum (.sum (.sum a0 a1) a2) a3) a4 :: Γ) t}
    {c5 : Comp _ (fsMultiHdrIface ℓ Pt) (a5 :: Γ) t} {Post : PostT Δ t}
    (h0 : SGQ (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap))))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr)))))
      (fun ρ5 => P (envTl (envTl (envTl (envTl (envTl ρ5))))) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl (envTl (envTl (envTl (envTl ρ5)))))) = Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (envHd ρ5)))))) c0
      (fun ρ5 y => Post (envTl (envTl (envTl (envTl (envTl ρ5))))) y))
    (h1 : SGQ (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap))))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr)))))
      (fun ρ5 => P (envTl (envTl (envTl (envTl (envTl ρ5))))) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl (envTl (envTl (envTl (envTl ρ5)))))) = Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (envHd ρ5)))))) c1
      (fun ρ5 y => Post (envTl (envTl (envTl (envTl (envTl ρ5))))) y))
    (h2 : SGQ (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 envMap)))) (exprWk1 (exprWk1 (exprWk1 (exprWk1 rExpr))))
      (fun ρ4 => P (envTl (envTl (envTl (envTl ρ4)))) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl (envTl (envTl (envTl ρ4))))) = Sum.inl (Sum.inl (Sum.inl (Sum.inr (envHd ρ4))))) c2
      (fun ρ4 y => Post (envTl (envTl (envTl (envTl ρ4)))) y))
    (h3 : SGQ (liftEnv1 (liftEnv1 (liftEnv1 envMap))) (exprWk1 (exprWk1 (exprWk1 rExpr)))
      (fun ρ3 => P (envTl (envTl (envTl ρ3))) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl (envTl (envTl ρ3)))) = Sum.inl (Sum.inl (Sum.inr (envHd ρ3)))) c3
      (fun ρ3 y => Post (envTl (envTl (envTl ρ3))) y))
    (h4 : SGQ (liftEnv1 (liftEnv1 envMap)) (exprWk1 (exprWk1 rExpr))
      (fun ρ2 => P (envTl (envTl ρ2)) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl (envTl ρ2))) = Sum.inl (Sum.inr (envHd ρ2))) c4
      (fun ρ2 y => Post (envTl (envTl ρ2)) y))
    (h5 : SGQ (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ1 => P (envTl ρ1) ∧ (FsPureE e).eval (evalEnvMap envMap (envTl ρ1)) = Sum.inr (envHd ρ1)) c5
      (fun ρ1 y => Post (envTl ρ1) y)) :
    SGQ envMap rExpr P (.caseSum e (.caseSum .v0 (.caseSum .v0 (.caseSum .v0 (.caseSum .v0 c0 c1) c2) c3) c4) c5) Post := by
  refine SubstGsuppQDom.caseSum_noOp hwEnv e he ?_ h5
  exact SubstGsuppQDom.caseSum5 (isWireOnly_liftEnv1 hwEnv) .v0 rfl
    (h0.conseq (fun ρ5 ⟨⟨hp, hE⟩, h1⟩ => ⟨hp, by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨s4, _⟩⟩⟩⟩⟩; change s4 = _ at h1; rw [hE, h1]; rfl⟩) (fun _ _ _ h => h))
    (h1.conseq (fun ρ5 ⟨⟨hp, hE⟩, h1⟩ => ⟨hp, by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨s4, _⟩⟩⟩⟩⟩; change s4 = _ at h1; rw [hE, h1]; rfl⟩) (fun _ _ _ h => h))
    (h2.conseq (fun ρ4 ⟨⟨hp, hE⟩, h1⟩ => ⟨hp, by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨s4, _⟩⟩⟩⟩; change s4 = _ at h1; rw [hE, h1]; rfl⟩) (fun _ _ _ h => h))
    (h3.conseq (fun ρ3 ⟨⟨hp, hE⟩, h1⟩ => ⟨hp, by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨s4, _⟩⟩⟩; change s4 = _ at h1; rw [hE, h1]; rfl⟩) (fun _ _ _ h => h))
    (h4.conseq (fun ρ2 ⟨⟨hp, hE⟩, h1⟩ => ⟨hp, by rcases ρ2 with _ | ⟨_, _ | ⟨s4, _⟩⟩; change s4 = _ at h1; rw [hE, h1]; rfl⟩) (fun _ _ _ h => h))

end SubstComb

end SubstGsuppEngine

end Computational.Proofs.WordRAM.Session.AutoSessBankedQDom
