/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SpkLiftCtx, SpkFlatInputTy2048, SessBaseRedParams, and SessCoinBaseRedParams appear in exported Hop2 kit definitions
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroExt
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AtomicT1
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Inline-`.ptEq` Compiler Equality Kit & Runtime Reducers for `hop2PrgRedK` / `hop2PrfRedK` (`Session/SpkHop2PtEqKit`)

**Not trusted.** Turns every lifted `Comp.query gPtEq e` (`Pt × Pt → Bool`) into
`Comp.ret (.op oPtEq e)` evaluated in-RAM via `Templates.BlobEqW.codeBlobEq` (`0` `RAMInstr.query`
instructions emitted for `.ptEq`), unifying `Hop2BaseRuntimeBounds` and `Hop2CoinRuntimeBounds`
under a single parameterized `Hop2RuntimeBounds` structure and shared `of_sessOK`,
`dynPatchInitOnlyRed`, `NatCodecHolesRB`, and simulation reducers.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes SessAdv)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs advCls advWire coinCls coinWire gameOf
  runAdv runCoin sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow
  TransducerWireSpec ramLiftCoins)
open MainSecurity.RAMBound (unifBridge)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops PtT Sig Ty Var
  atomicBaseSamplers atomicPureOps atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec
  extractPtPrfBaseIface isGameQuery)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl PostLe SampQTbl TEmbed liftC liftC_cost_le
  liftE postC_get simulateQ_anyML simulateQ_consumeFirstML simulateQ_findML simulateQ_foldML
  simulateQ_iterM simulateQ_liftRed_eval simulateQ_mapML withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compileComp compLen
  compReq genC_bind)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompGen (genC_caseOpt genC_caseSum genC_ite genC_sample)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_anyM genC_findM)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1 compileRedB
  compileRedB_eval_eqR_stateful_q)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode GenOK compileExpr exprExtra exprLen
  exprReq)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  QueryR SampCode SampCodeOK SampR asmExtCodeC asmExtRC concreteCompMapCfmCode
  concreteCompMapCfmCode_R concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_bnd0
  atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extL withInlineE_extR)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compOpW compSz)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR
  totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (BlobEqSpec blobEqExtra
  blobEqExtra_le_min codeBlobEq encode_eq_iff_of_lawful gen_blobEq)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_ok35' atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (cntSim simBound_of_isQueryBoundP
  simulateQ_capQ_eq_of_simBound)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit HioD)
open Computational.Proofs.WordRAM.Session.DynIdBase (pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynPatchInitOnlyRed
  redOps_dynPatchInitOnlyRed valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessPureOpSz sessPureOpW)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extL sumInl_extR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (ansOK_sessCoinPt_simCoin
  ansOK_sessPt_simAdv coinEmb compileRedB_reSampR dropSamplePtC dropSamplePtC_cost isSamplePt
  liftRed_totalQueries_wBaseQ_eq liftSessBaseRed liftSessBaseRed_eval liftSessBaseRed_totalQueries
  liftSessCoinBaseRed liftSessCoinBaseRed_eval noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC
  ptStbl ptStblC reSampEC sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessCoinBaseIface
  sessCoinBaseReSampFn sessCoinBaseReSampWireBij sessCoinPtIface sessPtIface sessTblC wBaseQ
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq PrgEq)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok
  pureOkOpB sessOkOpB sessSpqrExtCode sessSpqrExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams
  compileSessBaseAdv compileSessCoinBase extractPtPrfBaseWireBij extractPtPrfBase_fwdU
  postLe_sessTblC)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB finishPCN handlePCN initPCN
  nativeRC preReSampAtomicSampCode reSampEC_sessBase_eq reSampEC_sessCoinBase_eq sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (answersInSInvQ_cntSim_sess
  deqS_simAdv_sess fst_run_simulateQ_cntSim_sess reSamp_liftSessCoinBaseRed_redOps_spqrSplit
  totalQueries_zero_sess)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (reSamp_liftSessBaseRedPt_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessClass_allGameQueries
  sessClass_queryBound sessGameCodecCode smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkFlatInputTy2048 SpkLiftCtx isPtEqOp
  noPtEqE sessBasePtPrfAnsPredTight sessBasePtPrfQueryCodeTight sessBasePtPrfQueryCodeTight_ok
  sessBasePtPrfTightDynKit sessBasePtPrf_gsuppFiniteAll_tight sessBasePtPrf_himpl_tight
  sessCoinBaseAnsPredTight sessCoinBaseQueryCodeTight sessCoinBaseQueryCodeTight_ok
  sessCoinBaseTightDynKit sessCoinBase_gsuppFiniteAll_tight sessCoinBase_himpl_tight
  sessSpqr1600_opTableOKSize spkCoinLiftCtx spkPtPrfLiftCtx spkPureOnlyE wk1Comp_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_dropSamplePtC_eq
  compNodes_le_size compNodes_liftC_le compQFit_true compReq_reSampC nativeRC_reSampR_eq
  spkSessDelta spkSessDst spkSessFB spkSessHB spkSessRespCap spkSessTD spkSessTS spkSessXF
  spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.WireBijIso.WireIso (ofBij ofBij_bridge)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit

/-! ## §1. Inline `.grp .ptEq` `ExtCode` (`hop2ExtCode`) & `BlobEqSpec` Properties -/

section Hop2ExtCode

/-- The `AtomicGroupOp.ptEq` operator tag in `atomicSessionOps`. -/
@[expose] def oPtEq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op :=
  .inl (.inl (.inr .ptEq))

/-- Post-`unqueryPtEqC` operator predicate: `sessLiftOpPred pureOkOpB` OR `.grp .ptEq`. -/
@[expose] def hop2PostOpPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) : Prop :=
  sessLiftOpPred (fun p => pureOkOpB p = true) o ∨ o = oPtEq

/-- `BlobEqSpec` for `oPtEq` (`Pt × Pt → Bool`) under `LawfulBitCodec Pt`. -/
@[expose] def ptBlobEqSpec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    BlobEqSpec (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (aEnc ℓ Pt) oPtEq where
  b₁ := .pt
  b₂ := .pt
  hdom := rfl
  hcod := rfl
  eval_eq x y := by
    change decide (x = y) = decide (BitCodec.encode x = BitCodec.encode y)
    by_cases h : x = y
    · subst h; simp
    · have hne : BitCodec.encode x ≠ BitCodec.encode y :=
        fun he => h ((encode_eq_iff_of_lawful hLaw x y).mp he)
      simp [h, hne]

/-- Macro-free `ExtCode` for `hop2PrgRedK` and `hop2PrfRedK`: extends `sessSpqrExtCode …
(atomicSpqrStateSplitTbl ℓ Pt w)` solely on `oPtEq` with `codeBlobEq w`. -/
@[expose] def hop2ExtCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  let E₀ := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  { E₀ with
    op := fun o ga la => if isPtEqOp o then codeBlobEq w ga la else E₀.op o ga la
    opLen := fun o la => if isPtEqOp o then la + 48 else E₀.opLen o la
    opReq := fun o ra => if isPtEqOp o then opReq ra else E₀.opReq o ra
    opX := fun o =>
      match o with
      | .inl (.inl (.inr .ptEq)) => fun v =>
        blobEqExtra w (BitCodec.encode v.1).length (BitCodec.encode v.2).length
      | o' => E₀.opX o' }

theorem hop2ExtCode_extOKOn_false {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hB : 28 ≤ B) :
    ExtOKOn (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) B
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have h0 := sessSpqrExtCode_extOKOn_false (M := RAMMacros.none) (enc := aEnc ℓ Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (w := w) (atomicSpqrStateSplitTbl ℓ Pt w) hB
  exact ⟨h0.findB_ok, h0.anyB_ok, h0.mapB_ok, h0.foldrB_ok, fun _ _ _ _ _ _ h _ => h.elim⟩

/-- Expressions generated by `unqueryPtEqC` on a `sessLiftOpPred pureOkOpB` computation. -/
@[expose] def ExprPureOrTopPtEq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) : Prop :=
  ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e ∨
    ∃ (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod PtT PtT))
      (ht : t = .bool),
      e = ht ▸ .op oPtEq ea ∧ ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) ea

private theorem hop2ExtCode_eq_spqr_on_pure {ℓ : ℕ} (w : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e →
      let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      let E₀ := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
      compileExpr w E e = compileExpr w E₀ e ∧ exprLen E e = exprLen E₀ e ∧
      exprReq E e = exprReq E₀ e ∧ exprExtra E e = exprExtra E₀ e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | op o _ ih =>
    rintro ⟨ho, ha⟩; obtain ⟨h1, h2, h3, h4⟩ := ih ha
    rcases o with ((((p | _) | _) | _) | _)
    · dsimp only [compileExpr, exprLen, exprReq, exprExtra]
      rw [h1, h2, h3, h4]; exact ⟨rfl, rfl, rfl, rfl⟩
    all_goals exact ho.elim
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    intro ha; obtain ⟨h1, h2, h3, h4⟩ := ih ha
    dsimp only [compileExpr, exprLen, exprReq, exprExtra]
    rw [h1, h2, h3, h4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
  | mapB _ _ _ iha ihb =>
    rintro ⟨ha, hb⟩; obtain ⟨a1, a2, a3, a4⟩ := iha ha; obtain ⟨b1, b2, b3, b4⟩ := ihb hb
    dsimp only [compileExpr, exprLen, exprReq, exprExtra]
    rw [a1, a2, a3, a4, b1, b2, b3, b4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | tset _ _ _ iha ihb ihc | foldrB _ _ _ _ iha ihb ihc =>
    rintro ⟨ha, hb, hc⟩
    obtain ⟨a1, a2, a3, a4⟩ := iha ha
    obtain ⟨b1, b2, b3, b4⟩ := ihb hb
    obtain ⟨c1, c2, c3, c4⟩ := ihc hc
    dsimp only [compileExpr, exprLen, exprReq, exprExtra]
    rw [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem compileExpr_hop2ExtCode_pure {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw64 : 64 ≤ w) (hw35 : 23 * w + 30 ≤ 128 * 35)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e) :
    GenOK w RAMMacros.none (aEnc ℓ Pt) 35
      (compileExpr w (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprLen (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprExtra (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e) e := by
  obtain ⟨h1, h2, h3, h4⟩ := hop2ExtCode_eq_spqr_on_pure w e he
  rw [h1, h2, h3, h4]
  exact compileExpr_sessSpqrExtCode_ok hw64 (by decide) hw35 (atomicSpqrStateSplitTbl ℓ Pt w)
    (atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hw64)
    (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) e he

theorem compileExpr_hop2ExtCode_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hLaw : LawfulBitCodec Pt) (hw64 : 64 ≤ w) (hw35 : 23 * w + 30 ≤ 128 * 35)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprPureOrTopPtEq e) :
    GenOK w RAMMacros.none (aEnc ℓ Pt) 35
      (compileExpr w (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprLen (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprExtra (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e) e := by
  rcases he with hpure | ⟨ea, rfl, rfl, ha⟩
  · exact compileExpr_hop2ExtCode_pure hw64 hw35 e hpure
  · exact gen_blobEq oPtEq (ptBlobEqSpec hLaw) ea _ _ _ _
      (compileExpr_hop2ExtCode_pure hw64 hw35 ea ha)

theorem hop2ExtCode_opTableOKSize {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    OpTableOKSize (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w).opX
      hop2PostOpPred 1600 1600 (sessPureOpSz ℓ Pt w) := by
  have hBase := sessSpqr1600_opTableOKSize (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw64
  intro o ho x
  rcases ho with hp | rfl
  · have hEq : (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w).opX o x =
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)).opX o x := by
      rcases o with ((((p | _) | _) | _) | _)
      · rfl
      all_goals exact hp.elim
    rw [hEq]; exact hBase o hp x
  · change blobEqExtra w (BitCodec.encode x.1).length (BitCodec.encode x.2).length ≤
      1600 * 2 + 1600 * 0
    have h1 := blobEqExtra_le_min w (BitCodec.encode x.1).length (BitCodec.encode x.2).length
    have hmin : min (BitCodec.encode x.1).length (BitCodec.encode x.2).length ≤ 768 :=
      (Nat.min_le_left _ _).trans (hPt768 x.1)
    have hdiv : min (BitCodec.encode x.1).length (BitCodec.encode x.2).length / w ≤ 12 := by
      have h64 := Nat.div_le_div_left
        (a := min (BitCodec.encode x.1).length (BitCodec.encode x.2).length) hw64 (by decide)
      omega
    omega

private theorem compMFTbl_orElse_spqr_bndN {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hwN : w ≤ N) :
    TblBnd ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))
      (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v)
      7 4225 N (compOpW ℓ Pt) :=
  TblBnd.orElse
    ((compMFTbl_bnd ℓ Pt w hw64 (N := N) (by omega) hwN).mono
      (fun _ _ => Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600))
        (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600)))
      le_rfl (by decide : 4221 ≤ 4225) (fun _ => le_rfl))
    ((atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 hwN (compSz ℓ Pt w) (fun _ => le_rfl)).mono
      (fun _ _ => le_rfl) le_rfl (by decide : 4221 ≤ 4225) (fun _ => Nat.zero_le _))

theorem hop2ExtCode_extR16 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ExtR 16 (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have hLb : ExtR 16 (loopBase (atomicPureOps ℓ Pt)) :=
    { findB := fun _ ra rb => by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
      anyB := fun _ ra rb => by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
      mapB := fun _ ra rb => by show max 5 (max ra (rb + 4)) ≤ _; omega
      foldrB := fun _ ra rb rc => by show max 5 (max rb (max (ra + 1) (rc + 4))) ≤ _; omega
      op := fun _ ra => by show ra ≤ _; omega }
  have h0 : ExtR 16
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
    sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR
      (withInlineE_extR _ _ hLb (compMFTbl_orElse_spqr_bndN hw64 (Nat.le_refl w)) (by decide)))))
  refine ⟨h0.findB, h0.anyB, h0.mapB, h0.foldrB, fun o ra => ?_⟩
  dsimp only [hop2ExtCode]; split_ifs
  · dsimp only [opReq]; omega
  · exact h0.op o ra

theorem hop2ExtCode_extL {ℓ w C_L : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ExtL C_L (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have h0 : ExtL C_L
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
    sumInl_extL (sumInl_extL (sumInl_extL (sumInl_extL
      (withInlineE_extL _ _ (loopBase_extL (atomicPureOps ℓ Pt) (by omega))
        (compMFTbl_orElse_spqr_bndN hw64 (Nat.le_refl w)) hC))))
  refine ⟨h0.findB, h0.anyB, h0.mapB, h0.foldrB, fun o la => ?_⟩
  dsimp only [hop2ExtCode]; split_ifs
  · omega
  · exact h0.op o la

end Hop2ExtCode

/-! ## §2. `withInlinePtEqEC`, `unqueryPtEqC` / `unqueryPtEqR`, & Propositional `OracleRAMTransducer` Equality -/

section UnqueryCompilerEq

/-- Type-valued witness that an oracle tag `g` has domain `Pt × Pt` and codomain `Bool`. -/
structure PtEqTagWit {ℓ : ℕ} {Pt : Type} (dom cod : Ty (atomicSig ℓ Pt)) : Type where
  dom_eq : dom = .prod PtT PtT
  cod_eq : cod = .bool

section CoreDefs

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Cast-clean `.ret (.op oPtEq e)` constructor reducing definitionally on `⟨rfl, rfl⟩`. -/
@[expose] def mkPtEqRet {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ tc :=
  match td, tc, hp, e with
  | _, _, ⟨rfl, rfl⟩, e' => .ret (.op oPtEq e')

/-- Tag classifier identifying `.inl ⟨.inl (.inl (.inr .ptEq)), _⟩` on `sessBaseIface`. -/
@[expose] def ptEqTagBase? [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
      Option (PtEqTagWit
        ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g)
        ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g))
  | .inl ⟨.inl (.inl (.inr .ptEq)), _⟩ => some ⟨rfl, rfl⟩
  | _ => none

/-- Tag classifier identifying `.inl ⟨.inl (.inl (.inr .ptEq)), _⟩` on `sessCoinBaseIface`. -/
@[expose] def ptEqTagCoin? [SampleableType Pt] :
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
      Option (PtEqTagWit
        ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).dom g)
        ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g))
  | .inl ⟨.inl (.inl (.inr .ptEq)), _⟩ => some ⟨rfl, rfl⟩
  | _ => none

/-- Override `EC₀` on `ptEqTag?` tags with `codeBlobEq w`, `(· + 48)`, and `opReq`. -/
@[expose] def withInlinePtEqEC {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (w : ℕ) (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J) :
    ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J :=
  { EC₀ with
    query := fun g ge le => match ptEqTag? g with | some _ => codeBlobEq w ge le | none => EC₀.query g ge le
    queryLen := fun g le => match ptEqTag? g with | some _ => le + 48 | none => EC₀.queryLen g le
    queryReq := fun g re => match ptEqTag? g with | some _ => opReq re | none => EC₀.queryReq g re }

/-- Replace every `Comp.query g e` matching `ptEqTag? g` with `Comp.ret (.op oPtEq e)`. -/
@[expose] def unqueryPtEqC {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (unqueryPtEqC ptEqTag? c) (unqueryPtEqC ptEqTag? k)
  | _, _, .ite b c d => .ite b (unqueryPtEqC ptEqTag? c) (unqueryPtEqC ptEqTag? d)
  | _, _, .caseOpt b c d => .caseOpt b (unqueryPtEqC ptEqTag? c) (unqueryPtEqC ptEqTag? d)
  | _, _, .caseSum b c d => .caseSum b (unqueryPtEqC ptEqTag? c) (unqueryPtEqC ptEqTag? d)
  | _, _, .sample s e => .sample s e
  | _, _, .query g e => match ptEqTag? g with | some hp => mkPtEqRet hp e | none => .query g e
  | _, _, .iter n e b => .iter n e (unqueryPtEqC ptEqTag? b)
  | _, _, .findM n e b => .findM n e (unqueryPtEqC ptEqTag? b)
  | _, _, .anyM n e b => .anyM n e (unqueryPtEqC ptEqTag? b)
  | _, _, .mapM n e b => .mapM n e (unqueryPtEqC ptEqTag? b)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (unqueryPtEqC ptEqTag? p) mk
  | _, _, .foldM K l z f => .foldM K l z (unqueryPtEqC ptEqTag? f)

/-- Reduction-level `unqueryPtEqC` across `init`, `handle`, and `finish`. -/
@[expose] def unqueryPtEqR {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out where
  σ := R.σ
  init := unqueryPtEqC ptEqTag? R.init
  handle := unqueryPtEqC ptEqTag? R.handle
  finish := unqueryPtEqC ptEqTag? R.finish

private theorem mkPtEqRet_rfl {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hp : PtEqTagWit (.prod PtT PtT) .bool)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod PtT PtT)) :
    mkPtEqRet (J := J) hp e = .ret (.op oPtEq e) := by
  cases hp; rfl

private theorem ptEqWit_elim {Γ : List (Ty (atomicSig ℓ Pt))} {dom cod : Ty (atomicSig ℓ Pt)}
    (P : ∀ d c, PtEqTagWit d c → Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ d → Prop)
    (hp : PtEqTagWit dom cod) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ dom)
    (h : ∀ e', P (.prod PtT PtT) .bool ⟨rfl, rfl⟩ e') : P dom cod hp e := by
  rcases hp with ⟨rfl, rfl⟩; exact h e

theorem compileComp_withInlinePtEqEC_eq {w : ℕ} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    compileComp w E (withInlinePtEqEC w ptEqTag? EC₀) cm =
      compileComp w E EC₀ (unqueryPtEqC ptEqTag? cm) ∧
    compLen E (withInlinePtEqEC w ptEqTag? EC₀) cm =
      compLen E EC₀ (unqueryPtEqC ptEqTag? cm) ∧
    compReq E (withInlinePtEqEC w ptEqTag? EC₀) cm =
      compReq E EC₀ (unqueryPtEqC ptEqTag? cm) := by
  induction cm with
  | ret _ | sample _ _ => exact ⟨rfl, rfl, rfl⟩
  | query g e =>
    dsimp only [compLen, unqueryPtEqC]
    cases h : ptEqTag? g with
    | none => dsimp only [compileComp, compileComp.compLen, compReq, withInlinePtEqEC]; rw [h]; exact ⟨rfl, rfl, rfl⟩
    | some hp =>
      dsimp only [compileComp, compileComp.compLen, compReq, withInlinePtEqEC]; rw [h]
      exact ptEqWit_elim (fun d c hp' e' =>
        let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
        codeBlobEq w (compileExpr w E e') (exprLen E e') = compileComp w E EC₀ (mkPtEqRet hp' e') ∧
        exprLen E e' + 48 = compileComp.compLen E EC₀ (mkPtEqRet hp' e') ∧
        opReq (exprReq E e') = compReq E EC₀ (mkPtEqRet hp' e'))
        hp e fun _ => ⟨rfl, rfl, rfl⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    have h1L : compileComp.compLen _ (withInlinePtEqEC w ptEqTag? EC₀) _ = _ := ih1.2.1
    have h2L : compileComp.compLen _ (withInlinePtEqEC w ptEqTag? EC₀) _ = _ := ih2.2.1
    dsimp only [compileComp, compLen, compileComp.compLen, compReq, unqueryPtEqC]
    rw [ih1.1, h1L, ih1.2.2, ih2.1, h2L, ih2.2.2]; exact ⟨rfl, rfl, rfl⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    have hL : compileComp.compLen _ (withInlinePtEqEC w ptEqTag? EC₀) _ = _ := ih.2.1
    dsimp only [compileComp, compLen, compileComp.compLen, compReq, unqueryPtEqC]
    rw [ih.1, hL, ih.2.2]; exact ⟨rfl, rfl, rfl⟩

theorem reSampC_unqueryPtEqC_eq {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (f : SampFn J) (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    reSampC f (unqueryPtEqC ptEqTag? cm) = unqueryPtEqC (J := reSampI J f) ptEqTag? (reSampC f cm) := by
  induction cm with
  | query g e =>
    dsimp only [unqueryPtEqC, reSampC]
    cases ptEqTag? g with
    | none => rfl
    | some hp =>
      exact ptEqWit_elim (fun d c hp' e' =>
        reSampC f (mkPtEqRet (J := J) hp' e') = mkPtEqRet (J := reSampI J f) hp' e')
        hp e fun _ => rfl
  | sample _ _ => dsimp only [unqueryPtEqC, reSampC]
  | _ => simp_all [unqueryPtEqC, reSampC]

theorem cost_unqueryPtEqC_bounds {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (hqCost : ∀ g hp, ptEqTag? g = some hp → J.qCost g = 2)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    cm.cost ≤ (unqueryPtEqC ptEqTag? cm).cost ∧ (unqueryPtEqC ptEqTag? cm).cost ≤ 3 * cm.cost := by
  have hmul : ∀ n a b, a ≤ b → b ≤ 3 * a → n * a ≤ n * b ∧ n * b ≤ 3 * (n * a) := fun n a b h1 h2 =>
    ⟨Nat.mul_le_mul_left n h1, (Nat.mul_le_mul_left n h2).trans (by rw [← Nat.mul_assoc, Nat.mul_comm n 3, Nat.mul_assoc])⟩
  induction cm with
  | ret _ | sample _ _ | bind _ _ _ _ | ite _ _ _ _ _ | caseOpt _ _ _ _ _ | caseSum _ _ _ _ _ =>
    dsimp only [unqueryPtEqC, Comp.cost]; omega
  | query g e =>
    dsimp only [unqueryPtEqC]; cases h : ptEqTag? g with
    | none => dsimp only [Comp.cost]; omega
    | some hp =>
      have hq := hqCost g hp h
      have hmk := ptEqWit_elim (fun d c hp' e' =>
        (mkPtEqRet (J := J) hp' e').cost = e'.cost + 3) hp e fun e' => by
          rw [mkPtEqRet_rfl]; rfl
      dsimp only [Comp.cost]; omega
  | iter n _ body ih | findM n _ body ih | anyM n _ body ih | mapM n _ body ih | foldM n _ _ body ih =>
    have := hmul n (body.cost + 1) ((unqueryPtEqC ptEqTag? body).cost + 1) (by omega) (by omega)
    dsimp only [unqueryPtEqC, Comp.cost]; omega
  | consumeFirstM K _ p mk ih =>
    have := hmul K (p.cost + mk.cost + 1) ((unqueryPtEqC ptEqTag? p).cost + mk.cost + 1) (by omega) (by omega)
    dsimp only [unqueryPtEqC, Comp.cost]; omega

@[expose] def hop2NativeRC [BitCodec Pt]
    {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (R_base : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out)
    (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF : ℕ) : RedCode :=
  let R_uq := unqueryPtEqR ptEqTag? R_base
  let rc₀ := nativeRC E EC₀ R_uq cc FB HB dst xI xS xF
  { init := { rc₀.init with xMax := 35 * (R_uq.init.cost - R_base.init.cost) + xI }
    step := { rc₀.step with xMax := 35 * (R_uq.handle.cost - R_base.handle.cost) + xS }
    fin := { rc₀.fin with xMax := 35 * (R_uq.finish.cost - R_base.finish.cost) + xF } }

theorem compileRedB_withInlinePtEqEC_eq {w : ℕ} [BitCodec Pt]
    {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (hqCost : ∀ g hp, ptEqTag? g = some hp → J.qCost g = 2)
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    (R_base : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out)
    (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF : ℕ) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    compileRedB 35 w E (withInlinePtEqEC w ptEqTag? EC₀) R_base
        (hop2NativeRC E EC₀ ptEqTag? R_base cc FB HB dst xI xS xF) =
      compileRedB 35 w E EC₀ (unqueryPtEqR ptEqTag? R_base)
        (nativeRC E EC₀ (unqueryPtEqR ptEqTag? R_base) cc FB HB dst xI xS xF) := by
  have hI := (compileComp_withInlinePtEqEC_eq (w := w) ptEqTag? EC₀ R_base.init).1
  have hS := (compileComp_withInlinePtEqEC_eq (w := w) ptEqTag? EC₀ R_base.handle).1
  have hF := (compileComp_withInlinePtEqEC_eq (w := w) ptEqTag? EC₀ R_base.finish).1
  have hcI := (cost_unqueryPtEqC_bounds ptEqTag? hqCost R_base.init).1
  have hcS := (cost_unqueryPtEqC_bounds ptEqTag? hqCost R_base.handle).1
  have hcF := (cost_unqueryPtEqC_bounds ptEqTag? hqCost R_base.finish).1
  dsimp only [compileRedB, mkTransducer, compilePhase, hop2NativeRC, phaseFuel, nativeRC,
    initPCN, handlePCN, finishPCN, unqueryPtEqR]
  rw [hI, hS, hF]; congr 1 <;> omega

theorem ptEqTagBase?_qCost [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    ∀ (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (hp : _),
      ptEqTagBase? g = some hp →
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).qCost g = 2 := by
  rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg
  · cases hg
  · cases hg
  · cases o <;> cases hg; rfl
  · cases hg
  · cases hg
  · cases hg

theorem ptEqTagCoin?_qCost [SampleableType Pt] :
    ∀ (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) (hp : _),
      ptEqTagCoin? g = some hp →
      (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).qCost g = 2 := by
  rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg
  · cases hg
  · cases hg
  · cases o <;> cases hg; rfl
  · cases hg
  · cases hg
  · cases hg

end CoreDefs

@[expose] def mkHop2PtPrfParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ) {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) :=
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let R_base := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) R
  { B := 35, E := E, EC := withInlinePtEqEC w ptEqTagBase? EC₀
    rc := hop2NativeRC E EC₀ ptEqTagBase? R_base cc spkSessFB (spkSessHB n) spkSessDst
      (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) }

@[expose] def mkHop2CoinParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ) {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let R_base := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  { B := 35, E := E, EC := withInlinePtEqEC w ptEqTagCoin? EC₀
    rc := hop2NativeRC E EC₀ ptEqTagCoin? R_base cc spkSessFB (spkSessHB n) spkSessDst
      (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) }

private theorem compileRedB_hop2_reSamp_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (hw0 : 0 < w) (f : SampFn J)
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (hqCost : ∀ g hp, ptEqTag? g = some hp → J.qCost g = 2)
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    (R_base : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let R_uq := unqueryPtEqR (J := reSampI J f) ptEqTag? (reSampR f R_base)
    compileRedB 35 w E (withInlinePtEqEC w ptEqTag? EC₀) R_base
        (hop2NativeRC E EC₀ ptEqTag? R_base cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) =
      compileRedB 35 w E (reSampEC f EC₀) R_uq
        (nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) := by
  intro E cc R_uq
  have hReEq : reSampR f (unqueryPtEqR ptEqTag? R_base) = R_uq := by
    dsimp only [R_uq, reSampR, unqueryPtEqR]
    rw [reSampC_unqueryPtEqC_eq, reSampC_unqueryPtEqC_eq, reSampC_unqueryPtEqC_eq]
  rw [compileRedB_withInlinePtEqEC_eq (w := w) ptEqTag? hqCost EC₀ R_base cc spkSessFB
      (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n),
    ← compileRedB_reSampR f 35 w E EC₀ (unqueryPtEqR ptEqTag? R_base),
    ← nativeRC_reSampR_eq f E EC₀, hReEq]

theorem compileSessBaseAdv_hop2_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R))
    compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
        (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
      compileRedB 35 w E (reSampEC f EC₀) R_uq
        (nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) :=
  compileRedB_hop2_reSamp_eq hw0 _ ptEqTagBase? ptEqTagBase?_qCost _ _

theorem compileSessCoinBase_hop2_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
    compileSessCoinBase w
        (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
      compileRedB 35 w E (reSampEC f EC₀) R_uq
        (nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) :=
  compileRedB_hop2_reSamp_eq hw0 _ ptEqTagCoin? ptEqTagCoin?_qCost _ _

/-! ### Static AST preservation across `unqueryPtEqC` / `unqueryPtEqR` -/

/-- Expression-predicate lift across `Comp` constructors. -/
@[expose] def CompPE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {J : Iface S T}
    (PE : ∀ {Γ' : List (Ty S)} {t' : Ty S}, Expr O Γ' t' → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O J Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => PE e
  | _, _, .bind c k => CompPE PE c ∧ CompPE PE k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    PE b ∧ CompPE PE c ∧ CompPE PE d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    PE e ∧ CompPE PE b
  | _, _, .consumeFirstM _ l p mk => PE l ∧ CompPE PE p ∧ PE mk
  | _, _, .foldM _ l z f => PE l ∧ PE z ∧ CompPE PE f

section StaticAST

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem queriesIn_unqueryPtEqC {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    QueriesIn (fun g => (ptEqTag? g).isNone = true) (unqueryPtEqC ptEqTag? cm) := by
  induction cm with
  | ret _ | sample _ _ => trivial
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases h : ptEqTag? g with
    | none => simp [QueriesIn, h]
    | some hp =>
      exact ptEqWit_elim (fun d c hp' e' =>
        QueriesIn (fun g => (ptEqTag? g).isNone = true) (mkPtEqRet (J := J) hp' e'))
        hp e fun _ => trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1, ih2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

theorem compPE_unqueryPtEqC {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t}
    (hcm : CompOps (sessLiftOpPred (fun p => pureOkOpB p = true)) cm) :
    CompPE ExprPureOrTopPtEq (unqueryPtEqC ptEqTag? cm) := by
  induction cm with
  | ret _ | sample _ _ => exact Or.inl hcm
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => exact Or.inl hcm
    | some hp =>
      exact ptEqWit_elim (fun d c hp' e' =>
        ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e' →
        CompPE ExprPureOrTopPtEq (mkPtEqRet (J := J) hp' e'))
        hp e (fun e' he => Or.inr ⟨e', rfl, rfl, he⟩) hcm
  | bind _ _ ih1 ih2 => exact ⟨ih1 hcm.1, ih2 hcm.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨Or.inl hcm.1, ih1 hcm.2.1, ih2 hcm.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    exact ⟨Or.inl hcm.1, ih hcm.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨Or.inl hcm.1, ih hcm.2.1, Or.inl hcm.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨Or.inl hcm.1, Or.inl hcm.2.1, ih hcm.2.2⟩

theorem compOps_unqueryPtEqC {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {P : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop} (hPt : P oPtEq)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t}
    (hcm : CompOps P cm) : CompOps P (unqueryPtEqC ptEqTag? cm) := by
  induction cm with
  | ret _ | sample _ _ => exact hcm
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => exact hcm
    | some hp =>
      exact ptEqWit_elim (fun d c hp' e' =>
        ExprOps P e' → CompOps P (mkPtEqRet (J := J) hp' e'))
        hp e (fun _ he => ⟨hPt, he⟩) hcm
  | bind _ _ ih1 ih2 => exact ⟨ih1 hcm.1, ih2 hcm.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨hcm.1, ih1 hcm.2.1, ih2 hcm.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨hcm.1, ih hcm.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨hcm.1, ih hcm.2.1, hcm.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨hcm.1, hcm.2.1, ih hcm.2.2⟩

theorem redOps_unqueryPtEqR {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out}
    (hR : RedOps (sessLiftOpPred (fun p => pureOkOpB p = true)) R) :
    RedOps hop2PostOpPred (unqueryPtEqR ptEqTag? R) :=
  ⟨compOps_unqueryPtEqC ptEqTag? (Or.inr rfl) (CompOps.mono (fun _ => Or.inl) R.init hR.1),
   compOps_unqueryPtEqC ptEqTag? (Or.inr rfl) (CompOps.mono (fun _ => Or.inl) R.handle hR.2.1),
   compOps_unqueryPtEqC ptEqTag? (Or.inr rfl) (CompOps.mono (fun _ => Or.inl) R.finish hR.2.2)⟩

theorem compNodes_unqueryPtEqC_le {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    compNodes (unqueryPtEqC ptEqTag? cm) ≤ 2 * compNodes cm := by
  induction cm with
  | ret _ | sample _ _ => dsimp only [unqueryPtEqC, compNodes]; omega
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => dsimp only [compNodes]; omega
    | some hp =>
      exact ptEqWit_elim (fun d c hp' e' =>
        compNodes (mkPtEqRet (J := J) hp' e') ≤ 2 * (1 + exprNodes e'))
        hp e fun e' => by
          rw [mkPtEqRet_rfl]; change 1 + (1 + exprNodes e') ≤ 2 * (1 + exprNodes e'); omega
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [unqueryPtEqC, compNodes]; omega
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [unqueryPtEqC, compNodes]; omega

theorem compOpW_unqueryPtEqC_eq [BitCodec Pt] {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW (sessPureOpW ℓ Pt)
        (unqueryPtEqC ptEqTag? cm) =
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW (sessPureOpW ℓ Pt) cm := by
  induction cm with
  | ret _ | sample _ _ => rfl
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => rfl
    | some hp =>
      exact ptEqWit_elim (fun d c hp' e' =>
        Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW (sessPureOpW ℓ Pt)
          (mkPtEqRet (J := J) hp' e') =
          Computational.Proofs.WordRAM.Compile.CodeSizeDepth.exprOpW (sessPureOpW ℓ Pt) e')
        hp e fun _ => Nat.zero_add _
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [unqueryPtEqC, Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW]
    rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [unqueryPtEqC, Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW]
    rw [ih]

end StaticAST

private theorem asmCompileComp_of_exprPE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {PE : ∀ {Γ' : List (Ty S)} {t' : Ty S}, Expr O Γ' t' → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), PE e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompPE PE cm) (hU : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk => CompOKG_ret e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k _ _ _ _ _ h ihc ihk => intro hO hU; exact genC_bind c k (ihc hO.1 hU.1) (ihk hO.2 hU.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hO hU; exact (genC_ite b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (by omega)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hO hU; exact (genC_caseOpt e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (by omega)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hO hU; exact (genC_caseSum e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (by omega)).mono_X h
  | sample s e _ h => intro hO _; exact (genC_sample s e hsc (hExpr e hO)).mono_X h
  | query g e _ h => intro hO hU; exact (genC_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
    intro hO hU; exact (genC_iter n e body Y (hExpr e hO.1) (ihb hO.2 hU) hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp =>
    intro hO hU; exact (genC_findM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | anyM K l p _ _ _ h ihp =>
    intro hO hU; exact (genC_anyM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | mapM K l f _ _ _ h ihf =>
    intro hO hU; exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hO hU
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hU)
      (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hO hU
    exact (genC_foldM K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU) hY (by omega)).mono_X h

private theorem preReSampAtomicSampCode_R16 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type}
    {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (hJ : J.smp = atomicBaseSamplers ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    SampR 16 (preReSampAtomicSampCode hJ w hw0) := by
  rcases J with ⟨_, _, _, _, _, _, _, _, smp⟩; dsimp only at hJ; subst hJ
  exact ⟨fun _ => by change 1 + 2 ≤ 16; decide⟩

private theorem sessBasePtPrfQueryCodeTight_R16 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 16 (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
    · exact nomatch h
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · dsimp only [sessBasePtPrfQueryCodeTight]
      by_cases ho : Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'; simp only [show Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
        change 1 + 2 ≤ 16; decide
    · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | (change 1 + 2 ≤ 16; decide)
    · change 1 + 2 ≤ 16; decide

private theorem sessCoinBaseQueryCodeTight_R16 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 16 (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
    · exact nomatch h
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · dsimp only [sessCoinBaseQueryCodeTight]
      by_cases ho : Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'; simp only [show Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
        change 1 + 2 ≤ 16; decide
    · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | (change 1 + 2 ≤ 16; decide)
    · exact nomatch g₀

private theorem sessTbl_post_exprNodes_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 := by
  rintro ((((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _) h
  · exact nomatch h
  all_goals
    dsimp only [sessTbl, ReductionDsl.OpQuerySess.OpQTbl.sum,
      ReductionDsl.OpQuerySess.fig8Tbl, ReductionDsl.OpQuerySess.fsTbl,
      ReductionDsl.OpQuerySess.ptEncTbl, ReductionDsl.OpQuerySess.symTbl,
      ReductionDsl.OpQuerySess.grpTbl, ReductionDsl.OpQuerySess.ptDecTbl,
      ReductionDsl.OpQuerySess.curveTbl, ReductionDsl.OpQuerySess.spqrTbl,
      Option.map, Option.get, Expr.inlOps, Expr.inrOps, exprNodes]; omega

private theorem hop2_compReq_le_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T')
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (hTbl : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4)
    (stbl : SampQTbl (withAtomicSmp I₀) T')
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (QC : QueryCode (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (hQR : QueryR 16 QC)
    (ptEqTag? : (g : (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)).Tag) →
      Option (PtEqTagWit ((withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)).dom g)
        ((withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)).cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I₀) Γ t)
    (hno : LiftCompileSessPt.noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl cm) = true) :
    let hw0 : 0 < w := by omega
    compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) QC concreteCompMapCfmCode))
      (unqueryPtEqC (J := reSampI _ f) ptEqTag?
        (reSampC f (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno))) ≤ 1024 * cm.size := by
  intro hw0; rw [← reSampC_unqueryPtEqC_eq, compReq_reSampC]
  have h1 := compReq_le_nodes (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
    (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) QC concreteCompMapCfmCode)
    (by decide : 4 ≤ 16) (hop2ExtCode_extR16 hw64)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCode_R16 rfl w hw0) hQR
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 16)))
    (unqueryPtEqC ptEqTag? (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno))
  have h2 := compNodes_unqueryPtEqC_le ptEqTag? (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno)
  rw [compNodes_dropSamplePtC_eq (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) _ hno] at h2
  have h3 := compNodes_liftC_le (withAtomicSmp I₀) Emb tbl stbl hTbl cm
  have h4 := compNodes_le_size cm
  exact h1.trans ((Nat.mul_le_mul_left 16 h2).trans ((Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 2 h3)).trans (by omega)))

theorem hop2PtPrf_compReq_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode))
      (unqueryPtEqC (J := reSampI _ f) ptEqTagBase?
        (reSampC f (dropSamplePtC
          (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
          (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
            (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
            (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
          (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) cm)))) ≤ 1024 * cm.size :=
  hop2_compReq_le_core hw64 (extractPtPrfBaseIface ℓ Pt) _ _
    (sessTbl_post_exprNodes_local _ C K Dh encPt encT decT lam) _ _ _
    (sessBasePtPrfQueryCodeTight_R16 ℓ Pt C K Dh encPt encT decT lam w (by omega)) ptEqTagBase? cm _

theorem hop2Coin_compReq_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode))
      (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin?
        (reSampC f (dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
          (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
            (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
          (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)))) ≤ 1024 * cm.size :=
  hop2_compReq_le_core hw64 (coinOnlyIface ℓ Pt) _ _
    (sessTbl_post_exprNodes_local _ C K Dh encPt encT decT lam) _ _ _
    (sessCoinBaseQueryCodeTight_R16 ℓ Pt C K Dh encPt encT decT lam w (by omega)) ptEqTagCoin? cm _

private theorem hop2_tight_redGenOK1_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (J_re : Iface (atomicSig ℓ Pt) (unifSpec + T))
    [qc : BitCodec (Σ g : J_re.Tag, (J_re.dom g).denote)]
    [ac : BitCodec (Σ q' : (Σ g : J_re.Tag, (J_re.dom g).denote), (wireSpec J_re).Range q')]
    (hRand : J_re.smp = Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
      ReductionDsl.AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)))
    (A : AnsPred J_re) (QC_re : QueryCode J_re)
    (ptEqTag? : (g : J_re.Tag) → Option (PtEqTagWit (J_re.dom g) (J_re.cod g)))
    (hQC : QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (fun _ => True) QC_re)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re G Cd rIn aIn aOut out)
    (hOpsPure : RedOps (sessLiftOpPred (fun o => pureOkOpB o = true)) R_re) :
    RedGenOK1 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      35 w RAMMacros.none (aEnc ℓ Pt) A (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (asmExtCodeC (atomicSampCodeR (I := J_re) w (by omega) hRand) QC_re concreteCompMapCfmCode)
      (unqueryPtEqR (J := J_re) ptEqTag? R_re) := by
  have hsamp : SampCodeOK (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (atomicSampCodeR (I := J_re) w (by omega) hRand) := by
    rw [← sEnc_eq_aEnc ℓ Pt]; exact atomicSampCodeR_ok35' (I := J_re) (qc := qc) (ac := ac) A hw64 hRand
  have hQok : QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (fun g => (ptEqTag? g).isNone = true) QC_re := fun g _ => hQC g trivial
  have hExp := fun {Γ' t'} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') (he : ExprPureOrTopPtEq e) =>
    compileExpr_hop2ExtCode_ok hLaw hw64 (by omega) e he
  exact
    { init := fun hX => asmCompileComp_of_exprPE _ _ _ concreteCompMapCfmCode _ hExp hsamp hQok
        (concreteCompMapCfmCode_ok le_rfl) (by decide) hX (compPE_unqueryPtEqC ptEqTag? hOpsPure.1)
        (queriesIn_unqueryPtEqC ptEqTag? R_re.init)
      handle := fun hX => asmCompileComp_of_exprPE _ _ _ concreteCompMapCfmCode _ hExp hsamp hQok
        (concreteCompMapCfmCode_ok le_rfl) (by decide) hX (compPE_unqueryPtEqC ptEqTag? hOpsPure.2.1)
        (queriesIn_unqueryPtEqC ptEqTag? R_re.handle)
      finish := fun hX => asmCompileComp_of_exprPE _ _ _ concreteCompMapCfmCode _ hExp hsamp hQok
        (concreteCompMapCfmCode_ok le_rfl) (by decide) hX (compPE_unqueryPtEqC ptEqTag? hOpsPure.2.2)
        (queriesIn_unqueryPtEqC ptEqTag? R_re.finish) }

theorem hop2PtPrf_tight_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f)
      _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode))
      (unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R))) := by
  intro hw0 f BR; rw [reSampEC_sessBase_eq w hw0]
  exact hop2_tight_redGenOK1_core hLaw hw64 _hw192
    (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f)
    (qc := BR.domCodec) (ac := BR.pairCodec) rfl
    (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) _ ptEqTagBase?
    (sessBasePtPrfQueryCodeTight_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    _ (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps)

theorem hop2Coin_tight_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f) _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode))
      (unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))) := by
  intro hw0 f BR; rw [reSampEC_sessCoinBase_eq w hw0]
  exact hop2_tight_redGenOK1_core hLaw hw64 _hw192
    (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
    (qc := BR.domCodec) (ac := BR.pairCodec) rfl
    (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) _ ptEqTagCoin?
    (sessCoinBaseQueryCodeTight_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    _ (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps)

end UnqueryCompilerEq

/-! ## §3. `hop2*DynKit`, `Hop2LiftCtx`, Unified `Hop2RuntimeBounds`, & `dynPatchInitOnlyRed` Transfer -/

section Hop2DynKitAndLiftCtx

@[expose] noncomputable def hop2DynKit_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}
    (hSmp : J.smp = atomicBaseSamplers ℓ Pt) (f : SampFn J)
    (hRand : (reSampI J f).smp = Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
      ReductionDsl.AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)))
    (A : AnsPred (reSampI J f))
    (hFin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll (reSampI J f) A)
    (QC : QueryCode J)
    (hECeq : reSampEC f (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (preReSampAtomicSampCode hSmp w (by omega)) QC concreteCompMapCfmCode) =
      asmExtCodeC (atomicSampCodeR (I := reSampI J f) w (by omega) hRand) (reSampQC f QC)
        concreteCompMapCfmCode) :
    DynKit (I := reSampI J f) w RAMMacros.none (aEnc ℓ Pt) A
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode hSmp w (by omega)) QC concreteCompMapCfmCode)) :=
  DynKit.ofSize (I := reSampI J f) (A := A)
    (hop2ExtCode_extOKOn_false (by decide)) hFin (hop2ExtCode_opTableOKSize hw64 hPt768)
    (fun _ _ => 6) (fun g x => QC.XQ g x + 6) (fun e _ => ExprOps hop2PostOpPred e)
    (fun e ρ he => exprCalls_of_exprOps e ρ he)
    (fun s' _ e ρ _ => by
      rw [hECeq]
      change (atomicSampCodeR (I := reSampI J f) w (by omega) hRand).XS s' (e.eval ρ) + 6 ≤ 6
      have h0 : (atomicSampCodeR (I := reSampI J f) w (by omega) hRand).XS s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w (by omega)) hRand s' (e.eval ρ)
      omega)
    (fun _ _ _ _ _ => by rw [hECeq]; exact le_rfl)

@[expose] noncomputable def hop2PtPrfDynKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    DynKit (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      w RAMMacros.none (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam : AnsPred (reSampI _ f))
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode)) :=
  hop2DynKit_core hw64 hPt768 rfl
    (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (by omega)) rfl
    (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
    (sessBasePtPrf_gsuppFiniteAll_tight hLaw w (by omega))
    (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w (by omega))
    (reSampEC_sessBase_eq w (by omega) _)

@[expose] noncomputable def hop2CoinDynKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    DynKit (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      w RAMMacros.none (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam : AnsPred (reSampI _ f))
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode)) :=
  hop2DynKit_core hw64 hPt768 rfl
    (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (by omega)) rfl
    (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
    (sessCoinBase_gsuppFiniteAll_tight hLaw w (by omega))
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w (by omega))
    (reSampEC_sessCoinBase_eq w (by omega) _)

theorem hop2PtPrfDynKit_W_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    (hop2PtPrfDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hw64).W =
      (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hw64).W := rfl

theorem hop2CoinDynKit_W_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    (hop2CoinDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hw64).W =
      (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hw64).W := rfl

section NoPtEqAndLiftCtx

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `true` iff an unlifted `Comp` contains no `.grp .ptEq` operator node. -/
@[expose] def noPtEqC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noPtEqE e
  | _, _, .bind c k => noPtEqC c && noPtEqC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    noPtEqE b && noPtEqC c && noPtEqC d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    noPtEqE e && noPtEqC b
  | _, _, .consumeFirstM _ l p mk => noPtEqE l && noPtEqC p && noPtEqE mk
  | _, _, .foldM _ l z f => noPtEqE l && noPtEqE z && noPtEqC f

@[expose] def ctxPtEqTag? {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hRaw : ∀ h : (ctx.tbl oPtEq).isSome = true, ((ctx.tbl oPtEq).get h).raw = .bool) :
    (g : ctx.J_rs.Tag) → Option (PtEqTagWit (ctx.J_rs.dom g) (ctx.J_rs.cod g))
  | .inl ⟨.inl (.inl (.inr .ptEq)), h⟩ => some ⟨rfl, hRaw h⟩
  | _ => none

private theorem exprOps_of_noPtEqE :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      noPtEqE e = true → ExprOps (fun o => isPtEqOp o = false) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
    fun _ => trivial
  | _, _, .op _ a => fun h => by
    obtain ⟨hno_o, ha⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨(Bool.not_eq_true _).mp (by simpa using hno_o), exprOps_of_noPtEqE a ha⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOps_of_noPtEqE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => fun h =>
    ⟨exprOps_of_noPtEqE a (Bool.and_eq_true_iff.mp h).1,
     exprOps_of_noPtEqE b (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => fun h => by
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact ⟨exprOps_of_noPtEqE a h1, exprOps_of_noPtEqE b h2, exprOps_of_noPtEqE c h3⟩

private theorem compOps_of_noPtEqC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      noPtEqC c = true → CompOps (fun o => isPtEqOp o = false) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_of_noPtEqE e
  | _, _, .bind c k => fun h =>
    ⟨compOps_of_noPtEqC c (Bool.and_eq_true_iff.mp h).1,
     compOps_of_noPtEqC k (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => fun h => by
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact ⟨exprOps_of_noPtEqE b h1, compOps_of_noPtEqC c h2, compOps_of_noPtEqC d h3⟩
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => fun h =>
    ⟨exprOps_of_noPtEqE e (Bool.and_eq_true_iff.mp h).1,
     compOps_of_noPtEqC b (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .consumeFirstM _ l p mk => fun h => by
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact ⟨exprOps_of_noPtEqE l h1, compOps_of_noPtEqC p h2, exprOps_of_noPtEqE mk h3⟩
  | _, _, .foldM _ l z f => fun h => by
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact ⟨exprOps_of_noPtEqE l h1, exprOps_of_noPtEqE z h2, compOps_of_noPtEqC f h3⟩

private theorem queriesIn_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    ⟨queriesIn_true c, queriesIn_true k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true b

private theorem unqueryPtEqC_eq_self_of_queriesIn {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      QueriesIn (fun g => (ptEqTag? g).isNone = true) cm → unqueryPtEqC ptEqTag? cm = cm
  | _, _, .ret _ | _, _, .sample _ _ => fun _ => rfl
  | _, _, .query g _ => fun h => by
    dsimp only [unqueryPtEqC]; cases hp : ptEqTag? g with
    | none => rfl | some _ => simp [QueriesIn, hp] at h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    fun ⟨h1, h2⟩ => by
      dsimp only [unqueryPtEqC]
      rw [unqueryPtEqC_eq_self_of_queriesIn ptEqTag? c h1, unqueryPtEqC_eq_self_of_queriesIn ptEqTag? k h2]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
    fun h => by dsimp only [unqueryPtEqC]; rw [unqueryPtEqC_eq_self_of_queriesIn ptEqTag? b h]

private theorem queriesIn_dropSamplePtC [SampleableType Pt] {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp J) Γ t)
      (hno : LiftCompileSessPt.noSamp isSamplePt cm = true),
      QueriesIn (I := withAtomicSmp J) U cm → QueriesIn (I := withBaseSmp J) U (dropSamplePtC cm hno)
  | _, _, .ret _ => fun _ _ => trivial
  | _, _, .sample s _ => by
    rcases s with _ | _ | (_ | _ | _ | _) <;>
      exact fun hno _ => by first | exact Bool.noConfusion hno | exact trivial
  | _, _, .query _ _ => fun _ h => h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    fun _ h => ⟨queriesIn_dropSamplePtC c _ h.1, queriesIn_dropSamplePtC k _ h.2⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => fun _ h => queriesIn_dropSamplePtC b _ h

private theorem unqueryPtEqC_lift_of_noPtEqC [SampleableType Pt] {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T')
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (stbl : SampQTbl (withAtomicSmp I₀) T')
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (ptEqTag? : (g : (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).Tag) →
      Option (PtEqTagWit ((reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).dom g)
        ((reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).cod g)))
    (hTag : ∀ g : (withOpQ (withAtomicSmp I₀) Emb tbl stbl).Tag,
      (match g with | .inl ⟨o, _⟩ => isPtEqOp o = false | _ => True) → (ptEqTag? g).isNone = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I₀) Γ t)
    (hnoPt : noPtEqC c = true)
    (hnoSamp : LiftCompileSessPt.noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl c) = true) :
    unqueryPtEqC (J := reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f) ptEqTag?
      (reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
        (liftC (withAtomicSmp I₀) Emb tbl stbl c) hnoSamp)) =
      reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
        (liftC (withAtomicSmp I₀) Emb tbl stbl c) hnoSamp) :=
  unqueryPtEqC_eq_self_of_queriesIn ptEqTag? _
    ((Computational.Proofs.WordRAM.Compile.ReSamp.queriesIn_reSampC f (fun g => (ptEqTag? g).isNone = true) _).mpr
      (queriesIn_dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) _ hnoSamp
        (Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn.mono
          (I := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
          (fun g hg => hTag g (by cases g with | inl a => exact hg | inr _ => trivial)) _
          (queriesIn_liftC
            (U := fun g : (withOpQ (withAtomicSmp I₀) Emb tbl stbl).Tag =>
              match g with | .inl ⟨o, _⟩ => isPtEqOp o = false | _ => True)
            (fun _ _ => trivial) c
            (CompOps.mono (P := fun o => isPtEqOp o = false)
              (Q := fun o => ∀ (_ : (tbl o).isSome = true), isPtEqOp o = false)
              (fun _ h _ => h) c (compOps_of_noPtEqC c hnoPt))
            (queriesIn_true c)))))

theorem unqueryPtEqC_liftReC_of_noPtEqC {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hRaw : ∀ h : (ctx.tbl oPtEq).isSome = true, ((ctx.tbl oPtEq).get h).raw = .bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (hno : noPtEqC c = true) :
    unqueryPtEqC (ctxPtEqTag? ctx hRaw) (ctx.liftReC c) = ctx.liftReC c :=
  unqueryPtEqC_lift_of_noPtEqC ctx.I₀ ctx.Emb ctx.tbl ctx.stbl ctx.f (ctxPtEqTag? ctx hRaw)
    (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h <;>
          first | (cases o <;> first | exact Bool.noConfusion h | rfl) | rfl)
    c hno _

private theorem dite_true_eq_local {α : Sort _} {b : Bool} (hb : b = true)
    (t : (b = true) → α) (f : ¬(b = true) → α) : (if h : b = true then t h else f h) = t hb := by
  subst hb; rfl

theorem ok_unquery_ptEq {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hSom : (ctx.tbl oPtEq).isSome = true) (hRaw : ((ctx.tbl oPtEq).get hSom).raw = .bool)
    (hPost : ∀ Γ', HEq (((ctx.tbl oPtEq).get hSom).postE Γ')
      (.var .zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (.bool :: .prod PtT PtT :: Γ') .bool))
    (hWfPtEq : ∀ x, ctx.W.f oPtEq x ≤ 8000)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod PtT PtT))
    (hno : noPtEqE ea = true) {Ba : ℕ}
    (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
      (unqueryPtEqC (ctxPtEqTag? ctx (fun _ => hRaw)) (ctx.liftReE (.op oPtEq ea)))
      (fun _ _ => True) (Ba + 8192) := by
  let J₀ := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
  have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.op oPtEq ea) =
      .bind (liftE _ _ _ _ ea) (.bind (.query (I := J₀) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
        (.ret (((ctx.tbl oPtEq).get hSom).postE _))) := by
    dsimp only [liftE]; exact dite_true_eq_local hSom _ _
  have hle : ctx.liftReE (.op oPtEq ea) =
      .bind (ctx.liftReE ea) (.bind (.query (I := ctx.J_rs) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
        (.ret (((ctx.tbl oPtEq).get hSom).postE _))) := by
    have hgen : ∀ (c₁ : Comp _ J₀ Γ .bool) (h₁ : LiftCompileSessPt.noSamp (J := J₀) isSamplePt c₁ = true),
        c₁ = .bind (liftE _ _ _ _ ea) (.bind (.query (I := J₀) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
          (.ret (((ctx.tbl oPtEq).get hSom).postE _))) →
        ∀ (h_ea : LiftCompileSessPt.noSamp (J := J₀) isSamplePt (liftE _ _ _ _ ea) = true),
          reSampC ctx.f (dropSamplePtC (J := J₀) c₁ h₁) =
            .bind (reSampC ctx.f (dropSamplePtC (J := J₀) (liftE _ _ _ _ ea) h_ea))
              (.bind (.query (I := ctx.J_rs) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
                (.ret (((ctx.tbl oPtEq).get hSom).postE _))) := by
      intro _ _ heq _; subst heq; rfl
    exact hgen _ _ hl _
  rw [hle]; dsimp only [unqueryPtEqC, ctxPtEqTag?]
  have hNoEa : unqueryPtEqC (ctxPtEqTag? ctx (fun _ => hRaw)) (ctx.liftReE ea) = ctx.liftReE ea :=
    unqueryPtEqC_liftReC_of_noPtEqC ctx (fun _ => hRaw) (.ret ea) hno
  rw [hNoEa]
  have hFitOp : Fits w (80 * w) :=
    (by have := ctx.hw192; omega : 80 * w < 2 ^ 64).trans_le (Nat.pow_le_pow_right (by decide) ctx.hw64)
  have hio : ∀ v, Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW oPtEq v + 1) = 80 * w := fun _ => by
    simp [Computational.Proofs.WordRAM.Compile.Interface.opFitsK, Ops.ioW, oPtEq,
      atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicGroupOps, Ops.sum,
      _root_.ReductionDsl.AtomicGroupOp.dom, _root_.ReductionDsl.AtomicGroupOp.cod,
      PtT, Ty.io, atomicSig, _root_.ReductionDsl.AtomicSort.io]; omega
  have hTail : ∀ {tc : Ty (atomicSig ℓ Pt)} (hc : tc = .bool)
      (post' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (tc :: .prod PtT PtT :: Γ) .bool),
      HEq post' (.var .zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (.bool :: .prod PtT PtT :: Γ) .bool) →
      SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun _ : Env (.prod PtT PtT :: Γ) => True)
        (.bind (mkPtEqRet ⟨rfl, hc⟩ (.var .zero)) (.ret post')) (fun _ _ => True) 8000 := by
    intro _ hc _ hp; cases hc; cases eq_of_heq hp
    exact SessOK.bind (Qb := fun _ _ => True)
      (SessOK.ret (w := w) (enc := aEnc ℓ Pt) ctx.A ctx.W (P := fun _ => True)
        (e := .op oPtEq (.var .zero)) (Q := fun _ _ => True) (B := 8000)
        (fun ρ' _ _ => by cases ρ' with | cons v _ => exact ⟨trivial, trivial, by rw [hio]; exact hFitOp⟩)
        (fun _ _ _ => trivial)
        (fun ρ' _ _ => by cases ρ' with | cons v _ => change 0 + ctx.W.f oPtEq v ≤ 8000; have := hWfPtEq v; omega))
      (SessOK.ret (w := w) (enc := aEnc ℓ Pt) ctx.A ctx.W (P := fun _ => True ∧ True)
        (e := .var .zero) (Q := fun _ _ => True) (B := 0)
        (fun ρ' _ hEnv => by cases ρ' with | cons _ _ => exact hEnv.1)
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
  exact (SessOK.bind ha
    ((hTail hRaw (((ctx.tbl oPtEq).get hSom).postE Γ) (hPost Γ)).conseq (B' := 8000)
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem unqueryPtEqC_renameM_eq {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t)
      (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      unqueryPtEqC ptEqTag? (cm.renameM ξ) = (unqueryPtEqC ptEqTag? cm).renameM ξ
  | _, _, _, .ret _, _ | _, _, _, .sample _ _, _ => rfl
  | _, _, _, .query g e, ξ => by
    dsimp only [Comp.renameM, unqueryPtEqC]
    cases ptEqTag? g with
    | none => rfl
    | some hp =>
      exact ptEqWit_elim (fun d c hp' e' =>
        mkPtEqRet (J := J) hp' (e'.renameM ξ) = (mkPtEqRet (J := J) hp' e').renameM ξ)
        hp e fun e' => by rw [mkPtEqRet_rfl, mkPtEqRet_rfl]; rfl
  | _, _, _, .bind c k, _ | _, _, _, .ite _ c k, _ | _, _, _, .caseOpt _ c k, _
  | _, _, _, .caseSum _ c k, _ => by
    dsimp only [Comp.renameM, unqueryPtEqC]
    rw [unqueryPtEqC_renameM_eq ptEqTag? c, unqueryPtEqC_renameM_eq ptEqTag? k]
  | _, _, _, .iter _ _ b, _ | _, _, _, .findM _ _ b, _ | _, _, _, .anyM _ _ b, _
  | _, _, _, .mapM _ _ b, _ | _, _, _, .consumeFirstM _ _ b _, _
  | _, _, _, .foldM _ _ _ b, _ => by
    dsimp only [Comp.renameM, unqueryPtEqC]; rw [unqueryPtEqC_renameM_eq ptEqTag? b]

end NoPtEqAndLiftCtx

/-- Unified inline-`.ptEq` `SessOK` context (`Hop2LiftCtx`). -/
structure Hop2LiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  base : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam
  hSomPtEq : (base.tbl oPtEq).isSome = true
  hRawPtEq : ((base.tbl oPtEq).get hSomPtEq).raw = .bool
  hPostPtEq : ∀ Γ', HEq (((base.tbl oPtEq).get hSomPtEq).postE Γ')
    (.var .zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.bool :: .prod PtT PtT :: Γ') .bool)
  hWfPtEq : ∀ x, base.W.f oPtEq x ≤ 8000

namespace Hop2LiftCtx

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)

@[expose] def ptEqTag? :
    (g : hctx.base.J_rs.Tag) → Option (PtEqTagWit (hctx.base.J_rs.dom g) (hctx.base.J_rs.cod g)) :=
  ctxPtEqTag? hctx.base (fun _ => hctx.hRawPtEq)

@[expose] def liftUqC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) hctx.base.J_rs Γ t :=
  unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC c)

abbrev OK {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P (hctx.liftUqC c) Q B

theorem of_noPtEqC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hno : noPtEqC c = true) (h : hctx.base.OK P c Q B) : hctx.OK P c Q B := by
  dsimp only [OK, liftUqC, ptEqTag?]
  rw [unqueryPtEqC_liftReC_of_noPtEqC hctx.base (fun _ => hctx.hRawPtEq) c hno]; exact h

theorem ok_ptEq {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod PtT PtT))
    (hno : noPtEqE ea = true) {Ba : ℕ}
    (ha : hctx.base.OK P (.ret ea) (fun _ _ => True) Ba) :
    hctx.OK P (.ret (.op oPtEq ea)) (fun _ _ => True) (Ba + 8192) :=
  ok_unquery_ptEq hctx.base hctx.hSomPtEq hctx.hRawPtEq hctx.hPostPtEq hctx.hWfPtEq ea hno ha

theorem ok_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ a}
    {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    (hc : hctx.OK P c Qa Bc)
    (hk : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k (fun ρ' y => Qb (envTl ρ') y) Bk) :
    hctx.OK P (.bind c k) Qb (Bc + Bk) := SessOK.bind hc hk

theorem ok_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (hno : noPtEqE b = true) (hpure : spkPureOnlyE b = true)
    {c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) b ρ ∧ exprWork hctx.base.W.f b ρ ≤ Bb)
    (hc : hctx.OK (fun ρ => P ρ ∧ b.eval ρ = true) c Q Bbody)
    (hd : hctx.OK (fun ρ => P ρ ∧ b.eval ρ = false) d Q Bbody) :
    hctx.OK P (.ite b c d) Q (Bb + Bbody) := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC (.ite b c d))) Q (Bb + Bbody)
  rw [hctx.base.liftReC_ite_of_qFree b c d (hctx.base.qFree_of_pure b hno hpure)]
  exact SessOK.ite hb hc hd

theorem ok_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true)
    {n : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {s : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork hctx.base.W.f e ρ ≤ Be ∧ ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : hctx.OK (fun ρ => P ρ ∧ e.eval ρ = none) n Q Bbody)
    (hs : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s (fun ρ' y => Q (envTl ρ') y) Bbody) :
    hctx.OK P (.caseOpt e n s) Q (Be + Bbody) := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC (.caseOpt e n s))) Q (Be + Bbody)
  rw [hctx.base.liftReC_caseOpt_of_qFree e n s (hctx.base.qFree_of_pure e hno hpure)]
  exact SessOK.caseOpt he hn hs

theorem ok_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true)
    {l : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) (a :: Γ) t}
    {r : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork hctx.base.W.f e ρ ≤ Be ∧
        (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r (fun ρ' z => Q (envTl ρ') z) Bbody) :
    hctx.OK P (.caseSum e l r) Q (Be + Bbody) := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC (.caseSum e l r))) Q (Be + Bbody)
  rw [hctx.base.liftReC_caseSum_of_qFree e l r (hctx.base.qFree_of_pure e hno hpure)]
  exact SessOK.caseSum he hl hr

theorem ok_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : hctx.OK P cm Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    hctx.OK P' (cm.renameM ξ) Q' B := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P'
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC (cm.renameM ξ))) Q' B
  rw [hctx.base.liftReC_renameM cm ξ, unqueryPtEqC_renameM_eq hctx.ptEqTag? _ ξ]
  exact SessOK.renameM ξ h hpull

theorem ok_wk1Comp {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) [a] b)
    {Q : a.denote → b.denote → Prop} {Q' : Env (a :: Γ) → b.denote → Prop} {B : ℕ}
    (h : hctx.OK (fun ρ₀ => P (ρ₀.get .zero)) cm (fun ρ₀ y => Q (ρ₀.get .zero) y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ')) (hQ : ∀ ρ' y, P' ρ' → Q (envHd ρ') y → Q' ρ' y) :
    hctx.OK P' (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp (Γ := Γ) cm) Q' B := by
  rw [wk1Comp_eq_renameM]
  exact hctx.ok_renameM _ h fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hP (.cons x ρ) hp', ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | w; rfl; exact nomatch w), fun y hy => hQ (.cons x ρ) y hp' hy⟩

end Hop2LiftCtx

@[expose] noncomputable def hop2CoinLiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam where
  base := spkCoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  hSomPtEq := rfl
  hRawPtEq := rfl
  hPostPtEq _ := HEq.rfl
  hWfPtEq _ := by change 1600 * 2 + 1600 * 0 ≤ 8000; decide

@[expose] noncomputable def hop2PtPrfLiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam where
  base := spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  hSomPtEq := rfl
  hRawPtEq := rfl
  hPostPtEq _ := HEq.rfl
  hWfPtEq _ := by change 1600 * 2 + 1600 * 0 ≤ 8000; decide

/-! ### Unified `Hop2RuntimeBounds`, `of_sessOK`, & `dynPatchInitOnlyRed` Transfer -/

/-- Unified runtime-bound bundle for `unqueryPtEqR` under any Hop-2 `DynKit`. -/
structure Hop2RuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}
    {A : AnsPred J} {E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)}
    {EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J}
    (K_dyn : DynKit (I := J) w RAMMacros.none (aEnc ℓ Pt) A E EC)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R_uq : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) where
  Reach : rIn.denote → ℕ → R_uq.σ.denote → Prop
  hio : ∀ x : rIn.denote,
    HioD K_dyn R_uq (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      (Reach x) x q (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  smR : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    ∀ v ∈ gsupp J A (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      (smRBits t v.1).length ≤ spkSessRespCap ℓ
  fitsInit : ∀ x : rIn.denote, compFitsW (I := J) w (aEnc ℓ Pt) A R_uq.init (.cons x .nil)
  fitsStep : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    compFitsW (I := J) w (aEnc ℓ Pt) A R_uq.handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin : ∀ x k s b, k ≤ q → Reach x k s →
    compFitsW (I := J) w (aEnc ℓ Pt) A R_uq.finish (.cons s (.cons b .nil))
  reachInit : ∀ x : rIn.denote,
    ∀ v ∈ gsupp J A (wireEval R_uq.init (.cons x .nil)), Reach x q v.2
  reachStep : ∀ x k s, k < q → Reach x (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n →
    ∀ v ∈ gsupp J A (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      Reach x k v.2

/-- Runtime-bound bundle for `hop2PrfRedK` (`unqueryPtEqR ptEqTagBase?` under `hop2PtPrfDynKit`). -/
abbrev Hop2BaseRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :=
  Hop2RuntimeBounds n q
    (hop2PtPrfDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
    (unqueryPtEqR
      (J := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
        (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)))
      ptEqTagBase?
      (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R)))

/-- Runtime-bound bundle for `hop2PrgRedK` (`unqueryPtEqR ptEqTagCoin?` under `hop2CoinDynKit`). -/
abbrev Hop2CoinRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :=
  Hop2RuntimeBounds n q
    (hop2CoinDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
    (unqueryPtEqR
      (J := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)))
      ptEqTagCoin?
      (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
        (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)))

private def hop2RuntimeBounds_of_sessOK_core {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}
    {A : AnsPred J} {E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)}
    {EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J}
    (K_dyn : DynKit (I := J) w RAMMacros.none (aEnc ℓ Pt) A E EC)
    (W_base : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J) (hW_eq : K_dyn.W = W_base)
    (hPe_eq : ∀ {Γ t}, (K_dyn.Pe (Γ := Γ) (t := t)) = fun e _ => ExprOps hop2PostOpPred e)
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    (R_uq : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOpsUq : RedOps hop2PostOpPred R_uq)
    (Reach : rIn.denote → ℕ → R_uq.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R_uq.σ s)
    (hInit : ∀ x : rIn.denote, SessOK (I := J) w (aEnc ℓ Pt) A W_base
      (fun ρ => ρ.get .zero = x) R_uq.init (fun _ v => Reach x q v.2) (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      SessOK (I := J) w (aEnc ℓ Pt) A W_base
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        R_uq.handle (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2)
        (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q → SessOK (I := J) w (aEnc ℓ Pt) A W_base
      (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      R_uq.finish (fun _ _ => True) (spkSessXF ℓ q n)) :
    Hop2RuntimeBounds n q K_dyn R_uq :=
  have hBoolFit : ∀ b : Bool, ValFitsW w (aEnc ℓ Pt) .bool b := fun _ => trivial
  { Reach := Reach
    hio := fun x =>
      { sitesInit := by simpa only [SitesOK, hPe_eq] using sitesOK_of_compOps (A := A) (P := hop2PostOpPred) R_uq.init (.cons x .nil) hOpsUq.1
        dynInit := by rw [hW_eq]; exact (hInit x).dyn (.cons x .nil) rfl ⟨hInFit x, trivial⟩
        sitesStep := fun _ t s _ _ _ => by
          simpa only [SitesOK, hPe_eq] using sitesOK_of_compOps (A := A) (P := hop2PostOpPred) R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) hOpsUq.2.1
        dynStep := fun k t s hk ht hR => by
          rw [hW_eq]; exact (hStep x k t hk ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
            ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
        sitesFin := fun _ s b _ _ => by
          simpa only [SitesOK, hPe_eq] using sitesOK_of_compOps (A := A) (P := hop2PostOpPred) R_uq.finish (.cons s (.cons b .nil)) hOpsUq.2.2
        dynFin := fun k s b hk hR => by
          rw [hW_eq]; exact (hFin x k b hk).dyn (.cons s (.cons b .nil)) ⟨hR, rfl⟩
            ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩ }
    smR := fun x k t s hk ht hR v hv =>
      ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).1
    fitsInit := fun x => (hInit x).fits (.cons x .nil) rfl ⟨hInFit x, trivial⟩
    fitsStep := fun x k t s hk ht hR =>
      (hStep x k t hk ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
    fitsFin := fun x k s b hk hR =>
      (hFin x k b hk).fits (.cons s (.cons b .nil)) ⟨hR, rfl⟩
        ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩
    reachInit := fun x v hv => (hInit x).post (.cons x .nil) rfl ⟨hInFit x, trivial⟩ v hv
    reachStep := fun x k s hk hR t ht v hv =>
      ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).2 }

noncomputable def hop2BaseRuntimeBounds_of_sessOK {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote,
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => ρ.get .zero = x)
        (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
          (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) R))).init
        (fun _ v => Reach x q v.2) (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
          (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) R))).handle
        (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2) (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
          (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) R))).finish
        (fun _ _ => True) (spkSessXF ℓ q n)) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin R := by
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
  exact hop2RuntimeBounds_of_sessOK_core
    (hop2PtPrfDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
    (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W rfl rfl
    hInFit hQFit _
    (redOps_unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps))
    Reach hReachFit hInit hStep hFin

noncomputable def hop2CoinRuntimeBounds_of_sessOK {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote,
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => ρ.get .zero = x)
        (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
          (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).init
        (fun _ v => Reach x q v.2) (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
          (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).handle
        (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2) (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
          (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).finish
        (fun _ _ => True) (spkSessXF ℓ q n)) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin R := by
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
  exact hop2RuntimeBounds_of_sessOK_core
    (hop2CoinDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
    (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W rfl rfl
    hInFit hQFit _
    (redOps_unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps))
    Reach hReachFit hInit hStep hFin

private theorem heq_map_of_eq_rec {α : Type} {P Q : α → Type} (F : ∀ a, P a → Q a)
    {a b : α} (h : a = b) {x : P a} {y : P b} (hxy : h ▸ x = y) : HEq (F a x) (F b y) := by
  subst h; subst hxy; exact HEq.rfl

private noncomputable def hop2_dynPatchInitOnly_core {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι' : Type} {T' : OracleSpec ι'} {J : Iface (atomicSig ℓ Pt) (unifSpec + T')}
    {A : AnsPred J} {E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)}
    {EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J}
    (K_dyn : DynKit (I := J) w RAMMacros.none (aEnc ℓ Pt) A E EC)
    (W_base : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J) (hW_eq : K_dyn.W = W_base)
    (hPe_eq : ∀ {Γ t}, (K_dyn.Pe (Γ := Γ) (t := t)) = fun e _ => ExprOps hop2PostOpPred e)
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R_dyn : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J (SessG ℓ)
      (e2eSessionCodec ℓ Pt) (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy rIn) .unit .bool .bool)
    (hOpsDynUq : RedOps hop2PostOpPred R_dyn)
    (R_id : IdentityKey → IdentityKey → CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      J (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R_dyn.σ)
    (hHdl : ∀ idA idB, HEq (R_id idA idB).handle R_dyn.handle)
    (hFin : ∀ idA idB, HEq (R_id idA idB).finish R_dyn.finish)
    (hRun : ∀ idA idB, Hop2RuntimeBounds n q K_dyn (R_id idA idB))
    (hDynInitOK : SessOK (I := J) w (aEnc ℓ Pt) A W_base (fun _ => True) R_dyn.init
      (fun ρ v => (hRun (ρ.get .zero).1.1 (ρ.get .zero).1.2).Reach (ρ.get .zero).2 q
        ((hσ (ρ.get .zero).1.1 (ρ.get .zero).1.2).symm ▸ v.2))
      (spkSessXI ℓ q n)) :
    Hop2RuntimeBounds n q K_dyn R_dyn := by
  have hw9 : 9 ≤ w := by have := hWin.1; omega
  have hStepFin : ∀ idA idB x,
      let Reach₁ := fun k (s : R_dyn.σ.denote) => (hRun idA idB).Reach x k ((hσ idA idB).symm ▸ s)
      (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach₁ (k + 1) s →
        dynX A K_dyn.W R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n ∧
        compFitsW w (aEnc ℓ Pt) A R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
        ∀ v ∈ gsupp J A (wireEval R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach₁ k v.2) ∧
      (∀ k s b, k ≤ q → Reach₁ k s →
        dynX A K_dyn.W R_dyn.finish (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n ∧
        compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) := fun idA idB x => by
    have hTrans : ∀ {σ1 σd : Ty (atomicSig ℓ Pt)}
        (hd1 : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J [σ1, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ1))
        (fn1 : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J [σ1, .bool] .bool)
        (hdd : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J [σd, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σd))
        (fnd : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J [σd, .bool] .bool)
        (hσ' : σ1 = σd) (hH : HEq hd1 hdd) (hF : HEq fn1 fnd) (ReachId : ℕ → σ1.denote → Prop),
        (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → ReachId (k + 1) s →
          dynX A K_dyn.W hd1 (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n) →
        (∀ k s b, k ≤ q → ReachId k s →
          dynX A K_dyn.W fn1 (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n) →
        (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → ReachId (k + 1) s →
          ∀ v ∈ gsupp J A (wireEval hd1 (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
            (smRBits t v.1).length ≤ spkSessRespCap ℓ) →
        (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → ReachId (k + 1) s →
          compFitsW w (aEnc ℓ Pt) A hd1 (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) →
        (∀ k s b, k ≤ q → ReachId k s → compFitsW w (aEnc ℓ Pt) A fn1 (.cons s (.cons b .nil))) →
        (∀ k s, k < q → ReachId (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n →
          ∀ v ∈ gsupp J A (wireEval hd1 (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
            ReachId k v.2) →
        (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → ReachId (k + 1) (hσ'.symm ▸ s) →
          dynX A K_dyn.W hdd (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n ∧
          compFitsW w (aEnc ℓ Pt) A hdd (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
          ∀ v ∈ gsupp J A (wireEval hdd (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
            (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ ReachId k (hσ'.symm ▸ v.2)) ∧
        (∀ k s b, k ≤ q → ReachId k (hσ'.symm ▸ s) →
          dynX A K_dyn.W fnd (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n ∧
          compFitsW w (aEnc ℓ Pt) A fnd (.cons s (.cons b .nil))) := by
      rintro _ _ _ _ _ _ rfl hH hF _ hds hdf hsm hfs hff hrs; cases hH; cases hF
      exact ⟨fun k t s hk ht hR => ⟨hds k t s hk ht hR, hfs k t s hk ht hR,
          fun v hv => ⟨hsm k t s hk ht hR v hv, hrs k s hk hR t ht v hv⟩⟩,
        fun k s b hk hR => ⟨hdf k s b hk hR, hff k s b hk hR⟩⟩
    exact hTrans _ _ _ _ (hσ idA idB) (hHdl idA idB) (hFin idA idB) ((hRun idA idB).Reach x)
      ((hRun idA idB).hio x).dynStep ((hRun idA idB).hio x).dynFin
      ((hRun idA idB).smR x) ((hRun idA idB).fitsStep x) ((hRun idA idB).fitsFin x)
      ((hRun idA idB).reachStep x)
  exact
    { Reach := fun p k s => (hRun p.1.1 p.1.2).Reach p.2 k ((hσ p.1.1 p.1.2).symm ▸ s)
      hio := fun ⟨⟨idA, idB⟩, x⟩ =>
        { sitesInit := by simpa only [SitesOK, hPe_eq] using sitesOK_of_compOps (A := A) (P := hop2PostOpPred) R_dyn.init (.cons ((idA, idB), x) .nil) hOpsDynUq.1
          dynInit := by rw [hW_eq]; exact hDynInitOK.dyn (.cons ((idA, idB), x) .nil) trivial ⟨⟨valFitsW_idsT hw9 idA idB, hInFit x⟩, trivial⟩
          sitesStep := fun _ t s _ _ _ => by
            simpa only [SitesOK, hPe_eq] using sitesOK_of_compOps (A := A) (P := hop2PostOpPred) R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) hOpsDynUq.2.1
          dynStep := fun k t s hk ht hR => ((hStepFin idA idB x).1 k t s hk ht hR).1
          sitesFin := fun _ s b _ _ => by
            simpa only [SitesOK, hPe_eq] using sitesOK_of_compOps (A := A) (P := hop2PostOpPred) R_dyn.finish (.cons s (.cons b .nil)) hOpsDynUq.2.2
          dynFin := fun k s b hk hR => ((hStepFin idA idB x).2 k s b hk hR).1 }
      smR := fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR v hv => (((hStepFin idA idB x).1 k t s hk ht hR).2.2 v hv).1
      fitsInit := fun ⟨⟨idA, idB⟩, x⟩ => hDynInitOK.fits (.cons ((idA, idB), x) .nil) trivial ⟨⟨valFitsW_idsT hw9 idA idB, hInFit x⟩, trivial⟩
      fitsStep := fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR => ((hStepFin idA idB x).1 k t s hk ht hR).2.1
      fitsFin := fun ⟨⟨idA, idB⟩, x⟩ k s b hk hR => ((hStepFin idA idB x).2 k s b hk hR).2
      reachInit := fun ⟨⟨idA, idB⟩, x⟩ v hv => hDynInitOK.post (.cons ((idA, idB), x) .nil) trivial ⟨⟨valFitsW_idsT hw9 idA idB, hInFit x⟩, trivial⟩ v hv
      reachStep := fun ⟨⟨idA, idB⟩, x⟩ k s hk hR t ht v hv => (((hStepFin idA idB x).1 k t s hk ht hR).2.2 v hv).2 }

noncomputable def hop2BaseRuntimeBounds_dynPatchInitOnlyRed {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (hNoPtDynInit : noPtEqC
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init = true)
    (R_id : IdentityKey → IdentityKey → CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hRun : ∀ idA idB, Hop2BaseRuntimeBounds n q hLaw hPt768 hWin (R_id idA idB))
    (hDynInitOK :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
      let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun _ => True)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀))).init
        (fun ρ v => (hRun (ρ.get .zero).1.1 (ρ.get .zero).1.2).Reach (ρ.get .zero).2 q
          ((hσ (ρ.get .zero).1.1 (ρ.get .zero).1.2).symm ▸ v.2))
        (spkSessXI ℓ q n)) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
  have hOpsDyn := redOps_dynPatchInitOnlyRed L (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀
  have hUqI : (unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀)))).init = _ :=
    unqueryPtEqC_lift_of_noPtEqC (extractPtPrfBaseIface ℓ Pt) _ _ _ f ptEqTagBase?
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h <;> first | (cases o <;> first | exact Bool.noConfusion h | rfl) | rfl)
      _ hNoPtDynInit (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) _)
  exact hop2_dynPatchInitOnly_core n q hWin
    (hop2PtPrfDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
    (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W rfl rfl hInFit _
    (redOps_unqueryPtEqR (J := reSampI _ f) ptEqTagBase? (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOpsDyn))
    (fun idA idB => unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) (R_id idA idB))))
    hσ
    (fun idA idB => heq_map_of_eq_rec
      (P := fun σ => Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
      (fun _ c => unqueryPtEqC (J := reSampI _ f) ptEqTagBase?
        (reSampC f (dropSamplePtC (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) c)
          (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) c))))
      (hσ idA idB) (hHdl idA idB))
    (fun idA idB => heq_map_of_eq_rec
      (P := fun σ => Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, .bool] .bool)
      (fun _ c => unqueryPtEqC (J := reSampI _ f) ptEqTagBase?
        (reSampC f (dropSamplePtC (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) c)
          (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) c))))
      (hσ idA idB) (hFin idA idB))
    hRun (by rwa [hUqI])

noncomputable def hop2CoinRuntimeBounds_dynPatchInitOnlyRed {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (hNoPtDynInit : noPtEqC
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init = true)
    (R_id : IdentityKey → IdentityKey → CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hRun : ∀ idA idB, Hop2CoinRuntimeBounds n q hLaw hPt768 hWin (R_id idA idB))
    (hDynInitOK :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun _ => True)
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam (dynPatchInitOnlyRed L R₀))).init
        (fun ρ v => (hRun (ρ.get .zero).1.1 (ρ.get .zero).1.2).Reach (ρ.get .zero).2 q
          ((hσ (ρ.get .zero).1.1 (ρ.get .zero).1.2).symm ▸ v.2))
        (spkSessXI ℓ q n)) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
  have hOpsDyn := redOps_dynPatchInitOnlyRed L (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀
  have hUqI : (unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam (dynPatchInitOnlyRed L R₀)))).init = _ :=
    unqueryPtEqC_lift_of_noPtEqC (coinOnlyIface ℓ Pt) _ _ _ f ptEqTagCoin?
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h <;> first | (cases o <;> first | exact Bool.noConfusion h | rfl) | rfl)
      _ hNoPtDynInit (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam _)
  exact hop2_dynPatchInitOnly_core n q hWin
    (hop2CoinDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
    (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W rfl rfl hInFit _
    (redOps_unqueryPtEqR (J := reSampI _ f) ptEqTagCoin? (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOpsDyn))
    (fun idA idB => unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam (R_id idA idB))))
    hσ
    (fun idA idB => heq_map_of_eq_rec
      (P := fun σ => Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
      (fun _ c => unqueryPtEqC (J := reSampI _ f) ptEqTagCoin?
        (reSampC f (dropSamplePtC (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
          (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c))))
      (hσ idA idB) (hHdl idA idB))
    (fun idA idB => heq_map_of_eq_rec
      (P := fun σ => Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) [σ, .bool] .bool)
      (fun _ c => unqueryPtEqC (J := reSampI _ f) ptEqTagCoin?
        (reSampC f (dropSamplePtC (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
          (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c))))
      (hσ idA idB) (hFin idA idB))
    hRun (by rwa [hUqI])

end Hop2DynKitAndLiftCtx

/-! ## §4. `NatCodecHolesRB` & Linear Non-`ptEq` `PrgEq`/`AdvEq` Simulation -/

section Hop2SimAndBounds

private theorem hop2_natCodecHolesRB_core {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q')]
    (A : AnsPred J) (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    (K_dyn : DynKit (I := J) w RAMMacros.none (aEnc ℓ Pt) A
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) EC)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R_uq : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (ws : TransducerWireSpec (SessG ℓ) (wireSpec J) (unifSpec + T) rIn.denote Unit Bool Bool)
    (x : rIn.denote)
    (hwsIn : ws.cIn.encode x = BitCodec.encode x) (hwsG : ws.game = gameOf (SessG ℓ))
    (hwsAIn : ∀ bs, ws.cAIn.decodeOut bs = ()) (hwsAOut : ∀ b, ws.cAOut.encode b = BitCodec.encode b)
    (hwsOut : ∀ b, ws.cOut.decodeOut (BitCodec.encode b) = b)
    (hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) EC R_uq)
    (hReqI : compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) EC R_uq.init ≤ 1024 * 2 ^ 25)
    (hReqS : compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) EC R_uq.handle ≤ 1024 * 2 ^ 25)
    (hReqF : compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) EC R_uq.finish ≤ 1024 * 2 ^ 25)
    (hcI : R_uq.init.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcS : R_uq.handle.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcF : R_uq.finish.cost ≤ 60 * (2 ^ 22 * (q + 1)))
    (hRun : Hop2RuntimeBounds n q K_dyn R_uq) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    NatCodecHolesRB 35 w RAMMacros.none (aEnc ℓ Pt) A
      (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) EC R_uq
      (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
      (spkSessDelta ℓ q n) ws (hRun.Reach x) x q := by
  obtain ⟨hXI, hXS, hXF⟩ := (hRun.hio x).holesX (spkSessHB n) (spkSessDelta ℓ q n)
  exact SpkSessOKLib.mkSpkSessNatCodecHolesRB hPtFixed hWin hW hℓ hrIn A
    (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) EC R_uq ws
    (hRun.Reach x) x hwsIn hwsG hwsAIn hwsAOut hwsOut (hop2ExtCode_extOKOn_false (by decide))
    hGen hXI hXS hXF hReqI hReqS hReqF hcI hcS hcF
    (hRun.smR x) (hRun.fitsInit x) (hRun.fitsStep x) (hRun.fitsFin x)
    (hRun.reachInit x) (hRun.reachStep x)

theorem hop2Base_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dIn : rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1)) (hRun : Hop2BaseRuntimeBounds n q hLaw hPt768 hWin R)
    (x : rIn.denote) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let A : AnsPred (reSampI J f) := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let Q_in : (SessG ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ n
    let R_uq := unqueryPtEqR (J := reSampI J f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R))
    let ws := ((advWire ℓ Pt (PtPrfG Pt) (gameOf (SessG ℓ)) dIn ()).withBridge (wireBridgeT (reSampI J f)))
    NatCodecHolesRB 35 w RAMMacros.none (aEnc ℓ Pt) A Q_in E (reSampEC f EC₀) R_uq cc
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
      (spkSessDelta ℓ q n) ws (hRun.Reach x) x q := by
  intro hw0 J f BR E EC₀ cc A Q_in R_uq ws
  let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) :=
    fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) (SpkSessOKLib.spkSess_width_fits hℓ hW)
  have hPostLe : PostLe (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) := fun o h => by
    have hp : (((sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
      rw [← postC_get h]; exact postC_sessTbl_le_one ℓ Pt _ C K Dh encPt encT decT lam o
    have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o; omega
  have hCost : ∀ {Γ' τ'} (c : Comp _ _ Γ' τ'),
      (unqueryPtEqC (J := reSampI J f) ptEqTagBase? (reSampC f (dropSamplePtC (liftC _ _ _ _ c)
        (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ c)))).cost ≤ 60 * c.cost := fun c => by
    have h1 := (cost_unqueryPtEqC_bounds (J := reSampI J f) ptEqTagBase? ptEqTagBase?_qCost
      (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
        (liftC _ _ _ _ c) (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ c)))).2
    have h2 : (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ c))).cost ≤ 20 * c.cost := by
      rw [cost_reSampC]; exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos hPostLe c)
    omega
  exact hop2_natCodecHolesRB_core hPtFixed hWin hW hℓ A (reSampEC f EC₀)
    (hop2PtPrfDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1) hrIn R_uq ws x
    rfl rfl (fun _ => rfl) (fun _ => rfl) (nativeWire_decodeOut lawfulBitCodec_bool false)
    (hop2PtPrf_tight_redGenOK1 hLaw hPtEq hWin.1 hWin.2 hCapFit R hOps)
    ((hop2PtPrf_compReq_le hWin.1 R.init).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hop2PtPrf_compReq_le hWin.1 R.handle).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hop2PtPrf_compReq_le hWin.1 R.finish).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hCost R.init).trans (Nat.mul_le_mul_left 60 hcInit))
    ((hCost R.handle).trans (Nat.mul_le_mul_left 60 hcStep))
    ((hCost R.finish).trans (Nat.mul_le_mul_left 60 hcFin)) hRun

theorem hop2Coin_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dIn : rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1)) (hRun : Hop2CoinRuntimeBounds n q hLaw hPt768 hWin R)
    (x : rIn.denote) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec; letI := BR.pairCodec
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let A : AnsPred (reSampI J f) := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let Q_in : (SessG ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ n
    let R_uq := unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
    let ws := ((coinWire ℓ Pt (gameOf (SessG ℓ)) dIn ()).withBridge (wireBridgeT (reSampI J f)))
    NatCodecHolesRB 35 w RAMMacros.none (aEnc ℓ Pt) A Q_in E (reSampEC f EC₀) R_uq cc
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
      (spkSessDelta ℓ q n) ws (hRun.Reach x) x q := by
  intro hw0 J f BR E EC₀ cc A Q_in R_uq ws
  let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) :=
    fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) (SpkSessOKLib.spkSess_width_fits hℓ hW)
  have hCost : ∀ {Γ' τ'} (c : Comp _ _ Γ' τ'),
      (unqueryPtEqC (J := reSampI J f) ptEqTagCoin? (reSampC f (dropSamplePtC (liftC _ _ _ _ c)
        (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ c)))).cost ≤ 60 * c.cost := fun c => by
    have h1 := (cost_unqueryPtEqC_bounds (J := reSampI J f) ptEqTagCoin? ptEqTagCoin?_qCost
      (reSampC f (dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
        (liftC _ _ _ _ c) (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ c)))).2
    have h2 : (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ c))).cost ≤ 20 * c.cost := by
      rw [cost_reSampC]; exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) c)
    omega
  exact hop2_natCodecHolesRB_core hPtFixed hWin hW hℓ A (reSampEC f EC₀)
    (hop2CoinDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1) hrIn R_uq ws x
    rfl rfl (fun _ => rfl) (fun _ => rfl) (nativeWire_decodeOut lawfulBitCodec_bool false)
    (hop2Coin_tight_redGenOK1 hLaw hPtEq hWin.1 hWin.2 hCapFit R hOps)
    ((hop2Coin_compReq_le hWin.1 R.init).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hop2Coin_compReq_le hWin.1 R.handle).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hop2Coin_compReq_le hWin.1 R.finish).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hCost R.init).trans (Nat.mul_le_mul_left 60 hcInit))
    ((hCost R.handle).trans (Nat.mul_le_mul_left 60 hcStep))
    ((hCost R.finish).trans (Nat.mul_le_mul_left 60 hcFin)) hRun

/-! ### `simulateQ` equality across `unqueryPtEqR` & non-`ptEq` `wOpSamp` query bounds -/

private theorem simulateQ_eval_unqueryPtEqC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' : Type} {T : OracleSpec ι} {spec' : OracleSpec ι'} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (sim : QueryImpl T (OracleComp spec' : Type → Type))
    (hSimPt : ∀ g hp, ptEqTag? g = some hp → ∀ (x : (J.dom g).denote),
      simulateQ sim (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _)) =
        pure (hp.cod_eq.symm ▸ decide ((hp.dom_eq ▸ x).1 = (hp.dom_eq ▸ x).2))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) (ρ : Env Γ),
      simulateQ sim ((unqueryPtEqC ptEqTag? cm).eval ρ) = simulateQ sim (cm.eval ρ)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g e, ρ => by
    dsimp only [unqueryPtEqC]; cases h : ptEqTag? g with
    | none => rfl
    | some hp =>
      have hEv := ptEqWit_elim (fun d c hp' e' =>
        (mkPtEqRet (J := J) hp' e').eval ρ =
          pure (hp'.cod_eq.symm ▸ decide ((hp'.dom_eq ▸ e'.eval ρ).1 = (hp'.dom_eq ▸ e'.eval ρ).2)))
        hp e fun _ => rfl
      change simulateQ sim ((mkPtEqRet hp e).eval ρ) =
        simulateQ sim (J.dec g (e.eval ρ) <$> (liftM (T.query (J.enc g (e.eval ρ))) : OracleComp T _))
      rw [hEv, simulateQ_pure, hSimPt g hp h (e.eval ρ)]
  | _, _, .bind c k, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt c ρ]
    exact bind_congr fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt k (.cons x ρ)
  | _, _, .ite _ _ _, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]; split <;> exact simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt _ ρ
  | _, _, .caseOpt b _ _, ρ | _, _, .caseSum b _ _, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]; cases b.eval ρ <;> exact simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt _ _
  | _, _, .iter _ _ body, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_iterM, simulateQ_iterM, show (fun a => simulateQ sim ((unqueryPtEqC ptEqTag? body).eval (.cons a ρ))) =
      fun a => simulateQ sim (body.eval (.cons a ρ)) from funext fun a => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt body (.cons a ρ)]
  | _, _, .findM _ _ p, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_findML, simulateQ_findML, show (fun x => simulateQ sim ((unqueryPtEqC ptEqTag? p).eval (.cons x ρ))) =
      fun x => simulateQ sim (p.eval (.cons x ρ)) from funext fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt p (.cons x ρ)]
  | _, _, .anyM _ _ p, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_anyML, simulateQ_anyML, show (fun x => simulateQ sim ((unqueryPtEqC ptEqTag? p).eval (.cons x ρ))) =
      fun x => simulateQ sim (p.eval (.cons x ρ)) from funext fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt p (.cons x ρ)]
  | _, _, .mapM _ _ f, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_mapML, simulateQ_mapML, show (fun x => simulateQ sim ((unqueryPtEqC ptEqTag? f).eval (.cons x ρ))) =
      fun x => simulateQ sim (f.eval (.cons x ρ)) from funext fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt f (.cons x ρ)]
  | _, _, .consumeFirstM _ _ p _, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_consumeFirstML, simulateQ_consumeFirstML, show (fun x => simulateQ sim ((unqueryPtEqC ptEqTag? p).eval (.cons x ρ))) =
      fun x => simulateQ sim (p.eval (.cons x ρ)) from funext fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt p (.cons x ρ)]
  | _, _, .foldM _ _ _ f, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_foldML, simulateQ_foldML, show (fun x acc => simulateQ sim ((unqueryPtEqC ptEqTag? f).eval (.cons x (.cons acc ρ)))) =
      fun x acc => simulateQ sim (f.eval (.cons x (.cons acc ρ))) from funext fun x => funext fun acc => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt f (.cons x (.cons acc ρ))]

private theorem simulateQ_eval_unqueryPtEqR {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' κ : Type} {T : OracleSpec ι} {spec' : OracleSpec ι'} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (sim : QueryImpl T (OracleComp spec' : Type → Type))
    (hSimPt : ∀ g hp, ptEqTag? g = some hp → ∀ (x : (J.dom g).denote),
      simulateQ sim (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _)) =
        pure (hp.cod_eq.symm ▸ decide ((hp.dom_eq ▸ x).1 = (hp.dom_eq ▸ x).2)))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    simulateQ sim ((unqueryPtEqR ptEqTag? R).eval Adv x) = simulateQ sim (R.eval Adv x) := by
  have hStep : ∀ {α : Type} (oa : OracleComp (unifSpec + G) α) (s : R.σ.denote),
      simulateQ sim ((simulateQ (unqueryPtEqR ptEqTag? R).impl oa).run s) =
        simulateQ sim ((simulateQ R.impl oa).run s) := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _; rfl
    | query_bind q mx ih =>
      intro s
      rw [run_simulateQ_stateT_query_bind (unqueryPtEqR ptEqTag? R).impl q mx s,
        run_simulateQ_stateT_query_bind R.impl q mx s, simulateQ_bind, simulateQ_bind]
      rcases q with u | t
      · change simulateQ sim ((R.impl (.inl u)).run s) >>= _ = _; exact bind_congr fun p => ih p.1 p.2
      · dsimp only [CostedReduction.impl, ReductionDsl.handlerImpl, unqueryPtEqR, StateT.run_mk]
        rw [simulateQ_bind, simulateQ_bind, simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt R.handle]
        simp only [bind_assoc, pure_bind, simulateQ_pure]; exact bind_congr fun p => ih (Cd.rdec t p.1) p.2
  dsimp only [CostedReduction.eval]
  have hInit : simulateQ sim ((unqueryPtEqR ptEqTag? R).init.eval (.cons x .nil)) =
      simulateQ sim (R.init.eval (.cons x .nil)) :=
    simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt R.init (.cons x .nil)
  have hFin : ∀ q' : aOut.denote × R.σ.denote,
      simulateQ sim ((unqueryPtEqR ptEqTag? R).finish.eval (.cons q'.2 (.cons q'.1 .nil))) =
        simulateQ sim (R.finish.eval (.cons q'.2 (.cons q'.1 .nil))) := fun q' =>
    simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt R.finish (.cons q'.2 (.cons q'.1 .nil))
  rw [simulateQ_bind, simulateQ_bind, hInit]
  refine bind_congr fun p => ?_
  rw [simulateQ_bind, simulateQ_bind, hStep (Adv p.1) p.2]
  exact bind_congr fun q' => hFin q'

/-- Non-`ptEq` `wOpSamp` weight: `0` on `.inl ⟨.inl (.inl (.inr .ptEq)), _⟩` and `1` on every
other tabled op or `.sample (.base .pt)`. -/
@[expose] def wOpSampNonPtEq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (stbl : SampQTbl I T') : (withOpQ I Emb tbl stbl).Tag → ℕ
  | .inl ⟨.inl (.inl (.inr .ptEq)), _⟩ => 0
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

private theorem comp_queryBound_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {U : J.Tag → Prop} (P : ι → Prop) [DecidablePred P] (wTag : J.Tag → ℕ)
    (hw : ∀ g x, U g → P (J.enc g x) → 1 ≤ wTag g)
    (hU : ∀ u, (J.fwdU u).IsQueryBoundP P 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t),
      QueriesIn U c → ∀ ρ : Env Γ, (c.eval ρ).IsQueryBoundP P (c.queries wTag (fun _ => 0))
  | _, _, .ret _, _ => fun _ => by simp [Comp.eval]
  | _, _, .sample _ _, _ => fun _ => (ReductionDsl.liftP_queryBound P hU _).mono (Nat.zero_le _)
  | _, _, .query g _, hg => fun _ => by
    simp only [Comp.eval, Comp.queries, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    intro h; have := hw g _ hg h; omega
  | _, _, .bind c k, h => fun ρ =>
    isQueryBoundP_bind (comp_queryBound_of_queriesIn P wTag hw hU c h.1 ρ)
      (fun x _ => comp_queryBound_of_queriesIn P wTag hw hU k h.2 (.cons x ρ))
  | _, _, .ite _ c d, h => fun ρ => by
    dsimp only [Comp.eval, Comp.queries]; split
    · exact (comp_queryBound_of_queriesIn P wTag hw hU c h.1 ρ).mono (le_max_left _ _)
    · exact (comp_queryBound_of_queriesIn P wTag hw hU d h.2 ρ).mono (le_max_right _ _)
  | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => fun ρ => by
    dsimp only [Comp.eval, Comp.queries]; split
    · exact (comp_queryBound_of_queriesIn P wTag hw hU c h.1 _).mono (le_max_left _ _)
    · exact (comp_queryBound_of_queriesIn P wTag hw hU d h.2 _).mono (le_max_right _ _)
  | _, _, .iter n _ b, hb => fun ρ =>
    ReductionDsl.iterM_queryBound _ _ (fun a => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons a ρ)) n _
  | _, _, .findM K _ b, hb => fun ρ =>
    (ReductionDsl.findML_queryBound _ (fun x => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x ρ)) _).mono (ReductionDsl.take_mul_le _ K _)
  | _, _, .anyM K _ b, hb => fun ρ =>
    (ReductionDsl.anyML_queryBound _ (fun x => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x ρ)) _).mono (ReductionDsl.take_mul_le _ K _)
  | _, _, .mapM K _ b, hb => fun ρ =>
    (ReductionDsl.mapML_queryBound _ (fun x => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x ρ)) _).mono (ReductionDsl.take_mul_le _ K _)
  | _, _, .consumeFirstM K _ b _, hb => fun ρ =>
    (ReductionDsl.consumeFirstML_queryBound _ _ (fun x => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x ρ)) _).mono (ReductionDsl.take_mul_le _ K _)
  | _, _, .foldM K _ _ b, hb => fun ρ =>
    (ReductionDsl.foldML_queryBound _ (fun x acc => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x (.cons acc ρ))) _ _).mono (ReductionDsl.take_mul_le _ K _)

private theorem unqueryPtEqC_queries_eq_of_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (wTag : J.Tag → ℕ) (hZ : ∀ g hp, ptEqTag? g = some hp → wTag g = 0) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      (unqueryPtEqC ptEqTag? cm).queries wTag (fun _ => 0) = cm.queries wTag (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g e => by
    dsimp only [unqueryPtEqC]; cases h : ptEqTag? g with
    | none => rfl
    | some hp =>
      have hz := hZ g hp h
      have h0 := ptEqWit_elim (fun d c hp' e' =>
        (mkPtEqRet (J := J) hp' e').queries wTag (fun _ => 0) = 0) hp e fun _ => rfl
      change (mkPtEqRet (J := J) hp e).queries wTag (fun _ => 0) = wTag g
      omega
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
    dsimp only [unqueryPtEqC, Comp.queries]
    rw [unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ c, unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
    dsimp only [unqueryPtEqC, Comp.queries]; rw [unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ b]

private theorem hop2_uq_queryBound {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (R_rs : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (cls : ι → Bool) (wTag : J.Tag → ℕ)
    (hw : ∀ g' x', (ptEqTag? g').isNone = true → cls (J.enc g' x') = true → 1 ≤ wTag g')
    (hU : ∀ u, (J.fwdU u).IsQueryBoundP (fun i => cls i = true) 0)
    (hZ : ∀ g hp, ptEqTag? g = some hp → wTag g = 0)
    (Adv : Unit → OracleComp (unifSpec + SessG ℓ) Bool)
    (hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := SessG ℓ)) q)
    (x : rIn.denote) {bound : ℕ} (hb : R_rs.totalQueries wTag (fun _ => 0) q ≤ bound) :
    IsQueryBoundP ((unqueryPtEqR ptEqTag? R_rs).eval Adv x) (fun i => cls i = true) bound := by
  let R_uq := unqueryPtEqR ptEqTag? R_rs
  have hQIn : QueriesIn (fun g => (ptEqTag? g).isNone = true) R_uq.init ∧
      QueriesIn (fun g => (ptEqTag? g).isNone = true) R_uq.handle ∧
      QueriesIn (fun g => (ptEqTag? g).isNone = true) R_uq.finish :=
    ⟨queriesIn_unqueryPtEqC ptEqTag? R_rs.init, queriesIn_unqueryPtEqC ptEqTag? R_rs.handle,
      queriesIn_unqueryPtEqC ptEqTag? R_rs.finish⟩
  have hstep : ∀ t s, ((R_uq.impl t).run s).IsQueryBoundP (fun i => cls i = true)
      (if isGameQuery t then R_uq.handle.queries wTag (fun _ => 0) else 0) := by
    rintro (n | t) s
    · simpa [CostedReduction.impl, ReductionDsl.handlerImpl, isGameQuery] using
        isQueryBoundP_bind (n := 0) (m := 0) (hU n) (fun a _ => isQueryBoundP_pure (spec := T) _ (a, s) 0)
    · simpa [CostedReduction.impl, ReductionDsl.handlerImpl, isGameQuery] using
        isQueryBoundP_bind (comp_queryBound_of_queriesIn _ wTag hw hU R_uq.handle hQIn.2.1
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))
          (fun p _ => isQueryBoundP_pure (spec := T) _ ((e2eSessionCodec ℓ Pt).rdec t p.1, p.2) 0)
  have hqb : (R_uq.eval Adv x).IsQueryBoundP (fun i => cls i = true) (R_uq.totalQueries wTag (fun _ => 0) q) := by
    dsimp only [CostedReduction.eval, CostedReduction.totalQueries]
    exact (isQueryBoundP_bind (comp_queryBound_of_queriesIn _ wTag hw hU R_uq.init hQIn.1 (.cons x .nil))
      (fun p _ => isQueryBoundP_bind (ReductionDsl.simulateQ_run_StateT_of_step_le hstep (hA_game p.1) p.2)
        (fun q' _ => comp_queryBound_of_queriesIn _ wTag hw hU R_uq.finish hQIn.2.2 (.cons q'.2 (.cons q'.1 .nil))))).mono (by omega)
  refine hqb.mono (le_trans ?_ hb)
  dsimp only [R_uq, unqueryPtEqR, CostedReduction.totalQueries]
  rw [unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ, unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ,
    unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ]

theorem compileHop2Prf_runAdv {ℓ w n qep q qOut c : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dIn : rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hqOut : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (hwOp : (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))) (fun _ => 0) q ≤ c)
    (hRun : Hop2BaseRuntimeBounds n q hLaw
      (by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans (by omega)) hWin R)
    (x : rIn.denote) (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
        (PtPrfG Pt) (gameOf (SessG ℓ)) dIn () w q qOut c
        (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
          (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q R) R)
        (fun _ => X) x)
      (R.eval (fun _ => X) x) := by
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let hw0 := pos_of_ramWordWindow hWin
  have hw128 : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hPt512' : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans hk512
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt512' p).trans (by decide)
  let I := extractPtPrfBaseIface ℓ Pt; let hI := extractPtPrfBaseWireBij ℓ Pt; have hIU := extractPtPrfBase_fwdU ℓ Pt
  let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam I
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam I w hw0
  let J_rs := reSampI J f; let bij_rs := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam I w hw0 hI
  let _ := bij_rs.domCodec; let _ := bij_rs.pairCodec
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0) (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let Q_in : (SessG ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ n
  let R_base := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam I R
  let R_rs := reSampR f R_base; let R_uq := unqueryPtEqR (J := J_rs) ptEqTagBase? R_rs
  let rc_uq := nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  let T_ram := compileRedB 35 w E (reSampEC f EC₀) R_uq rc_uq
  have hT_eq : compileSessBaseAdv hI w (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R = T_ram :=
    compileSessBaseAdv_hop2_eq hw0 R
  have hRB := (hop2Base_natCodecHolesRB hLaw hPtFixed hPt768 hWin hW hℓ dIn hrIn R hOps hSize hcInit hcStep hcFin hRun x).toRB (by decide) hw128
  let Adv : Unit → OracleComp (unifSpec + SessG ℓ) Bool := fun _ => X
  have hQA : ∀ a, IsQueryBoundP (Adv a) (fun q' => q'.isRight = true) q := fun _ => sessClass_queryBound X hX
  have hGA : ∀ a, AllGameQueries Q_in (Adv a) := fun _ => sessClass_allGameQueries X hX
  have hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := SessG ℓ)) q := fun a =>
    (hQA a).of_imp fun q' hq' => by rcases q' with _ | _ <;> simp [isGameQuery] at hq' ⊢
  let wt := advWire ℓ Pt (PtPrfG Pt) (gameOf (SessG ℓ)) dIn ()
  have hXwire : T_ram.eval w RAMMacros.none wt Adv x q = T_ram.eval w RAMMacros.none (wt.withBridge (wireBridgeT J_rs)) Adv x q :=
    compileJ_eval_wire R_uq rc_uq (ofBij bij_rs) wt
      (ofBij_bridge bij_rs (unifBridge (sessPrimSpec ℓ Pt + PtPrfG Pt))
        (fun u => by show _ = simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).impl (I.fwdU u); rw [hIU u]; simp [unifBridge, TEmbed.impl, TEmbed.mid])
        (fun _ => rfl)) Adv x q
  have hcnt : ∀ i : Fin 2, (simulateQ (cntSim (advCls ℓ Pt _ i) (P.simAdv (PtPrfG Pt))) (T_ram.eval w RAMMacros.none wt Adv x q)).run 0 =
      (simulateQ (cntSim (advCls ℓ Pt _ i) (P.simAdv (PtPrfG Pt))) (R_uq.eval Adv x)).run 0 := fun i => by
    rw [hXwire, compileRedB_eval_eqR_stateful_q R_uq rc_uq _ _ (hRun.Reach x) x q 0 (fun _ _ => True) (fun _ => 0) (fun _ => 0)
      hRB (by decide) hw128 (wireBridgeT_toQueryImpl J_rs) (compQFit_true A _ _) (fun _ _ _ _ _ _ => compQFit_true A _ _)
      (fun _ _ _ _ _ => compQFit_true A _ _) (totalQueries_zero_sess R_uq q) Adv hQA hGA (cntSim (advCls ℓ Pt _ i) (P.simAdv (PtPrfG Pt)))
      (fun _ _ => True) (answersInSInvQ_cntSim_sess (J := J_rs) _ (P.simAdv (PtPrfG Pt)) (fun _ _ => True) A
        (fun g' x' _ u hu => sessBasePtPrf_himpl_tight hPt512' C K Dh encPt encT decT lam g' x' u hu)) 0 trivial]
  have hsim : simulateQ (P.simAdv (PtPrfG Pt)) (T_ram.eval w RAMMacros.none wt Adv x q) = simulateQ (P.simAdv (PtPrfG Pt)) (R_uq.eval Adv x) := by
    have hfst := congrArg (Prod.fst <$> ·) (hcnt 1)
    rwa [fst_run_simulateQ_cntSim_sess, fst_run_simulateQ_cntSim_sess] at hfst
  have hqb0 : IsQueryBoundP (R_uq.eval Adv x) (fun i => advCls ℓ Pt _ 0 i = true) qOut := by
    let wTag0 := wBaseQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PtPrfG Pt) I) (fun _ => 1)
    exact hop2_uq_queryBound (J := J_rs) ptEqTagBase? R_rs (advCls ℓ Pt _ 0) wTag0
      (by rintro (⟨(((p₀ | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h₀⟩ | (⟨_ | _ | (_ | _ | _ | _), hs₀⟩ | g₀)) _ _ hcls <;>
            first | exact Bool.noConfusion h₀ | exact Bool.noConfusion hs₀ | exact Bool.noConfusion hcls | exact le_rfl)
      (fun u => by change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).impl (I.fwdU u)).IsQueryBoundP _ 0; rw [hIU u]; simp [TEmbed.impl, TEmbed.mid, advCls])
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;> first | (cases hg; done) | (cases o <;> (cases hg <;> rfl)))
      Adv hA_game x ((totalQueries_reSampR f R_base wTag0 (fun _ => 0) q).trans_le ((liftSessBaseRed_totalQueries wTag0 R q).trans_le ((liftRed_totalQueries_wBaseQ_eq _ _ _ _ (fun _ => 1) R q).trans_le hqOut)))
  have hqb1 : IsQueryBoundP (R_uq.eval Adv x) (fun i => advCls ℓ Pt _ 1 i = true) c := by
    let wTag1 := wOpSampNonPtEq (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PtPrfG Pt) I)
    exact hop2_uq_queryBound (J := J_rs) ptEqTagBase? R_rs (advCls ℓ Pt _ 1) wTag1
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | (s₀ | g₀)) x' hnone hcls <;> try exact le_rfl
          · cases o <;> first | exact Bool.noConfusion hnone | exact le_rfl
          · change advCls ℓ Pt _ 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).emb (I.enc g₀ x')) = true at hcls
            cases henc : I.enc g₀ x' <;> simp [TEmbed.mid, henc, advCls] at hcls)
      (fun u => by change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).impl (I.fwdU u)).IsQueryBoundP _ 0; rw [hIU u]; simp [TEmbed.impl, TEmbed.mid, advCls])
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;> first | (cases hg; done) | (cases o <;> (cases hg <;> rfl)))
      Adv hA_game x ((totalQueries_reSampR f R_base wTag1 (fun _ => 0) q).trans_le hwOp)
  have : ∀ t, Nonempty ((unifSpec + PtPrfG Pt).Range t) := by rintro (n' | _); exact ⟨⟨0, Nat.succ_pos n'⟩⟩; exact ⟨default⟩
  have hrun : runAdv P (PtPrfG Pt) (gameOf (SessG ℓ)) dIn () w q qOut c
      (compileSessBaseAdv hI w (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) Adv x =
      simulateQ (P.simAdv (PtPrfG Pt)) (R_uq.eval Adv x) := by
    rw [hT_eq]; unfold runAdv
    rw [simulateQ_capQ_eq_of_simBound (advCls ℓ Pt _) _ (P.simAdv (PtPrfG Pt)) _ ![qOut, c]
      (Fin.forall_fin_two.2 ⟨fun z hz => by rw [hcnt 0] at hz; exact simBound_of_isQueryBoundP _ hqb0 z hz,
        fun z hz => by rw [hcnt 1] at hz; exact simBound_of_isQueryBoundP _ hqb1 z hz⟩), hsim]
  rw [hrun, simulateQ_eval_unqueryPtEqR (J := J_rs) ptEqTagBase? (P.simAdv (PtPrfG Pt)) (by
    rintro (⟨(((p | _) | o) | _) | _, hsom⟩ | _) hp hg x' <;>
      try (dsimp only [ptEqTagBase?] at hg; cases hg; done)
    cases o <;> try (dsimp only [ptEqTagBase?] at hg; cases hg; done)
    dsimp only [ptEqTagBase?] at hg; cases Option.some.inj hg
    change simulateQ (P.simAdv (PtPrfG Pt)) (J_rs.dec (.inl ⟨oPtEq, hsom⟩) x' <$>
      (liftM ((unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt)).query (J_rs.enc (.inl ⟨oPtEq, hsom⟩) x')) : OracleComp _ _)) = pure (decide (x'.1 = x'.2))
    rw [simulateQ_map, simulateQ_spec_query]; exact (ansOK_sessPt_simAdv P (PtPrfG Pt) I hIU).op oPtEq hsom x') R_rs Adv x]
  refine (deqS_simAdv_sess P (fun n' => by change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).impl (I.fwdU n') = _; rw [hIU n']; simp [TEmbed.impl, TEmbed.mid, ramLiftCoins])
    (eval_reSampR f (atomicSampR_deq w hw0) R_base Adv x)).trans (AdvEq.of_eq ?_)
  rw [liftSessBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessPt_simAdv P (PtPrfG Pt) I hIU)]

theorem compileHop2Prg_runCoin {ℓ w n qep q c : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dInOf : rIn.denote → rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hwOp : (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)) (fun _ => 0) q ≤ c)
    (hRun : Hop2CoinRuntimeBounds n q hLaw
      (by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans (by omega)) hWin R)
    (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    PrgEq
      (fun rc : rIn.denote =>
        runCoin (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
          (gameOf (SessG ℓ)) (dInOf rc) () w q c
          (compileSessCoinBase w
            (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q R) R)
          (fun _ => X) rc)
      (fun rc => R.eval (fun _ => X) rc) := by
  intro x
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let hw0 := pos_of_ramWordWindow hWin
  have hw128 : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hPt512' : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans hk512
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt512' p).trans (by decide)
  let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let J_rs := reSampI J f; let bij_rs := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
  let _ := bij_rs.domCodec; let _ := bij_rs.pairCodec
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0) (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let A : AnsPred J_rs := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let Q_in : (SessG ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ n
  let R_base := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let R_rs := reSampR f R_base; let R_uq := unqueryPtEqR (J := J_rs) ptEqTagCoin? R_rs
  let rc_uq := nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  let T_ram := compileRedB 35 w E (reSampEC f EC₀) R_uq rc_uq
  have hT_eq : compileSessCoinBase w (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R = T_ram :=
    compileSessCoinBase_hop2_eq hw0 R
  have hRB := (hop2Coin_natCodecHolesRB hLaw hPtFixed hPt768 hWin hW hℓ (dInOf x) hrIn R hOps hSize hcInit hcStep hcFin hRun x).toRB (by decide) hw128
  let Adv : Unit → OracleComp (unifSpec + SessG ℓ) Bool := fun _ => X
  have hQA : ∀ a, IsQueryBoundP (Adv a) (fun q' => q'.isRight = true) q := fun _ => sessClass_queryBound X hX
  have hGA : ∀ a, AllGameQueries Q_in (Adv a) := fun _ => sessClass_allGameQueries X hX
  have hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := SessG ℓ)) q := fun a =>
    (hQA a).of_imp fun q' hq' => by rcases q' with _ | _ <;> simp [isGameQuery] at hq' ⊢
  let wt := coinWire ℓ Pt (gameOf (SessG ℓ)) (dInOf x) ()
  have hXwire : T_ram.eval w RAMMacros.none wt Adv x q = T_ram.eval w RAMMacros.none (wt.withBridge (wireBridgeT J_rs)) Adv x q :=
    compileJ_eval_wire R_uq rc_uq (ofBij bij_rs) wt
      (ofBij_bridge bij_rs (unifBridge (sessPrimSpec ℓ Pt))
        (fun u => by show _ = simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl ((coinOnlyIface ℓ Pt).fwdU u); simp [unifBridge, TEmbed.impl, coinEmb])
        (fun _ => rfl)) Adv x q
  have hcnt : (simulateQ (cntSim (coinCls ℓ Pt 0) P.simCoin) (T_ram.eval w RAMMacros.none wt Adv x q)).run 0 =
      (simulateQ (cntSim (coinCls ℓ Pt 0) P.simCoin) (R_uq.eval Adv x)).run 0 := by
    rw [hXwire, compileRedB_eval_eqR_stateful_q R_uq rc_uq _ _ (hRun.Reach x) x q 0 (fun _ _ => True) (fun _ => 0) (fun _ => 0)
      hRB (by decide) hw128 (wireBridgeT_toQueryImpl J_rs) (compQFit_true A _ _) (fun _ _ _ _ _ _ => compQFit_true A _ _)
      (fun _ _ _ _ _ => compQFit_true A _ _) (totalQueries_zero_sess R_uq q) Adv hQA hGA (cntSim (coinCls ℓ Pt 0) P.simCoin)
      (fun _ _ => True) (answersInSInvQ_cntSim_sess (J := J_rs) _ P.simCoin (fun _ _ => True) A
        (fun g' x' _ u hu => sessCoinBase_himpl_tight hPt512' C K Dh encPt encT decT lam g' x' u hu)) 0 trivial]
  have hsim : simulateQ P.simCoin (T_ram.eval w RAMMacros.none wt Adv x q) = simulateQ P.simCoin (R_uq.eval Adv x) := by
    have hfst := congrArg (Prod.fst <$> ·) hcnt
    rwa [fst_run_simulateQ_cntSim_sess, fst_run_simulateQ_cntSim_sess] at hfst
  have hqb0 : IsQueryBoundP (R_uq.eval Adv x) (fun i => coinCls ℓ Pt 0 i = true) c := by
    let wTag := wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)
    exact hop2_uq_queryBound (J := J_rs) ptEqTagCoin? R_rs (coinCls ℓ Pt 0) wTag
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | (s₀ | g₀)) _ hnone _ <;> try exact le_rfl
          · cases o <;> first | exact Bool.noConfusion hnone | exact le_rfl
          · exact nomatch g₀)
      (fun u => by change (simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl ((coinOnlyIface ℓ Pt).fwdU u)).IsQueryBoundP _ 0; simp [TEmbed.impl, coinEmb, coinCls])
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;> first | (cases hg; done) | (cases o <;> (cases hg <;> rfl)))
      Adv hA_game x ((totalQueries_reSampR f R_base wTag (fun _ => 0) q).trans_le hwOp)
  have : ∀ t, Nonempty (unifSpec.Range t) := fun n' => ⟨⟨0, Nat.succ_pos n'⟩⟩
  have hrun : runCoin P (gameOf (SessG ℓ)) (dInOf x) () w q c
      (compileSessCoinBase w (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) Adv x =
      simulateQ P.simCoin (R_uq.eval Adv x) := by
    rw [hT_eq]; unfold runCoin
    rw [simulateQ_capQ_eq_of_simBound (coinCls ℓ Pt) _ P.simCoin _ ![c]
      (Fin.forall_fin_one.2 (fun z hz => by rw [hcnt] at hz; exact simBound_of_isQueryBoundP P.simCoin hqb0 z hz)), hsim]
  dsimp only; rw [hrun, simulateQ_eval_unqueryPtEqR (J := J_rs) ptEqTagCoin? P.simCoin (by
    rintro (⟨(((p | _) | o) | _) | _, hsom⟩ | _) hp hg x' <;>
      try (dsimp only [ptEqTagCoin?] at hg; cases hg; done)
    cases o <;> try (dsimp only [ptEqTagCoin?] at hg; cases hg; done)
    dsimp only [ptEqTagCoin?] at hg; cases Option.some.inj hg
    change simulateQ P.simCoin (J_rs.dec (.inl ⟨oPtEq, hsom⟩) x' <$>
      (liftM ((unifSpec + sessPrimSpec ℓ Pt).query (J_rs.enc (.inl ⟨oPtEq, hsom⟩) x')) : OracleComp _ _)) = pure (decide (x'.1 = x'.2))
    rw [simulateQ_map, simulateQ_spec_query]; exact (ansOK_sessCoinPt_simCoin P).op oPtEq hsom x') R_rs Adv x]
  refine ((eval_reSampR f (atomicSampR_deq w hw0) R_base Adv x).probComp P.simCoin fun n' => by
    change simulateQ P.simCoin (simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl ((coinOnlyIface ℓ Pt).fwdU n')) =ᵈ $[0..n']
    simp [TEmbed.impl, coinEmb, SessPrimArgs.simCoin, ProbComp.uniformFin_def]).trans ?_
  rw [liftSessCoinBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessCoinPt_simCoin P)]

theorem compileHop2Prg_runCoin_at {ℓ w n qep q c : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dInOf : rIn.denote → rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hwOp : (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)) (fun _ => 0) q ≤ c)
    (hRun : Hop2CoinRuntimeBounds n q hLaw
      (by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans (by omega)) hWin R)
    (x : rIn.denote) (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    runCoin (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
        (gameOf (SessG ℓ)) (dInOf x) () w q c
        (compileSessCoinBase w
          (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q R) R)
        (fun _ => X) x =ᵈ
      R.eval (fun _ => X) x :=
  compileHop2Prg_runCoin hLaw hPtFixed hWin hW hℓ dInOf hrIn R hOps hSize hcInit hcStep hcFin
    hwOp hRun X hX x

end Hop2SimAndBounds

end Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
