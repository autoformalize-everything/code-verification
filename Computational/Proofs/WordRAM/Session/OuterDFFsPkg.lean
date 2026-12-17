/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsMultiOpCerts, SubstSrcOK, and router invariants appear in exported signatures
public import Computational.Proofs.WordRAM.Session.ChallSimDFInst  -- proof-setup: allow-public-import OuterDFBudgetOK / outerDFParams / SessAdvUnliftSimHoles appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fsQC appears in exported RouterHooks.Sound witness signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK  -- proof-setup: allow-public-import FsHooksSubstSOK appears in exported witness signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK  -- proof-setup: allow-public-import pos_of_ge64, fsRouterOpW, fsRouterMacroQBudget, and FsShiftedStepInv appear in exported witness signatures
public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import RouterHooks and maxWNat appear in exported witness signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import RouterBoundedInv appears in exported witness signatures
import Computational.Proofs.WordRAM.ProofLibBridge
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthReach
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Leaves `#56` & `#59` (`SESS-ODF-6`/`SESS-ODF-9`): Multi-FS `DeliverForge` (`B_fs2`, `B_fs3`, `B_fs_u`) (`OuterDFFsPkg`)

**Not trusted.** Proves `DFPkgFs` for all multi-session FS-AEAD `DeliverForge` reductions of
`v1SessionRedsHaltedClamped` (`B_fs2`, `B_fs3`, and coin-averaged `(tL, par)`-bucket `B_fs_u`),
via shared step context (`FsBaseCtx`), context-threaded sum-peeling (`peelL`/`peelR`), reveal-tail
combinator (`fsRevealCaseOpt_substSrcOK`), and regime instantiation.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaHdrCtTy ckaPsTy ckaRrTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses healedByE isSomeE leN orE pGet senderOfE
  validGuessE)
open CryptoGames.SM.Construction (Mode bucketModeHandleDFPaperC bucketParPaperAuthCfgEC
  fsMultiDFBucketModeRevealC fsMultiDFBucketRedEsTy fsaeadMultiHeaderAdIface healEpoch
  hooksFSMultiC hooksFSMultiDFBucketPaperModeC isHonestHdrMultiDFBucketE
  redFSAuthDFPaperMultiBucketModeProg redFSAuthDFPaperMultiBucketModeProgGen
  validGuessBucketParPaperE)
open CryptoGames.SM.Engine (ConfigEC cAfterCorrE cCorrAllowedPaperE cEpMgmtE cGsEpoch cGsIdx
  cGsSt cGsTy cGsWin cRecordE corrECShiftedPaper esAbort esG esH esMk implECDFShiftedPaperGen
  implECShiftedPaperGen modeCfgEC optNatLit vSendC vpTcurNat)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Env Expr IdKey Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig
  fig8SmCodecDF fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsPkg

open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
  (redFSAuthDFShiftedDir2PaperMultiProg redFSAuthDFShiftedPaperMultiGenProg
   redFSAuthDFShiftedPaperMultiProg)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters fSortCKA
  fig8SrcQDFT fig8SrcRDFT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic
  evalEnvMap evalEnvMap_liftEnv1 evalEnvMap_liftEnvFst exprWk1 exprWk1_eval fsMultiPureAuxBundle
  liftEnv1 liftEnvFst routerQueryMacro routerStTy)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg_eq_compile
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  fig8AdaptRDF_match_and_outBound sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound
  fig8DFROutBound_inl_none fig8DFROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK exprFitsW_cAfterCorrShiftedE
  exprFitsW_cAuthOKE exprFitsW_cCorrAllowedPaperE exprFitsW_cEpMgmtE exprFitsW_cRecordE
  exprFitsW_corrDoomE exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_leakDoomE exprFitsW_orE
  exprFitsW_pGet exprOps_false_cAfterCorrShiftedE exprOps_false_cAuthOKE
  exprOps_false_cCorrAllowedPaperE exprOps_false_cEpMgmtE exprOps_false_cRecordE
  exprOps_false_corrDoomE exprOps_false_leakDoomE)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (exprFitsW_cAfterCorrE
  exprOps_false_cAfterCorrE gsOK_cAfterCorrE gsOK_cAfterCorrShiftedE gsOK_cEpMgmtE gsOK_cRecordE)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiCkaDFRed FsMultiOpCerts
  ckaCodecDF ckaCoinBranchDFRed_finish_substSrcOK
  ckaCoinBranchDFRed_handle_substSrcOK ckaCoinBranchDFRed_init_substSrcOK
  dfPkgFs_of_compileFsMultiDFAtomic envInitTop2 envTop3 isWireOnly_envInitTop2
  isWireOnly_envTop3 mapTyCKA prngSigAt)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsOuterQPost FsOuterQPre
  FsOuterRouterBudget FsRecOK FsSendCtOK FsSendMsgOK FsVpInv SubstSrcOK.caseSum_noOp_fs
  SubstSrcOK.of_false SubstSrcOK.ret_fsPure auxVar_fs1 auxVar_fsFst env_eval_fs1 env_eval_fsFst
  fig8DFROutBound_arm0_of_fsSendCtOK fsOuterStepOverhead fsRecvByteCap fsSendByteCap hw_fs1
  hw_fsFst isHonestHdrMultiDFBucketE_sessOK isWireOnly_wk1 outerDFQin_df_unpack
  outerDFQin_dl_unpack outerDFQin_ij_unpack outerDFQin_tr_unpack)
open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (FsChalAnsOK
  dummyFig8SmDFRed_dfPkgFs fsBookStrongTblOK_mono fsChalAnsOK_opCap
  fsMultiDFBucketModeRevealC_substSrcOK fsMultiFsRecvC_substSrcOK fsMultiFsSendC_substSrcOK
  fsMultiRevealC_substSrcOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK (FsShiftedPrefix FsShiftedStepInv
  finishFSMultiE_substSrcOK fits_of_lt64 fsMultiOpCerts_concrete fsMultiRouterBudget_of_slotHeadroom
  fsMultiStartRecvC_substSrcOK fsMultiStartSendC_substSrcOK fsOuterRouterBudget_holds
  fsRouterMacroQBudget fsShiftedStepInv_mono_tbl initFSMultiEStateC_substSrcOK mEsTyAt
  mVpTyAt pos_of_ge64 ret_noOp_fs routerQueryCert_concrete_u
  substSrcOK_withValFitsW_conseq)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (FsHooksSubstSOK
  SubstSrcOK.bind_fs SubstSrcOK.caseOpt_noOp_fs' SubstSrcOK.ite_noOp_fs' SubstSrcOK.le_work
  SubstSrcOK.ret_noOp_fs challEC_noChall_substSrcOK compilePureAuxExpr_fsLite_eq_fsPure
  deliverEC_substSrcOK deliverForgeECGen_substSrcOK deliverForgeEC_substSrcOK
  exprOps_false_of_noOpExpr fsPureLite injectECGen_substSrcOK injectEC_substSrcOK
  noOpExpr_of_exprOps_false transmitEC_substSrcOK vSendC_substSrcOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK (MbBucketStepInv
  fits_bucketRegCap fits_bucketSIdx fsSamplerBounds_opCap hooksFSMultiDFBucketPaperModeC_substSOK
  initFSMultiDFBucketPaperEStateC_substSrcOK mbEsTyAt mbHsTyAt routerBoundedInv_mono)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool
  liftReE_ite liftReE_not liftReE_pair)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (shiftedBfsRecvOpCap
  shiftedBfsSendOpCap)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgFs outerDFQinOf)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXF outerDFXI outerDFXS
  outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero isWireOnly
  isWireOnly_liftEnv1 noOpExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (fsAuthCapIn fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv
  routerBoundedInv_init)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

export Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK (routerHooks_fs_sound)

/-- Reachability invariant at remaining query fuel `k ≤ q` (`m := q - k` queries processed). -/
@[expose] def FsShiftedReach (ℓ w n q maxSkip : ℕ) (Pt : Type) [BitCodec Pt]
    (idOf : Party → IdentityKey) (k : ℕ)
    (s : (((mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)).denote × (IdentityKey × IdentityKey)) ×
      (routerStTy ℓ Pt).denote)) : Prop :=
  let m := q - k
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) s.1.1 ∧
  s.1.2 = (idOf .A, idOf .B) ∧
  ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) s.2 ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
    (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxSkip)) (FsRecOK ℓ q n Pt) s.1.1.1 ∧
  FsShiftedStepInv ℓ w Pt
    (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
    (2 * m + 1) m (2 * m) s.1.1.2.1 s.2

/-! ## §1. Shared Abbreviations, Output Matching, Budgets, & Combinators -/

section PureHelpers

private def sumFst {S : Sig} : Ty S → Ty S | .sum a _ => a | t => t
private def sumSnd {S : Sig} : Ty S → Ty S | .sum _ b => b | t => t

private abbrev v8 {S : Sig} {O : Ops S} {t0 t1 t2 t3 t4 t5 t6 t7 a : Ty S} {Γ : List (Ty S)} :
    Expr O (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: a :: Γ) a :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

private abbrev v9 {S : Sig} {O : Ops S} {t0 t1 t2 t3 t4 t5 t6 t7 t8 a : Ty S} {Γ : List (Ty S)} :
    Expr O (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: t8 :: a :: Γ) a :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

local macro "ckaT! " f:term:arg l:term:arg pt:term:arg : term =>
  `($f (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) $pt) (BitVec 256) $pt $pt (BitVec 256)
    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain $l) (ℕ × LibsignalCiphertextWithSalt32))

private abbrev fsPsTy (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) := ckaT! ckaPsTy ℓ Pt
private abbrev mbRedEsTy (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) := ckaT! fsMultiDFBucketRedEsTy ℓ Pt
private abbrev ckaQTy (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) := (ckaCodecDF ℓ Pt).Q
private abbrev ckaRTy (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) := (ckaCodecDF ℓ Pt).R
private abbrev sendArgTy (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
private abbrev mbStepTupTy (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (mbEsTyAt ℓ Pt) (.prod (.opt .nat) (ckaQTy ℓ Pt))
private abbrev mbSendOutTy (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (.opt (.prod (mVpTyAt ℓ Pt) (ckaT! ckaHdrCtTy ℓ Pt))) (mbHsTyAt ℓ Pt)
private abbrev mbInjOutTy (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod (.opt (ckaT! ckaRrTy ℓ Pt)) (mbEsTyAt ℓ Pt)
private abbrev mbRecvArgTy (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  .prod .bool (ckaT! ckaHdrCtTy ℓ Pt)
private abbrev fsHdrIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  (ckaT! fsaeadMultiHeaderAdIface ℓ Pt) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
    ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev fsSendBdg (ℓ q : ℕ) (qB : FSHdrTag → ℕ) : ℕ :=
  ((q + 1) * 100000000 + 60000000) +
    max 65000 (qB .cs + max (qB .tr) (qB .ch) + (240000 * ℓ + 1200000000))

private abbrev fsRecvBdg (c ℓ n q m : ℕ) (qB : FSHdrTag → ℕ) : ℕ :=
  2 * ((2 * m) * 375000000) + 3250000 +
    (((q + 1) * 20000000 + 30000000) +
      max (c * n + 65000 * ℓ + 159000000000)
        (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij))) +
    (400 * ℓ + 12000000)

private theorem eop_fs {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    (h : noOpExpr e = true := by
      simp [esG, esH, esAbort, isSomeE, pGet, cGsEpoch, cGsIdx, cGsSt, cGsWin,
        vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, noOpExpr]) :
    ExprOps (fun _ => False) e :=
  exprOps_false_of_noOpExpr e h

private theorem exprWk1_eval_eq {S : Sig} {O : Ops S} {a u : Ty S} {Δ : List (Ty S)}
    (e : Expr O Δ u) (ρ : Env (a :: Δ)) : (exprWk1 e).eval ρ = e.eval (envTl ρ) := by
  rcases ρ with _ | ⟨_, _⟩; exact exprWk1_eval e _ _

private theorem admissibleLastLeakGuesses_some_le {Δ N : ℕ} {tL : Option ℕ}
    (htL : tL ∈ admissibleLastLeakGuesses Δ N) : ∀ x, tL = some x → x ≤ N := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at htL
  rcases htL with rfl | ⟨_, hl, rfl⟩
  · intro _ h; cases h
  · intro x h; injection h with hEq; omega

/-- Shared output predicate for both `#56` (shifted) and `#59` (bucket) `DeliverForge` steps. -/
private def fsSrcOut (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt]
    (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote) : Prop :=
  match tq with
  | .inl (.inl (.inl (.inl (.inl _)))) =>
      ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)
  | .inl (.inl (.inl (.inl (.inr _)))) =>
      ∃ r1, r₂ = .inl (.inl (.inl (.inl (.inr r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)
  | .inl (.inl (.inl (.inr _))) =>
      ∃ r1, r₂ = .inl (.inl (.inl (.inr r1))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))
  | .inl (.inl (.inr _)) =>
      ∃ r1, r₂ = .inl (.inl (.inr r1)) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))
  | .inl (.inr _) =>
      ∃ r1, r₂ = .inl (.inr r1) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr r1)) ∧
        (∀ st, r1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)
  | .inr _ =>
      ∃ r1, r₂ = .inr r1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))

private theorem fsSrcOut_spec {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (tq : (Fig8DFG Pt ℓ).Domain) (r₂ : (fig8SrcRDFT ℓ Pt).denote)
    (hr : fsSrcOut ℓ w n q Pt tq r₂) :
    Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) := by
  rcases tq with (((((_ | _) | _) | _) | _) | _)
  all_goals first
    | (rcases hr with ⟨_, rfl, h, hn⟩
       refine fig8AdaptRDF_match_and_outBound _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
         (intro st h'; cases h'; try exact ⟨hn st rfl, h⟩))
    | (rcases hr with ⟨_, rfl, h⟩
       refine fig8AdaptRDF_match_and_outBound _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
         (intro _ h'; cases h'; try exact h))

private theorem bInit_le_outerDFXI {ℓ q c : ℕ} (hc : c ≤ 10) :
    2 ^ 20 + (c + ((q + 1) * 70000000 + 40000000)) ≤ outerDFXI ℓ q := by
  dsimp only [outerDFXI]; bound_solve

private theorem fsSend_work_cap_le (ℓ : ℕ) :
    2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ) ≤ 240000 * ℓ + 1200000000 := by
  dsimp only [shiftedBfsSendOpCap, fsSendByteCap]; bound_solve

private theorem fsRecv_work_cap_le {ℓ w n : ℕ} (hw64 : 64 ≤ w) :
    shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n) ≤ 490 * n + 65000 * ℓ + 159000000000 := by
  have hd9 := Nat.mul_div_le (2 * n + 36 * ℓ + 2 ^ 22) 9
  have hw := Nat.div_le_div_left hw64 (show 0 < 64 by decide) (a := fsRecvByteCap ℓ n + 8)
  have hd32 := Nat.mul_div_le (fsRecvByteCap ℓ n) 32
  have hd64 := Nat.mul_div_le (fsRecvByteCap ℓ n + 8) 64
  dsimp only [shiftedBfsRecvOpCap, fsRecvByteCap] at hd9 hw hd32 hd64 ⊢; rw [Nat.max_self]; bound_solve

private theorem step_work_le_outerDFXS {ℓ n q m : ℕ} {qB : FSHdrTag → ℕ}
    (hm : m < q) (hBdg : FsOuterRouterBudget ℓ n q qB) :
    fsSendBdg ℓ q qB ≤ outerDFXS ℓ n q ∧ fsRecvBdg 490 ℓ n q m qB ≤ outerDFXS ℓ n q := by
  dsimp only [FsOuterRouterBudget, fsOuterStepOverhead, outerDFXS, fsSendBdg, fsRecvBdg] at hBdg ⊢
  refine ⟨by bound_solve, ?_⟩
  have hdl : max (qB .dl) (qB .ij) ≤ max (max (qB .tr) (qB .ch)) (max (qB .dl) (qB .ij)) :=
    Nat.le_max_right _ _
  norm_num only at hBdg ⊢
  cases le_total (490 * n + 65000 * ℓ + 159000000000)
      (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij)) with
  | inl h => rw [Nat.max_eq_right h]; linarith
  | inr h => rw [Nat.max_eq_left h]; linarith

private theorem fsRecvBdg_sub_le {c ℓ n q m d : ℕ} {qB : FSHdrTag → ℕ}
    (hd : d ≤ 400 * ℓ + 12000000) (h : fsRecvBdg c ℓ n q m qB ≤ outerDFXS ℓ n q) :
    (2 * m) * 375000000 + (((q + 1) * 20000000 + 30000000) +
      max (c * n + 65000 * ℓ + 159000000000)
        (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij))) + d ≤ outerDFXS ℓ n q :=
  (Nat.add_le_add (Nat.add_le_add_right (by omega) _) hd).trans h

private theorem fsAuthCap_fits_of_slot {ℓ w n : ℕ} (hw64 : 64 ≤ w)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    Fits w (fsAuthCapK ℓ) ∧ Fits w (fsAuthCapIn ℓ n) := by
  have hIn : fsAuthCapIn ℓ n ≤ 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [fsAuthCapIn, sessQueryMaxSlot]; nlinarith
  have hK : fsAuthCapK ℓ ≤ fsAuthCapIn ℓ n := by dsimp only [fsAuthCapK, fsAuthCapIn]; bound_solve
  exact ⟨lt_of_le_of_lt (hK.trans hIn) hSlot, lt_of_le_of_lt hIn hSlot⟩

private def MbModeReach (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (m : ℕ) (st : (mapTy (fSortCKA ℓ Pt) (mbRedEsTy ℓ Pt)).denote) (r : (routerStTy ℓ Pt).denote) :
    Prop :=
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mbRedEsTy ℓ Pt)) st ∧
  ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r ∧
  GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
    (FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps)) (FsRecOK ℓ q n Pt) st.1.1 ∧
  MbBucketStepInv ℓ w Pt
    (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2))
    (2 * m + 1) (m + 1) m (2 * m) st.1.2.1 r

private def MbCoinReach (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (idOf : Party → IdentityKey) (k : ℕ)
    (s : ((Sum (mapTy (fSortCKA ℓ Pt) (mbRedEsTy ℓ Pt)).denote
        (mapTy (fSortCKA ℓ Pt) (mbRedEsTy ℓ Pt)).denote ×
        (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote)) : Prop :=
  s.1.2 = (idOf .A, idOf .B) ∧
    match s.1.1 with | .inl st | .inr st => MbModeReach ℓ w n q Pt (q - k) st s.2

end PureHelpers

section PkgCore

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {idOf : Party → IdentityKey}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt
local notation "rStT" => routerStTy ℓ Pt
local notation "B0Nat" => (q + 1) * (maxForwardJumps + 1)
local notation:max "mCtx" Γ:arg =>
  mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "mTy" t:arg =>
  Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t)
local notation:max "auxV" Γ:arg =>
  auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "FsOps" B0:arg =>
  fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "FsMB" B0:arg =>
  fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation:max "FsPL" B0:arg =>
  fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
local notation "FsAns" =>
  fsChalAnsA_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
local notation "FsRInv" =>
  RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
local notation "FsStepS" => FsShiftedStepInv ℓ w Pt FsRInv
local notation "FsStepB" => MbBucketStepInv ℓ w Pt FsRInv
local notation "FsGs" => fun epCap idxCap maxAccCap used tc sc sk =>
  GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
    (FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc sk) (FsRecOK ℓ q n Pt)
local notation:max "FsQB" qR:arg =>
  fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    ℓ w n q qR Pt idOf
local notation "FsPreGs" => fun m =>
  FsGs (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (m + 1) m (m * maxForwardJumps)
local notation "FsPostGs" => fun m dI dU =>
  FsGs (2 * q + 8) (m + 1 + dI) (2 ^ 60) (2 * m + dU) (m + 2) (m + 1) ((m + 1) * maxForwardJumps)

private abbrev FsPairInv (ℓ n q : ℕ) (Pt : Type) [BitCodec Pt] {hsT : Ty (prngSigAt ℓ Pt)}
    (StepInv : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop)
    (m dI dU tc sc sk : ℕ)
    (x : (mapTy (fSortCKA ℓ Pt) (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod hsT .bool))).denote)
    (r : (routerStTy ℓ Pt).denote) : Prop :=
  StepInv x.2.1 r ∧
  GsOK (vpT := mVpTyAt ℓ Pt) (fSortCKA ℓ Pt) (2 * q + 8) (m + 1 + dI) (2 ^ 60) (2 * m + dU)
    (FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc sk) (FsRecOK ℓ q n Pt) x.1

local notation:max "ShPre" m:arg =>
  FsPairInv ℓ n q Pt (FsStepS (2 * m + 1) m (2 * m)) m 0 0 (m + 1) m (m * maxForwardJumps)
local notation:max "ShPost" m:arg dI:arg dU:arg =>
  FsPairInv ℓ n q Pt (FsStepS (2 * m + 2) (m + 1) (2 * m + 2)) m dI dU (m + 2) (m + 1)
    ((m + 1) * maxForwardJumps)
local notation:max "BkPre" m:arg =>
  FsPairInv ℓ n q Pt (FsStepB (2 * m + 1) (m + 1) m (2 * m)) m 0 0 (m + 1) m (m * maxForwardJumps)
local notation:max "BkPost" m:arg dI:arg dU:arg =>
  FsPairInv ℓ n q Pt (FsStepB (2 * (m + 1) + 1) (m + 2) (m + 1) (2 * m + 2)) m dI dU (m + 2)
    (m + 1) ((m + 1) * maxForwardJumps)

private theorem mkFsFin (hLaw : LawfulBitCodec Pt) (hw0 : 0 < w) :
    GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0) FsAns :=
  fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ)
    hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem fsVpMono_step {m : ℕ} {v}
    (hv : FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 1) m (m * maxForwardJumps) v) :
    FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps) v :=
  hv.mono (Nat.le_succ _) (Nat.le_succ _) (by rw [show maxForwardJumps = 25000 from rfl]; nlinarith)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem fsPostGs_mono {m i' u' : ℕ} {s} (hI : i' ≤ m + 2) (hU : u' ≤ 2 * m + 2)
    (hs : FsGs (2 * q + 8) i' (2 ^ 60) u' (m + 2) (m + 1) ((m + 1) * maxForwardJumps) s) :
    FsPostGs m 1 2 s :=
  hs.mono le_rfl (by omega) le_rfl (by omega) (fun _ h => h)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem fsPreGs_idle {m dI dU : ℕ} {s} (hs : FsPreGs m s) : FsPostGs m dI dU s :=
  hs.mono le_rfl (Nat.le_add_right _ _) le_rfl (Nat.le_add_right _ _) (fun _ => fsVpMono_step)

/-- Shared base hypotheses for both `#56` (shifted) and `#59` (bucket) step contexts. -/
private structure FsBaseHyp (stage la : Bool) (qR sIdx qep_c Δcka m : ℕ) : Prop where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hℓ : ℓ < 10 ^ 6
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hqR : qR ≤ 2 * q + 2
  hsIdxFit : Fits w sIdx
  hm : m < q
  hΔ : Δcka ≤ 2
  hqep : qep_c ≤ q + 4
  hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w
  hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512
  hfin : GsuppFiniteAll
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
    FsAns

local notation "FBHyp" => FsBaseHyp (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C)
  (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private noncomputable abbrev FsKit {stage la : Bool} {qR sIdx qep_c Δcka m : ℕ}
    (H : FBHyp stage la qR sIdx qep_c Δcka m) :=
  (sessDynKit H.hw64 H.hw192 RAMMacros.none H.hfin
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ge64 H.hw64) n q)).W

private abbrev FSOKH (idOf : Party → IdentityKey) {stage la : Bool} {qR sIdx qep_c Δcka m : ℕ}
    (H : FBHyp stage la qR sIdx qep_c Δcka m)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {t : Ty (prngSigAt ℓ Pt)} :=
  SubstSrcOK K decT (pos_of_ge64 H.hw64) sEnc FsAns (FsKit H)
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (qep_c + 1) qR B0Nat ($ᵗ (BitVec 256)))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la sIdx qR) (Γ := Γ) (Δ := Δ) (t := t)

/-- Shared pre-derived certs, router budgets, and `Fits` bounds across `#56` and `#59`. -/
private structure FsBaseCtx {stage la : Bool} {qR sIdx qep_c Δcka m : ℕ}
    (H : FBHyp stage la qR sIdx qep_c Δcka m) : Prop where
  hB0Fit : Fits w (B0Nat + maxForwardJumps)
  hKFit : Fits w (fsAuthCapK ℓ)
  hInFit : Fits w (fsAuthCapIn ℓ n)
  hOps : FsMultiOpCerts (pos_of_ge64 H.hw64) FsAns (FsKit H) idOf B0Nat B0Nat
    (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n) (2 ^ 24)
    (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23)
  hc : RouterQueryCert idOf (pos_of_ge64 H.hw64) FsAns (FsKit H) stage la sIdx qR FsRInv
    (FsOuterQPre ℓ w n (2 * q + 2) sIdx Pt)
    (FsOuterQPost ℓ w n sIdx Pt C encT (hw0 := pos_of_ge64 H.hw64) FsAns) (FsQB qR)
  hAns : FsChalAnsOK ℓ w n q (pos_of_ge64 H.hw64) FsAns
  hSendLe : fsSendBdg ℓ q (FsQB qR) ≤ outerDFXS ℓ n q
  hRecvLe : fsRecvBdg 490 ℓ n q m (FsQB qR) ≤ outerDFXS ℓ n q
  hRecv489Le : fsRecvBdg 489 ℓ n q m (FsQB qR) ≤ outerDFXS ℓ n q
  hRvLe : (FsQB qR) .cs ≤ outerDFXS ℓ n q
  h1Fit : Fits w 1
  h2Fit : Fits w 2
  hLFit : Fits w (q + 1)
  hL1Fit : Fits w (q + 1 + 1)
  hQepFit : Fits w (qep_c + 1)
  hQep1Fit : Fits w (qep_c + 1 + 1)
  hEpFit : Fits w (2 * q + 8)
  hEp1Fit : Fits w (2 * q + 8 + 1)
  hEpDFit : Fits w (2 * q + 8 + (2 + Δcka))
  hEpD2Fit : Fits w (2 * q + 8 + (2 + Δcka) + 2)
  hIdx1Fit : Fits w (m + 1 + 1)
  hU1Fit : Fits w (2 * m + 1)
  hU2Fit : Fits w (2 * m + 2)
  hSkipFit : Fits w (2 ^ 60 + maxForwardJumps + 1)
  hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (rStT).denote⦄,
    u₁ ≤ u₂ → u₂ ≤ 2 * q + 2 → FsRInv u₁ r0 → FsRInv u₂ r0

private theorem mkFsBaseCtx {stage la : Bool} {qR sIdx qep_c Δcka m : ℕ}
    (H : FBHyp stage la qR sIdx qep_c Δcka m) : FsBaseCtx (idOf := idOf) H := by
  have ⟨hw64, hw192, hℓ, hq32, hqR, hsIdxFit, hm, hΔ, hqep, hSlot, hPt, hfin⟩ := H
  have hmf : maxForwardJumps = 25000 := rfl
  have hB0Fit : Fits w (B0Nat + maxForwardJumps) := fits_of_lt64 hw64 (by rw [hmf]; nlinarith)
  obtain ⟨hKFit, hInFit⟩ := fsAuthCap_fits_of_slot hw64 hSlot
  have hBdg := fsOuterRouterBudget_holds (n := n) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) idOf hw64 hℓ hqR
  obtain ⟨hSendLe, hRecvLe⟩ := step_work_le_outerDFXS hm hBdg
  exact
    { hB0Fit := hB0Fit, hKFit := hKFit, hInFit := hInFit
      hOps := fsMultiOpCerts_concrete hw64 hw192 hSlot hPt hfin idOf hB0Fit
      hc := routerQueryCert_concrete_u idOf stage la hw64 hw192 hq32 hqR hsIdxFit hSlot hPt hfin
      hAns := fsChalAnsOK_opCap (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt)
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (pos_of_ge64 hw64)
      hSendLe := hSendLe, hRecvLe := hRecvLe
      hRecv489Le := (by dsimp only [fsRecvBdg]; gcongr; decide : fsRecvBdg 489 ℓ n q m (FsQB qR) ≤ _).trans hRecvLe
      hRvLe := by clear * - hSendLe; dsimp only [fsSendBdg] at hSendLe ⊢; bound_solve
      h1Fit := fits_of_lt64 hw64 (by norm_num), h2Fit := fits_of_lt64 hw64 (by norm_num)
      hLFit := fits_of_lt64 hw64 (by omega), hL1Fit := fits_of_lt64 hw64 (by omega)
      hQepFit := fits_of_lt64 hw64 (by omega), hQep1Fit := fits_of_lt64 hw64 (by omega)
      hEpFit := fits_of_lt64 hw64 (by omega), hEp1Fit := fits_of_lt64 hw64 (by omega)
      hEpDFit := fits_of_lt64 hw64 (by omega), hEpD2Fit := fits_of_lt64 hw64 (by omega)
      hIdx1Fit := fits_of_lt64 hw64 (by omega), hU1Fit := fits_of_lt64 hw64 (by omega)
      hU2Fit := fits_of_lt64 hw64 (by omega)
      hSkipFit := fits_of_lt64 hw64 (by clear * - hmf; rw [hmf]; bound_solve)
      hRMono := fun _ _ _ hu _ h => ⟨by omega, RouterStInv.mono le_rfl hu le_rfl h.2⟩ }

section FsComb

variable {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {stage la : Bool} {sIdx qep' qR B0 : ℕ}
  {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
  {env : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ) u →
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
  {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)}
  {P : Env Δ → Prop} {B : ℕ}

local notation "FSOK" =>
  SubstSrcOK K decT hw0 sEnc Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
local notation:max "FSOKg" Γx:arg =>
  SubstSrcOK K decT hw0 sEnc Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR) (Γ := Γx)

private theorem bind_fs_zeroL {a b : Ty (prngSigAt ℓ Pt)}
    {ca : Comp (FsOps B0) _ Γ a} {ck : Comp (FsOps B0) _ (a :: Γ) b}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) b) rStT).denote → Prop}
    (Qa : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) a) rStT).denote → Prop)
    (ha : FSOK env rExpr P ca Qa 0)
    (hk : FSOKg (a :: Γ) (liftEnvFst (Γ := mCtx Γ) (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) env)
      (.snd (.var .zero)) (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) ck
      (fun ρ' y => Q (envTl ρ') y) B) :
    FSOK env rExpr P (.bind ca ck) Q B :=
  (SubstSrcOK.bind_fs Qa ha hk).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

private theorem bind_ret0 {a b : Ty (prngSigAt ℓ Pt)}
    {ca : Comp (FsOps B0) _ Γ a} {e : Expr (FsOps B0) (a :: Γ) b}
    {Qa : (Ty.prod (mapTy (fSortCKA ℓ Pt) a) rStT).denote → Prop}
    {Q : (Ty.prod (mapTy (fSortCKA ℓ Pt) b) rStT).denote → Prop}
    (hw : ∀ ⦃u⦄ v, isWireOnly (env (u := u) v) = true)
    (ha : FSOK env rExpr P ca (fun _ y => Qa y) B) (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P (envTl ρ) → Qa (envHd ρ) → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (compilePureAuxExpr (FsPL B0) e) (evalEnvMap (liftEnvFst env) ρ))
    (hPost : ∀ (x : mTy a) (r : (rStT).denote) (ρ0 : Env Δ), P ρ0 → Qa (x, r) →
      Q ((compilePureAuxExpr (FsPL B0) e).eval (.cons x (evalEnvMap env ρ0)), r)) :
    FSOK env rExpr P (.bind ca (.ret e)) (fun _ y => Q y) B :=
  (SubstSrcOK.bind_fs (fun _ y => Qa y) ha
    (SubstSrcOK.ret_noOp_fs (hw_fsFst a hw) rfl e heNo (fun ρ hp hρ => heFit ρ hp.1 hp.2 hρ)
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨⟨x, r⟩, ρ0⟩; rw [evalEnvMap_liftEnvFst]; exact hPost x r ρ0 hp.1 hp.2))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero B).le

private theorem peelL {esMT restMT : Ty (atomicSig ℓ Pt)} {a b t : Ty (prngSigAt ℓ Pt)}
    {Inv : esMT.denote → (routerStTy ℓ Pt).denote → Prop}
    {l : Comp (FsOps B0) (fsHdrIface ℓ Pt) (a :: Γ) t}
    {r : Comp (FsOps B0) (fsHdrIface ℓ Pt) (b :: Γ) t}
    {Q : (Ty.prod (mapTy (fSortCKA ℓ Pt) t) rStT).denote → Prop}
    (hw : ∀ ⦃u⦄ v, isWireOnly (env (u := u) v) = true) (hr : isWireOnly rExpr = true)
    (vEs : Var (mCtx Γ) (.prod esMT restMT)) (e : Expr (FsOps B0) Γ (.sum a b)) {x₀ : mTy a}
    (hAux : ∀ ρ, P ρ → (evalEnvMap env ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → Inv ((evalEnvMap env ρ).get vEs).1 (rExpr.eval ρ) ∧
      (compilePureAuxExpr (FsMB B0) e).eval (evalEnvMap env ρ) = .inl x₀)
    (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (FsMB B0) e) (evalEnvMap env ρ))
    (hK : ∀ {Δ'} (env' : ∀ ⦃u⦄, Var (mCtx (a :: Γ)) u → Expr aFig8Ops Δ' u) (r' : Expr aFig8Ops Δ' rStT)
      {P' : Env Δ' → Prop}, (∀ ⦃u⦄ v, isWireOnly (env' (u := u) v) = true) → isWireOnly r' = true →
      (∀ ρ, P' ρ → (evalEnvMap env' ρ).get (auxV (a :: Γ)) = (idOf .A, idOf .B)) →
      (∀ ρ, P' ρ → Inv ((evalEnvMap env' ρ).get (.succ vEs)).1 (r'.eval ρ) ∧ (evalEnvMap env' ρ).get .zero = x₀) →
      FSOKg (a :: Γ) env' r' P' l (fun _ y => Q y) B) :
    FSOK env rExpr P (.caseSum e l r) (fun _ y => Q y) B := by
  refine (SubstSrcOK.caseSum_noOp_fs hw e heNo heFit ?_
    (SubstSrcOK.of_false (B := 0) _ fun ρ' ⟨hp, hEq⟩ => by rw [(hPre _ hp).2] at hEq; cases hEq)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.max_zero B).le
  refine hK (liftEnv1 env) (exprWk1 rExpr) (hw_fs1 a hw) (isWireOnly_wk1 hr)
    (fun ρ' hp' => (auxVar_fs1 env ρ').trans (hAux _ hp'.1)) fun ρ' ⟨hp, hEq⟩ => ?_
  rw [env_eval_fs1, exprWk1_eval_eq]; rw [(hPre _ hp).2] at hEq; injection hEq with h
  exact ⟨(hPre _ hp).1, h.symm⟩

private theorem peelR {esMT restMT : Ty (atomicSig ℓ Pt)} {a b t : Ty (prngSigAt ℓ Pt)}
    {Inv : esMT.denote → (routerStTy ℓ Pt).denote → Prop}
    {l : Comp (FsOps B0) (fsHdrIface ℓ Pt) (a :: Γ) t}
    {r : Comp (FsOps B0) (fsHdrIface ℓ Pt) (b :: Γ) t}
    {Q : (Ty.prod (mapTy (fSortCKA ℓ Pt) t) rStT).denote → Prop}
    (hw : ∀ ⦃u⦄ v, isWireOnly (env (u := u) v) = true) (hr : isWireOnly rExpr = true)
    (vEs : Var (mCtx Γ) (.prod esMT restMT)) (e : Expr (FsOps B0) Γ (.sum a b)) {x₀ : mTy b}
    (hAux : ∀ ρ, P ρ → (evalEnvMap env ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → Inv ((evalEnvMap env ρ).get vEs).1 (rExpr.eval ρ) ∧
      (compilePureAuxExpr (FsMB B0) e).eval (evalEnvMap env ρ) = .inr x₀)
    (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (FsMB B0) e) (evalEnvMap env ρ))
    (hK : ∀ {Δ'} (env' : ∀ ⦃u⦄, Var (mCtx (b :: Γ)) u → Expr aFig8Ops Δ' u) (r' : Expr aFig8Ops Δ' rStT)
      {P' : Env Δ' → Prop}, (∀ ⦃u⦄ v, isWireOnly (env' (u := u) v) = true) → isWireOnly r' = true →
      (∀ ρ, P' ρ → (evalEnvMap env' ρ).get (auxV (b :: Γ)) = (idOf .A, idOf .B)) →
      (∀ ρ, P' ρ → Inv ((evalEnvMap env' ρ).get (.succ vEs)).1 (r'.eval ρ) ∧ (evalEnvMap env' ρ).get .zero = x₀) →
      FSOKg (b :: Γ) env' r' P' r (fun _ y => Q y) B) :
    FSOK env rExpr P (.caseSum e l r) (fun _ y => Q y) B := by
  refine (SubstSrcOK.caseSum_noOp_fs hw e heNo heFit
    (SubstSrcOK.of_false (B := 0) _ fun ρ' ⟨hp, hEq⟩ => by rw [(hPre _ hp).2] at hEq; cases hEq) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_max B).le
  refine hK (liftEnv1 env) (exprWk1 rExpr) (hw_fs1 b hw) (isWireOnly_wk1 hr)
    (fun ρ' hp' => (auxVar_fs1 env ρ').trans (hAux _ hp'.1)) fun ρ' ⟨hp, hEq⟩ => ?_
  rw [env_eval_fs1, exprWk1_eval_eq]; rw [(hPre _ hp).2] at hEq; injection hEq with h
  exact ⟨(hPre _ hp).1, h.symm⟩

/-- Shared `.bind revealC (.caseOpt (.fst .v0) (.ret noneE) (.ret someE))` tail unifying `#56` & `#59`. -/
private theorem fsRevealCaseOpt_substSrcOK {hsT outT : Ty (prngSigAt ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (env (u := u) v) = true) {HR2 : mTy hsT → (rStT).denote → Prop}
    {Q : (Ty.prod (mapTy (fSortCKA ℓ Pt) outT) rStT).denote → Prop}
    {revC : Comp (FsOps B0) _ Γ (.prod (.opt (fsPsTy ℓ Pt)) hsT)}
    {noneE : Expr (FsOps B0) (.prod (.opt (fsPsTy ℓ Pt)) hsT :: Γ) outT}
    {someE : Expr (FsOps B0) (fsPsTy ℓ Pt :: .prod (.opt (fsPsTy ℓ Pt)) hsT :: Γ) outT}
    (hRev : FSOK env rExpr P revC
      (fun _ yr1 => HR2 yr1.1.2 yr1.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr1.1.1)) ∧
        (∀ st, yr1.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)) B)
    (hNoneNo : noOpExpr noneE = true)
    (hNoneFit : ∀ x1 r1 ρ0, P ρ0 → HR2 x1.2 r1 →
      exprFitsW w sEnc (compilePureAuxExpr (FsPL B0) noneE) (.cons x1 (evalEnvMap env ρ0)))
    (hNonePost : ∀ x1 r1 ρ0, P ρ0 → HR2 x1.2 r1 →
      Q ((compilePureAuxExpr (FsPL B0) noneE).eval (.cons x1 (evalEnvMap env ρ0)), r1))
    (hSomeNo : noOpExpr someE = true)
    (hSomeFit : ∀ stOut x1 r1 ρ0, P ρ0 → HR2 x1.2 r1 →
      exprFitsW w sEnc (compilePureAuxExpr (FsPL B0) someE) (.cons stOut (.cons x1 (evalEnvMap env ρ0))))
    (hSomePost : ∀ stOut x1 r1 ρ0, P ρ0 → HR2 x1.2 r1 →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some stOut))) →
      (∀ k > stOut.2.2.2.2.2.2, stOut.2.2.2.1 k = none) →
      Q ((compilePureAuxExpr (FsPL B0) someE).eval (.cons stOut (.cons x1 (evalEnvMap env ρ0))), r1)) :
    FSOK env rExpr P (.bind revC (.caseOpt (.fst .v0) (.ret noneE) (.ret someE))) (fun _ y => Q y)
      (B + max 0 0) := by
  refine SubstSrcOK.bind_fs (Qa := fun _ yr1 => HR2 yr1.1.2 yr1.2 ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr1.1.1)) ∧
      (∀ st, yr1.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)) hRev ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (hw_fsFst _ hwEnv) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (hw_fsFst _ hwEnv) rfl noneE hNoneNo
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨x1, r1⟩, ρ0⟩; rw [evalEnvMap_liftEnvFst]; exact hNoneFit x1 r1 ρ0 hp1.1.1 hp1.1.2.1)
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨x1, r1⟩, ρ0⟩; rw [evalEnvMap_liftEnvFst]; exact hNonePost x1 r1 ρ0 hp1.1.1 hp1.1.2.1)
  · exact SubstSrcOK.ret_noOp_fs (hw_fs1 _ (hw_fsFst _ hwEnv)) rfl someE hSomeNo
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨stOut, _ | ⟨⟨x1, r1⟩, ρ0⟩⟩
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]; exact hSomeFit stOut x1 r1 ρ0 hp2.1.1 hp2.1.2.1)
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨stOut, _ | ⟨⟨x1, r1⟩, ρ0⟩⟩
        rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        have hEq : x1.1 = some stOut := hp2.2
        have hOut : Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some stOut))) := by
          have h0 := hp2.1.2.2.1; simp only [envHd_cons, envTl_cons] at h0; rwa [hEq] at h0
        exact hSomePost stOut x1 r1 ρ0 hp2.1.1 hp2.1.2.1 hOut (hp2.1.2.2.2 stOut hEq))

/-- Shared `orE (esAbort esE) (orE (cGsWin (esG esE)) (.not (cCorrAllowedPaperE L (esG esE) pE)))`
guard wrapper for both `#56` and `#59` corrupt arms. -/
private theorem fsCorrGate_substSrcOK {hsT outT : Ty (prngSigAt ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (env (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    {Q : (Ty.prod (mapTy (fSortCKA ℓ Pt) outT) rStT).denote → Prop} {L : ℕ} (hLFit : Fits w L)
    (esE : Expr (FsOps B0) Γ (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod hsT .bool)))
    (pE : Expr (FsOps B0) Γ .bool) (noneE : Expr (FsOps B0) Γ outT) {rest : Comp (FsOps B0) _ Γ outT}
    (hesNo : noOpExpr esE = true) (hpNo : noOpExpr pE = true) (hNoneNo : noOpExpr noneE = true)
    (hesFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (FsPL B0) esE) (evalEnvMap env ρ))
    (hpFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (FsPL B0) pE) (evalEnvMap env ρ))
    (hNoneFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (FsPL B0) noneE) (evalEnvMap env ρ))
    (hNonePost : ∀ ρ, P ρ → Q ((compilePureAuxExpr (FsPL B0) noneE).eval (evalEnvMap env ρ), rExpr.eval ρ))
    (hRest : FSOK env rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr (FsPL B0)
        (orE (esAbort esE) (orE (cGsWin (esG esE)) (.not (cCorrAllowedPaperE L (esG esE) pE))))).eval
          (evalEnvMap env ρ) = false) rest (fun _ y => Q y) B) :
    FSOK env rExpr P
      (.ite (orE (esAbort esE) (orE (cGsWin (esG esE)) (.not (cCorrAllowedPaperE L (esG esE) pE))))
        (.ret noneE) rest) (fun _ y => Q y) B := by
  let cond := orE (esAbort esE) (orE (cGsWin (esG esE)) (.not (cCorrAllowedPaperE L (esG esE) pE)))
  refine (SubstSrcOK.ite_noOp_fs' hwEnv cond
    (by simp only [cond, orE, esAbort, cGsWin, esG, noOpExpr, hesNo, Bool.and_true, Bool.true_and]
        exact noOpExpr_of_exprOps_false _ (exprOps_false_cCorrAllowedPaperE L
          (exprOps_false_of_noOpExpr _ (by simp [noOpExpr, hesNo])) (exprOps_false_of_noOpExpr _ hpNo)))
    (fun ρ hp hρ => exprFitsW_orE
      (by dsimp only [esAbort, compilePureAuxExpr, exprFitsW]; exact hesFit ρ hp hρ)
      (exprFitsW_orE
        (by dsimp only [cGsWin, esG, compilePureAuxExpr, exprFitsW]; exact hesFit ρ hp hρ)
        (by dsimp only [compilePureAuxExpr, exprFitsW]
            exact exprFitsW_cCorrAllowedPaperE (FsPL B0) L hLFit (esG esE) pE (evalEnvMap env ρ)
              (hesFit ρ hp hρ) (hpFit ρ hp hρ))))
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire noneE hNoneNo (fun ρ hp hρ => hNoneFit ρ hp.1 hρ)
      (fun ρ hp _ => hNonePost ρ hp.1)) hRest).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_max B).le

/-- Shared init-phase `bind initC (.ret packInitE)` wrapper unifying `#56` and `#59`. -/
private theorem fsInit_wrap_substSrcOK {es0T esT : Ty (prngSigAt ℓ Pt)}
    (hw : ∀ ⦃u⦄ v, isWireOnly (env (u := u) v) = true)
    {initC : Comp (FsOps B0) (fsHdrIface ℓ Pt) Γ es0T}
    {packE : Expr (FsOps B0) (es0T :: Γ) (.prod .unit esT)}
    {Q0 : (Ty.prod (mapTy (fSortCKA ℓ Pt) es0T) rStT).denote → Prop}
    {Q2 : (Ty.prod (mapTy (fSortCKA ℓ Pt) (.prod .unit esT)) rStT).denote → Prop}
    (proj : (mapTy (fSortCKA ℓ Pt) esT).denote → (mapTy (fSortCKA ℓ Pt) es0T).denote)
    (hInit : FSOK env rExpr P initC (fun _ yr => Q0 yr) B) (hPackNo : noOpExpr packE = true)
    (hPackFit : ∀ ρ, P (envTl ρ) → Q0 (envHd ρ) → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (compilePureAuxExpr (FsPL B0) packE) (evalEnvMap (liftEnvFst env) ρ))
    (hProj : ∀ x ρ0, proj ((compilePureAuxExpr (FsPL B0) packE).eval (.cons x (evalEnvMap env ρ0))).2 = x)
    (hConv : ∀ v, Q0 (proj v.1.2, v.2) →
      ValFitsW w sEnc (.prod (mapTy (fSortCKA ℓ Pt) (.prod .unit esT)) rStT) v → Q2 v) :
    FSOK env rExpr P (.bind initC (.ret packE)) (fun _ v => Q2 v) B :=
  substSrcOK_withValFitsW_conseq
    (M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (t := .prod .unit esT) (rStTy := rStT) (fun _ v => Q0 (proj v.1.2, v.2))
    (bind_ret0 hw hInit hPackNo hPackFit fun x r ρ0 _ h => by rw [hProj x ρ0]; exact h)
    (fun _ v _ ⟨h1, hv⟩ => hConv v h1 hv) le_rfl

end FsComb

/-- Shared step-shell peeler unifying `#56` (`peel_shifted_top`) and `#59` (`peel_bucket_top`). -/
private theorem peel_step_top {stage la : Bool} {qR sIdx qep_c Δcka m : ℕ}
    (H : FBHyp stage la qR sIdx qep_c Δcka m) {esT tupT : Ty (prngSigAt ℓ Pt)} {Δ : List (Ty sSig)}
    (env0 : ∀ ⦃u⦄, Var (mCtx [esT, ckaQTy ℓ Pt]) u → Expr aFig8Ops Δ u)
    (rExpr : Expr aFig8Ops Δ rStT) {P : Env Δ → Prop}
    (hw0 : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true) (hr0 : isWireOnly rExpr = true)
    (packE : Expr (FsOps B0Nat) [esT, ckaQTy ℓ Pt] tupT) (hPackNo : noOpExpr packE = true)
    {PreT : mTy tupT → (rStT).denote → Prop}
    {PostIn PostOut : (Ty.prod (mapTy (fSortCKA ℓ Pt) (.prod (ckaRTy ℓ Pt) esT)) rStT).denote → Prop}
    {body : Comp (FsOps B0Nat) (fsHdrIface ℓ Pt) (tupT :: [esT, ckaQTy ℓ Pt]) (.prod (ckaRTy ℓ Pt) esT)}
    {B : ℕ} (hB : B ≤ outerDFXS ℓ n q)
    (hInner : ∀ {Δ' : List (Ty sSig)}
      (env1 : ∀ ⦃u⦄, Var (mCtx (tupT :: [esT, ckaQTy ℓ Pt])) u → Expr aFig8Ops Δ' u)
      (r1 : Expr aFig8Ops Δ' rStT) {P1 : Env Δ' → Prop},
      (∀ ⦃u⦄ v, isWireOnly (env1 (u := u) v) = true) → isWireOnly r1 = true →
      (∀ ρ, P1 ρ → (evalEnvMap env1 ρ).get (auxV _) = (idOf .A, idOf .B)) →
      (∀ ρ, P1 ρ → PreT ((evalEnvMap env1 ρ).get .zero) (r1.eval ρ)) →
      FSOKH idOf H env1 r1 P1 body (fun _ v => PostIn v) B)
    (hPackFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (compilePureAuxExpr (FsPL B0Nat) packE) (evalEnvMap env0 ρ))
    (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (auxV _) = (idOf .A, idOf .B))
    (hPackPre : ∀ ρ, P ρ →
      PreT ((compilePureAuxExpr (FsPL B0Nat) packE).eval (evalEnvMap env0 ρ)) (rExpr.eval ρ))
    (hPost : ∀ v, PostIn v →
      ValFitsW w sEnc (.prod (mapTy (fSortCKA ℓ Pt) (.prod (ckaRTy ℓ Pt) esT)) rStT) v → PostOut v) :
    FSOKH idOf H env0 rExpr P (.bind (.ret packE) body) (fun _ v => PostOut v) (outerDFXS ℓ n q) := by
  refine substSrcOK_withValFitsW_conseq
    (M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (qep_c + 1) qR B0Nat ($ᵗ (BitVec 256)))
    (t := .prod (ckaRTy ℓ Pt) esT) (rStTy := rStT) (fun _ v => PostIn v) ?_
    (fun _ v _ ⟨h1, hv⟩ => hPost v h1 hv) hB
  refine bind_fs_zeroL (Qa := fun ρ tup =>
      tup.1 = (compilePureAuxExpr (FsPL B0Nat) packE).eval (evalEnvMap env0 ρ) ∧ tup.2 = rExpr.eval ρ)
    (ret_noOp_fs hw0 hr0 packE hPackNo
      (fun ρ hp hρ => by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact hPackFit ρ hp hρ)
      (fun _ _ _ => ⟨by rw [compilePureAuxExpr_fsLite_eq_fsPure], rfl⟩))
    (hInner _ (.snd (.var .zero)) (hw_fsFst _ hw0) rfl
      (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1)) fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, ρ0⟩; rw [evalEnvMap_liftEnvFst]
        simp only [Expr.eval, env_get_zero, envHd_cons, envTl_cons] at hp1 ⊢
        rw [hp1.2.1, hp1.2.2]; exact hPackPre ρ0 hp1.1)

local macro "peel_l " hw:ident hr:ident hAux:ident hPre:ident : tactic =>
  `(tactic| (refine peelL $hw $hr _ _ $hAux $hPre rfl (fun _ _ _ => trivial) ?_;
             intro _ _ _ _ $hw $hr $hAux $hPre))

local macro "peel_r " hw:ident hr:ident hAux:ident hPre:ident : tactic =>
  `(tactic| (refine peelR $hw $hr _ _ $hAux $hPre rfl (fun _ _ _ => trivial) ?_;
             intro _ _ _ _ $hw $hr $hAux $hPre))

local macro "fs_pre_rw " hP:ident : term =>
  `(fun ρ h hρ => by
    have h0 := $hP ρ h hρ; dsimp only at h0 ⊢
    simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h0; exact h0)

local macro "fs_arg_pre " hPre:ident " => " rest:term : term =>
  `(fun ρ hp _ => by
    obtain ⟨⟨hS, hG⟩, hA⟩ := $hPre ρ hp
    dsimp only [compilePureAuxExpr, Expr.eval, mapVarAux, Expr.v0]; erw [hA]
    exact ⟨trivial, trivial, hS, hG, $rest⟩)

/-! ## §2. Leaf `#56` (`SESS-ODF-6`): Shifted Multi-FS (`B_fs2` & `B_fs3`) -/

/-- Concrete `FsHooksSubstSOK` instantiation for the real `#56` multi-session hooks at step `m < q`. -/
theorem hooksFSMultiC_substSOK {ℓ w n q qR sIdx qep' Δcka l tStar m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) (stage authH la : Bool) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (_hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2)
    (hsIdx : sIdx < q) (hm : m < q) (hΔ : Δcka ≤ 2) (hl : l ≤ 2 * q + 8)
    (htStar : tStar ≤ 2 * q + 8)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    let hw0 := pos_of_ge64 hw64
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let qB := fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf
    let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
    FsHooksSubstSOK (idOf := idOf) hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W
      n q 0 stage la sIdx qep' qR B0
      (hooksFSMultiC (q + 1) B0 Δcka ⟨authH, some (l - 1), tStar⟩ false la)
      (2 * q + 8) (m + 1) (2 ^ 60) (2 * m)
      (m + 1) (m + 2) m (m + 1) (m * maxForwardJumps) ((m + 1) * maxForwardJumps)
      (FsShiftedStepInv ℓ w Pt RInv (2 * m + 1) m (2 * m))
      (FsShiftedStepInv ℓ w Pt RInv (2 * m + 2) m (2 * m))
      (FsShiftedStepInv ℓ w Pt RInv (2 * m + 2) (m + 1) (2 * m + 2))
      ((q + 1) * 100000000 + 60000000)
      (qB .cs + max (qB .tr) (qB .ch) + (240000 * ℓ + 1200000000))
      ((q + 1) * 20000000 + 30000000)
      (max (490 * n + 65000 * ℓ + 159000000000)
        (4 * (m * 375000000) + qB .cs + max (qB .dl) (qB .ij)))
      (qB .cs) := by
  intro hw0 B0 qB RInv
  have hmf : maxForwardJumps = 25000 := rfl
  have hsIdxFit : Fits w sIdx := fits_of_lt64 hw64 (by omega)
  have D := mkFsBaseCtx (idOf := idOf) (⟨hw64, hw192, _hℓ, hq32, hqR, hsIdxFit, hm, hΔ, Nat.zero_le _,
    hSlot, hPt, hfin⟩ : FsBaseHyp (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) stage la qR sIdx 0 Δcka m)
  obtain ⟨hBK, _⟩ := fsMultiRouterBudget_of_slotHeadroom hw64 hq32 hqR hsIdx hSlot
  obtain ⟨hWs, hWqPt⟩ := fsSamplerBounds_opCap hw64 hw192 hPt hfin
  have htStarFit : Fits w (⟨authH, some (l - 1), tStar⟩ : Mode).tStar :=
    fits_of_lt64 hw64 (by dsimp only [Mode.tStar]; omega)
  have htHFit : Fits w (⟨authH, some (l - 1), tStar⟩ : Mode).tH :=
    fits_of_lt64 hw64 (by dsimp only [Mode.tH, healEpoch]; omega)
  have hTbl1Fit : Fits w (2 * m + 1 + 1) := fits_of_lt64 hw64 (by omega)
  refine
    { hr01 := fun _ _ h => fsShiftedStepInv_mono_tbl (Nat.le_succ _) h
      hr12 := fun _ _ h => ⟨h.1, h.2.1, fsBookStrongTblOK_mono (Nat.le_succ _) h.2.2.1,
        D.hRMono (Nat.le_add_right _ 2) (by omega) h.2.2.2⟩
      tc_step := le_rfl, tc_le_ep := by omega, sc_step := le_rfl
      sc_lt60 := by clear * - hq32 hm; bound_solve
      sk_step := by rw [hmf]; omega, commit_eq := fun _ _ _ _ _ => rfl
      startSend_ok := ?_, fsSend_ok := ?_, startRecv_ok := ?_, fsRecv_ok := ?_, reveal_ok := ?_ }
  · intro _ _ eM rE hE cE pE tE γE σE ccE _ hwE hrW hh hc hp ht hγ hσ hcc hA hP
    exact fsMultiStartSendC_substSrcOK hw64 hPt D.hOps hWs hWqPt D.hL1Fit htStarFit htHFit hTbl1Fit
      eM rE hE cE pE tE γE σE ccE hwE hrW hh hc hp ht hγ hσ hcc hA (fs_pre_rw hP)
  · intro _ _ eM rE hE cE pE tE vE hdE mE prE _ hwE hrW hh hc hp ht hv hhd hmE hpr hA hP
    exact (fsMultiFsSendC_substSrcOK (HPrefix1 := FsShiftedPrefix (2 * m + 2))
      D.hc D.hAns D.hOps hBK.fits_cap hsIdxFit D.hEpDFit hPt le_rfl (by clear * - hq32 hm; bound_solve) le_rfl
      (fits_of_lt64 hw64 (by omega)) (by omega) (by clear * - hq32 hm; bound_solve) D.hRMono
      eM rE hE cE pE tE vE hdE mE prE hwE hrW hh hc hp ht hv hhd hmE hpr hA (fs_pre_rw hP)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_le_add_left (fsSend_work_cap_le ℓ) _)
  · intro _ _ eM rE hE cE pE tE γE σE tnE _ hwE hrW hh hc hp ht hγ hσ htn hA hP
    exact fsMultiStartRecvC_substSrcOK hw64 D.hOps hWs D.hL1Fit htStarFit hTbl1Fit
      eM rE hE cE pE tE γE σE tnE hwE hrW hh hc hp ht hγ hσ htn hA (fun ρ h hρ => by
        have h0 := hP ρ h hρ; simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h0
        exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
          h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.1⟩)
  · intro _ _ eM rE hE cE pE tE vE hdE ctE rcE _ hwE hrW hh hc hp ht hv hhd hct hrc hA hP
    exact (fsMultiFsRecvC_substSrcOK (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60)
      (used := 2 * m) (tcPre := m + 1) (scPre := m) (skPre := m * maxForwardJumps) (cntPre := m)
      (cntPost := m + 1) (u0 := 2 * m) (HPrefix1 := FsShiftedPrefix (2 * m + 2)) D.hc D.hAns D.hOps
      hw64 _hℓ D.hLFit hsIdxFit D.hEpDFit (by clear * - hq32 hmf; rw [hmf]; bound_solve)
      (by clear * - hq32 hmf; rw [hmf]; bound_solve) (by dsimp only [fsCapNat]; clear * -; bound_solve)
      (by clear * -; bound_solve) (by omega)
      (Nat.le_succ _) (by omega) D.hRMono eM rE hE cE pE tE vE hdE ctE rcE hwE hrW hh hc hp ht
      hv hhd hct hrc hA (fs_pre_rw hP)).conseq (fun _ h => h)
      (fun ρ _ _ hy => ⟨hy.1, fun v' idx mOut heq => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hy.2 v' idx mOut heq
        refine ⟨h1, h2, h3, h4, ?_⟩
        simp only [compilePureAuxExpr_fsLite_eq_fsPure] at h5 ⊢
        cases v' <;> cases hv0 : ((compilePureAuxExpr
            (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vE).eval
            (evalEnvMap eM ρ)) <;> (rw [hv0] at h5; exact h5)⟩)
      (max_le_max (fsRecv_work_cap_le hw64) le_rfl)
  · intro _ _ eM rE hE cE pE vpE _ hwE hrW hh hc hp hvp hA hP
    exact (fsMultiRevealC_substSrcOK (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60)
      (used := 2 * m) (tcPre := m + 1) (scPre := m) (skPre := m * maxForwardJumps) (cntPre := m)
      (cntPost := m + 1) (u0 := 2 * m) (HPrefix0 := FsShiftedPrefix (2 * m + 1))
      (HPrefix1 := FsShiftedPrefix (2 * m + 2)) D.hc D.hAns hw192 D.hLFit hsIdxFit htStarFit hPt
      (by omega) (by clear * - hq32 hm; bound_solve) (by clear * - hq32 hm; bound_solve) (by rw [hmf]; omega)
      (fun _ hp => Nat.le_trans hp (Nat.le_succ _)) (Nat.le_succ _) (by omega) D.hRMono
      eM rE hE cE pE vpE hwE hrW hh hc hp hvp hA (fs_pre_rw hP)).conseq
      (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl

private structure ShiftedArmHyp (stage authH la : Bool) (qR sIdx qep_c Δcka l tStar k : ℕ) : Prop where
  base : FBHyp stage la qR sIdx qep_c Δcka (q - (k + 1))
  hsIdx : sIdx < q
  hk : k < q
  hl : l ≤ 2 * q + 6
  htStar : tStar ≤ 2 * q + 6

local notation "SHyp" => ShiftedArmHyp (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C)
  (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private abbrev ShiftedStepGoal {qR sIdx qep_c Δcka l tStar k : ℕ} {stage authH la : Bool}
    (H : SHyp stage authH la qR sIdx qep_c Δcka l tStar k) (tq : (Fig8DFG Pt ℓ).Domain)
    (prog : Comp (FsOps B0Nat) (fsHdrIface ℓ Pt) [mEsTyAt ℓ Pt, ckaQTy ℓ Pt]
      (.prod (ckaRTy ℓ Pt) (mEsTyAt ℓ Pt))) : Prop :=
  FSOKH idOf H.base (Γ := [mEsTyAt ℓ Pt, ckaQTy ℓ Pt])
    (envTop3 (O := aFig8Ops) (a := mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) (b := fig8SrcQDFT ℓ Pt)
      (d := .prod IdKey IdKey) (x := .prod (mapTy (fSortCKA ℓ Pt) (mEsTyAt ℓ Pt)) (.prod IdKey IdKey))
      (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := rStT)) (.snd (.var .zero))
    (fun ρ => FsShiftedReach ℓ w n q maxForwardJumps Pt idOf (k + 1)
        (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
      (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
      (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
    prog
    (fun _ v => FsShiftedReach ℓ w n q maxForwardJumps Pt idOf k
        ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ fsSrcOut ℓ w n q Pt tq v.1.1)
    (outerDFXS ℓ n q)

/-- Match-preserving `SubstSrcOK` for `corrECShiftedPaper` on `hooksFSMultiC`. -/
private theorem corrECShiftedPaper_match_substSrcOK {qR sIdx qep_c Δcka l tStar k : ℕ}
    {stage authH la : Bool} (H : SHyp stage authH la qR sIdx qep_c Δcka l tStar k)
    (D : FsBaseCtx (idOf := idOf) H.base) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δctx u) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (FsOps B0Nat) Γ (mEsTyAt ℓ Pt)) (pE : Expr (FsOps B0Nat) Γ .bool) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hpNo : noOpExpr pE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (compilePureAuxExpr (FsPL B0Nat) esE) ρM ∧
      exprFitsW w sEnc (compilePureAuxExpr (FsPL B0Nat) pE) ρM ∧
      ShPre (q - (k + 1)) ((compilePureAuxExpr (FsPL B0Nat) esE).eval ρM) (rExpr.eval ρ)) :
    FSOKH idOf H.base envMap rExpr P
      (corrECShiftedPaper (hooksFSMultiC (q + 1) B0Nat Δcka ⟨authH, some (l - 1), tStar⟩ false la)
        (q + 1) l (⟨true, some (l - 1), tStar⟩ : Mode).policy esE pE)
      (fun _ yr => ShPost (q - (k + 1)) 0 1 yr.1.2 yr.2 ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
        (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)) ((FsQB qR) .cs) := by
  let m := q - (k + 1); have hmf : maxForwardJumps = 25000 := rfl
  have hm := H.base.hm; have hq32 := H.base.hq32; have hl := H.hl; have htStar := H.htStar
  have hlFit : Fits w l := fits_of_lt64 H.base.hw64 (by omega)
  have htStarFit : Fits w tStar := fits_of_lt64 H.base.hw64 (by omega)
  have hPiTL : ∀ x, (⟨true, some (l - 1), tStar⟩ : Mode).policy.tL = some x → Fits w x := fun x hx => by
    dsimp only [Mode.policy] at hx; injection hx with h; subst h; exact fits_of_lt64 H.base.hw64 (by omega)
  have hStepIdle : ∀ h r, FsStepS (2 * m + 1) m (2 * m) h r → FsStepS (2 * m + 2) (m + 1) (2 * m + 2) h r :=
    fun _ _ h => ⟨h.1, h.2.1.trans (Nat.le_succ _), fsBookStrongTblOK_mono (Nat.le_succ _) h.2.2.1,
      D.hRMono (Nat.le_add_right (2 * m) 2) (by omega) h.2.2.2⟩
  have mkNone : ∀ {es r}, FsStepS (2 * m + 2) (m + 1) (2 * m + 2) es.2.1 r → FsPreGs m es.1 →
      ShPost m 0 1 es r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr none)) ∧
        (∀ st, (none : Option (mTy (fsPsTy ℓ Pt))) = some st →
          ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none) :=
    fun hS hG => ⟨⟨hS, fsPreGs_idle hG⟩, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩
  dsimp only [corrECShiftedPaper, hooksFSMultiC]
  refine SubstSrcOK.le_work (B := 0 + max 0 ((FsQB qR) .cs + max 0 0)) (by omega) ?_
  refine SubstSrcOK.bind_fs (Qa := fun _ tup => ShPre m tup.1.1 tup.2)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hpNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩) (fun ρ hp hρ => (hPre ρ hp hρ).2.2)) ?_
  refine fsCorrGate_substSrcOK (hw_fsFst _ hwEnv) rfl D.hLFit (.fst .v0) (.snd .v0) _ rfl rfl rfl
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact mkNone (hStepIdle _ _ hp1.2.1) hp1.2.2) ?_
  refine SubstSrcOK.ite_noOp_fs' (hw_fsFst _ hwEnv) _
    (by simp only [orE, noOpExpr, Bool.and_true, Bool.and_eq_true]
        exact ⟨noOpExpr_of_exprOps_false _
          (exprOps_false_leakDoomE (q + 1) _ eop_fs (exprOps_false_cAfterCorrShiftedE (q + 1) l eop_fs eop_fs)),
          noOpExpr_of_exprOps_false _ (exprOps_false_corrDoomE _ eop_fs eop_fs)⟩)
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
      exact exprFitsW_orE (exprFitsW_leakDoomE _ (q + 1) _ _ _ _ D.hLFit htStarFit hPiTL trivial
          (exprFitsW_cAfterCorrShiftedE _ (q + 1) l D.hLFit hlFit D.hEp1Fit D.hU1Fit _ _ _
            hp1.1.2.2 trivial trivial))
        (exprFitsW_corrDoomE _ _ _ _ _ htStarFit hPiTL trivial trivial)) ?_ ?_
  · exact SubstSrcOK.ret_noOp_fs (hw_fsFst _ hwEnv) rfl _ rfl
      (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩) (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact mkNone (hStepIdle _ _ hp1.1.1.2.1) hp1.1.1.2.2)
  · refine fsRevealCaseOpt_substSrcOK (HR2 := FsStepS (2 * m + 2) (m + 1) (2 * m + 2)) (hw_fsFst _ hwEnv)
      (fsMultiRevealC_substSrcOK (epCap := 2 * q + 8) (idxCap := m + 1) (maxAccCap := 2 ^ 60)
        (used := 2 * m) (tcPre := m + 1) (scPre := m) (skPre := m * maxForwardJumps) (cntPre := m)
        (cntPost := m + 1) (u0 := 2 * m) (HPrefix0 := FsShiftedPrefix (2 * m + 1))
        (HPrefix1 := FsShiftedPrefix (2 * m + 2)) D.hc D.hAns H.base.hw192 D.hLFit H.base.hsIdxFit
        (by dsimp only [Mode.tStar]; exact htStarFit) H.base.hPt (by omega)
        (by clear * - hq32 hm; bound_solve) (by clear * - hq32 hm; bound_solve) (by rw [hmf]; nlinarith)
        (fun _ hp => Nat.le_trans hp (Nat.le_succ _)) (Nat.le_succ _) (by omega) D.hRMono
        _ (.snd (.var .zero)) _ _ _ _ (hw_fsFst _ hwEnv) rfl rfl rfl rfl
        (by simp [pGet, cGsSt, esG, noOpExpr, Expr.v0])
        (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1))
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨⟨tup, _⟩, _⟩; have hGs0 := hp1.1.1.2.2
          exact ⟨trivial, trivial, trivial,
            by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact exprFitsW_pGet trivial trivial,
            hp1.1.1.2.1, hGs0, hGs0.vpP tup.2⟩))
      rfl (fun _ _ _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun _ _ ρ1 hp1 hHR2 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact mkNone hHR2 hp1.1.1.2.2)
      (by simp only [esMk, esAbort, noOpExpr, Expr.v0, Expr.v1, Expr.v2, Bool.and_true, Bool.true_and]
          exact noOpExpr_of_exprOps_false _
            (exprOps_false_cAfterCorrShiftedE (q + 1) l (s := esG (.fst .v2)) (p := .snd .v2) eop_fs eop_fs))
      (fun _ _ _ ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]
        exact ⟨trivial, exprFitsW_cAfterCorrShiftedE _ (q + 1) l D.hLFit hlFit D.hEp1Fit D.hU1Fit
          _ _ _ hp1.1.1.2.2 trivial trivial, trivial, trivial⟩)
      (fun stOut _ _ ρ1 hp1 hHR2 hOut hNone => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]
        refine ⟨⟨hHR2, ?_⟩, hOut, fun st hst => by injection hst with h1; subst h1; exact hNone⟩
        dsimp only [esMk, compilePureAuxExpr, Expr.eval]
        exact (gsOK_cAfterCorrShiftedE (FsPL B0Nat) (q + 1) l (by omega) _ _ _ hp1.1.1.2.2).mono
          le_rfl le_rfl le_rfl le_rfl (fun _ => fsVpMono_step))

/-- Top shell peeler for all 6 arms of `implECDFShiftedPaperGen`. -/
private theorem peel_shifted_top {qR sIdx qep_c Δcka l tStar k : ℕ} {stage authH la : Bool}
    (H : SHyp stage authH la qR sIdx qep_c Δcka l tStar k)
    (tq : (Fig8DFG Pt ℓ).Domain) {B : ℕ} (hB : B ≤ outerDFXS ℓ n q)
    {body : Comp (FsOps B0Nat) (fsHdrIface ℓ Pt)
      (.prod (mEsTyAt ℓ Pt) (ckaQTy ℓ Pt) :: [mEsTyAt ℓ Pt, ckaQTy ℓ Pt])
      (.prod (ckaRTy ℓ Pt) (mEsTyAt ℓ Pt))}
    (hInner : ∀ {Δ' : List (Ty sSig)}
      (env1 : ∀ ⦃u⦄, Var (mCtx (.prod (mEsTyAt ℓ Pt) (ckaQTy ℓ Pt) :: [mEsTyAt ℓ Pt, ckaQTy ℓ Pt])) u →
        Expr aFig8Ops Δ' u) (r1 : Expr aFig8Ops Δ' rStT) {P1 : Env Δ' → Prop},
      (∀ ⦃u⦄ v, isWireOnly (env1 (u := u) v) = true) → isWireOnly r1 = true →
      (∀ ρ, P1 ρ → (evalEnvMap env1 ρ).get (auxV _) = (idOf .A, idOf .B)) →
      (∀ ρ, P1 ρ → ShPre (q - (k + 1)) ((evalEnvMap env1 ρ).get .zero).1 (r1.eval ρ) ∧
        ((evalEnvMap env1 ρ).get .zero).2 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq)) →
      FSOKH idOf H.base env1 r1 P1 body
        (fun _ v => ShPost (q - (k + 1)) 1 2 v.1.2 v.2 ∧ fsSrcOut ℓ w n q Pt tq v.1.1) B) :
    ShiftedStepGoal H tq (.bind (.ret (.pair .v0 .v1)) body) :=
  peel_step_top (idOf := idOf) (PreT := fun p r => ShPre (q - (k + 1)) p.1 r ∧
      p.2 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (PostIn := fun v => ShPost (q - (k + 1)) 1 2 v.1.2 v.2 ∧ fsSrcOut ℓ w n q Pt tq v.1.1)
    H.base _ (.snd (.var .zero)) isWireOnly_envTop3 rfl (.pair .v0 .v1) rfl
    hB hInner (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp.2.2)
    (fun ρ hp => by
      rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩
      exact ⟨⟨hp.1.2.2.2.2, hp.1.2.2.2.1⟩, hp.2.1⟩)
    (fun _ ⟨⟨hStep, hGs⟩, hOut⟩ hv => by
      have hmk : q - k = q - (k + 1) + 1 := by have := H.hk; omega
      dsimp only [FsShiftedReach]; rw [hmk]
      exact ⟨⟨hv.1.2, rfl, hv.2, hGs, fsShiftedStepInv_mono_tbl (by omega) hStep⟩, hOut⟩)

/-- Base arms 0–4 peeler for `implECDFShiftedPaperGen`. -/
private theorem peel_shifted_base {qR sIdx qep_c Δcka l tStar k : ℕ} {stage authH la : Bool}
    (H : SHyp stage authH la qR sIdx qep_c Δcka l tStar k)
    (tqIn : _) {qInnerVal : mTy (sumFst (ckaQTy ℓ Pt))}
    (hQInl : adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc (.inl tqIn)) = .inl qInnerVal)
    {body : Comp (FsOps B0Nat) (fsHdrIface ℓ Pt) (.prod (mEsTyAt ℓ Pt) (sumFst (ckaQTy ℓ Pt)) ::
      sumFst (ckaQTy ℓ Pt) :: .prod (mEsTyAt ℓ Pt) (ckaQTy ℓ Pt) :: [mEsTyAt ℓ Pt, ckaQTy ℓ Pt])
      (.prod (sumFst (ckaRTy ℓ Pt)) (mEsTyAt ℓ Pt))}
    {otherArm : Comp (FsOps B0Nat) (fsHdrIface ℓ Pt) (sumSnd (ckaQTy ℓ Pt) ::
      .prod (mEsTyAt ℓ Pt) (ckaQTy ℓ Pt) :: [mEsTyAt ℓ Pt, ckaQTy ℓ Pt])
      (.prod (ckaRTy ℓ Pt) (mEsTyAt ℓ Pt))}
    {B : ℕ} (hB : B ≤ outerDFXS ℓ n q)
    (hInner : ∀ {Δ' : List (Ty sSig)}
      (env2p : ∀ ⦃u⦄, Var (mCtx (.prod (mEsTyAt ℓ Pt) (sumFst (ckaQTy ℓ Pt)) ::
        sumFst (ckaQTy ℓ Pt) :: .prod (mEsTyAt ℓ Pt) (ckaQTy ℓ Pt) :: [mEsTyAt ℓ Pt, ckaQTy ℓ Pt])) u →
        Expr aFig8Ops Δ' u) (r2p : Expr aFig8Ops Δ' rStT) {P2p : Env Δ' → Prop},
      (∀ ⦃u⦄ v, isWireOnly (env2p (u := u) v) = true) → isWireOnly r2p = true →
      (∀ ρ, P2p ρ → (evalEnvMap env2p ρ).get (auxV _) = (idOf .A, idOf .B)) →
      (∀ ρ, P2p ρ → ShPre (q - (k + 1)) ((evalEnvMap env2p ρ).get .zero).1 (r2p.eval ρ) ∧
        ((evalEnvMap env2p ρ).get .zero).2 = qInnerVal) →
      FSOKH idOf H.base env2p r2p P2p body
        (fun _ yr => ShPost (q - (k + 1)) 1 2 yr.1.2 yr.2 ∧ fsSrcOut ℓ w n q Pt (.inl tqIn) (.inl yr.1.1)) B) :
    ShiftedStepGoal H (.inl tqIn)
      (.bind (.ret (.pair .v0 .v1))
        (.caseSum (.snd .v0) (.bind (.bind (.ret (.pair (.fst .v1) .v0)) body)
          (.ret (.pair (.inl (.fst .v0)) (.snd .v0)))) otherArm)) := by
  refine peel_shifted_top H (.inl tqIn) hB fun env1 r1 _ hw1 hr1 hAux1 hPre1 => ?_
  refine peelL hw1 hr1 .zero (.snd .v0) hAux1
    (fun ρ hp => ⟨(hPre1 ρ hp).1, (hPre1 ρ hp).2.trans hQInl⟩) rfl (fun _ _ _ => trivial) ?_
  intro _ env2 r2 P2 hw2 hr2 hAux2 hPre2
  refine bind_ret0 (a := .prod (sumFst (ckaRTy ℓ Pt)) (mEsTyAt ℓ Pt))
    (Qa := fun yr => ShPost (q - (k + 1)) 1 2 yr.1.2 yr.2 ∧
      fsSrcOut ℓ w n q Pt (.inl tqIn) (.inl yr.1.1))
    hw2 ?_ rfl (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ h => h)
  refine bind_fs_zeroL (Qa := fun ρ2 tup1 =>
      tup1.1 = (((evalEnvMap env2 ρ2).get (.succ .zero)).1, (evalEnvMap env2 ρ2).get .zero) ∧
      tup1.2 = r2.eval ρ2)
    (ret_noOp_fs hw2 hr2 _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => ⟨rfl, rfl⟩)) ?_
  refine hInner _ (.snd (.var .zero)) (hw_fsFst _ hw2) rfl
    (fun ρ2p hp2p => (auxVar_fsFst _ _).trans (hAux2 _ hp2p.1)) fun ρ2p hp2p => ?_
  rcases ρ2p with _ | ⟨⟨tup1, r1⟩, ρ2⟩
  erw [evalEnvMap_liftEnvFst]; simp only [Expr.eval, env_get_zero, envHd_cons, envTl_cons] at hp2p ⊢
  obtain ⟨hInv, hArg⟩ := hPre2 ρ2 hp2p.1
  simp only [env_get_zero] at hArg; rw [hArg] at hp2p; rw [hp2p.2.1, hp2p.2.2]; exact ⟨hInv, rfl⟩

/-- All 6 step arms of `implECDFShiftedPaperGen_substSrcOK`. -/
private theorem shiftedStep_substSrcOK {qR sIdx qep_c Δcka l tStar k : ℕ} {stage authH la : Bool}
    (H : SHyp stage authH la qR sIdx qep_c Δcka l tStar k)
    (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq) :
    ShiftedStepGoal H tq
      (redFSAuthDFShiftedPaperMultiGenProg (q + 1) B0Nat Δcka (qep_c + 1) maxForwardJumps
        l tStar authH la : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0Nat).handle := by
  have D := mkFsBaseCtx (idOf := idOf) H.base; let m := q - (k + 1)
  have hHk := hooksFSMultiC_substSOK (qep' := qep_c + 1) (Δcka := Δcka) (l := l) (tStar := tStar)
    (m := m) idOf stage authH la H.base.hw64 H.base.hw192 H.base.hℓ H.base.hq32 H.base.hqR H.hsIdx
    H.base.hm H.base.hΔ (by have := H.hl; omega) (by have := H.htStar; omega) H.base.hSlot
    H.base.hPt H.base.hfin
  have htStarFit : Fits w tStar := fits_of_lt64 H.base.hw64 (by have := H.htStar; have := H.base.hq32; omega)
  have hPolTL : ∀ x, (⟨true, some (l - 1), tStar⟩ : Mode).policy.tL = some x → Fits w x := fun x hx => by
    dsimp only [Mode.policy] at hx; injection hx with h; subst h
    exact fits_of_lt64 H.base.hw64 (by have := H.hl; have := H.base.hq32; omega)
  have hInjNo : ∀ {Γ'} (e : Expr (FsOps B0Nat) Γ' .nat), noOpExpr e = true →
      noOpExpr ((modeCfgEC (FsOps B0Nat) ⟨true, some (l - 1), tStar⟩).injectFullE e) = true :=
    fun e he => by simp [modeCfgEC, noOpExpr, he]
  have hInjFit : ∀ {Γ'} (e : Expr (FsOps B0Nat) Γ' .nat) (ρM : Env (mCtx Γ')),
      exprFitsW w sEnc (compilePureAuxExpr (FsMB B0Nat) e) ρM →
      exprFitsW w sEnc (compilePureAuxExpr (FsMB B0Nat)
        ((modeCfgEC (FsOps B0Nat) ⟨true, some (l - 1), tStar⟩).injectFullE e)) ρM :=
    fun _ _ he => ⟨he, htStarFit⟩
  dsimp only [redFSAuthDFShiftedPaperMultiGenProg, implECDFShiftedPaperGen, implECShiftedPaperGen]
  rcases tq with (((((⟨p, ⟨pub, msg⟩, rOpt⟩ | ⟨p, pm0, pm1, rOpt⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) | ⟨p, c0, c1⟩)
  · have hUnp := outerDFQin_tr_unpack D.hKFit p pub msg rOpt hQin
    refine peel_shifted_base H (.inl (.inl (.inl (.inl (p, (pub, msg), rOpt))))) rfl D.hSendLe ?_
    intro _ _ _ _ hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_l hw hr hAux hPre
    exact bind_ret0 hw (transmitEC_substSrcOK D.hOps hHk _ H.base.hℓ H.base.hPt D.h2Fit D.hLFit
      D.hQepFit D.hEp1Fit D.hEpDFit D.hIdx1Fit D.hU2Fit htStarFit hPolTL
      (by have := H.base.hqep; omega) (by have := H.base.hq32; omega)
      (by have := H.base.hm; have := H.base.hq32; omega) _ _ _ _ hw hr rfl rfl hAux
      (fs_arg_pre hPre => hUnp.1)) rfl (fun _ _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨_, rfl, h3⟩⟩)
  · refine peel_shifted_base H (.inl (.inl (.inl (.inr (p, pm0, pm1, rOpt))))) rfl (Nat.zero_le _) ?_
    intro _ _ _ _ hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_r hw hr hAux hPre
    exact bind_ret0 hw (challEC_noChall_substSrcOK _ _ _ (fun _ => rfl) D.h2Fit D.hQepFit D.hEp1Fit
      D.hEpDFit D.hU1Fit (by have := H.base.hqep; omega) _ _ _ _ hw hr rfl rfl fun ρ hp _ =>
        let ⟨⟨hS, hG⟩, _⟩ := hPre ρ hp; ⟨trivial, trivial, hS, hG⟩) rfl
      (fun _ _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨⟨hHk.hr12 _ _ (hHk.hr01 _ _ h1), fsPreGs_idle h2⟩, ⟨_, rfl, h3⟩⟩)
  · have hUnp := outerDFQin_dl_unpack D.hInFit H.base.hPt p c hQin
    refine peel_shifted_base H (.inl (.inl (.inr (p, c)))) rfl (fsRecvBdg_sub_le le_rfl D.hRecvLe) ?_
    intro _ _ _ _ hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_r hw hr hAux hPre
    exact bind_ret0 hw (deliverEC_substSrcOK H.base.hw64 H.base.hℓ H.base.hPt D.hOps _ hHk D.h2Fit
      D.hL1Fit D.hEpFit D.hSkipFit _ _ _ _ hw hr rfl rfl hAux
      (fs_arg_pre hPre => ⟨hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2⟩)) rfl
      (fun _ _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1, fsPostGs_mono (by omega) (by omega) h2⟩, ⟨_, rfl, h3⟩⟩)
  · have hUnp := outerDFQin_ij_unpack D.hInFit H.base.hPt p c hQin
    refine peel_shifted_base H (.inl (.inr (p, c))) rfl
      ((Nat.le_add_right _ _).trans (fsRecvBdg_sub_le le_rfl D.hRecvLe)) ?_
    intro _ _ _ _ hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_r hw hr hAux hPre
    exact bind_ret0 hw (injectECGen_substSrcOK (!authH) H.base.hw64 H.base.hℓ H.base.hPt D.hOps _
      hInjNo hInjFit hHk D.h2Fit D.hL1Fit D.hQep1Fit D.hEpD2Fit htStarFit _ _ _ _ hw hr rfl rfl hAux
      (fs_arg_pre hPre => ⟨hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2⟩)) rfl
      (fun _ _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1, fsPostGs_mono (by omega) (by omega) h2⟩, ⟨_, rfl, h3⟩⟩)
  · refine peel_shifted_base H (.inr p) rfl D.hRvLe ?_
    intro _ _ _ _ hw hr hAux hPre; peel_r hw hr hAux hPre
    exact bind_ret0 hw (corrECShiftedPaper_match_substSrcOK H D _ _ _ _ hw hr rfl rfl hAux
      (fun ρ hp _ => let ⟨hInv, _⟩ := hPre ρ hp; ⟨trivial, trivial, hInv⟩)) rfl
      (fun _ _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, fsPostGs_mono (by omega) (by omega) h2⟩, ⟨_, rfl, h3, h4⟩⟩)
  · have hUnp := outerDFQin_df_unpack D.hInFit H.base.hPt p c0 c1 hQin
    refine peel_shifted_top H (.inr (p, c0, c1))
      ((Nat.le_add_right _ (400 * ℓ + 12000000)).trans D.hRecvLe) ?_
    intro _ _ _ _ hw hr hAux hPre; peel_r hw hr hAux hPre
    exact bind_ret0 hw (deliverForgeECGen_substSrcOK (!authH) H.base.hw64 H.base.hℓ H.base.hPt
      D.hOps _ hInjNo hInjFit hHk D.h2Fit D.hL1Fit D.hQep1Fit D.hEpD2Fit htStarFit _ _ _ _ hw hr
      rfl rfl hAux (fs_arg_pre hPre => ⟨hUnp.1.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2.1, hUnp.2.2.2.2⟩))
      rfl (fun _ _ _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1, fsPostGs_mono (by omega) (by omega) h2⟩, ⟨_, rfl, h3⟩⟩)

/-- Shared init/setup bundle for `#56` (`shiftedMultiGen_dfPkgFs`) & `#59` (`bucketCoinBranch_dfPkgFs`). -/
private structure FsPkgSetup {qep : ℕ} (hWin : RAMWordWindow w) : Prop where
  hfin : GsuppFiniteAll
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (pos_of_ramWordWindow hWin)) FsAns
  hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w
  hOps : FsMultiOpCerts (pos_of_ramWordWindow hWin) FsAns
    (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
      (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
    idOf B0Nat B0Nat (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n) (2 ^ 24)
    (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23)

private theorem mkFsPkgSetup {qep : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    FsPkgSetup (ℓ := ℓ) (n := n) (q := q) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (qep := qep) hWin := by
  have hmf : maxForwardJumps = 25000 := rfl
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (pos_of_ramWordWindow hWin)) FsAns :=
    mkFsFin (n := n) (q := q) hLaw (pos_of_ramWordWindow hWin)
  exact ⟨hfin, hSlot, fsMultiOpCerts_concrete hWin.1 hWin.2 hSlot hPt hfin idOf
    (fits_of_lt64 hWin.1 (by rw [hmf]; nlinarith))⟩

/-- Unified `DFPkgFs` constructor for `compileFsMultiDFAtomic … (redFSAuthDFShiftedPaperMultiGenProg …)`. -/
private noncomputable def shiftedMultiGen_dfPkgFs {qep qep_c Δcka l tStar j : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (stage authH la : Bool) (hj : j < q) (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4)
    (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j (qep_c + 1)
        (min (2 * q) (q + 2)) B0Nat
        (redFSAuthDFShiftedPaperMultiGenProg (q + 1) B0Nat Δcka (qep_c + 1) maxForwardJumps
          l tStar authH la)) := by
  have hw64 := hWin.1; have hmf : maxForwardJumps = 25000 := rfl
  let qR := min (2 * q) (q + 2); have hqR : qR ≤ 2 * q + 2 := (Nat.min_le_right _ _).trans (by omega)
  have S := mkFsPkgSetup (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (idOf := idOf) hWin hℓ hq32 hW hLaw hPt
  obtain ⟨hWs, hWqPt⟩ := fsSamplerBounds_opCap hw64 hWin.2 hPt S.hfin
  have hGuard : j ≤ (qep_c + 1 + 2) * B0Nat + B0Nat * B0Nat ∧ qR ≤ B0Nat :=
    ⟨by have : j ≤ B0Nat := by rw [hmf]; nlinarith
        nlinarith, by dsimp only [qR]; rw [hmf]; omega⟩
  refine dfPkgFs_of_compileFsMultiDFAtomic hWin hℓ hW hLaw C K idOf Dh encPt encT decT lam
    stage la j (qep_c + 1) qR B0Nat _ hGuard (rSt := FsRInv 0)
    (routerBoundedInv_init (fsAuthCapK ℓ) (2 * q + 2)) (FsShiftedReach ℓ w n q maxForwardJumps Pt idOf)
    (fun _ _ _ hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩) (bInit := (q + 1) * 70000000 + 40000000)
    (by simpa using bInit_le_outerDFXI (ℓ := ℓ) (q := q) (c := 0) (by decide)) ?_ ?_ ?_
  · dsimp only [redFSAuthDFShiftedPaperMultiGenProg]
    exact fsInit_wrap_substSrcOK isWireOnly_envInitTop2 id
      (initFSMultiEStateC_substSrcOK (n := n) (q := q) (epCap := 2 * q + 8) (idxCap := 1)
        (maxAccCap := 2 ^ 60) hw64 hPt S.hOps hWs hWqPt (fits_of_lt64 hw64 (by omega))
        (fits_of_lt64 hw64 (by dsimp only [Mode.tStar]; omega))
        (fits_of_lt64 hw64 (by dsimp only [Mode.tH, healEpoch]; omega))
        (L := q + 1) (mo := ⟨authH, some (l - 1), tStar⟩) (RInv := FsRInv) (Γ := [.unit])
        (envInitTop2 (O := aFig8Ops) (auxT := .prod IdKey IdKey) (rStTy := rStT))
        (.snd (.var .zero)) isWireOnly_envInitTop2 rfl
        (fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.1)
        (fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hp.2))
      rfl (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => rfl)
      (fun _ ⟨hFitEs, hGs, hStep⟩ hv => by
        dsimp only [FsShiftedReach]; rw [Nat.sub_self]
        exact ⟨hFitEs, rfl, hv.2,
          hGs.mono le_rfl le_rfl le_rfl le_rfl (fun _ h => h.mono (by omega) le_rfl le_rfl), hStep⟩)
  · intro k hk tq hQin
    exact ⟨fsSrcOut ℓ w n q Pt tq, fsSrcOut_spec tq, shiftedStep_substSrcOK
      ⟨⟨hw64, hWin.2, hℓ, hq32, hqR, fits_of_lt64 hw64 (by omega), by omega, hΔ, hqep, S.hSlot, hPt, S.hfin⟩,
       hj, hk, hl, htStar⟩ tq hQin⟩
  · intro _ _
    dsimp only [redFSAuthDFShiftedPaperMultiGenProg]
    exact (finishFSMultiE_substSrcOK (idOf := idOf) (stage := stage) (la := la) (sIdx := j)
      (qep' := qep_c + 1) (qR := qR) (B0 := B0Nat) (L := q + 1) (Δ := 2 + Δcka)
      (pol := (⟨true, some (l - 1), tStar⟩ : Mode).policy) (fits_of_lt64 hw64 (by norm_num))
      (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by dsimp only [Mode.policy]; omega))
      (fun x hx => by
        dsimp only [Mode.policy] at hx; injection hx with h; subst h
        exact ⟨fits_of_lt64 hw64 (by omega), fits_of_lt64 hw64 (by omega), fits_of_lt64 hw64 (by omega)⟩)
      (Γ := [mEsTyAt ℓ Pt, .bool]) _ (.snd (.var .zero)) (.var .zero) isWireOnly_envTop3 rfl rfl
      (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)

private noncomputable def paper_B_fs_dfPkgFs {qep qep_c t j : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (stage la is3 : Bool) (hqep : qep_c ≤ q + 4) (htLo : (if is3 then 3 else 2) ≤ t)
    (ht : t < (qep_c + 1) + 2) (hj : j < q) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la j (min (2 * q) (q + 2)) q (qep_c + 1) (some (t - if is3 then 3 else 2)) t) := by
  have hcond : t ≤ (qep_c + 1) + 3 ∧ min (2 * q) (q + 2) ≤ 2 * q + 2 := by omega
  cases is3 <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at htLo ⊢
    dsimp only [redFSAuthDFCasePaperMultiAtomicProg]
    first
    | (simp only [htLo, and_self, ↓reduceIte]
       unfold redFSAuthDFShiftedDir2PaperMultiAtomicProg; simp only [hcond]
       exact shiftedMultiGen_dfPkgFs (idOf := idsOf idA idB) hWin hℓ hq32 hW hLaw hPt stage false la
         hj (by decide) hqep (by omega) (by omega))
    | (simp only [show ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) by intro h; simp at h; omega,
         show 3 ≤ t ∧ some (t - 3) = some (t - 3) from ⟨htLo, rfl⟩, ↓reduceIte]
       unfold redFSAuthDFShiftedPaperMultiAtomicProg; simp only [hcond]
       exact shiftedMultiGen_dfPkgFs (idOf := idsOf idA idB) hWin hℓ hq32 hW hLaw hPt stage true la
         hj (by decide) hqep (by omega) (by omega)))

private noncomputable def dfPkg_B_fs_gen {qep : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (idA idB : IdentityKey)
    (is3 : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (if is3 then 3 else 2) (qep + 1 + 2))
    (j : ℕ) (hj : j < q) (stage la : Bool) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - if is3 then 3 else 2)) t) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨_, hk, hp⟩ := hPtF; fun p => (hp p).le.trans hk
  rw [Finset.mem_Ico] at ht; rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs_dfPkgFs hWin hℓ hq32 hW hLaw hPt idA idB stage la is3 hq ht.1 ht.2 hj
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    cases is3 <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
      dsimp only [clampSessionCostedReductions, clampDFFsRed]; split_ifs with hc
      · rw [v1SessionRedsHaltedRaw_eq]
        first
        | exact paper_B_fs_dfPkgFs hWin hℓ hq32 hW hLaw hPt idA idB stage la false le_rfl ht.1 hc hj
        | exact paper_B_fs_dfPkgFs hWin hℓ hq32 hW hLaw hPt idA idB stage la true le_rfl ht.1 hc hj
      · exact dummyFig8SmDFRed_dfPkgFs hWin hℓ hW hLaw C K Dh encPt encT decT lam)

/-! ## §3. Leaf `#59` (`SESS-ODF-9`): Bucket Multi-FS (`B_fs_u`) -/

omit [SampleableType Pt] in
private theorem mbCoinReach_fits (k : ℕ)
    (s : ((Sum (mTy (mbRedEsTy ℓ Pt)) (mTy (mbRedEsTy ℓ Pt)) × (IdentityKey × IdentityKey)) ×
      (rStT).denote)) (_hk : k ≤ q) (hs : MbCoinReach ℓ w n q Pt idOf k s) :
    ValFitsW w sEnc (mapTyCKA ℓ Pt (.sum (mbRedEsTy ℓ Pt) (mbRedEsTy ℓ Pt))) s.1.1 ∧
    s.1.2 = (idOf .A, idOf .B) ∧ ValFitsW w sEnc rStT s.2 := by
  rcases hs with ⟨hId, hMode⟩
  cases hSum : s.1.1 <;> (rw [hSum] at hMode; exact ⟨hMode.1, hId, hMode.2.1⟩)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem noOpExpr_bucketParPaperInjectFullE {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (tE : Expr (FsOps B0) Γ' .nat) (ht : noOpExpr tE = true) :
    noOpExpr ((bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC (FsOps B0)).injectFullE tE) = true := by
  dsimp only [bucketParPaperAuthCfgEC]
  cases tL <;> cases par <;>
    (simp [validGuessBucketParPaperE, validGuessE, healedByE, leN, optNatLit, senderOfE,
      Expr.v0, Expr.v1, noOpExpr]; exact ht)

private theorem exprFitsW_bucketParPaperInjectFullE {B0 Δbucket : ℕ} (hw64 : 64 ≤ w)
    {tL : Option ℕ} (par : Bool)
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {Γ : List (Ty (prngSigAt ℓ Pt))} (tE : Expr (FsOps B0) Γ .nat) (ρM : Env (mCtx Γ))
    (ht : exprFitsW w sEnc (compilePureAuxExpr (FsMB B0) tE) ρM) :
    exprFitsW w sEnc (compilePureAuxExpr (FsMB B0)
      ((bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC (FsOps B0)).injectFullE tE)) ρM := by
  have h1 : Fits w 1 := fits_of_lt64 hw64 (by norm_num); have h2 : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hHeal : exprFitsW w sEnc (healedByE (compilePureAuxExpr (FsMB B0) (optNatLit tL)) Δbucket
      (compilePureAuxExpr (FsMB B0) tE)) ρM :=
    exprFitsW_healedByE (by cases tL with | none => exact trivial | some x => exact (htLFit x rfl).1) ht
      (fun x hx => by
        cases tL with | none => cases hx | some x0 =>
          dsimp only [optNatLit, compilePureAuxExpr, Expr.eval] at hx
          injection hx with hEq; subst hEq; exact (htLFit x0 rfl).2)
  dsimp only [bucketParPaperAuthCfgEC]; refine ⟨hHeal, trivial, ?_⟩
  cases par <;> (dsimp only [compilePureAuxExpr, Expr.eval, ↓reduceIte]; exact ⟨⟨h2, ht⟩, h1⟩)

private structure BucketArmHyp (qR sIdx qep_c m : ℕ) (stage la gMain par : Bool) (tL : Option ℕ) :
    Prop where
  base : FBHyp stage la qR sIdx qep_c 1 m
  htL : ∀ x, tL = some x → x ≤ qep_c + 2

local notation "BHyp" => BucketArmHyp (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C)
  (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private structure BucketExtraCtx {qR sIdx qep_c m : ℕ} {stage la gMain par : Bool} {tL : Option ℕ}
    (H : BHyp qR sIdx qep_c m stage la gMain par tL) : Prop where
  b : FsBaseCtx (idOf := idOf) H.base
  hHk : FsHooksSubstSOK (idOf := idOf) (pos_of_ge64 H.base.hw64) FsAns (FsKit H.base) n q 0
      stage la sIdx (qep_c + 1) qR B0Nat
      (hooksFSMultiDFBucketPaperModeC (q + 1) B0Nat 1 4 (qep_c + 1) gMain tL par la)
      (2 * q + 8) (m + 1) (2 ^ 60) (2 * m) (m + 1) (m + 2) m (m + 1)
      (m * maxForwardJumps) ((m + 1) * maxForwardJumps)
      (FsStepB (2 * m + 1) (m + 1) m (2 * m)) (FsStepB (2 * (m + 1) + 1) (m + 2) m (2 * m))
      (FsStepB (2 * (m + 1) + 1) (m + 2) (m + 1) (2 * m + 2))
      ((q + 1) * 100000000 + 60000000)
      ((FsQB qR) .cs + max ((FsQB qR) .tr) ((FsQB qR) .ch) + (240000 * ℓ + 1200000000))
      ((q + 1) * 20000000 + 30000000)
      (max (489 * n + 65000 * ℓ + 159000000000)
        (4 * (m * 375000000) + (FsQB qR) .cs + max ((FsQB qR) .dl) ((FsQB qR) .ij)))
      ((FsQB qR) .cs)
  htHFit : Fits w (healEpoch tL)
  hInjNo : ∀ {Γ'} (e : Expr (FsOps B0Nat) Γ' .nat),
    noOpExpr e = true → noOpExpr ((bucketParPaperAuthCfgEC 4 tL par).injectFullE e) = true
  hInjFit : ∀ {Γ'} (e : Expr (FsOps B0Nat) Γ' .nat) (ρM : Env (mCtx Γ')),
    exprFitsW w sEnc (compilePureAuxExpr (FsMB B0Nat) e) ρM →
    exprFitsW w sEnc (compilePureAuxExpr (FsMB B0Nat)
      ((bucketParPaperAuthCfgEC 4 tL par).injectFullE e)) ρM

private theorem mkBucketExtraCtx {qR sIdx qep_c m : ℕ} {stage la gMain par : Bool} {tL : Option ℕ}
    (H : BHyp qR sIdx qep_c m stage la gMain par tL) : BucketExtraCtx (idOf := idOf) H := by
  have B := mkFsBaseCtx (idOf := idOf) H.base
  have hw64 := H.base.hw64; have hq32 := H.base.hq32; have hm := H.base.hm; have hqep := H.base.hqep
  have hmf : maxForwardJumps = 25000 := rfl; have hcap : fsCapNat = 2 ^ 58 - 1 := rfl
  have htHLe : healEpoch tL ≤ q + 8 := by
    cases h : tL with
    | none => dsimp only [healEpoch]; omega
    | some x => have := H.htL x h; dsimp only [healEpoch]; omega
  have htHFit : Fits w (healEpoch tL) := fits_of_lt64 hw64 (by omega)
  have htLFit4 : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4) := fun x hx =>
    ⟨fits_of_lt64 hw64 (by have := H.htL x hx; omega), fits_of_lt64 hw64 (by norm_num),
      fits_of_lt64 hw64 (by have := H.htL x hx; omega)⟩
  have hm60 : m + 1 < 2 ^ 60 := by clear * - hq32 hm; bound_solve
  exact
    { b := B, htHFit := htHFit
      hHk := hooksFSMultiDFBucketPaperModeC_substSOK idOf (stage_u := 0) stage la gMain par tL
        hw64 H.base.hw192 H.base.hℓ hq32 H.base.hqR H.base.hSlot H.base.hPt H.base.hfin B.hB0Fit
        B.hL1Fit B.hQep1Fit htHFit htLFit4 (fits_bucketRegCap hw64 hq32 le_rfl (by omega))
        H.base.hsIdxFit B.hEpDFit (by omega) (fits_of_lt64 hw64 (by omega)) le_rfl le_rfl
        (by omega) (fits_of_lt64 hw64 (by omega)) (by omega) le_rfl (by omega) (by omega) hm60 le_rfl
        hm60 (Nat.succ_mul m maxForwardJumps).ge (Nat.mul_le_mul (by omega) (by rw [hmf]; decide))
        (by clear * - hq32 hmf; rw [hmf]; bound_solve)
        (by clear * - hq32 hmf; rw [hmf]; bound_solve)
        (by clear * - hcap; rw [hcap]; bound_solve) (by clear * -; bound_solve)
      hInjNo := fun e he => noOpExpr_bucketParPaperInjectFullE 4 tL par e he
      hInjFit := fun e ρM he => exprFitsW_bucketParPaperInjectFullE hw64 par htLFit4 e ρM he }

/-- Post-`vSendC` `.caseOpt` continuation for arm 0 (`0` work), split to keep `env3` opaque. -/
private theorem bucketModeTransmitPost_substSrcOK {qR sIdx qep_c m : ℕ} {stage la gMain par : Bool}
    {tL : Option ℕ} (H : BHyp qR sIdx qep_c m stage la gMain par tL)
    (D : BucketExtraCtx (idOf := idOf) H)
    {t1 t2 t3 t4 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ3 : List (Ty sSig)}
    (env3 : ∀ ⦃u⦄, Var (mCtx (mbSendOutTy ℓ Pt :: cGsTy (mVpTyAt ℓ Pt) :: sendArgTy ℓ Pt ::
      sendArgTy ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTy ℓ Pt :: Γ)) u → Expr aFig8Ops Δ3 u)
    (r3 : Expr aFig8Ops Δ3 rStT) {P3 : Env Δ3 → Prop}
    (hw3 : ∀ ⦃u⦄ v, isWireOnly (env3 (u := u) v) = true) (hr3 : isWireOnly r3 = true)
    (hPre3 : ∀ ρ, P3 ρ →
      let ρM := evalEnvMap env3 ρ; let yr := ρM.get .zero
      FsStepB (2 * (m + 1) + 1) (m + 2) (m + 1) (2 * m + 2) yr.2 (r3.eval ρ) ∧
      (∀ s2 hdr ct, yr.1 = some (s2, hdr, ct) →
        FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps) s2 ∧
        hdr.1 ≤ m + 2 ∧ FsSendCtOK ℓ q n Pt ct) ∧
      FsPreGs m (ρM.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))).1.1 ∧
      FsGs (2 * q + 8) (m + 1) (2 ^ 60) (2 * m + 1) (m + 1) m (m * maxForwardJumps)
        (ρM.get (.succ .zero)) ∧
      FsSendMsgOK ℓ Pt (ρM.get (.succ (.succ .zero))).2.1) :
    FSOKH idOf H.base (t := .prod (ckaRTy ℓ Pt) (mbRedEsTy ℓ Pt)) env3 r3 P3
      (.caseOpt (.fst .v0) (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none)))))
          (.pair (esMk (esG (.fst v8)) (.snd .v0) (.bool true)) (.fst (.snd v8)))))
        (.ret (.pair (.inl (.inl (.inl (.inl (.inl (.some (.snd .v0))))))) (.pair (esMk
          (cRecordE (q + 1) (2 + 1) .v2 (.fst .v3) (.fst .v0) (.pair (.pair (.fst .v3)
            (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
            (.pair (.fst (.snd .v3)) (.snd .v0))) (.bool false))
          (.snd .v1) (esAbort (.fst v9))) (.fst (.snd v9))))))
      (fun _ yr => BkPost m 1 2 yr.1.2.1 yr.2 ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inl (.inl (.inl r1)))) ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)))
      (max 0 0) := by
  have hm := H.base.hm; have hq32 := H.base.hq32
  have h1Fit := D.b.h1Fit; have hEpDFit := D.b.hEpDFit
  have hIdx1Fit := D.b.hIdx1Fit; have hU2Fit := D.b.hU2Fit; have hHk := D.hHk; clear D
  refine SubstSrcOK.caseOpt_noOp_fs' hw3 _ rfl (fun _ _ _ => trivial)
    (SubstSrcOK.ret_noOp_fs hw3 hr3 _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩)
      fun ρ3 hp3 _ => let ⟨hHR2, _, hGs0, _, _⟩ := hPre3 ρ3 hp3.1
        ⟨⟨hHR2, fsPreGs_idle hGs0⟩, ⟨none, rfl, fig8DFROutBound_inl_none w n q⟩⟩) ?_
  exact SubstSrcOK.ret_noOp_fs (hw_fs1 _ hw3) (isWireOnly_wk1 hr3) _
    (by simp only [noOpExpr, esMk, esAbort, Expr.v0, Expr.v1, Expr.v2, Expr.v3, v9, Bool.and_true, Bool.true_and]
        exact noOpExpr_of_exprOps_false _ (exprOps_false_cRecordE (q + 1) (2 + 1) eop_fs eop_fs eop_fs eop_fs eop_fs))
    (fun ρ4 hp4 _ => by
      rcases ρ4 with _ | ⟨_, ρ3⟩; obtain ⟨_, _, _, hs1, _⟩ := hPre3 ρ3 hp4.1
      rw [evalEnvMap_liftEnv1]
      exact ⟨trivial, ⟨exprFitsW_cRecordE (FsPL B0Nat) (q + 1) (2 + 1) _ _ _ _ _ _ trivial trivial trivial
        ⟨⟨trivial, exprFitsW_pGet trivial trivial, ⟨exprFitsW_pGet trivial trivial, h1Fit,
          fits_mono (Nat.succ_le_succ (hs1.idxP ((evalEnvMap env3 ρ3).get (.succ (.succ .zero))).1))
            hIdx1Fit⟩⟩, trivial, trivial⟩ trivial hs1 hEpDFit hU2Fit, trivial, trivial⟩, trivial⟩)
    (fun ρ4 hp4 _ => by
      rcases ρ4 with _ | ⟨x0, ρ3⟩; obtain ⟨hHR2, hSome, _, hs1, hmOK⟩ := hPre3 ρ3 hp4.1
      obtain ⟨hst'Inv, hhdrLe, hctOK⟩ := hSome x0.1 (x0.2.1.1, x0.2.1.2) x0.2.2 hp4.2
      have hIdx1 := Nat.succ_le_succ (hs1.idxP ((evalEnvMap env3 ρ3).get (.succ (.succ .zero))).1)
      rw [evalEnvMap_liftEnv1, exprWk1_eval_eq]
      refine ⟨⟨hHR2, gsOK_cRecordE (FsPL B0Nat) (q + 1) (2 + 1) _ _ _ _ _ _ hs1
        (fun _ => fsVpMono_step) (Nat.le_succ _) hst'Inv ⟨hmOK, hctOK⟩
        (hs1.epP ((evalEnvMap env3 ρ3).get (.succ (.succ .zero))).1)
        hIdx1 (hIdx1.trans (by omega))⟩,
        ⟨some x0.2, rfl, fig8DFROutBound_arm0_of_fsSendCtOK (Pt := Pt) x0.2.1.2 H.base.hℓ
          (lt_of_le_of_lt (hhdrLe.trans hHk.tc_le_ep) (by omega)) H.base.hPt hctOK⟩⟩)

/-- Arm 0 (`.transmit`) inner body of `bucketModeHandleDFPaperC`. -/
private theorem bucketModeTransmit_substSrcOK {qR sIdx qep_c m : ℕ} {stage la gMain par : Bool}
    {tL : Option ℕ} (H : BHyp qR sIdx qep_c m stage la gMain par tL)
    (D : BucketExtraCtx (idOf := idOf) H)
    {t1 t2 t3 t4 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx (sendArgTy ℓ Pt :: t1 :: t2 :: t3 :: t4 :: mbStepTupTy ℓ Pt :: Γ)) u →
      Expr aFig8Ops Δctx u) (rExpr : Expr aFig8Ops Δctx rStT) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV _) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let ρM := evalEnvMap envMap ρ
      BkPre m (ρM.get (.succ (.succ (.succ (.succ (.succ .zero)))))).1 (rExpr.eval ρ) ∧
      FsSendMsgOK ℓ Pt (ρM.get .zero).2.1) :
    FSOKH idOf H.base (t := .prod (ckaRTy ℓ Pt) (mbRedEsTy ℓ Pt)) envMap rExpr P
      (Comp.bind (.ret .v0) (.ite (orE (esAbort (.fst .v6)) (cGsWin (esG (.fst .v6))))
          (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) (.pair (.fst .v6) (.fst (.snd .v6)))))
          (.caseOpt (cEpMgmtE (2 + 1) (qep_c + 1) (esG (.fst .v6)) (.fst .v0) (isSomeE (.snd (.snd .v0))))
            (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) (.pair (.fst .v6) (.fst (.snd .v6)))))
            (.bind (vSendC (hooksFSMultiDFBucketPaperModeC (q + 1) B0Nat 1 4 (qep_c + 1) gMain tL par la)
                (esH (.fst .v7)) .v0 (.fst .v1) (pGet (cGsSt .v0) (.fst .v1))
                (.fst (.snd .v1)) .none (.snd (.snd .v1)))
              (.caseOpt (.fst .v0) (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none)))))
                  (.pair (esMk (esG (.fst v8)) (.snd .v0) (.bool true)) (.fst (.snd v8)))))
                (.ret (.pair (.inl (.inl (.inl (.inl (.inl (.some (.snd .v0))))))) (.pair (esMk
                  (cRecordE (q + 1) (2 + 1) .v2 (.fst .v3) (.fst .v0) (.pair (.pair (.fst .v3)
                    (.pair (pGet (cGsEpoch .v2) (.fst .v3)) (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1))))
                    (.pair (.fst (.snd .v3)) (.snd .v0))) (.bool false))
                  (.snd .v1) (esAbort (.fst v9))) (.fst (.snd v9))))))))))
      (fun _ yr => BkPost m 1 2 yr.1.2.1 yr.2 ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inl (.inl (.inl r1)))) ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)))
      (fsSendBdg ℓ q (FsQB qR)) := by
  let es0Fn : Env Δctx → mTy (mbEsTyAt ℓ Pt) := fun ρ =>
    ((evalEnvMap envMap ρ).get (.succ (.succ (.succ (.succ (.succ .zero)))))).1
  have hqep := H.base.hqep; have hm := H.base.hm; have hq32 := H.base.hq32
  have hTcFit : Fits w (m + 2) := fits_mono (by omega) D.b.hEp1Fit
  have mkNone : ∀ {es r}, FsStepB (2 * (m + 1) + 1) (m + 2) (m + 1) (2 * m + 2) es.2.1 r →
      FsPreGs m es.1 → BkPost m 1 2 es r ∧
        (∃ r1, (.inl (.inl (.inl (.inl (.inl none)))) : mTy (ckaRTy ℓ Pt)) =
          .inl (.inl (.inl (.inl (.inl r1)))) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl r1)) :=
    fun hS hG => ⟨⟨hS, fsPreGs_idle hG⟩, ⟨none, rfl, fig8DFROutBound_inl_none w n q⟩⟩
  have hEpOk : ∀ {pmr : mTy (sendArgTy ℓ Pt)} {r0 : (rStT).denote} {ρ : Env Δctx} {s1},
      FsPreGs m (es0Fn ρ).1 →
      (compilePureAuxExpr (FsPL B0Nat) (cEpMgmtE (2 + 1) (qep_c + 1) (esG (.fst .v6)) (.fst .v0)
        (isSomeE (.snd (.snd .v0))))).eval
        (evalEnvMap (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (sendArgTy ℓ Pt)) (rStTy := rStT) envMap)
          (.cons (pmr, r0) ρ)) =
        some s1 → FsGs (2 * q + 8) (m + 1) (2 ^ 60) (2 * m + 1) (m + 1) m (m * maxForwardJumps) s1 :=
    fun hGs heq => (gsOK_cEpMgmtE (FsPL B0Nat) (2 + 1) (qep_c + 1) (by omega) _ _ _ _
      (by rw [evalEnvMap_liftEnvFst]
          simp only [esG, Expr.v6, compilePureAuxExpr, mapVarAux, Expr.eval, env_get_succ, env_get_zero, envTl_cons]
          simp only [es0Fn, env_get_succ, env_get_zero] at hGs; exact hGs) _ heq).1
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (fsSendBdg ℓ q (FsQB qR) + max 0 0))) (by omega) ?_
  refine SubstSrcOK.bind_fs (Qa := fun ρ pmr => BkPre m (es0Fn ρ) pmr.2 ∧ FsSendMsgOK ℓ Pt pmr.1.2.1)
    (SubstSrcOK.ret_noOp_fs hwEnv hrWire _ rfl (fun _ _ _ => trivial) (fun ρ hp _ => hPre ρ hp)) ?_
  refine SubstSrcOK.ite_noOp_fs' (hw_fsFst _ hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial)
    (SubstSrcOK.ret_noOp_fs (hw_fsFst _ hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]
        exact mkNone (D.hHk.hr12 _ _ (D.hHk.hr01 _ _ hp1.1.2.1.1)) hp1.1.2.1.2) ?_
  refine SubstSrcOK.caseOpt_noOp_fs' (hw_fsFst _ hwEnv) _
    (noOpExpr_of_exprOps_false _ (exprOps_false_cEpMgmtE (2 + 1) (qep_c + 1)
      (by simp [esG, ExprOps, Expr.v6]) eop_fs (by simp [isSomeE, ExprOps, Expr.v0])))
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]
      exact exprFitsW_cEpMgmtE _ (2 + 1) (qep_c + 1) _ _ _ _ trivial trivial (exprFitsW_isSomeE trivial)
        hp1.1.2.1.2 D.b.h2Fit D.b.hQepFit D.b.hEp1Fit D.b.hEpDFit D.b.hU1Fit)
    (SubstSrcOK.ret_noOp_fs (hw_fsFst _ hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]
        exact mkNone (D.hHk.hr12 _ _ (D.hHk.hr01 _ _ hp1.1.1.2.1.1)) hp1.1.1.2.1.2) ?_
  have hw2 := hw_fs1 (cGsTy (mVpTyAt ℓ Pt)) (hw_fsFst (sendArgTy ℓ Pt) hwEnv)
  refine SubstSrcOK.bind_fs (Qa := fun _ yr1 =>
      FsStepB (2 * (m + 1) + 1) (m + 2) (m + 1) (2 * m + 2) yr1.1.2 yr1.2 ∧
      (∀ s2 hdr ct, yr1.1.1 = some (s2, hdr, ct) →
        FsVpInv (ℓ := ℓ) (Pt := Pt) (m + 2) (m + 1) ((m + 1) * maxForwardJumps) s2 ∧
        hdr.1 ≤ m + 2 ∧ FsSendCtOK ℓ q n Pt ct))
    (vSendC_substSrcOK D.b.hOps D.hHk D.b.h2Fit hTcFit _ (exprWk1 (.snd (.var .zero))) _ _ _ _ _ _ _
      hw2 rfl rfl rfl rfl (by simp [pGet, cGsSt, noOpExpr, Expr.v0, Expr.v1]) rfl rfl rfl
      (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1)))
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨s1, _ | ⟨⟨pmr, r0⟩, ρ⟩⟩
        have hs1 := hEpOk hp2.1.1.2.1.2 hp2.2; rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
        exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial, trivial,
          hp2.1.1.2.1.1, hs1, hs1.vpP pmr.1, hp2.1.1.2.2, rfl⟩))
    (bucketModeTransmitPost_substSrcOK H D _ _ (hw_fsFst _ hw2) rfl fun ρ3 hp3 => by
      rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨s1, _ | ⟨⟨pmr, _⟩, ρ⟩⟩⟩
      have hs1 := hEpOk hp3.1.1.1.2.1.2 hp3.1.2
      rw [evalEnvMap_liftEnvFst, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
      exact ⟨hp3.2.1, hp3.2.2, hp3.1.1.1.2.1.2, hs1, hp3.1.1.1.2.2⟩)

/-- Arm 3 (`.inject`) post-`injectEC` `.ret` continuation (`3250000` work). -/
private theorem bucketModeInjectRet_substSrcOK {qR sIdx qep_c m : ℕ} {stage la gMain par : Bool}
    {tL : Option ℕ} (H : BHyp qR sIdx qep_c m stage la gMain par tL)
    (D : BucketExtraCtx (idOf := idOf) H)
    {t1 t2 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx (mbInjOutTy ℓ Pt :: mbRecvArgTy ℓ Pt :: t1 :: t2 :: mbStepTupTy ℓ Pt :: Γ)) u →
      Expr aFig8Ops Δctx u) (rExpr : Expr aFig8Ops Δctx rStT) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV _) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ →
      let ρM := evalEnvMap envMap ρ; let yr := ρM.get .zero
      FsPreGs m (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.1 ∧
      BkPost m 0 0 yr.2 (rExpr.eval ρ) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1))) :
    FSOKH idOf H.base (t := .prod (ckaRTy ℓ Pt) (mbRedEsTy ℓ Pt)) envMap rExpr P
      (.ret (.pair (.inl (.inl (.inr (.fst .v0)))) (.pair (.snd .v0) (.ite
        (.and (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0)))) (orE (.bool gMain)
          (.and (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
            (.not (isHonestHdrMultiDFBucketE (esH (.fst .v4)) (.fst (.snd .v1)))))))
        (.some (.fst (.fst (.snd .v1)))) (.fst (.snd .v4))))))
      (fun _ yr => BkPost m 1 2 yr.1.2.1 yr.2 ∧
        (∃ r1, yr.1.1 = .inl (.inl (.inr r1)) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl r1))))
      3250000 := by
  let G := mbInjOutTy ℓ Pt :: mbRecvArgTy ℓ Pt :: t1 :: t2 :: mbStepTupTy ℓ Pt :: Γ
  let P₀ : Env (mCtx G) → Prop := fun ρM =>
    ρM.get (auxV G) = (idOf .A, idOf .B) ∧ FsPreGs m (ρM.get (.succ (.succ (.succ (.succ .zero))))).1.1
  have hOps := D.b.hOps; have h1Fit := D.b.h1Fit; have hIdx1Fit := D.b.hIdx1Fit; clear D
  dsimp only [FSOKH]
  generalize (FsKit H.base) = Wd at hOps ⊢; generalize FsAns = Ans at hOps ⊢
  have hw0 := pos_of_ge64 H.base.hw64
  have mkE := fun {u} (Q : Env (mCtx G) → mTy u → Prop) (e : Expr (FsOps B0Nat) G u) hno hfit hq =>
    pureAux_of_noOps (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
      (A := Ans) (Wd := Wd) (P := P₀) (Q := Q) (FsMB B0Nat) e hno hfit hq
  have mkT := fun {u} (e : Expr (FsOps B0Nat) G u) hno hfit => mkE (fun _ _ => True) e hno hfit (fun _ _ _ => trivial)
  have hHon := isHonestHdrMultiDFBucketE_sessOK hOps (P := P₀) (esH (.fst .v4)) (.fst (.snd .v1))
    (fun _ h => h.1) (mkT _ trivial fun _ _ _ => trivial) (mkT _ trivial fun _ _ _ => trivial)
  have hEqEp := mkT (.eqN (.fst (.fst (.snd .v1)))
      (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
    (by simp [vpTcurNat, pGet, cGsSt, esG, Expr.v0, Expr.v1, Expr.v4, ExprOps])
    (fun ρM h _ => ⟨trivial, exprFitsW_pGet trivial trivial, h1Fit,
      fits_mono (Nat.succ_le_succ (h.2.vpP (ρM.get (.succ .zero)).1).1) hIdx1Fit⟩)
  have hLeft := mkT (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0))))
    (by simp [cGsWin, esG, Expr.v0, Expr.v4, ExprOps]) (fun _ _ _ => ⟨trivial, trivial⟩)
  have hOr := (liftReE_ite (Q := fun _ _ => True) (liftReE_bool P₀ gMain)
    ((liftReE_bool P₀ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le 3250000))
    ((liftReE_and (Qa := fun _ _ => True) hEqEp (liftReE_not (Qa := fun _ _ => True) hHon)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega : 0 + max 3250000 3250000 ≤ 3250000)
  have hWinEp := (liftReE_ite (Q := fun _ _ => True)
    ((liftReE_and (Qa := fun _ _ => True) hLeft hOr).conseq (B' := 3250000)
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))
    (mkT (.some (.fst (.fst (.snd .v1)))) trivial fun _ _ _ => trivial)
    (mkT (.fst (.snd .v4)) trivial fun _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le
  have hOutE := mkE (u := ckaRTy ℓ Pt) (fun ρM y => y = .inl (.inl (.inr (ρM.get .zero).1)))
    (.inl (.inl (.inr (.fst .v0)))) trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)
  have hEsE := mkE (u := mbEsTyAt ℓ Pt) (fun ρM y => y = (ρM.get .zero).2)
    (.snd .v0) trivial (fun _ _ _ => trivial) (fun _ _ _ => rfl)
  exact SubstSrcOK.ret_fsPure hwEnv hrWire
    ((liftReE_pair hOutE (liftReE_pair hEsE hWinEp)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
    (fun ρ hp _ => ⟨hAux ρ hp, (hPre ρ hp).1⟩)
    (fun ρ _ hp _ ⟨hOutEq, hEsEq, _⟩ => by
      obtain ⟨_, ⟨hHR, hGs⟩, hBnd⟩ := hPre ρ hp; rw [hEsEq]
      exact ⟨⟨hHR, fsPostGs_mono (by omega) (by omega) hGs⟩, ⟨_, hOutEq, hBnd⟩⟩)

/-- Arm 4 (`.corrupt`) inner body of `bucketModeHandleDFPaperC` (`qB .cs` work). -/
private theorem bucketModeCorrupt_substSrcOK {qR sIdx qep_c m : ℕ} {stage la gMain par : Bool}
    {tL : Option ℕ} (H : BHyp qR sIdx qep_c m stage la gMain par tL)
    (D : BucketExtraCtx (idOf := idOf) H)
    {t1 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx (.bool :: t1 :: mbStepTupTy ℓ Pt :: Γ)) u → Expr aFig8Ops Δctx u)
    (rExpr : Expr aFig8Ops Δctx rStT) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV _) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → BkPre m ((evalEnvMap envMap ρ).get (.succ (.succ .zero))).1 (rExpr.eval ρ)) :
    FSOKH idOf H.base (t := .prod (ckaRTy ℓ Pt) (mbRedEsTy ℓ Pt)) envMap rExpr P
      (.ite (orE (esAbort (.fst .v2)) (orE (cGsWin (esG (.fst .v2))) (.not (cCorrAllowedPaperE (q + 1) (esG (.fst .v2)) .v0))))
        (.ret (.pair (.inl (.inr .none)) (.pair (.fst .v2) (.fst (.snd .v2)))))
        (.bind (fsMultiDFBucketModeRevealC (q + 1) gMain la tL (esH (.fst .v2)) (esG (.fst .v2)) .v0 (pGet (cGsSt (esG (.fst .v2))) .v0))
          (.caseOpt (.fst .v0) (.ret (.pair (.inl (.inr .none)) (.pair (esMk (esG (.fst .v3)) (.snd .v0) (.bool true)) (.fst (.snd .v3)))))
            (.ret (.pair (.inl (.inr (.some .v0))) (.pair (esMk (cAfterCorrE (q + 1) (esG (.fst .v4)) .v2) (.snd .v1) (esAbort (.fst .v4))) (.fst (.snd .v4))))))))
      (fun _ yr => BkPost m 1 2 yr.1.2.1 yr.2 ∧
        (∃ r1, yr.1.1 = .inl (.inr r1) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr r1)) ∧
          (∀ st, r1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none))) ((FsQB qR) .cs) := by
  have hm := H.base.hm; have hq32 := H.base.hq32; have hmf : maxForwardJumps = 25000 := rfl
  let HR2 := FsStepB (2 * (m + 1) + 1) (m + 2) (m + 1) (2 * m + 2)
  have hStepIdle : ∀ h r, FsStepB (2 * m + 1) (m + 1) m (2 * m) h r → HR2 h r :=
    fun _ _ h => ⟨h.1, h.2.1.mono (Nat.le_add_right _ 2) (Nat.le_succ _),
      fsBookStrongTblOK_mono (Nat.le_succ _) h.2.2.1, routerBoundedInv_mono (Nat.le_add_right _ 2) (by omega) h.2.2.2⟩
  refine SubstSrcOK.le_work (B := (FsQB qR) .cs + max 0 0) (by omega) ?_
  refine fsCorrGate_substSrcOK hwEnv hrWire D.b.hLFit (.fst .v2) .v0 _ rfl rfl rfl
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ hp =>
      ⟨⟨hStepIdle _ _ (hPre ρ hp).1, fsPreGs_idle (hPre ρ hp).2⟩,
        ⟨none, rfl, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩⟩) ?_
  exact fsRevealCaseOpt_substSrcOK (HR2 := HR2) hwEnv
    (fsMultiDFBucketModeRevealC_substSrcOK D.b.hc D.b.hAns H.base.hw192 D.b.hLFit H.base.hsIdxFit
      D.htHFit H.base.hPt (by omega) (by omega) (by omega) (by rw [hmf]; nlinarith)
      (fun _ hp => hp.mono (Nat.le_add_right _ 2) (Nat.le_succ _)) (Nat.le_succ _) (by omega)
      (fun _ _ _ hu huM hr => routerBoundedInv_mono hu huM hr) envMap rExpr _ _ _ _ hwEnv hrWire
      rfl rfl rfl (by simp [pGet, cGsSt, esG, noOpExpr, Expr.v0, Expr.v2]) (fun ρ hp => hAux ρ hp.1)
      (fun ρ hp _ => let ⟨hStep0, hGs0⟩ := hPre ρ hp.1
        ⟨trivial, trivial, trivial,
         by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact exprFitsW_pGet trivial trivial,
         hStep0, hGs0, hGs0.vpP ((evalEnvMap envMap ρ).get .zero)⟩))
    rfl (fun _ _ _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩)
    (fun _ _ ρ hp hHR2 => ⟨⟨hHR2, fsPreGs_idle (hPre ρ hp.1).2⟩,
      ⟨none, rfl, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩⟩)
    (by simp only [noOpExpr, esMk, esAbort, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Bool.and_true, Bool.true_and]
        exact noOpExpr_of_exprOps_false _ (exprOps_false_cAfterCorrE (q + 1) eop_fs eop_fs))
    (fun _ _ _ ρ hp _ => ⟨trivial, ⟨exprFitsW_cAfterCorrE _ (q + 1) D.b.hLFit D.b.hU1Fit _ _ _
      (hPre ρ hp.1).2 trivial trivial, trivial, trivial⟩, trivial⟩)
    (fun stOut _ _ ρ hp hHR2 hOut hNone => by
      refine ⟨⟨hHR2, ?_⟩, ⟨some stOut, rfl, hOut,
        fun st hst => by injection hst with h1; subst h1; exact hNone⟩⟩
      dsimp only [esMk, compilePureAuxExpr, Expr.eval]
      exact fsPostGs_mono (by omega) (by omega)
        ((gsOK_cAfterCorrE (FsPL B0Nat) (q + 1) _ _ _ (hPre ρ hp.1).2).mono
          le_rfl le_rfl le_rfl le_rfl (fun _ => fsVpMono_step)))

/-- Polymorphic shell peeler for `bucketModeHandleDFPaperC`. -/
private theorem peel_bucket_top {qR sIdx qep_c m : ℕ} {stage la gMain par : Bool} {tL : Option ℕ}
    (H : BHyp qR sIdx qep_c m stage la gMain par tL)
    {Δ : List (Ty sSig)} (env0 : ∀ ⦃u⦄, Var (mCtx [mbRedEsTy ℓ Pt, ckaQTy ℓ Pt]) u → Expr aFig8Ops Δ u)
    (rExpr : Expr aFig8Ops Δ rStT) {P : Env Δ → Prop}
    (hw0Env : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (tq : (Fig8DFG Pt ℓ).Domain)
    (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (auxV _) = (idOf .A, idOf .B))
    (hQEq : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (.succ .zero) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (hReachPre : ∀ ρ, P ρ → MbModeReach ℓ w n q Pt m (envHd (evalEnvMap env0 ρ)) (rExpr.eval ρ))
    {body : Comp (FsOps B0Nat) (fsHdrIface ℓ Pt) (mbStepTupTy ℓ Pt :: [mbRedEsTy ℓ Pt, ckaQTy ℓ Pt])
      (.prod (ckaRTy ℓ Pt) (mbRedEsTy ℓ Pt))}
    {B : ℕ} (hB : B ≤ outerDFXS ℓ n q)
    (hInner : ∀ {Δ' : List (Ty sSig)}
      (env1 : ∀ ⦃u⦄, Var (mCtx (mbStepTupTy ℓ Pt :: [mbRedEsTy ℓ Pt, ckaQTy ℓ Pt])) u → Expr aFig8Ops Δ' u)
      (r1 : Expr aFig8Ops Δ' rStT) {P1 : Env Δ' → Prop},
      (∀ ⦃u⦄ v, isWireOnly (env1 (u := u) v) = true) → isWireOnly r1 = true →
      (∀ ρ, P1 ρ → (evalEnvMap env1 ρ).get (auxV _) = (idOf .A, idOf .B)) →
      (∀ ρ, P1 ρ → BkPre m ((evalEnvMap env1 ρ).get .zero).1 (r1.eval ρ) ∧
        ((evalEnvMap env1 ρ).get .zero).2.2 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq)) →
      FSOKH idOf H.base (t := .prod (ckaRTy ℓ Pt) (mbRedEsTy ℓ Pt)) env1 r1 P1 body
        (fun _ v => BkPost m 1 2 v.1.2.1 v.2 ∧ fsSrcOut ℓ w n q Pt tq v.1.1) B) :
    FSOKH idOf H.base (Γ := [mbRedEsTy ℓ Pt, ckaQTy ℓ Pt]) env0 rExpr P
      (.bind (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v1))) body)
      (fun _ v => MbModeReach ℓ w n q Pt (m + 1) v.1.2 v.2 ∧ fsSrcOut ℓ w n q Pt tq v.1.1)
      (outerDFXS ℓ n q) :=
  peel_step_top (idOf := idOf) (PreT := fun p r => BkPre m p.1 r ∧
      p.2.2 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (PostIn := fun v => BkPost m 1 2 v.1.2.1 v.2 ∧ fsSrcOut ℓ w n q Pt tq v.1.1)
    H.base env0 rExpr hw0Env hrWire (.pair (.fst .v0) (.pair (.snd .v0) .v1)) rfl
    hB hInner (fun _ _ _ => ⟨trivial, trivial, trivial⟩) hAux
    (fun ρ hp => ⟨⟨(hReachPre ρ hp).2.2.2, (hReachPre ρ hp).2.2.1⟩, hQEq ρ hp⟩)
    (fun _ ⟨⟨hStep, hGs⟩, hOut⟩ hv => ⟨⟨hv.1.2, hv.2, hGs, hStep⟩, hOut⟩)

/-- All 6 step arms of `bucketModeHandleDFPaperC`. -/
private theorem bucketModeStep_substSrcOK {qR sIdx qep_c m : ℕ} {stage la gMain par : Bool}
    {tL : Option ℕ} (H : BHyp qR sIdx qep_c m stage la gMain par tL)
    {Δ : List (Ty sSig)} (env0 : ∀ ⦃u⦄, Var (mCtx [mbRedEsTy ℓ Pt, ckaQTy ℓ Pt]) u → Expr aFig8Ops Δ u)
    (rExpr : Expr aFig8Ops Δ rStT) {P : Env Δ → Prop}
    (hw0Env : ∀ ⦃u⦄ v, isWireOnly (env0 (u := u) v) = true) (hrWire : isWireOnly rExpr = true)
    (tq : (Fig8DFG Pt ℓ).Domain) (hQin : outerDFQinOf Pt ℓ w n tq)
    (hAux : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (auxV _) = (idOf .A, idOf .B))
    (hQEq : ∀ ρ, P ρ → (evalEnvMap env0 ρ).get (.succ .zero) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq))
    (hReachPre : ∀ ρ, P ρ → MbModeReach ℓ w n q Pt m (envHd (evalEnvMap env0 ρ)) (rExpr.eval ρ)) :
    FSOKH idOf H.base (Γ := [mbRedEsTy ℓ Pt, ckaQTy ℓ Pt]) env0 rExpr P
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0Nat 1 4 (qep_c + 1) maxForwardJumps gMain la tL par :
        FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0Nat).handle
      (fun _ v => MbModeReach ℓ w n q Pt (m + 1) v.1.2 v.2 ∧ fsSrcOut ℓ w n q Pt tq v.1.1)
      (outerDFXS ℓ n q) := by
  have D := mkBucketExtraCtx (idOf := idOf) H
  let cfg : ConfigEC (FsOps B0Nat) := bucketParPaperAuthCfgEC 4 tL par
  dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
    bucketModeHandleDFPaperC]
  rcases tq with (((((⟨p, ⟨pub, msg⟩, rOpt⟩ | ⟨p, _, _, rOpt⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) | ⟨p, c0, c1⟩)
  · have hUnp := outerDFQin_tr_unpack D.b.hKFit p pub msg rOpt hQin
    refine peel_bucket_top H env0 rExpr hw0Env hrWire _ hAux hQEq hReachPre D.b.hSendLe ?_
    intro _ _ _ _ hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_l hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_l hw hr hAux hPre
    exact bucketModeTransmit_substSrcOK H D _ _ hw hr hAux fun ρ hp => by
      obtain ⟨hInv, hA⟩ := hPre ρ hp; dsimp only; rw [hA]; exact ⟨hInv, hUnp.1⟩
  · refine peel_bucket_top H env0 rExpr hw0Env hrWire _ hAux hQEq hReachPre (Nat.zero_le _) ?_
    intro _ _ _ _ hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_l hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_r hw hr hAux hPre
    exact SubstSrcOK.ret_noOp_fs hw hr _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      fun ρ hp _ => let ⟨⟨hS, hG⟩, _⟩ := hPre ρ hp
        ⟨⟨D.hHk.hr12 _ _ (D.hHk.hr01 _ _ hS), fsPreGs_idle hG⟩, ⟨none, rfl, fig8DFROutBound_inl_none w n q⟩⟩
  · have hUnp := outerDFQin_dl_unpack D.b.hInFit H.base.hPt p c hQin
    refine peel_bucket_top H env0 rExpr hw0Env hrWire _ hAux hQEq hReachPre
      (fsRecvBdg_sub_le le_rfl D.b.hRecv489Le) ?_
    intro _ _ _ _ hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_r hw hr hAux hPre
    exact bind_ret0 hw (deliverEC_substSrcOK H.base.hw64 H.base.hℓ H.base.hPt D.b.hOps cfg D.hHk
      D.b.h2Fit D.b.hL1Fit D.b.hEpFit D.b.hSkipFit _ _ _ _ hw hr rfl rfl hAux
      (fs_arg_pre hPre => ⟨hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2⟩)) rfl
      (fun _ _ _ _ => ⟨trivial, trivial, trivial⟩)
      (fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1, fsPostGs_mono (by omega) (by omega) h2⟩, ⟨_, rfl, h3⟩⟩)
  · have hUnp := outerDFQin_ij_unpack D.b.hInFit H.base.hPt p c hQin
    refine peel_bucket_top H env0 rExpr hw0Env hrWire _ hAux hQEq hReachPre
      (fsRecvBdg_sub_le (d := 3250000) (by omega) D.b.hRecv489Le) ?_
    intro _ _ _ _ hw hr hAux hPre
    peel_l hw hr hAux hPre; peel_l hw hr hAux hPre; peel_r hw hr hAux hPre
    refine SubstSrcOK.bind_fs (a := mbInjOutTy ℓ Pt)
      (Qa := fun _ yr => BkPost m 0 0 yr.1.2 yr.2 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl yr.1.1))) ?_ ?_
    · exact (injectEC_substSrcOK H.base.hw64 H.base.hℓ H.base.hPt D.b.hOps cfg D.hInjNo D.hInjFit
        D.hHk D.b.h2Fit D.b.hL1Fit D.b.hQep1Fit D.b.hEpDFit _ _ _ _ hw hr rfl rfl hAux
        (fs_arg_pre hPre => ⟨hUnp.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2⟩)).conseq
        (fun _ h => h) (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) le_rfl
    · exact bucketModeInjectRet_substSrcOK H D _ _ (hw_fsFst _ hw) rfl
        (fun ρ5 hp5 => (auxVar_fsFst _ _).trans (hAux _ hp5.1))
        (fun ρ5 hp5 => by
          rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; rw [env_eval_fsFst]
          simp only [Expr.eval, env_get_zero, envHd_cons, envTl_cons] at hp5 ⊢
          exact ⟨(hPre _ hp5.1).1.2, hp5.2.1, hp5.2.2⟩)
  · refine peel_bucket_top H env0 rExpr hw0Env hrWire _ hAux hQEq hReachPre D.b.hRvLe ?_
    intro _ _ _ _ hw hr hAux hPre; peel_l hw hr hAux hPre; peel_r hw hr hAux hPre
    exact bucketModeCorrupt_substSrcOK H D _ _ hw hr hAux (fun ρ hp => (hPre ρ hp).1)
  · have hUnp := outerDFQin_df_unpack D.b.hInFit H.base.hPt p c0 c1 hQin
    refine peel_bucket_top H env0 rExpr hw0Env hrWire _ hAux hQEq hReachPre
      ((Nat.le_add_right _ (400 * ℓ + 12000000)).trans D.b.hRecv489Le) ?_
    intro _ _ _ _ hw hr hAux hPre; peel_r hw hr hAux hPre
    exact bind_ret0 hw (deliverForgeEC_substSrcOK H.base.hw64 H.base.hℓ H.base.hPt D.b.hOps cfg
      D.hInjNo D.hInjFit D.hHk D.b.h2Fit D.b.hL1Fit D.b.hQep1Fit D.b.hEpDFit _ _ _ _ hw hr rfl rfl
      hAux (fs_arg_pre hPre => ⟨hUnp.1.1, hUnp.2.1, hUnp.2.2.1, hUnp.2.2.2.1, hUnp.2.2.2.2⟩)) rfl
      (fun _ _ _ _ => ⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, by split <;> trivial⟩⟩)
      (fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1, fsPostGs_mono (by omega) (by omega) h2⟩, ⟨_, rfl, h3⟩⟩)

/-- Coin-averaged `DFPkgFs` for `compileFsMultiDFAtomic … (ckaCoinBranchDFRed … Rtrue Rfalse)`. -/
private noncomputable def bucketCoinBranch_dfPkgFs {qep qep_c sIdx : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (stage la par : Bool) (tL : Option ℕ)
    (hsIdxGuard : sIdx ≤ (qep_c + 1 + 2) * B0Nat) (hsIdxFit : Fits w sIdx)
    (hqep : qep_c ≤ q + 4) (htL : ∀ x, tL = some x → x ≤ qep_c + 2) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la sIdx (qep_c + 1)
        (min (2 * q) (q + 2)) B0Nat
        (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0Nat
          (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0Nat 1 4 (qep_c + 1) maxForwardJumps true la tL par)
          (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0Nat 1 4 (qep_c + 1) maxForwardJumps false la tL par))) := by
  have hw0 := pos_of_ramWordWindow hWin; have hw64 := hWin.1; have hmf : maxForwardJumps = 25000 := rfl
  let qR := min (2 * q) (q + 2); have hqR : qR ≤ 2 * q + 2 := (Nat.min_le_right _ _).trans (by omega)
  have S := mkFsPkgSetup (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (idOf := idOf) hWin hℓ hq32 hW hLaw hPt
  obtain ⟨hWs, hWqPt⟩ := fsSamplerBounds_opCap hw64 hWin.2 hPt S.hfin
  have hGuard : sIdx ≤ (qep_c + 1 + 2) * B0Nat + B0Nat * B0Nat ∧ qR ≤ B0Nat :=
    ⟨hsIdxGuard.trans (Nat.le_add_right _ _), by dsimp only [qR]; rw [hmf]; omega⟩
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (qep_c + 1) qR B0Nat ($ᵗ (BitVec 256))
  let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  let Rmode (gMain : Bool) : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0Nat :=
    redFSAuthDFPaperMultiBucketModeProg (q + 1) B0Nat 1 4 (qep_c + 1) maxForwardJumps gMain la tL par
  let R := ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0Nat (Rmode true) (Rmode false)
  have htHLe : healEpoch tL ≤ q + 8 := by
    cases h : tL with
    | none => dsimp only [healEpoch]; omega
    | some x => have := htL x h; dsimp only [healEpoch]; omega
  refine dfPkgFs_of_compileFsMultiDFAtomic hWin hℓ hW hLaw C K idOf Dh encPt encT decT lam
    stage la sIdx (qep_c + 1) qR B0Nat R hGuard (rSt := FsRInv 0)
    (routerBoundedInv_init (fsAuthCapK ℓ) (2 * q + 2))
    (MbCoinReach ℓ w n q Pt idOf) (mbCoinReach_fits (idOf := idOf))
    (bInit := 6 + ((q + 1) * 70000000 + 40000000)) (bInit_le_outerDFXI (by decide)) ?_ ?_ ?_
  · refine ckaCoinBranchDFRed_init_substSrcOK (hw0 := hw0) (hw64 := hw64) (hw192 := hWin.2)
      (Ans := FsAns) (hfin := S.hfin)
      (qc := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      stage la sIdx (qep_c + 1) qR B0Nat (Rmode true) (Rmode false) isWireOnly_envInitTop2 rfl
      (Qtrue := fun _ v => MbModeReach ℓ w n q Pt 0 v.1.2 v.2)
      (Qfalse := fun _ v => MbModeReach ℓ w n q Pt 0 v.1.2 v.2) ?_ ?_
      (fun _ _ _ hv => ⟨rfl, by dsimp only [MbCoinReach]; rw [Nat.sub_self]; exact hv⟩)
      (fun _ _ _ hv => ⟨rfl, by dsimp only [MbCoinReach]; rw [Nat.sub_self]; exact hv⟩)
    all_goals
      intro Δ' env' r' P' hw' hr' hEq
      dsimp only [Rmode, redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen]
      exact (fsInit_wrap_substSrcOK (packE := .pair .unit (.pair .v0 .none))
        (Q2 := fun v => MbModeReach ℓ w n q Pt 0 v.1.2 v.2) hw' Prod.fst
        (initFSMultiDFBucketPaperEStateC_substSrcOK (n := n) (q := q) (L := q + 1) (Δbucket := 4)
          (qep := qep_c + 1) (tL := tL) (par := par) (epCap := 2 * q + 8) (idxCap := 1)
          (maxAccCap := 2 ^ 60) (Γ := [.unit]) hw64 hPt S.hOps hWs hWqPt
          (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
          (fun x hx => ⟨fits_of_lt64 hw64 (by have := htL x hx; omega), fits_of_lt64 hw64 (by norm_num),
            fits_of_lt64 hw64 (by have := htL x hx; omega)⟩)
          (fits_bucketRegCap hw64 hq32 le_rfl (by omega)) env' r' hw' hr'
          (fun ρ' hp' => by
            obtain ⟨ρ, hp, hev, _⟩ := hEq ρ' hp'; rw [hev]
            rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.1)
          (fun ρ' hp' _ => by
            obtain ⟨ρ, hp, _, hrv⟩ := hEq ρ' hp'; rw [hrv]
            rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hp.2))
        (by simp [Expr.v0, noOpExpr])
        (fun _ _ _ _ => by dsimp only [Expr.v0, compilePureAuxExpr, exprFitsW]; exact ⟨trivial, trivial, trivial⟩)
        (fun _ _ => rfl)
        (fun _ h hv =>
          ⟨hv.1.2, hv.2,
            h.2.1.mono le_rfl le_rfl le_rfl le_rfl (fun _ hp => hp.mono (by omega) le_rfl le_rfl), h.2.2⟩)).conseq
        (fun _ h => h) (fun _ _ _ h _ _ _ _ => h) le_rfl
  · intro k hk tq hQin
    have hEnvW := isWireOnly_envTop3 (O := aFig8Ops) (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt)
      (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ) (y := (fig8SmCodecDF ℓ Pt).Q)
      (rStTy := rStT)
    have hmStep : q - (k + 1) + 1 = q - k := by omega
    have hBase : FBHyp stage la qR sIdx qep_c 1 (q - (k + 1)) :=
      ⟨hw64, hWin.2, hℓ, hq32, hqR, hsIdxFit, by omega, by decide, hqep, S.hSlot, hPt, S.hfin⟩
    refine ⟨fsSrcOut ℓ w n q Pt tq, fsSrcOut_spec tq, ?_⟩
    refine ckaCoinBranchDFRed_handle_substSrcOK stage la sIdx (qep_c + 1) qR B0Nat
      (Rmode true) (Rmode false) hEnvW (rExpr := .snd (.var .zero)) rfl
      (P := fun ρ => MbCoinReach ℓ w n q Pt idOf (k + 1)
          (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      (Qtrue := fun _ v => MbModeReach ℓ w n q Pt (q - (k + 1) + 1) v.1.2 v.2 ∧ fsSrcOut ℓ w n q Pt tq v.1.1)
      (Qfalse := fun _ v => MbModeReach ℓ w n q Pt (q - (k + 1) + 1) v.1.2 v.2 ∧ fsSrcOut ℓ w n q Pt tq v.1.1)
      (Q := fun _ v => MbCoinReach ℓ w n q Pt idOf k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
        fsSrcOut ℓ w n q Pt tq v.1.1) ?_ ?_
      (fun _ _ _ ⟨hMode, hOut⟩ => ⟨⟨rfl, by dsimp only [MbCoinReach]; rwa [← hmStep]⟩, hOut⟩)
      (fun _ _ _ ⟨hMode, hOut⟩ => ⟨⟨rfl, by dsimp only [MbCoinReach]; rwa [← hmStep]⟩, hOut⟩)
    all_goals
      refine bucketModeStep_substSrcOK (⟨hBase, htL⟩ : BHyp qR sIdx qep_c (q - (k + 1)) stage la _ par tL)
        _ _ (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _) rfl tq hQin
        (fun ρ' hp' => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp'.1.2.2)
        (fun ρ' hp' => by rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp'.1.2.1)
        (fun ρ' hp' => by
          rcases ρ' with _ | ⟨st, _ | ⟨⟨s0, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          have hC := hp'.1.1.2; rw [show s0 = _ from hp'.2] at hC; exact hC)
  · intro _ _
    have hEnvW := isWireOnly_envTop3 (O := aFig8Ops) (a := mapTyCKA ℓ Pt R.σ) (b := .bool)
      (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ) (y := .bool) (rStTy := rStT)
    have htLFit3 : ∀ x, tL = some x → Fits w x ∧ Fits w (2 + 1) ∧ Fits w (x + (2 + 1)) := fun x hx =>
      ⟨fits_of_lt64 hw64 (by have := htL x hx; omega), fits_of_lt64 hw64 (by norm_num),
        fits_of_lt64 hw64 (by have := htL x hx; omega)⟩
    refine (ckaCoinBranchDFRed_finish_substSrcOK stage la sIdx (qep_c + 1) qR B0Nat
      (Rmode true) (Rmode false) hEnvW (bFin := 0) ?_ ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le outerDFXF)
    all_goals
      dsimp only [Rmode, redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen]
      refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 0)) (by omega) ?_
      refine SubstSrcOK.bind_fs (Qa := fun _ _ => True)
        (SubstSrcOK.ret_noOp_fs (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _) rfl _ rfl
          (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)) ?_
      refine SubstSrcOK.ite_noOp_fs' (hw_fsFst _ (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _)) _ rfl (fun _ _ _ => trivial)
        (SubstSrcOK.ret_noOp_fs (hw_fsFst _ (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _)) rfl _ rfl
          (fun _ _ _ => trivial) (fun _ _ _ => trivial)) ?_
      refine SubstSrcOK.caseOpt_noOp_fs' (hw_fsFst _ (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _)) _ rfl (fun _ _ _ => trivial)
        (SubstSrcOK.ret_noOp_fs (hw_fsFst _ (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _)) rfl _ rfl
          (fun _ _ _ => trivial) (fun _ _ _ => trivial)) ?_
      exact SubstSrcOK.ret_noOp_fs (hw_fs1 _ (hw_fsFst _ (fun ⦃_⦄ _ => isWireOnly_liftEnv1 hEnvW _))) rfl _
        (by simp only [noOpExpr, esAbort, cGsWin, esG, Expr.v0, Expr.v1, Bool.and_true, Bool.true_and]
            exact noOpExpr_of_exprOps_false _
              (exprOps_false_cAuthOKE (q + 1) (2 + 1) (by cases tL <;> simp [optNatLit, ExprOps]) trivial eop_fs))
        (fun ρ2 _ _ => ⟨⟨trivial, trivial⟩, exprFitsW_cAuthOKE (FsPL B0Nat) (q + 1) (2 + 1)
            (fits_of_lt64 hw64 (by norm_num)) (fits_of_lt64 hw64 (by omega)) (optNatLit tL) .v0
            (esG (.fst .v1)) _ (by cases tL with | none => exact trivial | some x => exact (htLFit3 x rfl).1)
            trivial trivial (fun x hx => by
              cases tL with | none => cases hx | some x0 =>
                dsimp only [optNatLit, compilePureAuxExpr, Expr.eval] at hx
                injection hx with hEq; subst hEq; exact (htLFit3 x0 rfl).2)⟩) (fun _ _ _ => trivial)

private noncomputable def paper_B_fs_u_dfPkgFs {qep qep_c t j : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (stage la par : Bool) (tL : Option ℕ) (hqep : qep_c ≤ q + 4)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep_c + 1) + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) ((qep_c + 1) + 2)) (hj : j < q) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsPaper ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_fs_u stage la j tL par t) := by
  rw [Finset.mem_Ico] at ht
  have htL_le := admissibleLastLeakGuesses_some_le htL
  have hMin : min (qep_c + 1) (q + 11) = qep_c + 1 := Nat.min_eq_left (by omega)
  have hCond : healEpoch tL ≤ t ∧ t ≤ min (qep_c + 1) (q + 11) + 3 ∧ j < q :=
    ⟨ht.1, by rw [hMin]; omega, hj⟩
  dsimp only [v1SessionRedsPaper]; rw [ite_eq_left hCond]
  have hComp := redFSAuthDFPaperMultiBucketAtomicProg_eq_compile ℓ Pt C Dh encPt encT
    (idsOf idA idB) lam stage la (q * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) q (qep_c + 1)
    tL par (fun x hx => by rw [hMin]; exact (htL_le x hx).trans (by omega))
    ((Nat.min_le_right _ _).trans (by omega))
  rw [hComp, hMin]
  have hmf : maxForwardJumps = 25000 := rfl
  have hsIdxGuard : q * (t - healEpoch tL) + j ≤ (qep_c + 1 + 2) * B0Nat := by
    have hmul : q * (t - healEpoch tL) ≤ q * (qep_c + 2) := Nat.mul_le_mul_left q (by omega)
    rw [hmf]; nlinarith
  exact bucketCoinBranch_dfPkgFs (idOf := idsOf idA idB) hWin hℓ hq32 hW hLaw hPt stage la par tL
    hsIdxGuard (fits_bucketSIdx hWin.1 hq32 (by omega) hj) hqep htL_le

end PkgCore

/-! ## §4. Public `DFPkgFs` Entrypoints (`#56` & `#59`) -/

/-- **`#56` `SESS-ODF-6` (`B_fs`, shifted `t - 2`) `DFPkgFs`**. -/
noncomputable def dfPkg_B_fs2 {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 2)) t) :=
  dfPkg_B_fs_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) hWin hℓ hq32 hW hLaw hPtF idA idB false t ht j hj stage la

/-- **`#56` `SESS-ODF-6` (`B_fs`, shifted `t - 3`) `DFPkgFs`**. -/
noncomputable def dfPkg_B_fs3 {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 3)) t) :=
  dfPkg_B_fs_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) hWin hℓ hq32 hW hLaw hPtF idA idB true t ht j hj stage la

/-- **`#59` `SESS-ODF-9` (`B_fs_u`) `DFPkgFs`**. -/
noncomputable def dfPkg_B_fs_u {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q)
    (stage la : Bool) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨_, hk, hp⟩ := hPtF; fun p => (hp p).le.trans hk
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact paper_B_fs_u_dfPkgFs (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hWin hℓ hq32 hW hLaw hPt idA idB stage la par tL hq htL ht hj
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
      (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    split_ifs with hc
    · rw [v1SessionRedsHaltedRaw_eq]
      exact paper_B_fs_u_dfPkgFs (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hWin hℓ hq32 hW hLaw hPt idA idB stage la par tL le_rfl hc.1 hc.2 hj
    · exact dummyFig8SmDFRed_dfPkgFs hWin hℓ hW hLaw C K Dh encPt encT decT lam

end Computational.Proofs.WordRAM.Session.OuterDFFsPkg
