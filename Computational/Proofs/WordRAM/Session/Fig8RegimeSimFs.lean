/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported #48/#49 signatures
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import hooksFSC, implUniEC, redFSPrivUniProg, redFSPrivUniCoinProg, and redFsPolUni appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Spec -- proof-setup: allow-public-import compFitsW appears in exported PostOK
public import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK -- proof-setup: allow-public-import adaptQVal appears in exported adaptQVal_fsQin_bounds
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers -- proof-setup: allow-public-import EsInv, CSMQ, CSMR, CHdrCt, CM appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift -- proof-setup: allow-public-import optPtBitsLe appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK -- proof-setup: allow-public-import FsEs, FsVp, FsHs, FsHsInv, FsPs, FsSS, FsRS, FsMsg, FsHdrCt, FsSig, FsEsSrcTy appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts -- proof-setup: allow-public-import fsReI appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ProtoLen -- proof-setup: allow-public-import optBytesLen appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst -- proof-setup: allow-public-import Fig8SimPkg, fsCertAns, fsQC, fig8XI, fig8XS, fig8XF, and fig8QinOf appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftReC -- proof-setup: allow-public-import liftReC and liftReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fsAnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap -- proof-setup: allow-public-import sessOpByteCap appears in exported fsLocalRawCap
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8RegimeSimCommon
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts

/-!
# Unified `#48` (`redFSPriv`) & `#49` (`redFSPrivCoin`) FS-AEAD Fig8 Simulation Regime (`Fig8RegimeSimFs`)

**Not trusted.** Consolidates `Fig8SimFs{MacroA,MacroB,QinClamp,ExtEpoch,Engine,Inst}` into one
parameterized regime module:
- §1. Base caps, `PostOK` / `SessOK.and_post`, Arm 0/1/2 `Fig8ROutBound` bridges, and parameterized
  `fsPrimQB` / op / sampler / query (`tr`/`ch`, `dl`/`ij`) `SessOK` builders.
- §2. `ExtEpochVp` / `ExtEpochEs` / `FsCacheExtInv` preservation over `AutoSessFig8FsDynQDomBase.GPost`.
- §3. `FsEsInv`, `FsMacroCerts`, `hooksFSC` / `SM/Engine` handler certs (`transmitEC`, `challEC`,
  `deliverEC`, `injectEC`, `corrEC`, `implUniEC`, `init`, `finish`).
- §4. `fig8QinOf` unpacker, unified `isCoin`-parameterized clamp peeler, and closed `#48`/`#49`
  `Fig8SimPkg` packages.

LEAVES: SESS-FIG8-9 (#48), SESS-FIG8-10 (#49).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaSMCodec ckaSMQ ckaSMR)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (isSomeE maxAccGet maxAccSet orE pGet pSet posEpoch posIdx posTy)
open CryptoGames.SM.Construction (Mode fsCommitC fsFsRecvC fsHsCache fsStartRecvC hooksFSC implUniEC
  initFSEStateC redFSPrivUniCoinProg redFSPrivUniProg redFsPolUni)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAcceptE cAfterCorrE cCompDeleteE cCompInsertE
  cCompSetE cCorrAllowedE cDeleteE cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks
  cGsMaxAcc cGsMk cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin cLeakE cRecPos cRecTy cRecordE
  cSafeChE challEC commitEC corrDoomE corrEC deliverEC esAbort esG esH esMk esSetAbort esSetG esSetH
  implEC injectEC leakDoomE modeCfgEC transmitEC vRecvC vRecvStep1C vSendC vSendStep1C vpSetVR vpVR)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8G FsG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 Comp CostedReduction Env Expr IdKey Iface Ops PlainT PtT Sig Ty Var
  atomicFig8Ops atomicPureOps atomicSessionOps atomicSig ckaStT fig8CtV fig8HdrT fig8SmCodec
  fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT lctV lpubOfV lpubT
  wireSaltCtV)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8RegimeSimFs

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_sum_inl encode_sum_inr)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaToFig8Adapters compileFsAtomic
  fig8CkaOpsShallow fig8RedsInst fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len
  encode_option_none_len encode_option_some_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps (fsRecvExpr_fits_of_head
  fsSendExpr_fits_of_head)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase (GPost GPostFlip)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK (compilePureAuxExpr_hasNoOps
  exprHasNoOps liftQFree_of_hasNoOps)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprOps_ckaOpMacro exprOps_fig8AdaptQ
  exprOps_fig8AdaptR exprOps_fig8SplitIn redOps_compilePureAuxRed sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal adaptRVal
  ckaCompilePureAuxRed_finish_sessOK ckaCompilePureAuxRed_handle_sessOK
  ckaCompilePureAuxRed_init_sessOK fig8AdaptR_match_and_outBound fig8ROutBound_arm0_of_ctLen
  fig8ROutBound_arm1_accepted_none fig8ROutBound_arm1_rejected)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CRR CSMQ CSMR EsInv InvMono VpInv
  challEC_sessOK cpaMB_bind₀ cpaMB_caseOpt₀ cpaMB_caseSum₀ cpaMB_ite_u₀ cpaMB_let₀ cpaMB_noOp_eq₀
  cpaMB_noOp₀ cpaMB_none₀ cpaMB_not₀ cpaMB_orE₀ cpaMB_pair₀ cpaMB_ret₀ cpaMB_some₀ deliverEC_eq_sessOK
  esMk_sessOK esSetAbort_sessOK exposeGoalP injectEC_eq_sessOK modeCfgEC_challMsgE_sessOK
  modeCfgEC_challOKE_sessOK modeCfgEC_injectFullE_sessOK sessOK_conseqQ₀ sessOK_le₀
  transmitEC_sessOK vrCostSum)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CHdrCt CM CRec CgsInv CgsInv.init
  EngineFits Fig8CkaSig RecInv cAfterCorrE_sessOK cCorrAllowedE_sessOK corrDoomE_sessOK cpaC cpaE
  exprFitsW_pGet_eval leakDoomE_sessOK liftReE_cpa_noOp mkCkaBundle)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (grpTag optPtBitsLe pureOpSite)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB)
open Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK (FsCGs FsEs FsEsSrcTy FsHdr FsHdrCt
  FsHdrCtSrcTy FsHdrSrcTy FsHs FsHsInv FsHsInv.mono FsHsSrcTy FsLct FsMsg FsPs FsRS FsSS FsSig FsVp
  FsVpInv FsVpSrcTy FsΓ fsCommitC_sessOK fsFsRecvC_sessOK fsFsSendC_sessOK fsRevealC_priv_sessOK
  fsRootBranchBudget fsStartRecvC_priv_sessOK fsStartSendC_sessOK initFSEStateC_sessOK
  redFSPrivUniCoin_finish_sessOK redFSPrivUni_finish_sessOK vrSkSum)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsCertAns_gsuppFiniteAll fsQC_ch_XQ_le
  fsQC_cr_XQ_le fsQC_cs_XQ_le fsQC_dl_XQ_le fsQC_ij_XQ_le fsQC_tr_XQ_le fsQueryMacro_ch_sessOK
  fsQueryMacro_cr_sessOK fsQueryMacro_cs_sessOK fsQueryMacro_dl_sessOK fsQueryMacro_ij_sessOK
  fsQueryMacro_tr_sessOK fsReI fsSampMacro_sessOK_fsQC_opCap)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (Fig8SimPkg.of_sessOK LiftQFree
  dummyFig8SmRed_fig8SimPkg dummyRed_inlNone_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmRTSer_bits_arm1)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XF fig8XI fig8XS fig8_hQMaxFit fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg
  fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8QueryFit fsAnsCap sessQueryMaxF8
  sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le
  encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lctOfV_len_eq encode_lpubOfV_len_eq
  encode_nat_len_le_124 encode_nat_len_le_of_lt_pow encode_optRecv_list_len_eq encode_opt_pt_len_le
  fig8SmRTSer_bits_arm2_some_eq fig8SplitIn_sessOK_sessDynKit)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd bytesEq_work_le
  ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok fitsBytesHead_io fits_const_le
  fsInitRecvExpr_ok fsInitSendExpr_ok fsRecv_n_slope_exact lamIExpr_ok prngInitExpr_ok prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (fitsBytesHead_of_ramWidthOK
  primAnsOk_fs_opCap primQueryBnd_of_sessDynKit_opCap primQueryBnd_opCap_eqs sessOpByteCap
  sessOpByteCap_eq)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (fsChalAnsA_at_proj)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap)

/-! ## §1. Base Combinators, Caps, Out-Bounds, & Concrete Macro Cert Builders -/

public section

/-- Postcondition-only guarded-support judgment (zero `exprFitsW` or dynamic budget obligations). -/
@[expose] def PostOK (w : ℕ) {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (cm : Comp O I Γ t) (Q : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → EnvFitsW w enc ρ → compFitsW w enc A cm ρ →
    ∀ y ∈ gsupp I A (wireEval cm ρ), Q ρ y

theorem SessOK.and_post {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P1 P2 : Env Γ → Prop} {cm : Comp O I Γ t} {Q1 Q2 : Env Γ → t.denote → Prop} {B1 : ℕ}
    (h1 : SessOK w enc A W P1 cm Q1 B1)
    (h2 : PostOK w enc A (fun ρ => P1 ρ ∧ P2 ρ) cm Q2) :
    SessOK w enc A W (fun ρ => P1 ρ ∧ P2 ρ) cm (fun ρ y => Q1 ρ y ∧ Q2 ρ y) B1 where
  fits ρ hp hρ := h1.fits ρ hp.1 hρ
  post ρ hp hρ y hy := ⟨h1.post ρ hp.1 hρ y hy, h2 ρ hp hρ (h1.fits ρ hp.1 hρ) y hy⟩
  dyn ρ hp hρ := h1.dyn ρ hp.1 hρ

@[expose] def fsTrRawCap (ℓ : ℕ) : ℕ := (48 * ℓ + 2 ^ 25) / 9
@[expose] def fsLocalRawCap (ℓ : ℕ) : ℕ := sessOpByteCap ℓ
@[expose] def fsMCap (ℓ : ℕ) : ℕ := (28 * ℓ + 2 ^ 20) / 9
@[expose] def fsWLen (ℓ n : ℕ) : ℕ := (2 * n) / 9 + 7 * ℓ + 2 ^ 19

abbrev fsCertAnsRe (ℓ w n q : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0) :=
  fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q

end

private theorem sessOK_with_envFits {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ ρ₀, EnvFitsW w enc ρ₀ → SessOK w enc A W (fun ρ => ρ = ρ₀ ∧ P ρ) cm Q B) :
    SessOK w enc A W P cm Q B where
  fits ρ hp hρ := (h ρ hρ).fits ρ ⟨rfl, hp⟩ hρ
  post ρ hp hρ := (h ρ hρ).post ρ ⟨rfl, hp⟩ hρ
  dyn ρ hp hρ := (h ρ hρ).dyn ρ ⟨rfl, hp⟩ hρ

private def fsMOutCap (ℓ n : ℕ) : ℕ := (2 * n + 64 * ℓ + 2 ^ 25) / 9

public def FsChalMsgOK (ℓ n : ℕ) (m : FsMsg ℓ) : Prop :=
  9 * m.1.2.1.length + (match m.1.2.2.2 with | none => 0 | some ad => 9 * ad.length + 1) ≤
    2 * n + 64 * ℓ + 2 ^ 25

private theorem fsRecMsgOK_of_wLen {ℓ n : ℕ} (m : FsMsg ℓ)
    (hm : m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ fsWLen ℓ n + 8) : FsChalMsgOK ℓ n m := by
  rcases m with ⟨⟨_, pq, _, _ | ad⟩, _⟩
  · change pq.length + 0 ≤ (2 * n) / 9 + 7 * ℓ + 2 ^ 19 + 8 at hm
    change 9 * pq.length + 0 ≤ 2 * n + 64 * ℓ + 2 ^ 25; omega
  · change pq.length + ad.length ≤ (2 * n) / 9 + 7 * ℓ + 2 ^ 19 + 8 at hm
    change 9 * pq.length + (9 * ad.length + 1) ≤ 2 * n + 64 * ℓ + 2 ^ 25; omega

private theorem fsChalMsgOK_bounds {ℓ n : ℕ} (m : FsMsg ℓ) (hm : FsChalMsgOK ℓ n m) :
    m.1.2.1.length ≤ fsMOutCap ℓ n ∧ optBytesLen m.1.2.2.2 ≤ fsMOutCap ℓ n := by
  rcases m with ⟨⟨_, pq, _, _ | ad⟩, _⟩
  · change 9 * pq.length + 0 ≤ 2 * n + 64 * ℓ + 2 ^ 25 at hm
    change pq.length ≤ (2 * n + 64 * ℓ + 2 ^ 25) / 9 ∧ 0 ≤ (2 * n + 64 * ℓ + 2 ^ 25) / 9; omega
  · change 9 * pq.length + (9 * ad.length + 1) ≤ 2 * n + 64 * ℓ + 2 ^ 25 at hm
    change pq.length ≤ (2 * n + 64 * ℓ + 2 ^ 25) / 9 ∧ ad.length ≤ (2 * n + 64 * ℓ + 2 ^ 25) / 9; omega

private theorem fsEngineFits {w q qep' i : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    {k : ℕ} (hk : k ≤ q) :
    EngineFits w (q + 1) (2 + 1) qep' k maxForwardJumps fsCapNat (redFsPolUni 1 i) where
  hw64 := hw64
  hL := fits_const_le hw64 (by omega)
  hk := fits_const_le hw64 (by omega)
  hEpΔ := fits_const_le hw64 (by omega)
  hMaxAcc := fits_const_le hw64 (by dsimp only [fsCapNat, maxForwardJumps]; omega)
  htStar := fits_const_le hw64 (by dsimp only [redFsPolUni]; omega)
  htL l hl := by
    dsimp only [redFsPolUni] at hl; split_ifs at hl
    cases Option.some.inj hl; exact fits_const_le hw64 (by omega)

private theorem fig8ROutBound_arm0_fsPriv {ℓ w n q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k ≤ q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hc : FsHdrCt Pt)
    (hep : hc.1.1 ≤ k + 1) (hidx : hc.2.1 ≤ fsCapNat + (2 * k + 1) + 1)
    (hraw : hc.2.2.1.1.length ≤ fsTrRawCap ℓ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc)) := by
  rcases hc with ⟨⟨ep, t?⟩, ⟨idx, ⟨⟨ct, tag⟩, salt⟩⟩⟩
  refine fig8ROutBound_arm0_of_ctLen t? (lt_of_le_of_lt hep (by omega))
    (lt_of_le_of_lt hidx (by dsimp only [fsCapNat]; omega)) hPt ?_
  dsimp only [fsTrRawCap] at hraw; omega

private theorem fig8ROutBound_arm1_fsPriv {ℓ w n q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k ≤ q)
    (rr : Unit ⊕ (ℕ × ℕ × Option (FsMsg ℓ)))
    (hrr : ∀ t' i' mo', rr = .inr (t', i', mo') →
      t' ≤ k + 1 ∧ i' ≤ fsCapNat ∧ (∀ m', mo' = some m' → FsChalMsgOK ℓ n m')) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr))) := by
  rcases rr with ⟨⟩ | ⟨t', i', mo'⟩
  · exact fig8ROutBound_arm1_rejected w n q
  · obtain ⟨ht', hi', hmo⟩ := hrr t' i' mo' rfl
    have ht60 : t' < 2 ^ 60 := lt_of_le_of_lt ht' (by omega)
    have hi60 : i' < 2 ^ 60 := lt_of_le_of_lt hi' (by dsimp only [fsCapNat]; omega)
    cases mo' with
    | none => exact fig8ROutBound_arm1_accepted_none ht60 hi60
    | some m' =>
        rcases m' with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
        have hm := hmo _ rfl
        dsimp only [Fig8ROutBound]; rw [fig8SmRTSer_bits_arm1]
        change (true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++
          (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (salt, ad?)))) ++
            BitCodec.encode pl))))).length ≤ _
        rw [List.length_cons, List.length_cons, List.length_append, List.length_append,
          List.length_cons, List.length_append, encode_lpubOfV_len_eq, encode_plain_len]
        have h1 := encode_nat_len_le_124 ht60; have h2 := encode_nat_len_le_124 hi60
        clear ht60 hi60
        cases ad? with
        | none => change 9 * pq.length + 0 ≤ 2 * n + 64 * ℓ + 2 ^ 25 at hm; dsimp only; omega
        | some ad =>
            change 9 * pq.length + (9 * ad.length + 1) ≤ 2 * n + 64 * ℓ + 2 ^ 25 at hm
            dsimp only; omega

private theorem fig8ROutBound_arm2_fsPriv {ℓ w n q k iStar : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k ≤ q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (ps : FsPs Pt)
    (hps : let (_p, (_rk, (vs?, (vrTbl, (_γv, (_cur?, tc)))))) := ps
      tc ≤ k ∧ Fits w tc ∧ (∀ m, tc < m → vrTbl m = none) ∧
      (∀ ss, vs? = some ss → ss.2 ≤ fsCapNat + 2 * k) ∧
      (∀ ep ≤ tc, ∀ rck ri sk, vrTbl ep = some (rck, (ri, sk)) →
        Fits w ri ∧ ∀ e ∈ sk, Fits w e.1) ∧
      (∀ rs, vrTbl iStar = some rs →
        (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ fsAnsCap ℓ q n .cr ∨
          rs.2.2.length ≤ max (k * maxForwardJumps) ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps)) ∧
      ((List.range (tc + 1)).map fun ep =>
        if ep = iStar then 0 else
          match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ k * maxForwardJumps) :
    (∀ m > ps.2.2.2.2.2.2, ps.2.2.2.1 m = none) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some ps))) := by
  rcases ps with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
  obtain ⟨htcK, _, hAbove, hvs, hFitAll, hStar, hSkOther⟩ := hps
  refine ⟨hAbove, ?_⟩
  dsimp only [Fig8ROutBound]; rw [fig8SmRTSer_bits_arm2_some_eq]
  have hvsLen : (BitCodec.encode (vs?.map (fsSendStOfV (ℓ := ℓ) (Pt := Pt)))).length ≤ 381 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rw [Option.map_some, encode_option_some_len]; rcases ss with ⟨ck, idx⟩
        rw [encode_fsSendStOfV_len_eq]
        have hi60 : idx < 2 ^ 60 := lt_of_le_of_lt (hvs (ck, idx) rfl) (by dsimp only [fsCapNat]; omega)
        have := encode_nat_len_le_124 hi60; clear hi60; omega
  have hcka : (BitCodec.encode (ReductionDsl.ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by decide)
  have hcur : (BitCodec.encode cur?).length ≤ 513 := encode_opt_pt_len_le hPt cur?
  have htcLen : (BitCodec.encode tc).length ≤ 124 := encode_nat_len_le_124 (lt_of_le_of_lt htcK (by omega))
  let starCap : ℕ := 2 ^ 25 * (q + 3) + (645 + 645 * ((q + 1) * 25001 + 25000))
  have hRec192 : ∀ ep ≤ tc, ∀ rck ri sk, vrTbl ep = some (rck, (ri, sk)) →
      (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) (rck, (ri, sk)))).length ≤ 645 + sk.length * 645 := by
    intro ep hep rck ri sk hrs
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by omega) hw192
    obtain ⟨hriFit, hskFit⟩ := hFitAll ep hep rck ri sk hrs
    have hrec := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) (k := 192) rck ri sk
      (lt_of_lt_of_le hriFit hpow) (fun e he => lt_of_lt_of_le (hskFit e he) hpow)
    clear hpow hriFit hskFit; omega
  have hStarEnc : ∀ ep ≤ tc, ep = iStar → ∀ rs, vrTbl ep = some rs →
      (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ starCap := by
    intro ep hep heq rs hrs; rcases rs with ⟨rck, ri, sk⟩
    have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
    rcases hStar (rck, (ri, sk)) (heq ▸ hrs) with hcr | hlen
    · rw [show fsAnsCap ℓ q n .cr = 2 ^ 25 * (fsQ q + 1) from rfl] at hcr; clear hStar
      exact (hcr.trans (Nat.mul_le_mul_left _ (by omega))).trans (Nat.le_add_right _ _)
    · clear hStar; have hrec := hRec192 ep hep rck ri sk hrs
      have hmul : sk.length * 645 ≤ ((q + 1) * 25001 + 25000) * 645 :=
        Nat.mul_le_mul_right 645 (by dsimp only [maxForwardJumps] at hlen; omega)
      dsimp only [starCap]; omega
  have hVr : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map
      (Option.map (fsRecvStOfV (ℓ := ℓ) (Pt := Pt))))).length ≤
      1 + 647 * (tc + 1) + starCap + 645 * ((List.range (tc + 1)).map fun ep =>
        if ep = iStar then 0 else match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum := by
    rw [encode_optRecv_list_len_eq]
    have haux : ∀ ks : List ℕ, ks.Nodup → (∀ ep ∈ ks, ep ≤ tc) →
        (((ks.map vrTbl).map (Option.map (fsRecvStOfV (ℓ := ℓ) (Pt := Pt)))).map
            fun o => 1 + (BitCodec.encode o).length).sum ≤
          647 * ks.length + (if iStar ∈ ks then starCap else 0) + 645 * (ks.map fun ep =>
            if ep = iStar then 0 else match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum := by
      intro ks hnd hks; induction ks with
      | nil => simp
      | cons ep tl ih =>
          rw [List.nodup_cons] at hnd
          have htl := ih hnd.2 (fun x hx => hks x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
          by_cases hepS : ep = iStar
          · subst hepS; simp only [hnd.1, ↓reduceIte, true_or] at htl ⊢
            cases hk0 : vrTbl ep with
            | none => simp only [Option.map_none, encode_option_none_len]; omega
            | some rs =>
                simp only [Option.map_some, encode_option_some_len]
                have := hStarEnc ep (hks ep List.mem_cons_self) rfl rs hk0; omega
          · have hneq : (iStar = ep) = False := propext ⟨fun h => hepS h.symm, False.elim⟩
            simp only [hepS, ↓reduceIte, hneq, false_or]
            cases hk0 : vrTbl ep with
            | none => simp only [Option.map_none, encode_option_none_len]; omega
            | some rs =>
                rcases rs with ⟨rck, ri, sk⟩; simp only [Option.map_some, encode_option_some_len]
                have := hRec192 ep (hks ep List.mem_cons_self) rck ri sk hk0; omega
    have h := haux (List.range (tc + 1)) List.nodup_range (fun ep hep => by rw [List.mem_range] at hep; omega)
    rw [List.length_range] at h
    have hif : (if iStar ∈ List.range (tc + 1) then starCap else 0) ≤ starCap := by split <;> omega
    omega
  have hSkLe : ((List.range (tc + 1)).map fun ep =>
      if ep = iStar then 0 else
        match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ q * 25000 :=
    hSkOther.trans (by dsimp only [maxForwardJumps]; exact Nat.mul_le_mul_right 25000 hk)
  have htcQ : tc ≤ q := htcK.trans hk; dsimp only [starCap] at hVr; omega

public def FsTrPre {Pt : Type} [BitCodec Pt] [SampleableType Pt] (ℓ : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) : Prop :=
  optPtBitsLe 512 x.1.2 ∧ x.2.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.1.2.2.2 ≤ fsMCap ℓ

public def FsChPre {Pt : Type} [BitCodec Pt] [SampleableType Pt] (ℓ : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote) : Prop :=
  optPtBitsLe 512 x.1.2 ∧ x.2.1.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ fsMCap ℓ ∧
  x.2.2.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.2.1.2.2.2 ≤ fsMCap ℓ

public def FsDlIjPre {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) (x : FsHdr Pt × FsLct) : Prop :=
  optPtBitsLe 512 x.1.2 ∧ x.2.2.1.1.length ≤ fsWLen ℓ n

private theorem encode_hdr_len_le_901 {w : ℕ} {Pt : Type} [BitCodec Pt] (hw192 : w ≤ 192)
    (hdr : FsHdr Pt) (hep : Fits w hdr.1) (ht : optPtBitsLe 512 hdr.2) :
    (BitCodec.encode hdr).length ≤ 901 := by
  rcases hdr with ⟨ep, t?⟩; rw [encode_prod_length]
  have h1 := encode_nat_len_le_of_lt_pow (k := 192) (lt_of_lt_of_le hep (Nat.pow_le_pow_right (by omega) hw192))
  cases t? with
  | none => rw [encode_option_none_len]; omega
  | some p => rw [encode_option_some_len]; dsimp only [optPtBitsLe] at ht; omega

private theorem encode_msg_len_le {ℓ : ℕ} {Pt : Type} (m : FsMsg ℓ)
    (hpq : m.1.2.1.length ≤ fsMCap ℓ) (had : optBytesLen m.1.2.2.2 ≤ fsMCap ℓ) :
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ 18 * fsMCap ℓ + 8 * ℓ + 300 := by
  rcases m with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
  dsimp only at hpq had; rw [encode_prod_length, encode_lpubOfV_len_eq, encode_plain_len]
  cases ad? <;> dsimp only [optBytesLen] at had ⊢ <;> omega

private theorem encode_lct_len_le {ℓ w n : ℕ} {Pt : Type} (hw192 : w ≤ 192)
    (ct : FsLct) (hidx : Fits w ct.1) (hwsc : ct.2.1.1.length ≤ fsWLen ℓ n) :
    (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) ct)).length ≤ 9 * fsWLen ℓ n + 710 := by
  rcases ct with ⟨idx, ⟨⟨raw, tag⟩, salt⟩⟩
  dsimp only at hidx hwsc; rw [encode_lctOfV_len_eq]
  have h1 := encode_nat_len_le_of_lt_pow (k := 192) (lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by omega) hw192))
  omega

private theorem trCh_ans_post {ℓ : ℕ} {Pt : Type} (ct : FsLct) (h1 : ct.1 < fsCapNat + 1)
    (hlen : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ 48 * ℓ + 2 ^ 25) :
    ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ := by
  rcases ct with ⟨idx, ⟨⟨raw, tag⟩, salt⟩⟩
  rw [encode_option_some_len, encode_lctOfV_len_eq] at hlen
  dsimp only [fsTrRawCap] at hlen ⊢; exact ⟨by omega, by omega⟩

private theorem dlIj_ans_post {ℓ n : ℕ} {Pt : Type} (idx : ℕ) (m : FsMsg ℓ)
    (hlen : (true :: true :: (BitCodec.encode idx ++
        (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1) ++ BitCodec.encode m.2)))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25) : FsChalMsgOK ℓ n m := by
  rcases m with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
  rw [List.length_cons, List.length_cons, List.length_append, List.length_cons,
    List.length_append, encode_lpubOfV_len_eq, encode_plain_len] at hlen
  cases ad? <;> (simp only [FsChalMsgOK] at hlen ⊢; omega)

/-! ## §2. `ExtEpochVp` / `ExtEpochEs` Preservation via `AutoSessFig8FsDynQDomBase.GPost` -/

public section

@[expose] def ExtEpochVp {Pt : Type} (i : ℕ) (v : FsVp 0 Pt) : Prop :=
  ∀ ep, v.2.2.2.1 ep = some none → ep = i

@[expose] def ExtEpochEs {ℓ : ℕ} {Pt : Type} (i : ℕ) (es : FsEs ℓ Pt) : Prop :=
  ExtEpochVp i es.1.1.1 ∧ ExtEpochVp i es.1.1.2

@[expose] def FsCacheExtInv {Pt : Type} (i : ℕ) (h : FsHs 0 Pt) : Prop :=
  ∀ ep tMsg σ kv isExt, h.1 ep = some (tMsg, (σ, (kv, isExt))) → isExt = true → ep = i

theorem fsCacheExtInv_of_fsHsInv {qep k i trRawCap ptCap natCap B0 crBits : ℕ}
    {Pt : Type} [BitCodec Pt] {h : FsHs 0 Pt}
    (hh : FsHsInv qep k i trRawCap ptCap natCap B0 crBits h) : FsCacheExtInv i h :=
  fun ep tMsg σ kv isExt hc => (hh.1 ep tMsg σ kv isExt hc).2

end

private theorem extEpochVp_vpMk_tset {i t0 : ℕ} {Pt : Type} {idB : Bool} {σ' : BitVec 256}
    {vS : Option (Option FsSS)} {vR : ℕ → Option (Option FsRS)} {γ' : FsΓ Pt} {tc : Option Pt}
    {rsv : Option FsRS} (hv : ∀ ep, vR ep = some none → ep = i) (hr : rsv = none → t0 = i) :
    ExtEpochVp i (idB, σ', vS, (fun ep => if ep = t0 then some rsv else vR ep), γ', tc, t0) := by
  intro ep hep; dsimp only at hep
  by_cases h : ep = t0
  · subst h; simp only [↓reduceIte, Option.some.injEq] at hep; exact hr hep
  · simp only [h, ↓reduceIte] at hep; exact hv ep hep

private theorem pSet_extEpoch {i : ℕ} {Pt : Type} {p : Bool} {vA vB st' : FsVp 0 Pt}
    (hAB : ExtEpochVp i vA ∧ ExtEpochVp i vB) (hst : ExtEpochVp i st') :
    let pair' := if p = true then (vA, st') else (st', vB)
    ExtEpochVp i pair'.1 ∧ ExtEpochVp i pair'.2 := by
  cases p; exact ⟨hst, hAB.2⟩; exact ⟨hAB.1, hst⟩

private theorem pGet_extEpoch {i : ℕ} {Pt : Type} {p : Bool} {vA vB : FsVp 0 Pt}
    (hAB : ExtEpochVp i vA ∧ ExtEpochVp i vB) : ExtEpochVp i (if p = true then vB else vA) := by
  cases p; exact hAB.1; exact hAB.2

section AbstractCgsFst

variable {KC Γc CCoins T I_s KR RSt K_s SS RS M_m E : Type} {S₂ : Sig}
  {O₁ : Ops (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E)} {O₂ : Ops S₂}
  {ι : Type} {W : OracleSpec ι}
  {I₁ : Iface (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E) W} {I₂ : Iface S₂ W}
  {auxT : Ty S₂} {M : PureAuxBundle (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E)
    S₂ O₁ O₂ I₁ I₂ auxT}
  {vpT : Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E)}

private theorem cEpMgmtE_eval_fst {Δ qep : ℕ} {Γ}
    (s : Expr O₁ Γ (cGsTy vpT)) (p bad : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ))
    {g' : (mapTy M.fSort (cGsTy vpT)).denote}
    (hg : (compilePureAuxExpr M (cEpMgmtE Δ qep s p bad)).eval ρ = some g') :
    g'.1 = ((compilePureAuxExpr M s).eval ρ).1 := by
  have hlet : ∀ {Γ' a b} (e : Expr O₁ Γ' a) (body : Expr O₁ (a :: Γ') b)
      (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.letE e body)).eval ρ' =
        (compilePureAuxExpr M body).eval (.cons ((compilePureAuxExpr M e).eval ρ') ρ') :=
    fun _ _ _ => rfl
  have hite : ∀ {Γ' a} (c : Expr O₁ Γ' .bool) (t e : Expr O₁ Γ' a)
      (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.ite c t e)).eval ρ' =
        if (compilePureAuxExpr M c).eval ρ' then (compilePureAuxExpr M t).eval ρ'
        else (compilePureAuxExpr M e).eval ρ' := fun _ _ _ _ => rfl
  have hsome : ∀ {Γ' a} (e : Expr O₁ Γ' a) (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.some e)).eval ρ' = some ((compilePureAuxExpr M e).eval ρ') :=
    fun _ _ => rfl
  have hnone : ∀ {Γ' a} (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.none : Expr O₁ Γ' (.opt a))).eval ρ' = none := fun _ => rfl
  unfold cEpMgmtE at hg; rw [hlet, hite] at hg; split at hg
  · rw [hite] at hg; split at hg
    · rw [hnone] at hg; cases hg
    · rw [hlet, hsome] at hg; injection hg with hg; subst hg
      change ((compilePureAuxExpr M (.ite _ (cLeakE _ _) _)).eval _).1 = _
      rw [hite]; split <;> rfl
  · rw [hite] at hg; split at hg
    · rw [hnone] at hg; cases hg
    · rw [hsome] at hg; injection hg with hg; subst hg; rfl

private theorem cAfterCorrE_eval_fst {L : ℕ} {Γ}
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cAfterCorrE L s p)).eval ρ).1 = ((compilePureAuxExpr M s).eval ρ).1 := by
  have hlet : ∀ {Γ' a b} (e : Expr O₁ Γ' a) (body : Expr O₁ (a :: Γ') b)
      (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.letE e body)).eval ρ' =
        (compilePureAuxExpr M body).eval (.cons ((compilePureAuxExpr M e).eval ρ') ρ') :=
    fun _ _ _ => rfl
  have hmk : ∀ {Γ'} (st : Expr O₁ Γ' (.prod vpT vpT)) b win ep idx tL tr ch co ma lk cr
      (ρ' : Env (mapCtx M.fSort auxT Γ')),
      ((compilePureAuxExpr M (cGsMk st b win ep idx tL tr ch co ma lk cr)).eval ρ').1 =
        (compilePureAuxExpr M st).eval ρ' := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  unfold cAfterCorrE; rw [hlet, hmk]
  change ((compilePureAuxExpr M (cLeakE _ _)).eval _).1 = _
  unfold cLeakE; rw [hlet, hmk]; exact hmk ..

private theorem cAcceptE_eval_fst {L : ℕ} {Γ}
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT) (pos : Expr O₁ Γ posTy)
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).1 =
      if (compilePureAuxExpr M p).eval ρ = true then (((compilePureAuxExpr M s).eval ρ).1.1, (compilePureAuxExpr M st').eval ρ)
      else ((compilePureAuxExpr M st').eval ρ, ((compilePureAuxExpr M s).eval ρ).1.2) := rfl

private theorem cRecordE_eval_fst {L Δ : ℕ} {Γ}
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (r : Expr O₁ Γ cRecTy) (isChall : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cRecordE L Δ s p st' r isChall)).eval ρ).1 =
      if (compilePureAuxExpr M p).eval ρ = true then (((compilePureAuxExpr M s).eval ρ).1.1, (compilePureAuxExpr M st').eval ρ)
      else ((compilePureAuxExpr M st').eval ρ, ((compilePureAuxExpr M s).eval ρ).1.2) := rfl

private theorem cGsSetStP_eval_fst {Γ}
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cGsSetStP s p st')).eval ρ).1 =
      if (compilePureAuxExpr M p).eval ρ = true then (((compilePureAuxExpr M s).eval ρ).1.1, (compilePureAuxExpr M st').eval ρ)
      else ((compilePureAuxExpr M st').eval ρ, ((compilePureAuxExpr M s).eval ρ).1.2) := rfl

end AbstractCgsFst

section FsExtEpochProofs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ} {hw0 : 0 < w}
  {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}

local notation "OO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "II" =>
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "MB" => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation:max "FsEnv" G:arg => Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) G)
local notation:max "FMapD" t:arg => Ty.denote (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t)
local notation:max "gpE" P:arg e:arg Q:arg =>
  GPostFlip (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MB e)) A P Q
local notation:max "gpC" P:arg c:arg Q:arg =>
  GPostFlip (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxComp MB c)) A P Q

private theorem gNoOp {Γ t} {P : FsEnv Γ → Prop} {Q : FsEnv Γ → FMapD t → Prop}
    (e : Expr OO Γ t) (hno : exprHasNoOps e = true)
    (hpost : ∀ ρ, P ρ → Q ρ ((compilePureAuxExpr MB e).eval ρ)) : gpE P e Q :=
  GPost.liftReE_qFree _ (liftQFree_of_hasNoOps (W := FsG Pt ℓ) C K Dh encPt encT decT lam _
    (compilePureAuxExpr_hasNoOps MB e hno)) hpost

private theorem gRet {Γ t} {P : FsEnv Γ → Prop} {Q : FsEnv Γ → FMapD t → Prop}
    (e : Expr OO Γ t) (hno : exprHasNoOps e = true)
    (hpost : ∀ ρ, P ρ → Q ρ ((compilePureAuxExpr MB e).eval ρ)) : gpC P (.ret e) Q :=
  gNoOp e hno hpost

private theorem gLet {Γ a b} {P : FsEnv Γ → Prop} (e : Expr OO Γ a)
    (Qa : FsEnv Γ → FMapD a → Prop) {Qb : FsEnv Γ → FMapD b → Prop}
    {k : Comp OO II (a :: Γ) b} (hno : exprHasNoOps e = true)
    (he : ∀ ρ, P ρ → Qa ρ ((compilePureAuxExpr MB e).eval ρ))
    (hk : gpC (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y)) : gpC P (.bind (.ret e) k) Qb :=
  GPost.liftReC_bind (gNoOp e hno he) hk

private theorem gOpt {Γ a t} {P : FsEnv Γ → Prop}
    {Qa : FsEnv Γ → FMapD a → Prop} {Q : FsEnv Γ → FMapD t → Prop}
    {e : Expr OO Γ (.opt a)} {cn : Comp OO II Γ t} {cs : Comp OO II (a :: Γ) t}
    (hno : exprHasNoOps e = true)
    (hSome : ∀ ρ x, P ρ → (compilePureAuxExpr MB e).eval ρ = some x → Qa ρ x)
    (hn : gpC (fun ρ => P ρ ∧ (compilePureAuxExpr MB e).eval ρ = none) cn Q)
    (hs : gpC (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) cs
      (fun ρ' y => Q (envTl ρ') y)) : gpC P (.caseOpt e cn cs) Q :=
  GPost.liftReC_caseOpt_qFree (liftQFree_of_hasNoOps (W := FsG Pt ℓ) C K Dh encPt encT decT lam _
    (compilePureAuxExpr_hasNoOps MB e hno)) hSome hn hs

private theorem gOpt2 {Γ a t} {P : FsEnv Γ → Prop}
    {Qa : FsEnv Γ → FMapD a → Prop} {Q : FsEnv Γ → FMapD t → Prop}
    {e : Expr OO Γ (.opt (.opt a))} {n1 : Comp OO II Γ t} {n2 : Comp OO II (.opt a :: Γ) t}
    {s2 : Comp OO II (a :: .opt a :: Γ) t} (hno : exprHasNoOps e = true)
    (hSome2 : ∀ ρ x, P ρ → (compilePureAuxExpr MB e).eval ρ = some (some x) → Qa ρ x)
    (hn1 : gpC P n1 Q)
    (hn2 : gpC (fun ρ' : FsEnv (.opt a :: Γ) => P (envTl ρ')) n2 (fun ρ' y => Q (envTl ρ') y))
    (hs2 : gpC (fun ρ'' : FsEnv (a :: .opt a :: Γ) =>
        P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd ρ'')) s2
      (fun ρ'' y => Q (envTl (envTl ρ'')) y)) :
    gpC P (.caseOpt e n1 (.caseOpt (.var .zero) n2 s2)) Q :=
  GPost.liftReC_caseOpt2_v0 (liftQFree_of_hasNoOps (W := FsG Pt ℓ) C K Dh encPt encT decT lam _
    (compilePureAuxExpr_hasNoOps MB e hno)) hSome2 hn1 hn2 hs2

private theorem gSum {Γ a b t} {P : FsEnv Γ → Prop} {Q : FsEnv Γ → FMapD t → Prop}
    (e : Expr OO Γ (.sum a b)) {cl : Comp OO II (a :: Γ) t} {cr : Comp OO II (b :: Γ) t}
    (hno : exprHasNoOps e = true)
    (hl : gpC (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ')) cl (fun ρ' z => Q (envTl ρ') z))
    (hr : gpC (fun ρ' : FsEnv (b :: Γ) => P (envTl ρ')) cr (fun ρ' z => Q (envTl ρ') z)) :
    gpC P (.caseSum e cl cr) Q :=
  GPost.liftReC_caseSum_qFree (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    (liftQFree_of_hasNoOps (W := FsG Pt ℓ) C K Dh encPt encT decT lam _ (compilePureAuxExpr_hasNoOps MB e hno))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (hl.conseq (fun _ h => h.1) (fun _ _ _ h => h)) (hr.conseq (fun _ h => h.1) (fun _ _ _ h => h))

private theorem gBindSnd {Γ ta tb tc} {P : FsEnv Γ → Prop} {Q : FsEnv Γ → FMapD tb → Prop}
    {c : Comp OO II Γ (.prod ta tb)} {f : Expr OO (.prod ta tb :: Γ) tc}
    (hno : exprHasNoOps f = true) (hc : gpC P c (fun ρ y => Q ρ y.2)) :
    gpC P (.bind c (.ret (.pair f (.snd .v0)))) (fun ρ y => Q ρ y.2) :=
  GPost.liftReC_bind hc (gRet _ (by change (exprHasNoOps f && true) = true; rw [hno]; rfl)
    fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hp.2)

set_option linter.unusedSectionVars false in
private theorem extEpochVp_vpSetVR_tset {Γ} (s : Expr OO Γ (FsVpSrcTy ℓ Pt)) (epE : Expr OO Γ .nat)
    (valE : Expr OO Γ (.opt (.base CKASort.rs))) (ρ : FsEnv Γ) {i : ℕ}
    (hs : ExtEpochVp i ((compilePureAuxExpr MB s).eval ρ))
    (hval : (compilePureAuxExpr MB valE).eval ρ = none → (compilePureAuxExpr MB epE).eval ρ = i) :
    ExtEpochVp i ((compilePureAuxExpr MB (vpSetVR s (.tset (vpVR s) epE (.some valE)))).eval ρ) := by
  intro ep hep
  change (if ep = (compilePureAuxExpr MB epE).eval ρ then some ((compilePureAuxExpr MB valE).eval ρ)
    else ((compilePureAuxExpr MB s).eval ρ).2.2.2.1 ep) = some none at hep
  by_cases h : ep = (compilePureAuxExpr MB epE).eval ρ
  · subst h; simp only [↓reduceIte, Option.some.injEq] at hep; exact hval hep
  · simp only [h, ↓reduceIte] at hep; exact hs ep hep

private theorem pair_esSetG_ite_setWin_gp {Γ ta} {P : FsEnv Γ → Prop}
    (ans : Expr OO Γ ta) (es : Expr OO Γ (FsEsSrcTy ℓ Pt)) (cond : Expr OO Γ .bool)
    (g : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))) (i : ℕ) (hg : exprHasNoOps g = true)
    (hP : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB g).eval ρ).1.1 ∧
                     ExtEpochVp i ((compilePureAuxExpr MB g).eval ρ).1.2) :
    gpC P (.ret (.pair ans (esSetG es (.ite cond (cGsSetWin g (.bool true)) g))))
      (fun _ y => ExtEpochEs i y.2) :=
  (GPost.liftReE_pair GPost.trivial
    (GPost.liftReE_letE
      (GPost.liftReE_pair GPost.trivial
        (GPost.liftReE_ite (Post := fun _ (x : FsCGs ℓ Pt) => ExtEpochVp i x.1.1 ∧ ExtEpochVp i x.1.2)
          GPost.trivial
          (gNoOp (cGsSetWin g (.bool true))
            (by simp only [cGsSetWin, cGsMk, cGsSt, cGsB, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
              cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, Expr.v0, exprHasNoOps, hg, Bool.and_self])
            fun ρ hp => hP ρ hp.1)
          (gNoOp g hg fun ρ hp => hP ρ hp.1)))
      (gNoOp _ rfl fun ρ' hp' => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.2.2))).conseq
    (fun _ h => h) (fun _ _ _ h => h.2)

private theorem fsStartRecvC_priv_extEpoch_gp (L : ℕ) (tL : Option ℕ) (i j : ℕ)
    {Γ} {P : FsEnv Γ → Prop} {Qt : FsEnv Γ → ℕ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {tE : Expr OO Γ .nat} {γE : Expr OO Γ (.base CKASort.γ)}
    {σE : Expr OO Γ (.base CKASort.sig)} {tnE : Expr OO Γ (.base CKASort.t)}
    (hh : ∀ ρ, P ρ → FsCacheExtInv i ((compilePureAuxExpr MB hE).eval ρ))
    (ht : ∀ ρ, P ρ → Qt ρ ((compilePureAuxExpr MB tE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair tE (.pair γE (.pair σE tnE)))) = true) :
    gpC P (fsStartRecvC L ⟨false, tL, i⟩ j hE ctxE pE tE γE σE tnE)
      (fun ρ (y : Option (Option (FsΓ Pt × BitVec 256 × Option FsRS)) × FsHs ℓ Pt) =>
        ∃ t0, Qt ρ t0 ∧ ∀ γ' σ' rsv, y.1 = some (some (γ', (σ', rsv))) → rsv = none → t0 = i) := by
  dsimp only [fsStartRecvC]
  let argT : Ty (FsSig ℓ Pt) :=
    .prod (FsHsSrcTy ℓ Pt) (.prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.base CKASort.t))))
  refine gLet (.pair hE (.pair tE (.pair γE (.pair σE tnE))))
    (fun ρ x => FsCacheExtInv i x.1 ∧ Qt ρ x.2.1) hnoArg (fun ρ hp => ⟨hh ρ hp, ht ρ hp⟩) ?_
  have hHon : gpE (fun ρ1 : FsEnv (argT :: Γ) => P (envTl ρ1) ∧ FsCacheExtInv i (envHd ρ1).1 ∧ Qt (envTl ρ1) (envHd ρ1).2.1)
      (.caseOpt (.tget (fsHsCache (.fst (.var .zero))) (.fst (.snd (.var .zero))))
        (.none : Expr OO _ (.opt (.prod (.base CKASort.sig) (.prod (.base CKASort.k) .bool))))
        (.ite (.op (O := OO) CKAOp.eqT (.pair (.fst (.var .zero)) (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))
          (.some (.snd (.var .zero))) (.none : Expr OO _ (.opt (.prod (.base CKASort.sig) (.prod (.base CKASort.k) .bool))))))
      (fun ρ1 o => ∀ σc kv ext, o = some (σc, (kv, ext)) → ext = true → (envHd ρ1).2.1 = i) :=
    GPost.liftReE_caseOpt
      (Qa := fun (ρ1 : FsEnv (argT :: Γ)) (ce : Pt × BitVec 256 × BitVec 256 × Bool) => ce.2.2.2 = true → (envHd ρ1).2.1 = i)
      (gNoOp _ rfl fun _ _ => rfl)
      (fun ρ1 ce hp1 heq hex => by rcases ρ1 with _ | ⟨x1, _⟩; exact hp1.2.1 x1.2.1 ce.1 ce.2.1 ce.2.2.1 ce.2.2.2 heq hex)
      (gNoOp _ rfl fun _ _ _ _ _ hs => by cases hs)
      (GPost.liftReE_ite GPost.trivial
        (gNoOp _ rfl fun ρ2 hp2 _ _ _ hs => by rcases ρ2 with _ | ⟨⟨_, _, _, _⟩, _ | ⟨_, _⟩⟩; cases hs; exact hp2.1.2)
        (gNoOp _ rfl fun _ _ _ _ _ hs => by cases hs))
  refine GPost.liftReC_caseOpt hHon
    (Qa := fun (ρ1 : FsEnv (argT :: Γ)) (er : BitVec 256 × BitVec 256 × Bool) => er.2.2 = true → (envHd ρ1).2.1 = i)
    (fun _ ⟨_, _, _⟩ _ h => h _ _ _ rfl)
    (GPost.liftReC_ite (gNoOp _ rfl fun _ _ => rfl)
      (GPost.trivial.conseq (fun _ h => h) (fun _ _ hp _ => Bool.noConfusion hp.2))
      (gRet _ rfl fun ρ1 hp1 => ⟨(envHd ρ1).2.1, hp1.1.1.2.2, fun _ _ _ hs => by cases hs⟩)) ?_
  have hRsv : gpE
      (fun ρ2 : FsEnv ((.prod (.base CKASort.sig) (.prod (.base CKASort.k) .bool)) :: argT :: Γ) =>
        (P (envTl (envTl ρ2)) ∧ FsCacheExtInv i (envHd (envTl ρ2)).1 ∧
          Qt (envTl (envTl ρ2)) (envHd (envTl ρ2)).2.1) ∧ ((envHd ρ2).2.2 = true → (envHd (envTl ρ2)).2.1 = i))
      (.ite (.snd (.snd (.var .zero))) (.none : Expr OO _ (.opt (.base CKASort.rs)))
        (.some (.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.var .zero))))))
      (fun ρ2 (rsv : Option FsRS) => rsv = none → (envHd (envTl ρ2)).2.1 = i) :=
    GPost.liftReE_ite (gNoOp _ rfl fun _ _ => rfl)
      (gNoOp _ rfl fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨⟨_, _, _⟩, _⟩; exact hp2.1.2 hp2.2)
      ((GPost.liftReE_some GPost.trivial).conseq (fun _ h => h) fun _ _ _ ⟨_, hr, _⟩ hn => by rw [hr] at hn; cases hn)
  exact (GPost.liftReE_pair (GPost.liftReE_some (GPost.liftReE_some
    (GPost.liftReE_pair GPost.trivial (GPost.liftReE_pair GPost.trivial hRsv)))) GPost.trivial).conseq
    (fun _ h => h) fun ρ2 y hp2 ⟨⟨_, hy1, ⟨_, ho1, _, _, hrsv⟩⟩, _⟩ =>
      ⟨(envHd (envTl ρ2)).2.1, hp2.1.2.2, fun _ _ rsv hs hr => by rw [hy1, ho1] at hs; cases hs; exact hrsv hr⟩

private theorem fsFsRecvC_extEpoch_gp (L B : ℕ) {Γ} {P : FsEnv Γ → Prop} {Qrsv : FsEnv Γ → Option FsRS → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {tE : Expr OO Γ .nat} {rsvE : Expr OO Γ (.opt (.base CKASort.rs))}
    {hdrE : Expr OO Γ (FsHdrSrcTy ℓ Pt)} {eE : Expr OO Γ (.base CKASort.ct)} {recE : Expr OO Γ (.opt cRecTy)}
    (hrsv : ∀ ρ, P ρ → Qrsv ρ ((compilePureAuxExpr MB rsvE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair rsvE (.pair hdrE (.pair eE recE)))) = true) :
    gpC P (fsFsRecvC L B hE ctxE pE tE rsvE hdrE eE recE)
      (fun ρ (y : Option (Option (Option FsRS × ℕ × FsMsg ℓ)) × FsHs ℓ Pt) =>
        ∃ rsv0, Qrsv ρ rsv0 ∧ ∀ rsv' idx m, y.1 = some (some (rsv', (idx, m))) → rsv' = none → rsv0 = none) := by
  dsimp only [fsFsRecvC]
  let argT : Ty (FsSig ℓ Pt) :=
    .prod (FsHsSrcTy ℓ Pt) (.prod (.opt (.base CKASort.rs)) (.prod (FsHdrSrcTy ℓ Pt) (.prod (.base CKASort.ct) (.opt cRecTy))))
  refine gLet (.pair hE (.pair rsvE (.pair hdrE (.pair eE recE)))) (fun ρ x => Qrsv ρ x.2.1) hnoArg hrsv ?_
  exact gOpt (Qa := fun (ρ1 : FsEnv (argT :: Γ)) rs => Qrsv (envTl ρ1) (some rs)) rfl
    (fun ρ1 rs hp1 heq => by rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩; exact heq ▸ hp1.2)
    (GPost.trivial.conseq (fun _ h => h) fun ρ1 _ ⟨⟨_, hqr⟩, hnone⟩ _ => by
      rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩; exact ⟨none, hnone ▸ hqr, fun _ _ _ _ _ => rfl⟩)
    (GPost.liftReC_caseOpt_triv
      (gRet _ rfl fun ρ2 hp2 => ⟨some (envHd ρ2), hp2.2, fun _ _ _ hs => by cases hs⟩)
      (gRet _ rfl fun ρ3 hp3 => by
        rcases ρ3 with _ | ⟨⟨_, _, _⟩, _ | ⟨rs0, _⟩⟩; exact ⟨some rs0, hp3.2, fun _ _ _ hs hn => by cases hs; cases hn⟩))

private theorem vSendStep1C_extEpoch_gp (L B Δcka : ℕ) (mo : Mode) (i j : ℕ) {Γ} {P : FsEnv Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {sE : Expr OO Γ (FsVpSrcTy ℓ Pt)} {rE : Expr OO Γ (.opt (.base CKASort.ccoins))}
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair ctxE (.pair pE (.pair sE rE)))) = true) :
    gpC P (vSendStep1C (hooksFSC L B Δcka mo j) hE ctxE pE sE rE)
      (fun _ (y : Option (FsVp ℓ Pt) × FsHs ℓ Pt) => ∀ s1, y.1 = some s1 → ExtEpochVp i s1) := by
  dsimp only [vSendStep1C, hooksFSC]
  refine gLet (.pair hE (.pair ctxE (.pair pE (.pair sE rE)))) (fun _ x => ExtEpochVp i x.2.2.2.1) hnoArg hs ?_
  exact GPost.liftReC_ite_triv
    (GPost.liftReC_bind GPost.trivial
      (GPost.liftReC_caseOpt_triv (gRet _ rfl fun _ _ _ hs1 => by cases hs1)
        (gRet _ rfl fun ρ3 hp3 _ hs1 => by rcases ρ3 with _ | ⟨⟨_, _, _, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; cases hs1; exact hp3.1.2)))
    (gRet _ rfl fun ρ1 hp1 _ hs1 => by rcases ρ1 with _ | ⟨_, _⟩; cases hs1; exact hp1.2)

private theorem vSendC_extEpoch_gp (L B Δcka : ℕ) (mo : Mode) (i j : ℕ) {Γ} {P : FsEnv Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {sE : Expr OO Γ (FsVpSrcTy ℓ Pt)} {mE : Expr OO Γ (.base CKASort.msg)}
    {pairE : Expr OO Γ (.opt (.prod (.base CKASort.msg) (.base CKASort.msg)))}
    {rE : Expr OO Γ (.opt (.base CKASort.ccoins))}
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair pairE rE)))))) = true) :
    gpC P (vSendC (hooksFSC L B Δcka mo j) hE ctxE pE sE mE pairE rE)
      (fun _ (y : Option (FsVp ℓ Pt × FsHdrCt Pt) × FsHs ℓ Pt) => ∀ st' ct, y.1 = some (st', ct) → ExtEpochVp i st') := by
  dsimp only [vSendC]
  refine gLet (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair pairE rE))))))
    (fun _ x => ExtEpochVp i x.2.2.2.1) hnoArg hs ?_
  refine GPost.liftReC_bind
    (vSendStep1C_extEpoch_gp L B Δcka mo i j (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2) rfl) ?_
  exact gOpt (Qa := fun _ (s1 : FsVp ℓ Pt) => ExtEpochVp i s1) rfl
    (fun ρ2 s1 hp2 heq => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 s1 heq)
    (gRet _ rfl fun _ _ _ _ hs1 => by cases hs1)
    (GPost.liftReC_caseOpt_triv
      ((GPost.liftReE_pair (GPost.liftReE_some (GPost.liftReE_pair (gNoOp (.var .zero) rfl fun _ _ => rfl) GPost.trivial)) GPost.trivial).conseq
        (fun _ h => h) fun ρ3 _ hp3 ⟨⟨_, hsome, hst0, _⟩, _⟩ _ _ hst => by
          rcases ρ3 with _ | ⟨_, _⟩; rw [hsome] at hst; cases hst
          dsimp only [compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux, Expr.eval, Env.get] at hst0
          exact hst0 ▸ hp3.2)
      (GPost.liftReC_bind GPost.trivial
        (GPost.liftReC_caseOpt_triv (gRet _ rfl fun _ _ _ _ hst => by cases hst)
          (gRet _ rfl fun ρ6 hp6 _ _ hst => by rcases ρ6 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; cases hst; exact hp6.1.2))))

private theorem vRecvStep1C_extEpoch_gp (L B Δcka : ℕ) (tL : Option ℕ) (i j : ℕ) {Γ} {P : FsEnv Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {sE : Expr OO Γ (FsVpSrcTy ℓ Pt)} {cE : Expr OO Γ (FsHdrCtSrcTy ℓ Pt)}
    (hh : ∀ ρ, P ρ → FsCacheExtInv i ((compilePureAuxExpr MB hE).eval ρ))
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair ctxE (.pair pE (.pair sE cE)))) = true) :
    gpC P (vRecvStep1C (hooksFSC L B Δcka ⟨false, tL, i⟩ j) hE ctxE pE sE cE)
      (fun _ (y : Option (Option (FsVp ℓ Pt)) × FsHs ℓ Pt) => ∀ s1, y.1 = some (some s1) → ExtEpochVp i s1) := by
  dsimp only [vRecvStep1C, hooksFSC]
  let argT : Ty (FsSig ℓ Pt) :=
    .prod (FsHsSrcTy ℓ Pt) (.prod (cGsTy (FsVpSrcTy ℓ Pt)) (.prod .bool (.prod (FsVpSrcTy ℓ Pt) (FsHdrCtSrcTy ℓ Pt))))
  refine gLet (.pair hE (.pair ctxE (.pair pE (.pair sE cE))))
    (fun _ x => FsCacheExtInv i x.1 ∧ ExtEpochVp i x.2.2.2.1) hnoArg (fun ρ hp => ⟨hh ρ hp, hs ρ hp⟩) ?_
  refine GPost.liftReC_ite_triv ?_ (gRet _ rfl fun ρ1 hp1 _ hs1 => by rcases ρ1 with _ | ⟨_, _⟩; cases hs1; exact hp1.2.2)
  refine GPost.liftReC_caseOpt_triv (gRet _ rfl fun _ _ _ hs1 => by cases hs1) ?_
  refine GPost.liftReC_bind
    (fsStartRecvC_priv_extEpoch_gp L tL i j
      (Qt := fun (ρ2 : FsEnv (.base CKASort.t :: argT :: Γ)) t0 => t0 = (envHd (envTl ρ2)).2.2.2.2.1.1)
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp2.2.1)
      (fun ρ2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl) rfl) ?_
  exact gOpt2 (Qa := fun (ρ3 : FsEnv (_ :: .base CKASort.t :: argT :: Γ)) (x : FsΓ Pt × BitVec 256 × Option FsRS) =>
      x.2.2 = none → (envHd (envTl (envTl ρ3))).2.2.2.2.1.1 = i) rfl
    (fun ρ3 x hp3 heq => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; obtain ⟨_, ht0, hr⟩ := hp3.2; exact ht0 ▸ hr x.1 x.2.1 x.2.2 heq)
    (gRet _ rfl fun _ _ _ hs1 => by cases hs1) (gRet _ rfl fun _ _ _ hs1 => by cases hs1)
    (gRet _ rfl fun ρ5 hp5 _ hs1 => by
      rcases ρ5 with _ | ⟨⟨_, _, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
      cases hs1; exact extEpochVp_vpMk_tset hp5.1.1.2.2 hp5.2)

private theorem vRecvC_extEpoch_gp (L B Δcka : ℕ) (tL : Option ℕ) (i j : ℕ) {Γ} {P : FsEnv Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {sE : Expr OO Γ (FsVpSrcTy ℓ Pt)} {cE : Expr OO Γ (FsHdrCtSrcTy ℓ Pt)}
    {recE : Expr OO Γ (.opt cRecTy)}
    (hh : ∀ ρ, P ρ → FsCacheExtInv i ((compilePureAuxExpr MB hE).eval ρ))
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))) = true) :
    gpC P (vRecvC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) hE ctxE pE sE cE recE)
      (fun _ (y : Option (Option (FsVp ℓ Pt × ℕ × ℕ × FsMsg ℓ)) × FsHs ℓ Pt) =>
        ∀ s2 t0 idx mOut, y.1 = some (some (s2, (t0, (idx, mOut)))) → ExtEpochVp i s2) := by
  dsimp only [vRecvC, hooksFSC]
  let argT : Ty (FsSig ℓ Pt) :=
    .prod (FsHsSrcTy ℓ Pt) (.prod (cGsTy (FsVpSrcTy ℓ Pt)) (.prod .bool (.prod (FsVpSrcTy ℓ Pt)
      (.prod (FsHdrCtSrcTy ℓ Pt) (.opt cRecTy)))))
  refine gLet (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE)))))
    (fun _ x => FsCacheExtInv i x.1 ∧ ExtEpochVp i x.2.2.2.1) hnoArg (fun ρ hp => ⟨hh ρ hp, hs ρ hp⟩) ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2) ?_
  refine GPost.liftReC_bind
    (vRecvStep1C_extEpoch_gp L B Δcka tL i j
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2.1)
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2.2) rfl) ?_
  refine gOpt2 (Qa := fun _ (s1 : FsVp ℓ Pt) => ExtEpochVp i s1) rfl
    (fun ρ2 s1 hp2 heq => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 s1 heq)
    (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2) (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2) ?_
  refine gOpt (Qa := fun (ρ4 : FsEnv (_ :: _ :: _ :: argT :: Γ)) (rsv0 : Option FsRS) =>
      rsv0 = none → (envHd (envTl (envTl (envTl ρ4)))).2.2.2.2.1.1.1 = i) rfl
    (fun ρ4 rsv0 hp4 heq hr0 => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩; exact hp4.2 x.2.2.2.2.1.1.1 (hr0 ▸ heq))
    (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2) ?_
  exact GPost.liftReC_bind
    (fsFsRecvC_extEpoch_gp L B (Qrsv := fun (ρ5 : FsEnv (.opt (.base CKASort.rs) :: _ :: _ :: _ :: argT :: Γ)) r => r = envHd ρ5)
      (fun ρ5 _ => by rcases ρ5 with _ | ⟨_, _⟩; rfl) rfl)
    (gOpt2 (Qa := fun (ρ6 : FsEnv (_ :: _ :: _ :: _ :: _ :: argT :: Γ)) (x : Option FsRS × ℕ × FsMsg ℓ) =>
        x.1 = none → (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2.2.2.2.1.1.1 = i) rfl
      (fun ρ6 x hp6 heq hv' => by rcases ρ6 with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨_, hr0, hr⟩ := hp6.2; exact hp6.1.2 (hr0 ▸ hr x.1 x.2.1 x.2.2 heq hv'))
      (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2) (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2)
      (gRet _ rfl fun ρ8 hp8 _ _ _ _ hs2 => by
        rcases ρ8 with _ | ⟨⟨_, _, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
        cases hs2; exact extEpochVp_vpSetVR_tset _ _ _ _ hp8.1.1.1.2 hp8.2))

private theorem commitEC_extEpoch_gp (L B Δcka : ℕ) (mo : Mode) (i j : ℕ) {Γ} {P : FsEnv Γ → Prop}
    {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)} {sE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {oldE newE : Expr OO Γ (FsVpSrcTy ℓ Pt)} {posE : Expr OO Γ posTy}
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ))
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ).1.1 ∧ ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ).1.2)
    (hnew : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB newE).eval ρ))
    (hno : exprHasNoOps (Expr.pair esE (.pair sE (.pair pE (.pair oldE (.pair newE posE))))) = true) :
    gpC P (commitEC (hooksFSC L B Δcka mo j) L esE sE pE oldE newE posE)
      (fun _ (y : Option (FsCGs ℓ Pt) × FsEs ℓ Pt) =>
        ExtEpochEs i y.2 ∧ ∀ s_acc, y.1 = some s_acc → ExtEpochVp i s_acc.1.1 ∧ ExtEpochVp i s_acc.1.2) := by
  have hnoP : exprHasNoOps esE = true ∧ exprHasNoOps sE = true ∧ exprHasNoOps pE = true ∧
      exprHasNoOps oldE = true ∧ exprHasNoOps newE = true ∧ exprHasNoOps posE = true := by
    simp only [exprHasNoOps, Bool.and_eq_true] at hno
    exact ⟨hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1, hno.2.2.2.2.2⟩
  have hnoArg : exprHasNoOps (Expr.pair esE (.pair (cAcceptE L sE pE newE posE) (.pair pE (.pair oldE newE)))) = true := by
    simp only [cAcceptE, cDeleteE, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
      cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cCompDeleteE, cCompSetE, maxAccSet, maxAccGet,
      CryptoGames.SM.maxN, pSet, pGet, posEpoch, posIdx, CryptoGames.SM.posSender, CryptoGames.SM.posEq,
      CryptoGames.SM.boolEq, Expr.v0, exprHasNoOps, hnoP.1, hnoP.2.1, hnoP.2.2.1, hnoP.2.2.2.1,
      hnoP.2.2.2.2.1, hnoP.2.2.2.2.2, Bool.and_self]; rfl
  dsimp only [commitEC, hooksFSC, fsCommitC]
  refine gLet (.pair esE (.pair (cAcceptE L sE pE newE posE) (.pair pE (.pair oldE newE))))
    (fun _ x => ExtEpochEs i x.1 ∧ (ExtEpochVp i x.2.1.1.1 ∧ ExtEpochVp i x.2.1.1.2) ∧ ExtEpochVp i x.2.2.2.2)
    hnoArg (fun ρ hp => ⟨hes ρ hp, by
      change ExtEpochVp i ((compilePureAuxExpr MB (cAcceptE L sE pE newE posE)).eval ρ).1.1 ∧
        ExtEpochVp i ((compilePureAuxExpr MB (cAcceptE L sE pE newE posE)).eval ρ).1.2
      rw [cAcceptE_eval_fst]; exact pSet_extEpoch (hs ρ hp) (hnew ρ hp), hnew ρ hp⟩) ?_
  refine gLet (.pair (.some (.snd (.snd (.snd (.snd (.var .zero)))))) (esH (.fst (.var .zero))))
    (fun _ (y : Option (FsVp ℓ Pt) × FsHs ℓ Pt) => ∀ new', y.1 = some new' → ExtEpochVp i new') rfl
    (fun ρ1 hp1 _ hs => by cases hs; rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2.2.2) ?_
  exact gOpt (Qa := fun _ (new' : FsVp ℓ Pt) => ExtEpochVp i new') rfl
    (fun ρ2 new' hp2 heq => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 new' heq)
    (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp2.1.1.2.1, fun _ h => by cases h⟩)
    (gRet _ rfl fun ρ3 hp3 => by
      refine ⟨by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp3.1.1.2.1, fun s_acc hs_acc => ?_⟩
      change some ((compilePureAuxExpr MB (cGsSetStP (vpT := FsVpSrcTy ℓ Pt) _ _ _)).eval ρ3) = some s_acc at hs_acc
      injection hs_acc with hs_acc; rw [← hs_acc, cGsSetStP_eval_fst]
      rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact pSet_extEpoch hp3.1.1.2.2.1 hp3.2)

private theorem sendTail_extEpoch_gp (L B Δcka Δ : ℕ) (tL : Option ℕ) (i j : ℕ) {Γ argT}
    {P : FsEnv (cGsTy (FsVpSrcTy ℓ Pt) :: .prod (FsEsSrcTy ℓ Pt) (.prod .bool argT) :: Γ) → Prop}
    {mE : Expr OO (cGsTy (FsVpSrcTy ℓ Pt) :: .prod (FsEsSrcTy ℓ Pt) (.prod .bool argT) :: Γ) (.base CKASort.msg)}
    {pairE : Expr OO (cGsTy (FsVpSrcTy ℓ Pt) :: .prod (FsEsSrcTy ℓ Pt) (.prod .bool argT) :: Γ)
      (.opt (.prod (.base CKASort.msg) (.base CKASort.msg)))}
    {rE : Expr OO (cGsTy (FsVpSrcTy ℓ Pt) :: .prod (FsEsSrcTy ℓ Pt) (.prod .bool argT) :: Γ)
      (.opt (.base CKASort.ccoins))}
    {recE : Expr OO (.prod (FsVpSrcTy ℓ Pt) (FsHdrCtSrcTy ℓ Pt) ::
      .prod (.opt (.prod (FsVpSrcTy ℓ Pt) (FsHdrCtSrcTy ℓ Pt))) (FsHsSrcTy ℓ Pt) ::
      cGsTy (FsVpSrcTy ℓ Pt) :: .prod (FsEsSrcTy ℓ Pt) (.prod .bool argT) :: Γ) cRecTy}
    {isCh : Bool}
    (hEs : ∀ ρ, P ρ → ExtEpochEs i (envHd (envTl ρ)).1)
    (hS1 : ∀ ρ, P ρ → ExtEpochVp i (envHd ρ).1.1 ∧ ExtEpochVp i (envHd ρ).1.2)
    (hnoS : exprHasNoOps (Expr.pair (esH (.fst .v1)) (.pair .v0 (.pair (.fst (.snd .v1))
      (.pair (pGet (cGsSt .v0) (.fst (.snd .v1))) (.pair mE (.pair pairE rE)))))) = true)
    (hnoRec : exprHasNoOps recE = true) :
    gpC P (.bind (vSendC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) (esH (.fst .v1)) .v0
          (.fst (.snd .v1)) (pGet (cGsSt .v0) (.fst (.snd .v1))) mE pairE rE)
        (.caseOpt (.fst .v0)
          (.ret (.pair .none (esMk (esG (.fst .v2)) (.snd .v0) (.bool true))))
          (.ret (.pair (.some (.snd .v0))
            (esMk (cRecordE L Δ .v2 (.fst (.snd .v3)) (.fst .v0) recE (.bool isCh))
              (.snd .v1) (esAbort (.fst .v3)))))))
      (fun _ (y : Option (FsHdrCt Pt) × FsEs ℓ Pt) => ExtEpochEs i y.2) := by
  refine GPost.liftReC_bind (vSendC_extEpoch_gp L B Δcka ⟨false, tL, i⟩ i j
    (fun ρ2 hp2 => by
      have hs := hS1 ρ2 hp2; rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact pGet_extEpoch hs) hnoS) ?_
  exact gOpt (Qa := fun _ (x : FsVp ℓ Pt × FsHdrCt Pt) => ExtEpochVp i x.1) rfl
    (fun ρ3 x hp3 heq => by rcases ρ3 with _ | ⟨_, _⟩; exact hp3.2 x.1 x.2 heq)
    (gRet _ rfl fun ρ3 hp3 => by
      have he := hEs _ hp3.1.1; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact he)
    (gRet _ (by
        simp only [esMk, esAbort, cRecordE, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL,
          cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cCompInsertE, cCompSetE,
          pSet, pGet, posEpoch, posIdx, CryptoGames.SM.posSender, cRecPos,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3, exprHasNoOps, hnoRec, Bool.and_self]; rfl)
      fun ρ4 hp4 => by
        change ExtEpochVp i ((compilePureAuxExpr MB (cRecordE (vpT := FsVpSrcTy ℓ Pt) _ _ _ _ _ _ _)).eval ρ4).1.1 ∧
          ExtEpochVp i ((compilePureAuxExpr MB (cRecordE (vpT := FsVpSrcTy ℓ Pt) _ _ _ _ _ _ _)).eval ρ4).1.2
        rw [cRecordE_eval_fst]; have hs := hS1 _ hp4.1.1
        rcases ρ4 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩⟩; exact pSet_extEpoch hs hp4.2)

private theorem transmitEC_extEpoch_gp (L B Δcka Δ qep : ℕ) (tL : Option ℕ) (π : Policy) (i j : ℕ)
    {Γ} {P : FsEnv Γ → Prop} {eE : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {argE : Expr OO Γ (.prod .bool (.prod (.base CKASort.msg) (.opt (.base CKASort.ccoins))))}
    (hE : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB eE).eval ρ))
    (hno : exprHasNoOps (Expr.pair eE argE) = true) :
    gpC P (transmitEC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) L Δ qep π eE argE)
      (fun _ y => ExtEpochEs i y.2) := by
  dsimp only [transmitEC]
  refine gLet (.pair eE argE) (fun _ x => ExtEpochEs i x.1) hno hE ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2) ?_
  refine gOpt rfl (Qa := fun _ (s1 : FsCGs ℓ Pt) => ExtEpochVp i s1.1.1 ∧ ExtEpochVp i s1.1.2)
    (fun ρ1 s1 hp1 heq => by
      rcases ρ1 with _ | ⟨⟨es0, _⟩, _⟩
      have hfst := cEpMgmtE_eval_fst (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
        (isSomeE (.snd (.snd (.snd (.var .zero))))) _ heq
      change s1.1 = es0.1.1 at hfst; rw [hfst]; exact hp1.2)
    (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.2) ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2) ?_
  exact sendTail_extEpoch_gp L B Δcka Δ tL i j (fun _ h => h.1.2) (fun _ h => h.2) rfl rfl

private theorem challEC_extEpoch_gp (L B Δcka Δ qep : ℕ) (tL : Option ℕ) (π : Policy) (i j : ℕ)
    {Γ} {P : FsEnv Γ → Prop} {eE : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {argE : Expr OO Γ (.prod .bool (.prod (.base CKASort.msg) (.prod (.base CKASort.msg) (.opt (.base CKASort.ccoins)))))}
    (hE : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB eE).eval ρ))
    (hno : exprHasNoOps (Expr.pair eE argE) = true) :
    gpC P (challEC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) L Δ qep (modeCfgEC OO ⟨false, tL, i⟩) π eE argE)
      (fun _ y => ExtEpochEs i y.2) := by
  dsimp only [challEC]
  refine gLet (.pair eE argE) (fun _ x => ExtEpochEs i x.1) hno hE ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2) ?_
  refine gOpt rfl (Qa := fun _ (s1 : FsCGs ℓ Pt) => ExtEpochVp i s1.1.1 ∧ ExtEpochVp i s1.1.2)
    (fun ρ1 s1 hp1 heq => by
      rcases ρ1 with _ | ⟨⟨es0, _⟩, _⟩
      have hfst := cEpMgmtE_eval_fst (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
        (isSomeE (.snd (.snd (.snd (.snd (.var .zero)))))) _ heq
      change s1.1 = es0.1.1 at hfst; rw [hfst]; exact hp1.2)
    (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.2) ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2) ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2) ?_
  exact sendTail_extEpoch_gp L B Δcka Δ tL i j (fun _ h => h.1.2) (fun _ h => h.2) rfl rfl

private theorem deliverEC_extEpoch_gp (L B Δcka maxSkip : ℕ) (tL : Option ℕ) (i j : ℕ)
    {Γ} {P : FsEnv Γ → Prop} {eE : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {argE : Expr OO Γ (.prod .bool (FsHdrCtSrcTy ℓ Pt))}
    (hE : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB eE).eval ρ) ∧
                     FsCacheExtInv i ((compilePureAuxExpr MB eE).eval ρ).2.1)
    (hno : exprHasNoOps (Expr.pair eE argE) = true) :
    gpC P (deliverEC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) L maxSkip (modeCfgEC OO ⟨false, tL, i⟩) eE argE)
      (fun _ y => ExtEpochEs i y.2) := by
  dsimp only [deliverEC]
  refine gLet (.pair eE argE) (fun _ x => ExtEpochEs i x.1 ∧ FsCacheExtInv i x.1.2.1) hno hE ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.1) ?_
  refine GPost.liftReC_caseOpt_triv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.1) ?_
  refine GPost.liftReC_bind (vRecvC_extEpoch_gp L B Δcka tL i j
    (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.2.2)
    (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact pGet_extEpoch hp2.2.1) rfl) ?_
  refine gOpt2 (Qa := fun _ (x : FsVp ℓ Pt × ℕ × ℕ × FsMsg ℓ) => ExtEpochVp i x.1) rfl
    (fun ρ3 x hp3 heq => by rcases ρ3 with _ | ⟨_, _⟩; exact hp3.2 x.1 x.2.1 x.2.2.1 x.2.2.2 heq)
    (gRet _ rfl fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.1.2.1)
    (gRet _ rfl fun ρ4 hp4 => by
      have hite : ∀ {Γ' a} (c : Expr OO Γ' .bool) (t e : Expr OO Γ' a) (ρ' : FsEnv Γ'),
          (compilePureAuxExpr MB (.ite c t e)).eval ρ' =
            if (compilePureAuxExpr MB c).eval ρ' then (compilePureAuxExpr MB t).eval ρ'
            else (compilePureAuxExpr MB e).eval ρ' := fun _ _ _ _ => rfl
      change ExtEpochVp i ((compilePureAuxExpr MB (.ite _ (cGsSetWin (vpT := FsVpSrcTy ℓ Pt) _ _) _)).eval ρ4).1.1 ∧
        ExtEpochVp i ((compilePureAuxExpr MB (.ite _ (cGsSetWin (vpT := FsVpSrcTy ℓ Pt) _ _) _)).eval ρ4).1.2
      rw [hite]; split <;> (rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.2.1)) ?_
  refine GPost.liftReC_bind (commitEC_extEpoch_gp L B Δcka ⟨false, tL, i⟩ i j
    (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hp5.1.1.2.1)
    (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hp5.1.1.2.1)
    (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; exact hp5.2) rfl) ?_
  exact gOpt (Qa := fun _ (s_acc : FsCGs ℓ Pt) => ExtEpochVp i s_acc.1.1 ∧ ExtEpochVp i s_acc.1.2) rfl
    (fun ρ6 s_acc hp6 heq => by rcases ρ6 with _ | ⟨_, _⟩; exact hp6.2.2 s_acc heq)
    (gRet _ rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨⟨_, _⟩, _⟩; exact hp6.1.2.1)
    (pair_esSetG_ite_setWin_gp _ _ _ _ i rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _⟩; exact hp6.2)

private theorem injectEC_extEpoch_gp (L B Δcka Δ qep : ℕ) (tL : Option ℕ) (i j : ℕ)
    {Γ} {P : FsEnv Γ → Prop} {eE : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {argE : Expr OO Γ (.prod .bool (FsHdrCtSrcTy ℓ Pt))}
    (hE : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB eE).eval ρ) ∧
                     FsCacheExtInv i ((compilePureAuxExpr MB eE).eval ρ).2.1)
    (hno : exprHasNoOps (Expr.pair eE argE) = true) :
    gpC P (injectEC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) L Δ qep (modeCfgEC OO ⟨false, tL, i⟩) eE argE)
      (fun _ y => ExtEpochEs i y.2) := by
  dsimp only [injectEC]
  refine gLet (.pair eE argE) (fun _ x => ExtEpochEs i x.1 ∧ FsCacheExtInv i x.1.2.1) hno hE ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.1) ?_
  refine GPost.liftReC_bind (vRecvC_extEpoch_gp L B Δcka tL i j
    (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.2)
    (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩; exact pGet_extEpoch hp1.2.1) rfl) ?_
  refine gOpt2 (Qa := fun _ (x : FsVp ℓ Pt × ℕ × ℕ × FsMsg ℓ) => ExtEpochVp i x.1) rfl
    (fun ρ2 x hp2 heq => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 heq)
    (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2.1)
    (gRet _ rfl fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.1.2.1) ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.1.2.1) ?_
  refine GPost.liftReC_ite_triv ?_ (pair_esSetG_ite_setWin_gp _ _ _ _ i rfl fun ρ4 hp4 => by
    rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.1.2.1)
  refine GPost.liftReC_bind (commitEC_extEpoch_gp L B Δcka ⟨false, tL, i⟩ i j
    (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.1.2.1)
    (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.1.2.1)
    (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨⟨_, _⟩, _⟩; exact hp4.2) rfl) ?_
  exact gOpt (Qa := fun _ (s_acc : FsCGs ℓ Pt) => ExtEpochVp i s_acc.1.1 ∧ ExtEpochVp i s_acc.1.2) rfl
    (fun ρ5 s_acc hp5 heq => by rcases ρ5 with _ | ⟨_, _⟩; exact hp5.2.2 s_acc heq)
    (gRet _ rfl fun ρ5 hp5 => by rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; exact hp5.1.2.1)
    (gRet _ rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp6.2)

private theorem corrEC_extEpoch_gp (L B Δcka : ℕ) (tL : Option ℕ) (π : Policy) (i j : ℕ)
    {Γ} {P : FsEnv Γ → Prop} {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)} {pE : Expr OO Γ .bool}
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ))
    (hno : exprHasNoOps (Expr.pair esE pE) = true) :
    gpC P (corrEC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) L π esE pE)
      (fun _ y => ExtEpochEs i y.2) := by
  dsimp only [corrEC, hooksFSC]
  refine gLet (.pair esE pE) (fun _ x => ExtEpochEs i x.1) hno hes ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2) ?_
  refine GPost.liftReC_ite_triv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2) ?_
  exact GPost.liftReC_bind GPost.trivial (GPost.liftReC_caseOpt_triv
    (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2)
    (gRet _ rfl fun ρ3 hp3 => by
      change ExtEpochVp i ((compilePureAuxExpr MB (cAfterCorrE (vpT := FsVpSrcTy ℓ Pt) _ _ _)).eval ρ3).1.1 ∧
        ExtEpochVp i ((compilePureAuxExpr MB (cAfterCorrE (vpT := FsVpSrcTy ℓ Pt) _ _ _)).eval ρ3).1.2
      rw [cAfterCorrE_eval_fst]; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.1.2))

private theorem implEC_extEpoch_gp (L B Δcka Δ qep maxSkip : ℕ) (tL : Option ℕ) (π : Policy) (i j : ℕ)
    {Γ} {P : FsEnv Γ → Prop} {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {qE : Expr OO Γ (ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))}
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ) ∧
                      FsCacheExtInv i ((compilePureAuxExpr MB esE).eval ρ).2.1)
    (hnoArg : exprHasNoOps (Expr.pair esE qE) = true) :
    gpC P (implEC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) L Δ qep maxSkip
        (CryptoGames.SM.Engine.modeCfgEC OO ⟨false, tL, i⟩) π esE qE)
      (fun _ y => ExtEpochEs i y.2) := by
  dsimp only [implEC]
  refine gLet (.pair esE qE) (fun _ x => ExtEpochEs i x.1 ∧ FsCacheExtInv i x.1.2.1) hnoArg hes ?_
  refine gSum (.snd (.var .zero)) rfl ?_ ?_
  · refine gSum (.var .zero) rfl ?_ ?_
    · refine gSum (.var .zero) rfl ?_ ?_
      · refine gSum (.var .zero) rfl ?_ ?_
        · exact gBindSnd rfl (transmitEC_extEpoch_gp L B Δcka Δ qep tL π i j
            (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hp5.2.1) rfl)
        · exact gBindSnd rfl (challEC_extEpoch_gp L B Δcka Δ qep tL π i j
            (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hp5.2.1) rfl)
      · exact gBindSnd rfl (deliverEC_extEpoch_gp L B Δcka maxSkip tL i j
          (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.2) rfl)
    · exact gBindSnd rfl (injectEC_extEpoch_gp L B Δcka Δ qep tL i j
        (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.2) rfl)
  · exact gBindSnd rfl (corrEC_extEpoch_gp L B Δcka tL π i j
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.2.1) rfl)

private theorem gp_to_postOK {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {c : Comp OO II Γ t} {Q : FsEnv Γ → FMapD t → Prop} (h : gpC P c Q) :
    PostOK w (aEnc ℓ Pt) A P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxComp MB c)) Q :=
  fun ρ hp _ _ y hy => h ρ hp y hy

public theorem implUniEC_handle_extEpoch_post (L B Δcka qep maxSkip i : ℕ)
    {Γ0 : List (Ty (FsSig ℓ Pt))}
    {P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (FsEsSrcTy ℓ Pt :: ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32) :: Γ0)) → Prop}
    (hP : ∀ ρ, P ρ → ExtEpochEs i (envHd ρ) ∧ FsCacheExtInv i (envHd ρ).2.1) :
    PostOK w (aEnc ℓ Pt) A P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB (implUniEC L B Δcka qep maxSkip i .v0 .v1)))
      (fun _ y => ExtEpochEs i y.2) :=
  gp_to_postOK (implEC_extEpoch_gp L B Δcka (2 + Δcka) qep maxSkip none (redFsPolUni Δcka i) i 0
    (fun ρ' hp' => by rcases ρ' with _ | ⟨_, _⟩; exact hP _ hp') rfl)

end FsExtEpochProofs

/-! ## §3. Engine Invariants, `FsMacroCerts`, & Handler `SessOK` Suite -/

public section

def fsB0 (q : ℕ) : ℕ := (q + 1) * (maxForwardJumps + 1)

theorem fsB0_eq (q : ℕ) : fsB0 q = (q + 1) * (maxForwardJumps + 1) := by unfold fsB0; rfl

theorem fits_fsStep_bounds {w q k : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k ≤ q) :
    Fits w (q + 1) ∧ Fits w (q + 1 + 1) ∧ Fits w 0 ∧ Fits w (2 * k + 2) ∧
    Fits w (fsCapNat + (2 * k + 1) + 1) ∧
    Fits w (fsCapNat + (2 * k + 1) * (maxForwardJumps + 1)) ∧
    Fits w ((2 * k + 1) * (maxForwardJumps + 1)) :=
  ⟨fits_const_le hw64 (by omega), fits_const_le hw64 (by omega), fits_const_le hw64 (by norm_num),
   fits_const_le hw64 (by omega), fits_const_le hw64 (by dsimp only [fsCapNat]; omega),
   fits_const_le hw64 (by dsimp only [fsCapNat, maxForwardJumps]; omega),
   fits_const_le hw64 (by dsimp only [maxForwardJumps]; omega)⟩

theorem fits_fsEpoch_bounds {w q qep' i : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) :
    Fits w i ∧ (∀ l ≤ qep' + 1, Fits w (l + (2 + 1))) :=
  ⟨fits_const_le hw64 (by omega), fun _ hl => fits_const_le hw64 (by omega)⟩

@[expose, reducible] def fsΓOK {Pt : Type} [BitCodec Pt] (_k : ℕ) (g : FsΓ Pt) : Prop :=
  match g with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True

@[expose, reducible] def fsSvOK (_k : ℕ) (_σ : BitVec 256) : Prop := True
@[expose, reducible] def fsSsvOK (k : ℕ) (ssv : Option FsSS) : Prop := ∀ ss, ssv = some ss → ss.2 ≤ 2 * k
@[expose, reducible] def fsRsvOK (k : ℕ) (rsv : Option FsRS) : Prop :=
  ∀ rs, rsv = some rs → rs.2.1 ≤ (2 * k) * (maxForwardJumps + 1)

@[expose] def fsRsvCost : Option FsRS → ℕ | none => 0 | some (_, (_, sk)) => sk.length

@[expose, reducible] def fsHsOK {Pt : Type} [BitCodec Pt] (ℓ q n i k : ℕ) (hv : FsHs ℓ Pt) : Prop :=
  FsHsInv q (2 * k) i (fsTrRawCap ℓ) 512 fsCapNat (fsB0 q) (fsAnsCap ℓ q n .cr) hv

@[expose, reducible] def FsEsInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (qep' q n i k : ℕ) (ev : FsEs ℓ Pt) : Prop :=
  EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .base .sig)
    (ssvT := .opt (.base .ss)) (rsvT := .opt (.base .rs)) (hsT := FsHsSrcTy ℓ Pt)
    fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost (fsHsOK ℓ q n i)
    0 maxForwardJumps qep' k (fsTrRawCap ℓ) (fsMCap ℓ) 512 fsCapNat ev

theorem vrSkSum_eq_vrCostSum {Pt : Type} (vp : FsVp 0 Pt) :
    vrSkSum vp = vrCostSum fsRsvCost vp.2.2.2.2.2.2 vp.2.2.2.1 := by
  dsimp only [vrSkSum, vrCostSum]; congr 1
  refine List.map_congr_left fun ep _ => ?_
  rcases vp.2.2.2.1 ep with _ | (_ | ⟨_, _, _⟩) <;> rfl

@[expose] def fsMOK {ℓ : ℕ} {Pt : Type} (mv : CM ℓ Pt) : Prop :=
  mv.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen mv.1.2.2.2 ≤ fsMCap ℓ

@[expose] def fsCtOKL (ℓ k : ℕ) (ct : FsLct) : Prop :=
  ct.1 ≤ fsCapNat + (2 * k + 1) + 1 ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ

structure FsMacroCerts (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hw0 : 0 < w)
    (A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)) : Prop where
  ptEq_le : ∀ p1 p2 : Pt, Wd.q (grpTag C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .ptEq) (p1, p2) ≤ 3250000
  small_le :
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ 200 * ℓ + 20000) ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ 50000 ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ 50000 ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ 50000
  bytesEq_trRaw_le : ∀ x y : List (BitVec 8), x.length ≤ fsTrRawCap ℓ →
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 200000000
  bytesEq_mCap_le : ∀ x y : List (BitVec 8), y.length ≤ fsMCap ℓ →
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 100000000
  ckaInitA_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.ckaInitA))
    (fun _ (g : FsΓ Pt) => fsΓOK 0 g) 6300000
  ckaInitB_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.ckaInitB))
    (fun _ (g : FsΓ Pt) => fsΓOK 0 g) 0
  ckaSend_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod ckaStT BV256, .prod IdKey IdKey] => fsΓOK 0 (envHd ρ).1)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.ckaSend))
    (fun _ (y : FsΓ Pt × Pt × Pt) =>
      fsΓOK 0 y.1 ∧ (BitCodec.encode y.2.1).length ≤ 512 ∧ (BitCodec.encode y.2.2).length ≤ 512) 9500000
  ckaReceive_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod ckaStT PtT, .prod IdKey IdKey] =>
      fsΓOK 0 (envHd ρ).1 ∧ (BitCodec.encode (envHd ρ).2).length ≤ 512)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.ckaReceive))
    (fun _ (y : FsΓ Pt × Pt) => fsΓOK 0 y.1 ∧ (BitCodec.encode y.2).length ≤ 512) 3200000
  prngInit_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.prngInit))
    (fun _ _ => True) 0
  prngUp_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] => (BitCodec.encode (envHd ρ).2).length ≤ 512)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.prngUp))
    (fun _ _ => True) 6350000
  fsInitS_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.fsInitSender))
    (fun _ (s : FsSS) => s.2 = 0) 0
  fsInitR_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.fsInitReceiver))
    (fun _ (rs : FsRS) => rs = (rs.1, (0, []))) 0
  lamI_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.lamI))
    (fun _ (ik : Pt) => (BitCodec.encode ik).length ≤ 512) 3100000
  fsSend_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
      let (ss, hdr, pub, _) := envHd ρ
      Fits w (ss.2 + 1) ∧ optPtBitsLe 512 hdr.2 ∧ pub.2.1.length ≤ fsMCap ℓ ∧ optBytesLen pub.2.2.2 ≤ fsMCap ℓ)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.fsSend))
    (fun ρ (res : FsSS × FsLct) =>
      res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧ res.2.2.1.1.length ≤ fsLocalRawCap ℓ)
    (120000 * ℓ + 800000000)
  fsRecv_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
      let (rs, hdr, (_, wsc)) := envHd ρ
      Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (fsB0 q + maxForwardJumps) ∧
      wsc.1.1.length ≤ fsWLen ℓ n ∧ optPtBitsLe 512 hdr.2)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro (.fsReceive (fsB0 q))))
    (fun ρ (res : Option (FsRS × ℕ × FsMsg ℓ)) => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
      rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
      rs'.2.2.length ≤ min (fsB0 q) (envHd ρ).1.2.2.length + maxForwardJumps ∧ i' ≤ fsB0 q ∧
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
    (495 * n + 80000 * ℓ + 160000000000)
  samp_nonI_ok : ∀ (s : CKASamp), s ≠ .i →
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).sampMacro s))
      (fun _ _ => True) 6
  samp_i_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).sampMacro CKASamp.i))
    (fun _ (ir : Pt) => (BitCodec.encode ir).length ≤ 512) 160000
  qry_cs_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.cs))
    (fun _ (y : Option FsSS) => ∀ ss, y = some ss → ss.2 ≤ fsCapNat) 300000
  qry_cr_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.cr))
    (fun _ (y : Option (FsSS × FsRS)) => ∀ ss rs, y = some (ss, rs) →
      ss.2 ≤ fsCapNat ∧ rs.2.1 ≤ fsCapNat ∧
      (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ fsAnsCap ℓ q n .cr)
    (23000000000 * (q + 3) + 2000)
  qry_tr_ok : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsTrPre ℓ (envHd ρ))
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.tr))
    (fun _ (y : Option FsLct) => ∀ ct, y = some ct → ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
    (10000 * ℓ + 2600000000)
  qry_ch_ok : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsChPre ℓ (envHd ρ))
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.ch))
    (fun _ (y : Option FsLct) => ∀ ct, y = some ct → ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
    (16000 * ℓ + 2800000000)
  qry_dl_ok : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsDlIjPre ℓ n (envHd ρ))
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.dl))
    (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
      idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
    (340 * n + 10000 * ℓ + 3000000000)
  qry_ij_ok : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsDlIjPre ℓ n (envHd ρ))
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.ij))
    (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
      idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
    (340 * n + 10000 * ℓ + 3000000000)

end

private abbrev fsHsMid {Pt : Type} [BitCodec Pt] (ℓ q n i k : ℕ) (hv : FsHs ℓ Pt) : Prop :=
  FsHsInv q (2 * k + 1) i (fsTrRawCap ℓ) 512 fsCapNat (fsB0 q) (fsAnsCap ℓ q n .cr) hv

private def fsPairOK {ℓ : ℕ} {Pt : Type} (pv : Option (CM ℓ Pt × CM ℓ Pt)) : Prop :=
  ∀ mp, pv = some mp → fsMOK mp.1 ∧ fsMOK mp.2

private def fsRrMsgOK {Pt : Type} (ℓ n : ℕ) (im : ℕ × CM ℓ Pt) : Prop :=
  im.1 ≤ fsCapNat ∧ FsChalMsgOK ℓ n im.2

private theorem fsInvMono {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ q n i : ℕ) :
    InvMono (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .base .sig)
      (ssvT := .opt (.base .ss)) (rsvT := .opt (.base .rs)) (hsT := FsHsSrcTy ℓ Pt)
      fsΓOK fsSvOK fsSsvOK fsRsvOK (fsHsOK ℓ q n i) where
  γ_mono _ _ h := h
  sv_mono _ _ h := h
  ssv_mono hk _ h ss hss := le_trans (h ss hss) (Nat.mul_le_mul_left 2 hk)
  rsv_mono hk _ h rs hrs :=
    le_trans (h rs hrs) (Nat.mul_le_mul_right (maxForwardJumps + 1) (Nat.mul_le_mul_left 2 hk))
  hs_mono hk _ h := FsHsInv.mono (Nat.mul_le_mul_left 2 hk) h

private theorem fsVpInv_zero_imp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {i : ℕ} {vp : FsVp ℓ Pt}
    (h : FsVpInv 0 i 512 vp) :
    VpInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .base .sig)
      (ssvT := .opt (.base .ss)) (rsvT := .opt (.base .rs))
      fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost 0 maxForwardJumps 512 0 vp ∧
    (∀ ep, vp.2.2.2.1 ep = some none → ep = i) := by
  rcases vp with ⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩
  obtain ⟨hvs, hvrGt, hExt, hvrLoc, hsk, hγ, hcur, htc⟩ := h
  refine ⟨⟨htc, hcur, hvrGt, hγ, trivial, fun o ho ss hss => hvs o ss ho hss,
    fun j _ rsv hrsv rs hrs => by subst hrs; exact hvrLoc j rs hrsv, ?_⟩, hExt⟩
  rw [← vrSkSum_eq_vrCostSum (id0, rt0, vs0, vr0, γ0, cur0, tc0)]; exact hsk

private theorem fits_fsRecv_io {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (opFitsK * w * (1 + ((fsTrRawCap ℓ + 31) / 32 + 1) + ((fsWLen ℓ n + 31) / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + ((fsMOutCap ℓ n + 31) / 32 + 1) + ((fsMCap ℓ + 31) / 32 + 1) + 2)) := by
  have h1 : FitsBytesHead w ℓ (fsTrRawCap ℓ + fsWLen ℓ n + 128) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [fsTrRawCap, fsWLen]; omega)
  have h2 : FitsBytesHead w ℓ (fsMOutCap ℓ n + fsMCap ℓ + 128) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [fsMOutCap, fsMCap]; omega)
  exact ⟨fitsBytesHead_io h1 (by omega), fitsBytesHead_io h2 (by omega), fitsBytesHead_io h2 (by omega)⟩

section EngineParametric

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
  {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}

local notation "OO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)
local notation "II" =>
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "MB" => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
local notation "fsSMac0" => PureAuxBundle.sampMacro MB
local notation "fsQMac0" => PureAuxBundle.queryMacro MB
local notation "MB₀" =>
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (I₁ := II) fsSMac0 fsQMac0
local notation:max "FsEnv" G:arg => Env (mapCtx (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) G)
local notation:max "sokE" P:arg e:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB₀ e) Q B
local notation:max "sokC" P:arg c:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB₀ c) Q B
local notation:max "FsVpL" k1:arg =>
  VpInv (γvT := Ty.base CryptoGames.CKA.CKASort.γ) (svT := Ty.base CryptoGames.CKA.CKASort.sig)
    (ssvT := Ty.opt (Ty.base CryptoGames.CKA.CKASort.ss)) (rsvT := Ty.opt (Ty.base CryptoGames.CKA.CKASort.rs))
    fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost 0 maxForwardJumps 512 k1
local notation:max "FsCgsL" qep':arg k1:arg k2:arg =>
  CgsInv (FsVpL k1) qep' k2 (fsTrRawCap ℓ) (fsMCap ℓ) 512 fsCapNat

private theorem sessOK_cpaE_mb {Γ t} {P : FsEnv Γ → Prop} {Q : FsEnv Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {e : Expr OO Γ t} :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB e) Q B ↔ sokE P e Q B := Iff.rfl

private theorem sessOK_cpaC_mb {Γ t} {P : FsEnv Γ → Prop} {Q : FsEnv Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {c : Comp OO II Γ t} :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB c) Q B ↔ sokC P c Q B := Iff.rfl

local macro "fsMB " f:ident : term =>
  `($f (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q)
    (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0)
    (qMac := fsQMac0))
local notation "cpaMB_noOp" => fsMB cpaMB_noOp₀
local notation "cpaMB_noOp_eq" => fsMB cpaMB_noOp_eq₀
local notation "sessOK_le" => fsMB sessOK_le₀
local notation "sessOK_conseqQ" => fsMB sessOK_conseqQ₀
local notation "cpaMB_some" => fsMB cpaMB_some₀
local notation "cpaMB_none" => fsMB cpaMB_none₀
local notation "cpaMB_not" => fsMB cpaMB_not₀
local notation "cpaMB_orE" => fsMB cpaMB_orE₀
local notation "cpaMB_ret" => fsMB cpaMB_ret₀
local notation "cpaMB_bind" => fsMB cpaMB_bind₀
local notation "cpaMB_ite_u" => fsMB cpaMB_ite_u₀
local notation "cpaMB_caseOpt" => fsMB cpaMB_caseOpt₀
local notation "cpaMB_caseSum" => fsMB cpaMB_caseSum₀
local notation "cpaMB_pair" => fsMB cpaMB_pair₀
local notation "cpaMB_let" => fsMB cpaMB_let₀
local notation:max "mbTriv" e:arg hno:arg hfit:arg => cpaMB_noOp e hno hfit (fun _ _ _ => trivial)
local notation:max "mbVar" e:arg hpost:arg => cpaMB_noOp e rfl (fun _ _ _ => trivial) hpost

private theorem fsStartSend_hook_ok (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd) {Γh} {Ph : FsEnv Γh → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (tE : Expr OO Γh .nat) (γE : Expr OO Γh (.base .γ))
    (σE : Expr OO Γh (.base .sig)) (rE : Expr OO Γh (.opt (.base .ccoins)))
    (hh : sokE Ph hE (fun _ hv => fsHsOK ℓ q n i k hv) 0) (_hctx : sokE Ph ctxE (fun _ gv => FsCgsL qep' k (k + 1) gv) 0)
    (_hp : sokE Ph pE (fun _ _ => True) 0) (ht : sokE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hγ : sokE Ph γE (fun _ γv => fsΓOK k γv) 0) (hσ : sokE Ph σE (fun _ σv => fsSvOK k σv) 0)
    (hr : sokE Ph rE (fun _ _ => True) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).startSend hE ctxE pE tE γE σE rE)
      (fun _ (y : Option (FsΓ Pt × Pt × BitVec 256 × Option FsSS) × FsHs ℓ Pt) =>
        fsHsMid ℓ q n i k y.2 ∧ ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
          (BitCodec.encode T').length ≤ 512 ∧ fsΓOK (k + 1) γ' ∧ fsSvOK (k + 1) σ' ∧ fsSsvOK k ss)
      (62000000 * (q + 1) + 51000000) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 hk; have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  exact sessOK_cpaC_mb.mp
    ((fsStartSendC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      (qep := q) (k := 2 * k) (trRawCap := fsTrRawCap ℓ) (ptCap := 512) (natCap := fsCapNat)
      (crBits := fsAnsCap ℓ q n .cr) (q + 1) ⟨false, none, i⟩ 0 hs.1 hs.2.1 hs.2.2.1 hep.1 hs.2.2.1 hs.2.2.2.1
      (fun p1 p2 _ _ => mc.ptEq_le p1 p2)
      (mc.ckaSend_ok.conseq
        (fun ρ h => by rcases h1 : (envHd ρ).1 with p | _ <;> rw [h1] at h <;> exact h)
        (fun _ y _ h => ⟨by rcases h1 : y.1 with p | _ <;> rw [h1] at h <;> exact h.1, h.2⟩) le_rfl)
      mc.prngUp_ok mc.fsInitS_ok
      (mc.samp_nonI_ok .ccoins (by decide)) mc.samp_i_ok (mc.samp_nonI_ok .k (by decide)) (ctxE := ctxE) (pE := pE)
      (sessOK_cpaE_mb.mpr hh) ((sessOK_cpaE_mb.mpr ht).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((sessOK_cpaE_mb.mpr hγ).conseq (fun _ h => h)
        (fun _ γ _ h => by rcases γ with p | _ <;> exact h) le_rfl)
      (sessOK_cpaE_mb.mpr hσ) (sessOK_cpaE_mb.mpr hr)).conseq
      (fun _ h => h) (fun _ y _ ⟨hh', hg⟩ => ⟨hh', fun γ' T' σ' ss hEq => by
        obtain ⟨h1, h2, h3⟩ := hg γ' T' σ' ss hEq
        exact ⟨h2, by rcases γ' with p | _ <;> exact h1, trivial,
          fun ss0 hs0 => by rw [h3 ss0 hs0]; exact Nat.zero_le _⟩⟩)
      (by clear! A Wd; dsimp only [fsRootBranchBudget]; omega))

private theorem fsFsSend_hook_ok (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd) {Γh} {Ph : FsEnv Γh → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (tE : Expr OO Γh .nat) (ssE : Expr OO Γh (.opt (.base .ss)))
    (hdrE : Expr OO Γh (ckaHdrTy _ _ _ _ _ _ _ _ _ _ _ _)) (mE : Expr OO Γh (.base .msg))
    (pairE : Expr OO Γh (.opt (.prod (.base .msg) (.base .msg))))
    (hh : sokE Ph hE (fun _ hv => fsHsMid ℓ q n i k hv) 0) (hctx : sokE Ph ctxE (fun _ gv => FsCgsL qep' k (k + 1) gv) 0)
    (hp : sokE Ph pE (fun _ _ => True) 0) (_ht : sokE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hss : sokE Ph ssE (fun _ ssv => fsSsvOK k ssv) 0)
    (hhdr : sokE Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (hm : sokE Ph mE (fun _ mv => fsMOK mv) 0) (hpair : sokE Ph pairE (fun _ pv => fsPairOK pv) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).fsSend hE ctxE pE tE ssE hdrE mE pairE)
      (fun _ (y : Option (Option FsSS × FsLct) × FsHs ℓ Pt) =>
        fsHsOK ℓ q n i (k + 1) y.2 ∧ ∀ v' ct, y.1 = some (v', ct) → fsSsvOK (k + 1) v' ∧ fsCtOKL ℓ k ct)
      (240000 * ℓ + 2800300000) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 hk; have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  exact sessOK_cpaC_mb.mp
    ((fsFsSendC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      1 (fits_const_le hWin.1 (by norm_num)) (qep := q) (k := 2 * k + 1) (tStar := i)
      (trRawCap := fsTrRawCap ℓ) (localRawCap := fsLocalRawCap ℓ) (pqCap := fsMCap ℓ) (adCap := fsMCap ℓ)
      (ptCap := 512) (natCap := fsCapNat) (crBits := fsAnsCap ℓ q n .cr)
      (by dsimp only [fsLocalRawCap, fsTrRawCap]; rw [sessOpByteCap_eq]; omega) hs.2.2.2.1 hs.2.2.2.2.1
      (mc.qry_cs_ok.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      mc.qry_tr_ok mc.qry_ch_ok mc.fsSend_ok (tE := tE) (sessOK_cpaE_mb.mpr hh)
      ((sessOK_cpaE_mb.mpr hctx).conseq (fun _ h => h) (fun _ gv _ hgv l hl => hep.2 l (hgv.2.2.2.2.2.2.1 l hl)) le_rfl)
      (sessOK_cpaE_mb.mpr hp)
      ((sessOK_cpaE_mb.mpr hss).conseq (fun _ h => h) (fun _ ssv _ hssv ss hEq => le_trans (hssv ss hEq) (Nat.le_succ _)) le_rfl)
      ((sessOK_cpaE_mb.mpr hhdr).conseq (fun _ h => h) (fun _ hd _ ⟨h1, h2⟩ => ⟨le_trans h1 (Nat.add_le_add_right hk 1), h2⟩) le_rfl)
      (sessOK_cpaE_mb.mpr hm)
      ((sessOK_cpaE_mb.mpr hpair).conseq (fun _ h => h)
        (fun _ pv _ hpv => ⟨fun _ _ _ _ hp2 hm1 hm2 => ⟨hp2, hm1, hm2⟩,
          fun mp hmp _ _ hp2 => let ⟨hm0, hm1⟩ := hpv mp hmp; ⟨hp2, hm0.1, hm0.2, hm1.1, hm1.2⟩⟩) le_rfl)).conseq
      (fun _ h => h)
      (fun _ y _ ⟨hh', hy⟩ => ⟨by simpa [fsHsOK, Nat.mul_add] using hh',
        fun v' ct hEq => by obtain ⟨h1, h2, h3⟩ := hy v' ct hEq; exact ⟨fun ss' hs' => by simpa [Nat.mul_add] using h1 ss' hs', ⟨h2, h3⟩⟩⟩)
      (by clear! A Wd; omega))

public theorem transmitEC_fs_esInv_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)} {arg : Expr OO Γ (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB es)
      (fun _ ev => FsEsInv qep' q n i k ev) 0)
    (harg : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB arg)
      (fun _ (av : Bool × CM ℓ Pt × Option (BitVec 256)) => fsMOK av.2.1 ∧ True) 0) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        (transmitEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (q + 1) (2 + 1) qep' (redFsPolUni 1 i) es arg))
      (fun _ (out : Option (CHdrCt ℓ Pt) × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧
        ∀ hc, out.1 = some hc → hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ fsCtOKL ℓ k hc.2)
      (240000 * ℓ + 2900000000 * (q + 2)) := by
  have hMain := (fsMB transmitEC_sessOK) (fsInvMono ℓ q n i)
    (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (fsEngineFits hWin.1 hq32 hqep hi hk)
    (hsMid := fsHsMid ℓ q n i k) (fun _ h => FsHsInv.mono (by omega : 2 * k ≤ 2 * k + 1) h)
    (fun _ h => FsHsInv.mono (by omega : 2 * k + 1 ≤ 2 * (k + 1)) h)
    mc.small_le.2.2.2.2.1 mc.small_le.2.2.2.2.2.1 mc.small_le.2.2.2.2.2.2
    (rOK := fun _ => True) (mOK := fsMOK) (pairOK := fsPairOK) (ctOK := fsCtOKL ℓ k)
    (fun _ h => by cases h) ⟨Nat.zero_le _, Nat.zero_le _⟩ (fun _ h => h) (fun _ h => h.2)
    (BstartSend := 62000000 * (q + 1) + 51000000) (BfsSend := 240000 * ℓ + 2800300000)
    (fsStartSend_hook_ok hWin hq32 hqep hi hk mc) (fsFsSend_hook_ok hWin hq32 hqep hi hk mc)
    (sessOK_cpaE_mb.mp hes) (sessOK_cpaE_mb.mp harg)
  exact sessOK_cpaC_mb.mpr (hMain.conseq (fun _ h => h) (fun _ _ _ h => h) (by clear! A Wd P; omega))

public theorem challEC_fs_esInv_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {arg : Expr OO Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB es)
      (fun _ ev => FsEsInv qep' q n i k ev) 0)
    (harg : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB arg)
      (fun _ (av : Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) => fsMOK av.2.1 ∧ fsMOK av.2.2.1 ∧ True) 0) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        (challEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
          (q + 1) (2 + 1) qep' (modeCfgEC OO ⟨false, none, i⟩) (redFsPolUni 1 i) es arg))
      (fun _ (out : Option (CHdrCt ℓ Pt) × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧
        ∀ hc, out.1 = some hc → hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ fsCtOKL ℓ k hc.2)
      (240000 * ℓ + 2900000000 * (q + 2)) := by
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  have hMain := (fsMB challEC_sessOK) (fsInvMono ℓ q n i)
    (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (modeCfgEC OO ⟨false, none, i⟩)
    (fsEngineFits hWin.1 hq32 hqep hi hk) (hsMid := fsHsMid ℓ q n i k)
    (fun _ h => FsHsInv.mono (by omega : 2 * k ≤ 2 * k + 1) h)
    (fun _ h => FsHsInv.mono (by omega : 2 * k + 1 ≤ 2 * (k + 1)) h)
    mc.small_le.2.2.2.2.1 mc.small_le.2.2.2.2.2.1 mc.small_le.2.2.2.2.2.2
    (rOK := fun _ => True) (mOK := fsMOK) (pairOK := fsPairOK) (ctOK := fsCtOKL ℓ k)
    (fun _ _ h0 h1 _ hs => by injection hs with hs; subst hs; exact ⟨h0, h1⟩)
    ⟨Nat.zero_le _, Nat.zero_le _⟩ (fun _ h => h) (fun _ h => h.2)
    (fun _ he => (fsMB modeCfgEC_challOKE_sessOK) ⟨false, none, i⟩ hep.1 he)
    (fun e _ _ _ hb hm0 hm1 => ((fsMB modeCfgEC_challMsgE_sessOK) ⟨false, none, i⟩ (e := e) hb hm0 hm1).conseq
      (fun _ h => h) (fun _ _ _ h => h) le_rfl)
    (BstartSend := 62000000 * (q + 1) + 51000000) (BfsSend := 240000 * ℓ + 2800300000)
    (fsStartSend_hook_ok hWin hq32 hqep hi hk mc) (fsFsSend_hook_ok hWin hq32 hqep hi hk mc)
    (sessOK_cpaE_mb.mp hes) (sessOK_cpaE_mb.mp harg)
  exact sessOK_cpaC_mb.mpr (hMain.conseq (fun _ h => h) (fun _ _ _ h => h) (by clear! A Wd P; omega))

private theorem fsStartRecv_hook_ok (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd) {Γh} {Ph : FsEnv Γh → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (tE : Expr OO Γh .nat) (γE : Expr OO Γh (.base .γ))
    (σE : Expr OO Γh (.base .sig)) (tnE : Expr OO Γh (.base .t))
    (hh : sokE Ph hE (fun _ hv => fsHsOK ℓ q n i k hv) 0) (_hctx : sokE Ph ctxE (fun _ gv => FsCgsL qep' k k gv) 0)
    (_hp : sokE Ph pE (fun _ _ => True) 0) (ht : sokE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hγ : sokE Ph γE (fun _ γv => fsΓOK k γv) 0) (hσ : sokE Ph σE (fun _ σv => fsSvOK k σv) 0)
    (htn : sokE Ph tnE (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).startRecv hE ctxE pE tE γE σE tnE)
      (fun _ (y : Option (Option (FsΓ Pt × BitVec 256 × Option FsRS)) × FsHs ℓ Pt) =>
        fsHsOK ℓ q n i k y.2 ∧ ∀ inner γ' σ' rsv, y.1 = some inner → inner = some (γ', σ', rsv) →
          fsΓOK k γ' ∧ fsSvOK k σ' ∧ fsRsvOK k rsv ∧ fsRsvCost rsv = 0) 6450000 := by
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  exact sessOK_cpaC_mb.mp
    ((fsStartRecvC_priv_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      (qep := q) (k := 2 * k) (trRawCap := fsTrRawCap ℓ) (ptCap₁ := 512) (ptCap₂ := 512)
      (natCap := fsCapNat) (crBits := fsAnsCap ℓ q n .cr) (q + 1) none i 0 hep.1
      (fun p1 p2 _ _ => mc.ptEq_le p1 p2)
      (mc.ckaReceive_ok.conseq
        (fun ρ h => ⟨by rcases h1 : (envHd ρ).1 with p | _ <;> rw [h1] at h <;> exact h.1, h.2⟩)
        (fun _ y _ h => ⟨by rcases h1 : y.1 with p | _ <;> rw [h1] at h <;> exact h.1, h.2⟩) le_rfl)
      mc.fsInitR_ok (ctxE := ctxE) (pE := pE)
      (sessOK_cpaE_mb.mpr hh) ((sessOK_cpaE_mb.mpr ht).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((sessOK_cpaE_mb.mpr hγ).conseq (fun _ h => h)
        (fun _ γ _ h => by rcases γ with p | _ <;> exact h) le_rfl)
      (sessOK_cpaE_mb.mpr hσ) (sessOK_cpaE_mb.mpr htn)).conseq
      (fun _ h => h)
      (fun _ y _ ⟨_, _, hh', hg⟩ => ⟨hh', fun inner γ' σ' rsv h1 h2 => by
        obtain ⟨hγ', _, hrs⟩ := hg γ' σ' rsv (by rw [h1, h2])
        refine ⟨by rcases γ' with p | _ <;> exact hγ', trivial,
          fun rs hr => by rw [(hrs rs hr).1]; exact Nat.zero_le _, ?_⟩
        cases rsv with | none => rfl | some rs =>
          rcases rs with ⟨_, _, sk⟩; have hsk : sk = [] := (hrs _ rfl).2; dsimp only [fsRsvCost]; rw [hsk]; rfl⟩)
      (by omega))

private theorem fsFsRecv_hook_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ} (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd) {Γh} {Ph : FsEnv Γh → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (tE : Expr OO Γh .nat) (rsE : Expr OO Γh (.opt (.base .rs)))
    (hdrE : Expr OO Γh (ckaHdrTy _ _ _ _ _ _ _ _ _ _ _ _)) (eE : Expr OO Γh (.base .ct))
    (recE : Expr OO Γh (.opt cRecTy))
    (hh : sokE Ph hE (fun _ hv => fsHsOK ℓ q n i k hv) 0) (_hctx : sokE Ph ctxE (fun _ gv => FsCgsL qep' k k gv) 0)
    (_hp : sokE Ph pE (fun _ _ => True) 0) (_ht : sokE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hrs : sokE Ph rsE (fun ρh rsv => rsv = (compilePureAuxExpr MB₀ rsE).eval ρh ∧ fsRsvOK k rsv) 0)
    (hhdr : sokE Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (he : sokE Ph eE (fun _ (ev : FsLct) => ev.2.1.1.length ≤ fsWLen ℓ n) 0)
    (hrec : sokE Ph recE (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep' k (fsTrRawCap ℓ) (fsMCap ℓ) 512 r1) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).fsRecv hE ctxE pE tE rsE hdrE eE recE)
      (fun ρh (y : Option (Option (Option FsRS × ℕ × CM ℓ Pt)) × FsHs ℓ Pt) =>
        fsHsOK ℓ q n i (k + 1) y.2 ∧ ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
          fsRsvOK (k + 1) v' ∧ fsRsvCost v' ≤ fsRsvCost ((compilePureAuxExpr MB₀ rsE).eval ρh) + maxForwardJumps ∧
          fsRrMsgOK ℓ n (idx, mOut)) (495 * n + 80000 * ℓ + 813080000 * q + 160000000000) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 hk
  have hb0 : Fits w (fsB0 q + maxForwardJumps) := by
    rw [fsB0_eq]; exact fits_const_le hWin.1 (by dsimp only [maxForwardJumps]; omega)
  have hio := fits_fsRecv_io hWin hℓ hW
  exact sessOK_cpaC_mb.mp
    ((fsFsRecvC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      hWin.1 (q + 1) (fsB0 q) hs.1 (qep := q) (k := 2 * k) (tStar := i) (trRawCap := fsTrRawCap ℓ)
      (wLen := fsWLen ℓ n) (mCap := fsMCap ℓ) (ptCap₁ := 512) (ptCap₂ := 512) (natCap := fsCapNat)
      (crBits := fsAnsCap ℓ q n .cr) hio.1 hb0 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2
      (by rw [fsB0_eq]; dsimp only [fsCapNat, maxForwardJumps]; omega)
      (by dsimp only [fsMCap, fsWLen]; omega)
      (ChalMsgOK := FsChalMsgOK ℓ n) (fun m hm => fsRecMsgOK_of_wLen m hm)
      (fun p1 p2 _ _ => mc.ptEq_le p1 p2) (fun x y hx _ => mc.bytesEq_trRaw_le x y hx)
      mc.small_le.1 mc.small_le.2.1 mc.qry_ij_ok mc.qry_dl_ok mc.fsRecv_ok
      (ctxE := ctxE) (pE := pE) (tE := tE) (sessOK_cpaE_mb.mpr hh) (sessOK_cpaE_mb.mpr hrs)
      (fun _ rs _ ⟨_, hr⟩ => hr rs rfl)
      ((sessOK_cpaE_mb.mpr hhdr).conseq (fun _ h => h) (fun _ _ _ h => h.2) le_rfl)
      ((sessOK_cpaE_mb.mpr he).conseq (fun _ h => h) (fun _ _ _ h => ⟨h, fun _ hp => ⟨⟨hp, h⟩, ⟨hp, h⟩⟩⟩) le_rfl)
      ((sessOK_cpaE_mb.mpr hrec).conseq (fun _ h => h)
        (fun _ ro _ hro r hr => ⟨(hro r hr).2.2.1, (hro r hr).2.2.2.1⟩) le_rfl)).conseq
      (fun _ h => h)
      (fun _ y _ ⟨rsv0, ⟨hrEq, hrOK⟩, hh', hy⟩ =>
        ⟨FsHsInv.mono (by omega : 2 * k + 1 ≤ 2 * (k + 1)) hh',
         fun inner v' idx mOut h1 h2 => by
           obtain ⟨hidx, hm, _, hsome⟩ := hy v' idx mOut (by rw [h1, h2])
           refine ⟨fun rs' hv' => ?_, ?_, ⟨hidx, hm⟩⟩
           · obtain ⟨rs, hrs0, hle1, _⟩ := hsome rs' hv'; have hrsBound := hrOK rs hrs0
             calc rs'.2.1 ≤ rs.2.1 + maxForwardJumps + 1 := hle1
               _ ≤ (2 * k) * (maxForwardJumps + 1) + (maxForwardJumps + 1) := by omega
               _ = (2 * k + 1) * (maxForwardJumps + 1) := by ring
               _ ≤ (2 * (k + 1)) * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ (by omega)
           · rw [← hrEq]; cases v' with | none => exact Nat.zero_le _ | some rs' =>
               obtain ⟨rs, hrs0, _, hsk⟩ := hsome rs' rfl; subst hrs0
               rcases rs' with ⟨_, _, sk'⟩; rcases rs with ⟨_, _, sk⟩; dsimp only [fsRsvCost] at hsk ⊢
               have hmLe : min (fsB0 q) sk.length ≤ sk.length := Nat.min_le_right _ _; omega⟩)
      (by clear! A Wd; omega))

private theorem fsCommit_hook_ok {i k : ℕ} {Γh} {Ph : FsEnv Γh → Prop} {Qvp : FsVp ℓ Pt → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (oldE newE : Expr OO Γh (FsVpSrcTy ℓ Pt))
    (hh : sokE Ph hE (fun _ hv => fsHsOK ℓ q n i (k + 1) hv) 0) (hnew : sokE Ph newE (fun _ v => Qvp v) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).commit hE ctxE pE oldE newE)
      (fun _ (y : Option (FsVp ℓ Pt) × FsHs ℓ Pt) => fsHsOK ℓ q n i (k + 1) y.2 ∧ ∀ new', y.1 = some new' → Qvp new') 0 :=
  sessOK_cpaC_mb.mp
    ((fsCommitC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      (ctxE := ctxE) (pE := pE) (oldE := oldE) (sessOK_cpaE_mb.mpr hh) (sessOK_cpaE_mb.mpr hnew)).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨_, hEq, hvp⟩, hh'⟩ => ⟨hh', fun _ hn => by rw [hEq] at hn; cases hn; exact hvp⟩) le_rfl)

private theorem deliverEC_fs_esInv_sessOK (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd) {Γ} {P : FsEnv Γ → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)} {arg : Expr OO Γ (.prod .bool (ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _))}
    (hes : sokE P es (fun _ ev => FsEsInv qep' q n i k ev) 0)
    (harg : sokE P arg (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ fsWLen ℓ n) 0) :
    sokC P (deliverEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (q + 1) maxForwardJumps (modeCfgEC OO ⟨false, none, i⟩) es arg)
      (fun _ (out : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧ ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ fsCapNat ∧ (∀ m', mo' = some m' → fsRrMsgOK ℓ n (i', m')))
      (495 * n + 81000 * ℓ + 85000000000 * (q + 2)) := by
  have hio := fits_fsRecv_io hWin hℓ hW
  exact ((fsMB deliverEC_eq_sessOK) (fsInvMono ℓ q n i)
    (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (modeCfgEC OO ⟨false, none, i⟩)
    (fsEngineFits hWin.1 hq32 hqep hi hk) (le_trans hk (by dsimp only [fsCapNat]; omega)) hio.1 hio.2.1 hio.2.2
    (wPtCap := 512) (wLen := fsWLen ℓ n) (mOutCap := fsMOutCap ℓ n)
    (fun p1 p2 _ _ => mc.ptEq_le p1 p2) (fun x y hx _ => mc.bytesEq_trRaw_le x y hx)
    mc.small_le.1 mc.small_le.2.1 mc.small_le.2.2.1 (fun x y _ hy => mc.bytesEq_mCap_le x y hy)
    mc.small_le.2.1 (fun x y _ hy => mc.bytesEq_mCap_le x y hy) mc.small_le.2.2.2.1
    (rrMsgOK := fsRrMsgOK ℓ n) (fun _ mOut h => ⟨h.1, fsChalMsgOK_bounds mOut h.2⟩)
    (BstartRecv := 6450000) (BfsRecv := 495 * n + 80000 * ℓ + 813080000 * q + 160000000000) (Bcommit := 0)
    (fsStartRecv_hook_ok hWin hq32 hqep hi mc) (fsFsRecv_hook_ok hWin hℓ hW hq32 hk mc)
    (fun hE ctxE pE oldE newE hh _ _ _ hnew => fsCommit_hook_ok hE ctxE pE oldE newE hh hnew) hes harg).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by clear! A Wd P; omega)

private theorem injectEC_fs_esInv_sessOK (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd) {Γ} {P : FsEnv Γ → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)} {arg : Expr OO Γ (.prod .bool (ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _))}
    (hes : sokE P es (fun _ ev => FsEsInv qep' q n i k ev) 0)
    (harg : sokE P arg (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ fsWLen ℓ n) 0) :
    sokC P (injectEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (q + 1) (2 + 1) qep' (modeCfgEC OO ⟨false, none, i⟩) es arg)
      (fun _ (out : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧ ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ fsCapNat ∧ (∀ m', mo' = some m' → fsRrMsgOK ℓ n (i', m')))
      (495 * n + 81000 * ℓ + 85000000000 * (q + 2)) := by
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  exact ((fsMB injectEC_eq_sessOK) (fsInvMono ℓ q n i)
    (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (modeCfgEC OO ⟨false, none, i⟩)
    (fsEngineFits hWin.1 hq32 hqep hi hk) (fits_fsRecv_io hWin hℓ hW).1
    (wPtCap := 512) (wLen := fsWLen ℓ n) (mOutCap := fsMOutCap ℓ n)
    (fun p1 p2 _ _ => mc.ptEq_le p1 p2) (fun x y hx _ => mc.bytesEq_trRaw_le x y hx)
    mc.small_le.1 mc.small_le.2.1 (rrMsgOK := fsRrMsgOK ℓ n) (fun _ mOut h => ⟨h.1, fsChalMsgOK_bounds mOut h.2⟩)
    (fun _ he => (fsMB modeCfgEC_injectFullE_sessOK) ⟨false, none, i⟩ hep.1 he)
    (BstartRecv := 6450000) (BfsRecv := 495 * n + 80000 * ℓ + 813080000 * q + 160000000000) (Bcommit := 0)
    (fsStartRecv_hook_ok hWin hq32 hqep hi mc) (fsFsRecv_hook_ok hWin hℓ hW hq32 hk mc)
    (fun hE ctxE pE oldE newE hh _ _ _ hnew => fsCommit_hook_ok hE ctxE pE oldE newE hh hnew) hes harg).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by clear! A Wd P; omega)

private theorem corrEC_fs_sessOK (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    {ExtVp : FsVp ℓ Pt → Prop} (hExtVp : ∀ vp, ExtVp vp → ∀ ep, vp.2.2.2.1 ep = some none → ep = i)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd) {Γ} {P : FsEnv Γ → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)} {p : Expr OO Γ .bool}
    (hes : sokE P es (fun _ (ev : FsEs ℓ Pt) => FsEsInv qep' q n i k ev ∧ ExtVp ev.1.1.1 ∧ ExtVp ev.1.1.2) 0)
    (hp : sokE P p (fun _ _ => True) 0) :
    sokC P (corrEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (q + 1) (redFsPolUni 1 i) es p)
      (fun _ (out : Option (FsPs Pt) × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧ ∀ st, out.1 = some st →
          (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st)))) (35000000000 * (q + 2)) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 hk; have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  have hf := fsEngineFits hWin.1 hq32 hqep hi hk; have hMono := fsInvMono (Pt := Pt) ℓ q n i
  let Breveal : ℕ := 300000 + (23000000000 * (q + 3) + 2000)
  let tupTy : Ty (Fig8CkaSig ℓ Pt) := .prod (FsEsSrcTy ℓ Pt) .bool
  let es0E : Expr OO (tupTy :: Γ) (FsEsSrcTy ℓ Pt) := .fst (.var .zero)
  let s0E : Expr OO (tupTy :: Γ) (cGsTy (FsVpSrcTy ℓ Pt)) := esG es0E
  let p0E : Expr OO (tupTy :: Γ) .bool := .snd (.var .zero)
  dsimp only [corrEC]
  refine sessOK_le (by dsimp only [Breveal]; omega) (cpaMB_let (Bb := Breveal) (cpaMB_pair hes hp) ?_)
  refine exposeGoalP ?_; intro P1
  have hRef : sokE P1 (orE (esAbort es0E) (orE (cGsWin s0E) (.not (cCorrAllowedE (q + 1) s0E p0E)))) (fun _ _ => True) 0 :=
    (cpaMB_orE (mbTriv (esAbort es0E) rfl (fun _ _ _ => trivial))
      (cpaMB_orE (mbTriv (cGsWin s0E) rfl (fun _ _ _ => trivial))
        (cpaMB_not ((fsMB cCorrAllowedE_sessOK) (q + 1) hf.fits_L (P := P1) (s := s0E) (p := p0E)
          (mbTriv s0E rfl (fun _ _ _ => trivial)) (mbTriv p0E rfl (fun _ _ _ => trivial)))))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hesRef : sokE P1 es0E (fun _ (e : FsEs ℓ Pt) => FsEsInv qep' q n i (k + 1) e) 0 :=
    mbVar es0E fun ρ' hP _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hP.2.1.1.mono hMono (Nat.le_succ k)
  refine sessOK_le (Nat.zero_add Breveal).le (cpaMB_ite_u (Bbody := Breveal) hRef
    (sessOK_conseqQ (Nat.zero_le _) (fun _ ⟨_, _⟩ _ ⟨ho, hes'⟩ => ⟨hes', fun _ h => by rw [ho] at h; cases h⟩)
      (cpaMB_ret (cpaMB_pair (cpaMB_none (ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _) (P := P1)) hesRef))) ?_)
  have hAfter := (fsMB cAfterCorrE_sessOK) hf.fits_L hf.hk
    (show sokE P1 s0E (fun _ g => FsCgsL qep' k k g) 0 from
      mbVar s0E fun ρ' hP _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hP.2.1.1.1)
    (mbTriv p0E rfl (fun _ _ _ => trivial))
  have hDoom : sokE P1 (orE (leakDoomE (q + 1) (redFsPolUni 1 i) s0E (cAfterCorrE (q + 1) s0E p0E))
      (corrDoomE (redFsPolUni 1 i) s0E p0E)) (fun _ _ => True) 0 :=
    (cpaMB_orE
      ((fsMB leakDoomE_sessOK) (q + 1) (redFsPolUni 1 i) hf.fits_L hf.htStar hf.fits_tL (P := P1)
        (g := s0E) (g' := cAfterCorrE (q + 1) s0E p0E) (mbTriv s0E rfl (fun _ _ _ => trivial))
        (hAfter.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega : 0 + 0 ≤ 0)))
      ((fsMB corrDoomE_sessOK) (redFsPolUni 1 i) hf.htStar hf.fits_tL (P := P1) (g := s0E) (p := p0E)
        (mbTriv s0E rfl (fun _ _ _ => trivial)) (mbTriv p0E rfl (fun _ _ _ => trivial)))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  refine sessOK_le (Nat.zero_add Breveal).le (cpaMB_ite_u (Bbody := Breveal) hDoom ?_ ?_)
  · exact (cpaMB_ret (cpaMB_pair (cpaMB_none (ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _) (P := P1))
      ((esSetAbort_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
        (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II)
        (sMac := fsSMac0) (qMac := fsQMac0) (vpT := FsVpSrcTy ℓ Pt) (hsT := FsHsSrcTy ℓ Pt)
        (Qes := fun _ (gh : FsCGs ℓ Pt × FsHs ℓ Pt) => FsCgsL qep' (k + 1) (k + 1) gh.1 ∧ fsHsOK ℓ q n i (k + 1) gh.2)
        hesRef (mbTriv (.bool true : Expr OO (tupTy :: Γ) .bool) rfl (fun _ _ _ => trivial))).conseq
        (fun _ h => h) (fun _ _ _ h => h) le_rfl))).conseq
      (fun _ h => h) (fun _ ⟨_, _⟩ _ ⟨ho, hes'⟩ => ⟨hes', fun _ h => by rw [ho] at h; cases h⟩)
      (by dsimp only [Breveal]; omega)
  · have hGetVp : sokE P1 (pGet (cGsSt s0E) p0E)
        (fun _ (vp : FsVp ℓ Pt) => FsVpL k vp ∧ ExtVp vp) 0 :=
      cpaMB_noOp (pGet (cGsSt s0E) p0E) rfl (fun _ _ _ => exprFitsW_pGet_eval _ _ _ trivial trivial)
        fun ρ' hP _ => by
          rcases ρ' with _ | ⟨⟨_, p0⟩, _⟩; obtain ⟨hes0, heA, heB⟩ := hP.2.1
          cases p0; exact ⟨hes0.1.1, heA⟩; exact ⟨hes0.1.2.1, heB⟩
    have hRevealCall : sokC P1 ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).reveal (esH es0E) s0E p0E (pGet (cGsSt s0E) p0E))
        (fun _ (y : Option (FsPs Pt) × FsHs ℓ Pt) => fsHsOK ℓ q n i (k + 1) y.2 ∧ ∀ st, y.1 = some st →
          (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st)))) Breveal :=
      sessOK_cpaC_mb.mp ((fsRevealC_priv_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
        (qep := q) (k := 2 * k) (k_vp := k) (trRawCap := fsTrRawCap ℓ) (ptCap := 512) (natCap := fsCapNat)
        (crBits := fsAnsCap ℓ q n .cr) (q + 1) none i hs.1 hs.2.1 hep.1 (Nat.lt_succ_of_le hk) mc.qry_cs_ok mc.qry_cr_ok
        (ctxE := s0E) (pE := p0E)
        (sessOK_cpaE_mb.mpr (mbVar (esH es0E) fun ρ' hP _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hP.2.1.1.2))
        ((sessOK_cpaE_mb.mpr hGetVp).conseq
          (fun _ h => h) (fun _ vp _ ⟨hvp0, hex⟩ => by
            rcases vp with ⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩; obtain ⟨htc, _, hvrGt, _, _, hvs, _, hsum⟩ := hvp0
            refine ⟨fun o ss ho hs0 => hvs o ho ss hs0, hvrGt, hExtVp (id0, rt0, vs0, vr0, γ0, cur0, tc0) hex, ?_, htc⟩
            rw [vrSkSum_eq_vrCostSum (id0, rt0, vs0, vr0, γ0, cur0, tc0)]; simpa using hsum) le_rfl)).conseq
        (fun _ h => h) (fun _ y _ ⟨hh', hps⟩ => ⟨FsHsInv.mono (by omega : 2 * k ≤ 2 * (k + 1)) hh', fun st hEq => by
          have hst := hps st hEq; rw [fsB0_eq q] at hst; exact fig8ROutBound_arm2_fsPriv hWin.2 hq32 hk hPt st hst⟩)
        (by dsimp only [Breveal]; omega))
    refine sessOK_le (Nat.add_zero Breveal).le (cpaMB_bind (Bb := 0) hRevealCall ?_)
    let rvResTy : Ty (Fig8CkaSig ℓ Pt) := .prod (.opt (ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _)) (FsHsSrcTy ℓ Pt)
    let Γ2 : List (Ty (Fig8CkaSig ℓ Pt)) := rvResTy :: tupTy :: Γ
    refine sessOK_le le_rfl (cpaMB_caseOpt (Bbody := 0)
      (Qa := fun _ (st : FsPs Pt) => (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st))))
      (cpaMB_noOp_eq (.fst (Expr.var (Γ := Γ2) .zero)) rfl (fun _ _ _ => trivial))
      (fun ρ2 st hP hEq => by rcases ρ2 with _ | ⟨⟨_, _⟩, _⟩; exact hP.2.2 st hEq.symm) ?_ ?_)
    · refine exposeGoalP ?_; intro P2n
      exact sessOK_conseqQ (by omega)
        (fun _ ⟨_, _⟩ _ ⟨ho, hg, hh', _⟩ => ⟨⟨hg, hh'⟩, fun _ h => by rw [ho] at h; cases h⟩)
        (cpaMB_ret (cpaMB_pair (cpaMB_none (ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _) (P := P2n))
          ((fsMB esMk_sessOK)
            (show sokE P2n (esG (.fst (Expr.var (Γ := Γ2) (.succ .zero))))
              (fun _ g => FsCgsL qep' (k + 1) (k + 1) g) 0 from
              mbVar (esG (.fst (Expr.var (Γ := Γ2) (.succ .zero)))) fun ρ2 hP _ => by
                rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact (hP.1.1.2.1.1.mono hMono (Nat.le_succ k)).1)
            (show sokE P2n (.snd (Expr.var (Γ := Γ2) .zero)) (fun _ h => fsHsOK ℓ q n i (k + 1) h) 0 from
              mbVar (.snd (Expr.var (Γ := Γ2) .zero)) fun ρ2 hP _ => by
                rcases ρ2 with _ | ⟨⟨_, _⟩, _⟩; exact hP.1.2.1)
            (show sokE P2n (.bool true : Expr OO Γ2 .bool) (fun _ _ => True) 0 from
              mbTriv (.bool true : Expr OO Γ2 .bool) rfl (fun _ _ _ => trivial)))))
    · refine exposeGoalP ?_; intro P3
      let Γ3 : List (Ty (Fig8CkaSig ℓ Pt)) := ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _ :: Γ2
      let es3E : Expr OO Γ3 (FsEsSrcTy ℓ Pt) := .fst (Expr.var (Γ := Γ3) (.succ (.succ .zero)))
      let p3E : Expr OO Γ3 .bool := .snd (Expr.var (Γ := Γ3) (.succ (.succ .zero)))
      have hAfterWk : sokE P3 (cAfterCorrE (q + 1) (esG es3E) p3E) (fun _ g1 => FsCgsL qep' (k + 1) (k + 1) g1) 0 :=
        ((fsMB cAfterCorrE_sessOK) hf.fits_L hf.hk
          (show sokE P3 (esG es3E) (fun _ g => FsCgsL qep' (k + 1) k g) 0 from
            mbVar (esG es3E) fun ρ3 hP _ => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩
              exact hP.1.1.2.1.1.1.mono_vp (fun _ hv => hv.mono (Nat.le_succ k)
                (fun _ => hMono.γ_mono (Nat.le_succ k)) (fun _ => hMono.sv_mono (Nat.le_succ k))
                (fun _ => hMono.ssv_mono (Nat.le_succ k)) (fun _ => hMono.rsv_mono (Nat.le_succ k))) le_rfl)
          (mbTriv p3E rfl (fun _ _ _ => trivial))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hSt : sokE P3 (Expr.var (Γ := Γ3) .zero)
          (fun _ (st : FsPs Pt) => (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧
            Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st)))) 0 :=
        mbVar (Expr.var (Γ := Γ3) .zero) fun ρ3 hP _ => by rcases ρ3 with _ | ⟨_, _⟩; exact hP.2
      exact sessOK_conseqQ (by omega)
        (fun _ ⟨_, _⟩ _ ⟨⟨_, hst, hoEq⟩, hg1, hh1, _⟩ => ⟨⟨hg1, hh1⟩, fun _ hEq => by rw [hoEq] at hEq; cases hEq; exact hst⟩)
        (cpaMB_ret (cpaMB_pair (cpaMB_some hSt)
          ((fsMB esMk_sessOK) hAfterWk
            (show sokE P3 (.snd (Expr.var (Γ := Γ3) (.succ .zero))) (fun _ h => fsHsOK ℓ q n i (k + 1) h) 0 from
              mbVar (.snd (Expr.var (Γ := Γ3) (.succ .zero))) fun ρ3 hP _ => by
                rcases ρ3 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hP.1.2.1)
            (show sokE P3 (esAbort es3E) (fun _ _ => True) 0 from
              mbTriv (esAbort es3E) rfl (fun _ _ _ => trivial)))))

public theorem implUniEC_fs_esInv_sessOK (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    {ExtVp : FsVp ℓ Pt → Prop} (hExtVp : ∀ vp, ExtVp vp → ∀ ep, vp.2.2.2.1 ep = some none → ep = i)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)} {qE : Expr OO Γ (ckaSMQ _ _ _ _ _ _ _ _ _ _ _ _)}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB es)
      (fun _ (ev : FsEs ℓ Pt) => FsEsInv qep' q n i k ev ∧ ExtVp ev.1.1.1 ∧ ExtVp ev.1.1.2) 0)
    (hq : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB qE)
      (fun _ (qv : CSMQ ℓ Pt) => match qv with
        | .inl (.inl (.inl (.inl x))) => fsMOK x.2.1 ∧ True
        | .inl (.inl (.inl (.inr x))) => fsMOK x.2.1 ∧ fsMOK x.2.2.1 ∧ True
        | .inl (.inl (.inr x)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
        | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
        | .inr _ => True) 0) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB (implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i es qE))
      (fun _ (out : CSMR ℓ Pt × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧
        (∀ hc, out.1 = .inl (.inl (.inl (.inl (some hc)))) → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc))) ∧
        (∀ hc, out.1 = .inl (.inl (.inl (.inr (some hc)))) → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc))) ∧
        (∀ rr, out.1 = .inl (.inl (.inr (some rr))) → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr)))) ∧
        (∀ rr, out.1 = .inl (.inr (some rr)) → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr)))) ∧
        (∀ st, out.1 = .inr (some st) → (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st))))) (fig8XS ℓ n q) := by
  let Bmax5 : ℕ := fig8XS ℓ n q
  have hBtr : 240000 * ℓ + 2900000000 * (q + 2) + 0 ≤ Bmax5 := by
    rw [Nat.add_zero]; dsimp only [Bmax5, fig8XS]
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_right ℓ (by decide : 240000 ≤ 2 ^ 20))
      (Nat.mul_le_mul_right (q + 2) (by decide : 2900000000 ≤ 2 ^ 42))) (Nat.add_le_add_right (Nat.le_add_left _ (600 * n)) _)
  have hBdl : 495 * n + 81000 * ℓ + 85000000000 * (q + 2) + 0 ≤ Bmax5 := by
    rw [Nat.add_zero]; dsimp only [Bmax5, fig8XS]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right n (by decide : 495 ≤ 600))
      (Nat.mul_le_mul_right ℓ (by decide : 81000 ≤ 2 ^ 20))) (Nat.mul_le_mul_right (q + 2) (by decide : 85000000000 ≤ 2 ^ 42))
  have hBcr : 35000000000 * (q + 2) + 0 ≤ Bmax5 := by
    rw [Nat.add_zero]; dsimp only [Bmax5, fig8XS]
    exact le_trans (Nat.mul_le_mul_right (q + 2) (by decide : 35000000000 ≤ 2 ^ 42)) (Nat.le_add_left _ _)
  rw [show implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i es qE =
    implEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (q + 1) (2 + 1) qep' maxForwardJumps
      (modeCfgEC OO ⟨false, none, i⟩) (redFsPolUni 1 i) es qE from rfl]
  refine sessOK_cpaC_mb.mpr ?_; dsimp only [implEC]
  refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_let (Bb := Bmax5) (cpaMB_pair (sessOK_cpaE_mb.mp hes) (sessOK_cpaE_mb.mp hq)) ?_)
  let tTr : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let tCh : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let tDl : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _)
  let tS3 : Ty (Fig8CkaSig ℓ Pt) := .sum tTr tCh; let tS2 : Ty (Fig8CkaSig ℓ Pt) := .sum tS3 tDl
  let tS1 : Ty (Fig8CkaSig ℓ Pt) := .sum tS2 tDl; let tupTy : Ty (Fig8CkaSig ℓ Pt) := .prod (FsEsSrcTy ℓ Pt) (ckaSMQ _ _ _ _ _ _ _ _ _ _ _ _)
  let Qa4 {Γz} : FsEnv Γz → (Bool × CM ℓ Pt × Option (BitVec 256)) → Prop := fun _ x => fsMOK x.2.1 ∧ True
  let Qb4 {Γz} : FsEnv Γz → (Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) → Prop := fun _ x => fsMOK x.2.1 ∧ fsMOK x.2.2.1 ∧ True
  let Qb3 {Γz} : FsEnv Γz → (Bool × CHdrCt ℓ Pt) → Prop := fun _ x => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
  let Qa3 {Γz} : FsEnv Γz → _ → Prop := fun ρ s => match s with | Sum.inl x => Qa4 ρ x | Sum.inr y => Qb4 ρ y
  let Qa2 {Γz} : FsEnv Γz → _ → Prop := fun ρ s => match s with | Sum.inl x => Qa3 ρ x | Sum.inr y => Qb3 ρ y
  let Qa1 {Γz} : FsEnv Γz → _ → Prop := fun ρ s => match s with | Sum.inl x => Qa2 ρ x | Sum.inr y => Qb3 ρ y
  refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_caseSum (Bbody := Bmax5) Qa1 (fun _ (_ : Bool) => True)
    (mbVar (.snd (Expr.var (Γ := tupTy :: Γ) .zero)) fun ρ1 hP _ => by
      rcases ρ1 with _ | ⟨⟨_, q0⟩, _⟩; rcases q0 with (((x | x) | x) | x) | x <;> exact hP.2.2) ?_ ?_)
  · refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_caseSum (Bbody := Bmax5) Qa2 Qb3
      (mbVar (.var .zero) fun ρ2 hP _ => by rcases ρ2 with _ | ⟨x, _⟩; rcases x with ((x | x) | x) | x <;> exact hP.2) ?_ ?_)
    · refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_caseSum (Bbody := Bmax5) Qa3 Qb3
        (mbVar (.var .zero) fun ρ3 hP _ => by rcases ρ3 with _ | ⟨x, _⟩; rcases x with (x | x) | x <;> exact hP.2) ?_ ?_)
      · refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_caseSum (Bbody := Bmax5) Qa4 Qb4
          (mbVar (.var .zero) fun ρ4 hP _ => by rcases ρ4 with _ | ⟨x, _⟩; rcases x with x | x <;> exact hP.2) ?_ ?_)
        · refine exposeGoalP ?_; intro P5
          refine sessOK_le hBtr (cpaMB_bind (Bb := 0) (sessOK_cpaC_mb.mp
            (transmitEC_fs_esInv_sessOK hWin hq32 hqep hi hk mc
              (sessOK_cpaE_mb.mpr (mbVar
                (.fst (Expr.var (Γ := tTr :: tS3 :: tS2 :: tS1 :: tupTy :: Γ)
                  (.succ (.succ (.succ (.succ .zero))))))
                fun ρ5 hP _ => by
                  rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩
                  exact hP.1.1.1.1.2.1.1))
              (sessOK_cpaE_mb.mpr (mbVar (.var .zero) fun ρ5 hP _ => by
                rcases ρ5 with _ | ⟨_, _⟩; exact hP.2)))) ?_)
          exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ6 hP _ => by
            rcases ρ6 with _ | ⟨⟨_, _⟩, _⟩
            exact ⟨hP.2.1,
              (fun hc hEq => by
                cases hEq; obtain ⟨h1, _, h2, h3⟩ := hP.2.2 hc rfl
                exact fig8ROutBound_arm0_fsPriv hq32 hk hPt hc h1 h2 h3),
              (fun _ h => by cases h), (fun _ h => by cases h),
              (fun _ h => by cases h), (fun _ h => by cases h)⟩)
        · refine exposeGoalP ?_; intro P5
          refine sessOK_le hBtr (cpaMB_bind (Bb := 0) (sessOK_cpaC_mb.mp
            (challEC_fs_esInv_sessOK hWin hq32 hqep hi hk mc
              (sessOK_cpaE_mb.mpr (mbVar
                (.fst (Expr.var (Γ := tCh :: tS3 :: tS2 :: tS1 :: tupTy :: Γ)
                  (.succ (.succ (.succ (.succ .zero))))))
                fun ρ5 hP _ => by
                  rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩
                  exact hP.1.1.1.1.2.1.1))
              (sessOK_cpaE_mb.mpr (mbVar (.var .zero) fun ρ5 hP _ => by
                rcases ρ5 with _ | ⟨_, _⟩; exact hP.2)))) ?_)
          exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ6 hP _ => by
            rcases ρ6 with _ | ⟨⟨_, _⟩, _⟩
            exact ⟨hP.2.1, (fun _ h => by cases h),
              (fun hc hEq => by
                cases hEq; obtain ⟨h1, _, h2, h3⟩ := hP.2.2 hc rfl
                exact fig8ROutBound_arm0_fsPriv hq32 hk hPt hc h1 h2 h3),
              (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩)
      · refine exposeGoalP ?_; intro P4
        refine sessOK_le hBdl (cpaMB_bind (Bb := 0)
          (deliverEC_fs_esInv_sessOK hWin hℓ hW hq32 hqep hi hk mc
            (mbVar (.fst (Expr.var (Γ := tDl :: tS2 :: tS1 :: tupTy :: Γ)
                (.succ (.succ (.succ .zero)))))
              fun ρ4 hP _ => by
                rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
                exact hP.1.1.1.2.1.1)
            (mbVar (.var .zero) fun ρ4 hP _ => by rcases ρ4 with _ | ⟨_, _⟩; exact hP.2)) ?_)
        exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ5 hP _ => by
          rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩
          exact ⟨hP.2.1, (fun _ h => by cases h), (fun _ h => by cases h),
            (fun rr hEq => by
              cases hEq
              exact fig8ROutBound_arm1_fsPriv hℓ hq32 hk rr fun t' i' mo' hr =>
                let ⟨h1, h2, h3⟩ := hP.2.2 rr rfl t' i' mo' hr
                ⟨h1, h2, fun m' hm => (h3 m' hm).2⟩),
            (fun _ h => by cases h), (fun _ h => by cases h)⟩)
    · refine exposeGoalP ?_; intro P3
      refine sessOK_le hBdl (cpaMB_bind (Bb := 0)
        (injectEC_fs_esInv_sessOK hWin hℓ hW hq32 hqep hi hk mc
          (mbVar (.fst (Expr.var (Γ := tDl :: tS1 :: tupTy :: Γ) (.succ (.succ .zero))))
            fun ρ3 hP _ => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩
              exact hP.1.1.2.1.1)
          (mbVar (.var .zero) fun ρ3 hP _ => by rcases ρ3 with _ | ⟨_, _⟩; exact hP.2)) ?_)
      exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ4 hP _ => by
        rcases ρ4 with _ | ⟨⟨_, _⟩, _⟩
        exact ⟨hP.2.1, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
          (fun rr hEq => by
            cases hEq
            exact fig8ROutBound_arm1_fsPriv hℓ hq32 hk rr fun t' i' mo' hr =>
              let ⟨h1, h2, h3⟩ := hP.2.2 rr rfl t' i' mo' hr
              ⟨h1, h2, fun m' hm => (h3 m' hm).2⟩),
          (fun _ h => by cases h)⟩)
  · refine exposeGoalP ?_; intro P2
    refine sessOK_le hBcr (cpaMB_bind (Bb := 0)
      (corrEC_fs_sessOK hWin hq32 hPt hqep hi hk hExtVp mc
        (mbVar (.fst (Expr.var (Γ := .bool :: tupTy :: Γ) (.succ .zero)))
          fun ρ2 hP _ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hP.1.2.1)
        (mbTriv (.var .zero) rfl (fun _ _ _ => trivial))) ?_)
    exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ3 hP _ => by
      rcases ρ3 with _ | ⟨⟨_, _⟩, _⟩
      exact ⟨hP.2.1, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => by cases h), (fun st hEq => by cases hEq; exact hP.2.2 st rfl)⟩)

public theorem redFSPrivUni_init_fs_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        ((redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i :
          CostedReduction OO II _ _ .unit .unit .bool .bool).init))
      (fun _ (y : Unit × FsEs ℓ Pt) =>
        FsEsInv qep' q n i 0 y.2 ∧
        (∀ ep, y.2.1.1.1.2.2.2.1 ep = some none → ep = i) ∧
        (∀ ep, y.2.1.1.2.2.2.2.1 ep = some none → ep = i)) (fig8XI ℓ q - 560000) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 (Nat.zero_le q); have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  have hCore : sokC P (initFSEStateC (q + 1) ⟨false, none, i⟩ 0 (.bool false : Expr OO [.unit] .bool))
      (fun _ (es : FsEs ℓ Pt) => FsEsInv qep' q n i 0 es ∧
        (∀ ep, es.1.1.1.2.2.2.1 ep = some none → ep = i) ∧ (∀ ep, es.1.1.2.2.2.2.1 ep = some none → ep = i))
      (40000000 * (q + 2)) :=
    sessOK_cpaC_mb.mp ((initFSEStateC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      (qep := q) (trRawCap := fsTrRawCap ℓ) (ptCap := 512) (natCap := fsCapNat) (crBits := fsAnsCap ℓ q n .cr)
      hWin.1 (q + 1) ⟨false, none, i⟩ 0 hs.1 hs.2.1 hs.2.2.1 hep.1 hs.2.2.1
      (fun p1 p2 _ _ => mc.ptEq_le p1 p2) (mc.samp_nonI_ok .kr (by decide)) (mc.samp_nonI_ok .kc (by decide))
      mc.lamI_ok mc.prngInit_ok mc.prngUp_ok mc.samp_i_ok (mc.samp_nonI_ok .k (by decide))
      mc.ckaInitA_ok mc.ckaInitB_ok mc.fsInitS_ok mc.fsInitR_ok (Γ := [.unit]) (P := P)
      (sessOK_cpaE_mb.mpr (mbTriv (.bool false : Expr OO [.unit] .bool) rfl (fun _ _ _ => trivial)))).conseq
      (fun _ h => h) (fun _ es _ ⟨⟨_, _, b0, hes1, hvA, hvB⟩, hhs, _⟩ => by
        obtain ⟨hvA', heA⟩ := fsVpInv_zero_imp (ℓ := ℓ) hvA; obtain ⟨hvB', heB⟩ := fsVpInv_zero_imp (ℓ := ℓ) hvB
        exact ⟨⟨by rw [hes1]; exact CgsInv.init b0 hvA' hvB' qep' (fsTrRawCap ℓ) (fsMCap ℓ) 512 fsCapNat, hhs⟩,
          by rw [hes1]; exact heA, by rw [hes1]; exact heB⟩)
      (by clear! A Wd P; dsimp only [fsRootBranchBudget]; omega))
  rw [show ((redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i :
      CostedReduction OO II _ _ .unit .unit .bool .bool).init) =
    .bind (initFSEStateC (q + 1) ⟨false, none, i⟩ 0 (.bool false)) (.ret (.pair .unit (.var .zero))) from rfl]
  refine sessOK_cpaC_mb.mpr (sessOK_le ?_ (cpaMB_bind 0 hCore (cpaMB_ret (cpaMB_noOp (.pair .unit (.var .zero)) rfl
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _⟩; exact hP.2)))))
  rw [Nat.add_zero]; dsimp only [fig8XI]
  have hq2 : 40000000 * (q + 2) + 560000 ≤ 2 ^ 32 * (q + 2) :=
    le_trans (by omega : 40000000 * (q + 2) + 560000 ≤ 41000000 * (q + 2))
      (Nat.mul_le_mul_right (q + 2) (by decide : 41000000 ≤ 2 ^ 32))
  exact Nat.le_sub_of_add_le (le_trans hq2 (Nat.le_add_left _ _))

public theorem redFSPrivUniCoin_init_fs_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        ((redFSPrivUniCoinProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i :
          CostedReduction OO II _ _ .unit .unit .bool .bool).init))
      (fun _ (y : Unit × FsEs ℓ Pt) =>
        FsEsInv qep' q n i 0 y.2 ∧
        (∀ ep, y.2.1.1.1.2.2.2.1 ep = some none → ep = i) ∧
        (∀ ep, y.2.1.1.2.2.2.2.1 ep = some none → ep = i)) (fig8XI ℓ q - 560000) :=
  redFSPrivUni_init_fs_sessOK hWin hq32 hqep hi mc

end EngineParametric

public theorem fsCertAnsRe_gsuppFiniteAll {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)) :=
  fsCertAns_gsuppFiniteAll hLaw w n q _

private theorem fsMacroCerts_queries {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    let hw0 := pos_of_ramWordWindow hWin
    let A := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (fsQC C K Dh encPt encT decT lam w hw0 n q)).W
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (MB.queryMacro .cs))
      (fun _ (y : Option FsSS) => ∀ ss, y = some ss → ss.2 ≤ fsCapNat) 300000 ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (MB.queryMacro .cr))
      (fun _ (y : Option (FsSS × FsRS)) => ∀ ss rs, y = some (ss, rs) →
        ss.2 ≤ fsCapNat ∧ rs.2.1 ≤ fsCapNat ∧
        (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ fsAnsCap ℓ q n .cr)
      (23000000000 * (q + 3) + 2000) ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsTrPre ℓ (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (MB.queryMacro .tr))
      (fun _ (y : Option FsLct) => ∀ ct, y = some ct → ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
      (10000 * ℓ + 2600000000) ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsChPre ℓ (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (MB.queryMacro .ch))
      (fun _ (y : Option FsLct) => ∀ ct, y = some ct → ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
      (16000 * ℓ + 2800000000) ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsDlIjPre ℓ n (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (MB.queryMacro .dl))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
        idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
      (340 * n + 10000 * ℓ + 3000000000) ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsDlIjPre ℓ n (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (MB.queryMacro .ij))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
        idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
      (340 * n + 10000 * ℓ + 3000000000) := by
  intro hw0 A Wd MB
  have hw192 := hWin.2; have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hQLen : ∀ (hdr : FsHdr Pt) (ct : FsLct), Fits w hdr.1 → optPtBitsLe 512 hdr.2 →
      Fits w ct.1 → ct.2.1.1.length ≤ fsWLen ℓ n →
      (BitCodec.encode hdr).length + (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) ct)).length ≤
        9 * fsWLen ℓ n + 1611 := fun hdr ct h1 h2 h3 h4 => by
    have := encode_hdr_len_le_901 hw192 hdr h1 h2
    have := encode_lct_len_le (Pt := Pt) hw192 ct h3 h4; omega
  have hDl : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsDlIjPre ℓ n (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (MB.queryMacro .dl))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo',
        y = some (.inr (idx, mo')) → idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
      (340 * n + 10000 * ℓ + 3000000000) :=
    sessOK_with_envFits fun ρ₀ hρ₀ => by
      rcases ρ₀ with _ | ⟨x₀, _⟩
      exact (fsQueryMacro_dl_sessOK C K Dh encPt encT decT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
        (A := A) (Wd := Wd) (P := fun x _ => x = x₀ ∧ FsDlIjPre ℓ n x)
        (Q := fun _ _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) =>
          ∀ idx mo', y = some (.inr (idx, mo')) →
            idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
        (B := 340 * n + 10000 * ℓ + 3000000000)
        (fun x _ ⟨hx, hdl⟩ => by
          subst hx; rcases x with ⟨hdr, ct⟩
          have hxq := fsQC_dl_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) hw0 n q (hdr, ct)
          have hql : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl (hdr, ct)) :
              (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 9 * fsWLen ℓ n + 1620 := by
            dsimp only [fsHdrToQ]; simp only [encode_sum_inr, encode_sum_inl, List.length_cons]
            rw [encode_prod_length]; dsimp only
            have := hQLen hdr ct hρ₀.1.1.1 hdl.1 hρ₀.1.2.1 hdl.2; omega
          refine hxq.trans ?_; dsimp only [fsWLen] at hql
          generalize (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl (hdr, ct)) :
            (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = Lq at hql ⊢; omega)
        (fun _ _ y _ hy => by
          obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .dl hy
          refine ⟨hval, fun idx mo' hy' => ?_⟩
          subst hy'; have : idx < fsCapNat + 1 := hnat.1
          exact ⟨by omega, fun m hm => by subst hm; exact dlIj_ans_post (Pt := Pt) idx m hlen⟩)).conseq
        (fun _ ⟨hEq, hdl⟩ => ⟨by subst hEq; rfl, hdl⟩) (fun _ _ _ h => h) le_rfl
  have hIj : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsDlIjPre ℓ n (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (MB.queryMacro .ij))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo',
        y = some (.inr (idx, mo')) → idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
      (340 * n + 10000 * ℓ + 3000000000) :=
    sessOK_with_envFits fun ρ₀ hρ₀ => by
      rcases ρ₀ with _ | ⟨x₀, _⟩
      exact (fsQueryMacro_ij_sessOK C K Dh encPt encT decT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
        (A := A) (Wd := Wd) (P := fun x _ => x = x₀ ∧ FsDlIjPre ℓ n x)
        (Q := fun _ _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) =>
          ∀ idx mo', y = some (.inr (idx, mo')) →
            idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
        (B := 340 * n + 10000 * ℓ + 3000000000)
        (fun x _ ⟨hx, hij⟩ => by
          subst hx; rcases x with ⟨hdr, ct⟩
          have hxq := fsQC_ij_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) hw0 n q (hdr, ct)
          have hql : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij (hdr, ct)) :
              (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 9 * fsWLen ℓ n + 1620 := by
            dsimp only [fsHdrToQ]; simp only [encode_sum_inr, List.length_cons]
            rw [encode_prod_length]; dsimp only
            have := hQLen hdr ct hρ₀.1.1.1 hij.1 hρ₀.1.2.1 hij.2; omega
          refine hxq.trans ?_; dsimp only [fsWLen] at hql
          generalize (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij (hdr, ct)) :
            (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = Lq at hql ⊢; omega)
        (fun _ _ y _ hy => by
          obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .ij hy
          refine ⟨hval, fun idx mo' hy' => ?_⟩
          subst hy'; have : idx < fsCapNat + 1 := hnat.1
          exact ⟨by omega, fun m hm => by subst hm; exact dlIj_ans_post (Pt := Pt) idx m hlen⟩)).conseq
        (fun _ ⟨hEq, hij⟩ => ⟨by subst hEq; rfl, hij⟩) (fun _ _ _ h => h) le_rfl
  refine ⟨?_, ?_, ?_, ?_, hDl, hIj⟩
  · exact fsQueryMacro_cs_sessOK C K Dh encPt encT decT idOf lam (fsB0 q)
      ($ᵗ (BitVec 256)) (A := A) (Wd := Wd) (P := fun _ _ => True)
      (Q := fun _ _ (y : Option FsSS) => ∀ ss, y = some ss → ss.2 ≤ fsCapNat) (B := 300000)
      (fun _ _ => (fsQC_cs_XQ_le hw0 n q).trans (by omega))
      (fun _ y _ hy => by
        obtain ⟨_, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .cs hy
        refine ⟨hval, fun ss hss => ?_⟩
        subst hss; have : ss.2 < fsCapNat + 1 := hnat.2; omega)
  · exact fsQueryMacro_cr_sessOK C K Dh encPt encT decT idOf lam (fsB0 q)
      ($ᵗ (BitVec 256)) (A := A) (Wd := Wd) (P := fun _ _ => True)
      (Q := fun _ _ (y : Option (FsSS × FsRS)) => ∀ ss rs, y = some (ss, rs) →
        ss.2 ≤ fsCapNat ∧ rs.2.1 ≤ fsCapNat ∧
        (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ fsAnsCap ℓ q n .cr)
      (B := 23000000000 * (q + 3) + 2000)
      (fun _ _ => (fsQC_cr_XQ_le hw0 n q).trans (by generalize fsQ q = fq at hfsQ ⊢; omega))
      (fun _ y _ hy => by
        obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .cr hy
        refine ⟨hval, fun ss rs hsr => ?_⟩; subst hsr
        have h1 : ss.2 < fsCapNat + 1 := hnat.1.2
        have h2 : rs.2.1 < fsCapNat + 1 := hnat.2.2.1
        change (BitCodec.encode (some (fsSendStOfV (ℓ := ℓ) (Pt := Pt) ss,
          fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs))).length ≤ fsAnsCap ℓ q n .cr at hlen
        rw [encode_option_some_len, encode_prod_length] at hlen; dsimp only at hlen
        generalize fsAnsCap ℓ q n .cr = capCr at hlen ⊢
        exact ⟨by omega, by omega, by omega⟩)
  · exact sessOK_with_envFits fun ρ₀ hρ₀ => by
      rcases ρ₀ with _ | ⟨x₀, _⟩
      exact (fsQueryMacro_tr_sessOK C K Dh encPt encT decT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
        (A := A) (Wd := Wd) (P := fun x _ => x = x₀ ∧ FsTrPre ℓ x)
        (Q := fun _ _ (y : Option FsLct) => ∀ ct, y = some ct →
          ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
        (B := 10000 * ℓ + 2600000000)
        (fun x _ ⟨hx, htr⟩ => by
          subst hx
          have hxq := fsQC_tr_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) hw0 n q x
          have hql : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .tr x) :
              (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
              18 * fsMCap ℓ + 8 * ℓ + 1220 := by
            rcases x with ⟨hdr, m⟩
            dsimp only [fsHdrToQ]
            simp only [encode_sum_inr, encode_sum_inl, List.length_cons]
            rw [encode_prod_length]; dsimp only
            have := encode_hdr_len_le_901 hw192 hdr hρ₀.1.1.1 htr.1
            have := encode_msg_len_le (Pt := Pt) m htr.2.1 htr.2.2
            omega
          refine hxq.trans ?_; dsimp only [fsMCap] at hql
          generalize (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .tr x) :
            (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = Lq at hql ⊢; omega)
        (fun _ _ y _ hy => by
          obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .tr hy
          exact ⟨hval, fun ct hct => by
            subst hct; exact trCh_ans_post ct hnat.1 hlen⟩)).conseq
        (fun _ ⟨hEq, htr⟩ => ⟨by subst hEq; rfl, htr⟩) (fun _ _ _ h => h) le_rfl
  · exact sessOK_with_envFits fun ρ₀ hρ₀ => by
      rcases ρ₀ with _ | ⟨x₀, _⟩
      exact (fsQueryMacro_ch_sessOK C K Dh encPt encT decT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
        (A := A) (Wd := Wd) (P := fun x _ => x = x₀ ∧ FsChPre ℓ x)
        (Q := fun _ _ (y : Option FsLct) => ∀ ct, y = some ct →
          ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
        (B := 16000 * ℓ + 2800000000)
        (fun x _ ⟨hx, hch⟩ => by
          subst hx
          have hxq := fsQC_ch_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) hw0 n q x
          have hql : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ch x) :
              (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
              36 * fsMCap ℓ + 16 * ℓ + 1520 := by
            rcases x with ⟨hdr, m0, m1⟩
            dsimp only [fsHdrToQ]
            simp only [encode_sum_inr, encode_sum_inl, List.length_cons]
            rw [encode_prod_length (hdr, _), encode_prod_length ((lpubOfV m0.1, m0.2), _)]
            dsimp only
            have := encode_hdr_len_le_901 hw192 hdr hρ₀.1.1.1 hch.1
            have := encode_msg_len_le (Pt := Pt) m0 hch.2.1 hch.2.2.1
            have := encode_msg_len_le (Pt := Pt) m1 hch.2.2.2.1 hch.2.2.2.2
            omega
          refine hxq.trans ?_; dsimp only [fsMCap] at hql
          generalize (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ch x) :
            (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = Lq at hql ⊢; omega)
        (fun _ _ y _ hy => by
          obtain ⟨hlen, hval, hnat⟩ := fsChalAnsA_at_proj (capPrim := 0) .ch hy
          exact ⟨hval, fun ct hct => by
            subst hct; exact trCh_ans_post ct hnat.1 hlen⟩)).conseq
        (fun _ ⟨hEq, hch⟩ => ⟨by subst hEq; rfl, hch⟩) (fun _ _ _ h => h) le_rfl

private noncomputable def fsPrimQB {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (pos_of_ramWordWindow hWin)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W :=
  primQueryBnd_of_sessDynKit_opCap (fsaeadHeaderWireBij ℓ Pt) (pos_of_ramWordWindow hWin)
    (sessOpAnsCap ℓ)
    (fsChalQC_tight w (pos_of_ramWordWindow hWin) (fsAnsCap ℓ q n) fsCapNat) hWin.1 hWin.2 hfin
    (fun p => Nat.le_trans (hPt p) (by decide))

private theorem fsMacroCerts_fsSendRecv {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    let hw0 := pos_of_ramWordWindow hWin
    let A := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
      (fsQC C K Dh encPt encT decT lam w hw0 n q)).W
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, hdr, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ optPtBitsLe 512 hdr.2 ∧
        pub.2.1.length ≤ fsMCap ℓ ∧ optBytesLen pub.2.2.2 ≤ fsMCap ℓ)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro
          CKAOp.fsSend))
      (fun ρ (res : FsSS × FsLct) =>
        res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ fsLocalRawCap ℓ)
      (120000 * ℓ + 800000000) ∧
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (fsB0 q + maxForwardJumps) ∧
        wsc.1.1.length ≤ fsWLen ℓ n ∧ optPtBitsLe 512 hdr.2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro
          (.fsReceive (fsB0 q))))
      (fun ρ (res : Option (FsRS × ℕ × FsMsg ℓ)) => ∀ rs' i' pub m,
        res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min (fsB0 q) (envHd ρ).1.2.2.length + maxForwardJumps ∧ i' ≤ fsB0 q ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      (495 * n + 80000 * ℓ + 160000000000) := by
  intro hw0 A Wd
  have hw64 := hWin.1; have hw192 := hWin.2
  have hbc : fsLocalRawCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have hB0Fit : Fits w (fsB0 q) ∧ Fits w (fsB0 q + maxForwardJumps) := by
    rw [fsB0_eq]; exact ⟨fits_const_le hw64 (by dsimp only [maxForwardJumps]; omega),
      fits_const_le hw64 (by dsimp only [maxForwardJumps]; omega)⟩
  have hHeadS := fitsBytesHead_of_ramWidthOK hWin hℓ hW
    (byteCap := max (fsLocalRawCap ℓ + fsMCap ℓ + fsMCap ℓ) (fsLocalRawCap ℓ))
    (by dsimp only [fsMCap]; rw [hbc]; omega)
  have hHeadR := fitsBytesHead_of_ramWidthOK hWin hℓ hW
    (byteCap := 2 * fsWLen ℓ n + 80) (by dsimp only [fsWLen]; omega)
  generalize hqb : fsPrimQB C K Dh encPt encT decT lam hWin hPt hfin = qb
  have heq := primQueryBnd_opCap_eqs (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) hw0
    (fsChalQC_tight w hw0 (fsAnsCap ℓ q n) fsCapNat) hw64 hw192 hfin
    (fun p => Nat.le_trans (hPt p) (by decide))
  rw [show primQueryBnd_of_sessDynKit_opCap (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ)
    (fsChalQC_tight w hw0 (fsAnsCap ℓ q n) fsCapNat) hw64 hw192 hfin
    (fun p => Nat.le_trans (hPt p) (by decide)) = qb from hqb] at heq
  clear hqb
  obtain ⟨hpt, hhmac, hder, haenc, hsbase, hsslope, hmacB, hmacS, hadecB, hadecS, _⟩ := heq
  constructor
  · exact (fsSendExpr_fits_of_head (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hw64 hw192
      (fsLocalRawCap ℓ) (fsMCap ℓ) (fsMCap ℓ) (120000 * ℓ + 800000000)
      (primAnsOk_fs_opCap (ℓ := ℓ) (capNat := fsCapNat) C K Dh encPt encT decT lam hw0
        (fsAnsCap ℓ q n)) qb hHeadS
      (by rw [hpt, hhmac, hder, haenc, hsbase, hsslope, hbc]; dsimp only [fsMCap]; clear! qb; omega)).conseq
      (fun _ h => h) (fun _ _ _ hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩) le_rfl
  · exact fsRecvExpr_fits_of_head (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hw64 hw192 hℓ
      (fsB0 q) (fsB0 q) (fsWLen ℓ n) (495 * n + 80000 * ℓ + 160000000000) qb hB0Fit.2 hB0Fit.1
      hHeadR (by
        rw [hpt, hhmac, hder, hmacB, hmacS, hadecB, hadecS]; clear! qb
        have hSlope :
            1377 * (10 * (fsWLen ℓ n / 32)) + 1377 * ((fsWLen ℓ n + 8) / w) +
              (873 + max 873 873) * (fsWLen ℓ n + 8) ≤
              489 * (n + 32 * ℓ + 2360000) + 15000 :=
          fsRecv_n_slope_exact hw64 (by dsimp only [fsWLen]; omega)
        have hmaxPt : max 155000 (3164048 + w) = 3164048 + w := Nat.max_eq_right (by omega)
        rw [hmaxPt]
        have hL32 : 1377 * (2 * (ℓ / 32)) ≤ 2754 * ℓ := by omega
        omega)

private theorem fsMacroCerts_ops {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    let hw0 := pos_of_ramWordWindow hWin
    let A := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
      (fsQC C K Dh encPt encT decT lam w hw0 n q)).W
    let op := fun o => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro o)
    (∀ p1 p2 : Pt, Wd.q (grpTag C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .ptEq) (p1, p2) ≤ 3250000) ∧
    ((∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ 10000) ∧
     (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ 10000) ∧
     (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ 10000) ∧
     (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ 200 * ℓ + 20000) ∧
     Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ 50000 ∧
     Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ 50000 ∧
     Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ 50000) ∧
    (∀ x y : List (BitVec 8), x.length ≤ fsTrRawCap ℓ →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 200000000) ∧
    (∀ x y : List (BitVec 8), y.length ≤ fsMCap ℓ →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 100000000) ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True) (op .ckaInitA) (fun _ (g : FsΓ Pt) => fsΓOK 0 g) 6300000 ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True) (op .ckaInitB) (fun _ (g : FsΓ Pt) => fsΓOK 0 g) 0 ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ : Env [.prod ckaStT BV256, .prod IdKey IdKey] => fsΓOK 0 (envHd ρ).1)
      (op .ckaSend)
      (fun _ (y : FsΓ Pt × Pt × Pt) =>
        fsΓOK 0 y.1 ∧ (BitCodec.encode y.2.1).length ≤ 512 ∧ (BitCodec.encode y.2.2).length ≤ 512) 9500000 ∧
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod ckaStT PtT, .prod IdKey IdKey] =>
        fsΓOK 0 (envHd ρ).1 ∧ (BitCodec.encode (envHd ρ).2).length ≤ 512)
      (op .ckaReceive) (fun _ (y : FsΓ Pt × Pt) => fsΓOK 0 y.1 ∧ (BitCodec.encode y.2).length ≤ 512) 3200000 ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True) (op .prngInit) (fun _ _ => True) 0 ∧
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] => (BitCodec.encode (envHd ρ).2).length ≤ 512)
      (op .prngUp) (fun _ _ => True) 6350000 ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True) (op .fsInitSender) (fun _ (s : FsSS) => s.2 = 0) 0 ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True) (op .fsInitReceiver) (fun _ (rs : FsRS) => rs = (rs.1, (0, []))) 0 ∧
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True) (op .lamI) (fun _ (ik : Pt) => (BitCodec.encode ik).length ≤ 512) 3100000 := by
  intro hw0 A Wd op
  have hw64 := hWin.1; have hw192 := hWin.2
  generalize hqb : fsPrimQB C K Dh encPt encT decT lam hWin hPt hfin = qb
  have heq := primQueryBnd_opCap_eqs (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) hw0
    (fsChalQC_tight w hw0 (fsAnsCap ℓ q n) fsCapNat) hw64 hw192 hfin
    (fun p => Nat.le_trans (hPt p) (by decide))
  rw [show primQueryBnd_of_sessDynKit_opCap (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ)
    (fsChalQC_tight w hw0 (fsAnsCap ℓ q n) fsCapNat) hw64 hw192 hfin
    (fun p => Nat.le_trans (hPt p) (by decide)) = qb from hqb] at heq
  clear hqb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbase, hlam, hdh, hextr, hrexp, hptEq, _⟩ := heq
  obtain ⟨hBL, hU64L, hBVL, hU32E, hU64E, hBVE, hPlE⟩ :=
    Fig8RegimeSimCommon.pureOp_lit_bounds_of_primQB qb
  refine ⟨fun p1 p2 => (qb.ok_ptEq (p1, p2)).trans (by rw [hptEq]; clear! qb; omega),
    ⟨hU64E, hBVE, hU32E, fun p => (hPlE p).trans (by omega),
     hBL, hU64L.trans (by omega), hBVL.trans (by omega)⟩,
    fun x y hx => by
      have h := bytesEq_work_le qb x y
      have hdiv : min x.length y.length / w ≤ fsTrRawCap ℓ / 64 :=
        (Nat.div_le_div_right ((Nat.min_le_left _ _).trans hx)).trans (Nat.div_le_div_left hw64 (by omega))
      dsimp only [Wd, fsQC, fsTrRawCap, pureOpSite] at hdiv h ⊢; clear! qb; omega,
    fun x y hy => by
      have h := bytesEq_work_le qb x y
      have hdiv : min x.length y.length / w ≤ fsMCap ℓ / 64 :=
        (Nat.div_le_div_right ((Nat.min_le_right _ _).trans hy)).trans (Nat.div_le_div_left hw64 (by omega))
      dsimp only [Wd, fsQC, fsMCap, pureOpSite] at hdiv h ⊢; clear! qb; omega,
    (ckaInitAExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hw64
      (fun p => (hPt p).trans (by decide)) qb _).conseq (fun _ h => h)
      (fun _ g _ _ => by cases g with | inl p => exact hPt p | inr _ => trivial)
      (by rw [hbase, hdh]; clear! qb; omega),
    (ckaInitBExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) _).conseq (fun _ h => h)
      (fun _ g _ _ => by cases g with | inl p => exact hPt p | inr _ => trivial) le_rfl,
    (ckaSendExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hw64
      (fun p => (hPt p).trans (by decide)) qb _).conseq (fun _ h => h)
      (fun _ y _ _ => ⟨by cases y.1 with | inl p => exact hPt p | inr _ => trivial, hPt y.2.1, hPt y.2.2⟩)
      (by rw [hbase, hdh]; clear! qb; omega),
    (ckaRecvExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hw64
      (fun p => (hPt p).trans (by decide)) qb _).conseq (fun _ h => h)
      (fun _ y _ _ => ⟨by cases y.1 with | inl p => exact hPt p | inr _ => trivial, hPt y.2⟩)
      (by rw [hbase, hdh]; clear! qb; omega),
    prngInitExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) _,
    (prngUpExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hw64 qb _).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by rw [hextr, hrexp]; clear! qb; omega),
    fsInitSendExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hw64 _,
    (fsInitRecvExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hw64 _).conseq
      (fun _ h => h) (fun _ rs _ ⟨h1, h2⟩ => by rcases rs with ⟨_, _, _⟩; dsimp only at h1 h2; subst h1 h2; rfl) le_rfl,
    (lamIExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hw64
      (fun p => (hPt p).trans (by decide)) qb _).conseq
      (fun _ h => h) (fun _ ik _ _ => hPt ik) (by rw [hlam]; clear! qb; omega)⟩

public theorem fsMacroCerts_of_slice {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam (pos_of_ramWordWindow hWin)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W := by
  have hw64 := hWin.1; have hw192 := hWin.2
  obtain ⟨hcs, hcr, htr, hch, hdl, hij⟩ := fsMacroCerts_queries hWin C K Dh encPt encT decT idOf lam hfin
  obtain ⟨hfsSend, hfsRecv⟩ := fsMacroCerts_fsSendRecv hWin hℓ hW hq32 hPt C K Dh encPt encT decT idOf lam hfin
  obtain ⟨hptEq, hsmall, hbeqTr, hbeqM, hckaIA, hckaIB, hckaS, hckaR, hprI, hprU, hfsIS, hfsIR, hlamI⟩ :=
    fsMacroCerts_ops hWin hℓ hPt C K Dh encPt encT decT idOf lam hfin
  refine
    { ptEq_le := hptEq
      small_le := hsmall
      bytesEq_trRaw_le := hbeqTr
      bytesEq_mCap_le := hbeqM
      ckaInitA_ok := hckaIA
      ckaInitB_ok := hckaIB
      ckaSend_ok := hckaS
      ckaReceive_ok := hckaR
      prngInit_ok := hprI
      prngUp_ok := hprU
      fsInitS_ok := hfsIS
      fsInitR_ok := hfsIR
      lamI_ok := hlamI
      fsSend_ok := hfsSend
      fsRecv_ok := hfsRecv
      samp_nonI_ok := fun s hs =>
        (fsSampMacro_sessOK_fsQC_opCap hw64 hw192 RAMMacros.none n q hLaw hPt idOf (fsB0 q)
          ($ᵗ (BitVec 256)) (K_b := 512) (N_b := 0) le_rfl s).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial)
          (by cases s <;> first | exact absurd rfl hs | exact le_rfl)
      samp_i_ok :=
        (fsSampMacro_sessOK_fsQC_opCap hw64 hw192 RAMMacros.none n q hLaw hPt idOf (fsB0 q)
          ($ᵗ (BitVec 256)) (K_b := 512) (N_b := 0) le_rfl .i).conseq
          (fun _ h => h) (fun _ ir _ _ => hPt ir)
          (by clear! hcs hcr htr hch hdl hij hfsSend hfsRecv hptEq hsmall hbeqTr hbeqM hckaIA hckaIB hckaS hckaR hprI hprU hfsIS hfsIR hlamI; dsimp only; omega)
      qry_cs_ok := hcs
      qry_cr_ok := hcr
      qry_tr_ok := htr
      qry_ch_ok := hch
      qry_dl_ok := hdl
      qry_ij_ok := hij }

/-! ## §4. `fig8QinOf` Unpacker, Unified Clamp Peeler, & `#48`/`#49` `Fig8SimPkg` Closers -/

public section

theorem fig8QinOf_valFitsW {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ t, fig8QinOf Pt ℓ w n t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) :=
  Fig8RegimeSimCommon.fig8QinOf_valFitsW hWin hℓ hW

theorem adaptQVal_fsQin_bounds {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (t : (Fig8G Pt ℓ).Domain)
    (ht : fig8QinOf Pt ℓ w n t) :
    match adaptQVal ((fig8SmCodec ℓ Pt).qenc t) with
    | .inl (.inl (.inl (.inl x))) =>
        (x.2.1.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ fsMCap ℓ) ∧ True
    | .inl (.inl (.inl (.inr x))) =>
        (x.2.1.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ fsMCap ℓ) ∧
        (x.2.2.1.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen x.2.2.1.1.2.2.2 ≤ fsMCap ℓ) ∧ True
    | .inl (.inl (.inr x)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
    | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
    | .inr _ => True := by
  have hfit := ht.2
  have hmsgLen : ∀ (pn : BitVec 32) (pq : List (BitVec 8))
      (salt : CryptoGames.Ratchet.LibsignalInst.Salt32) (ad? : Option (List (BitVec 8))) (pl : Plain ℓ),
      9 * (pq.length + optBytesLen ad?) + 8 * ℓ ≤
        (BitCodec.encode ((⟨pn, pq, salt, ad?⟩ : LibsignalMsgPublicPart), pl)).length := by
    intro pn pq salt ad? pl
    change _ ≤ ((BitCodec.encode pn ++ (BitCodec.encode pq ++
      (BitCodec.encode salt ++ BitCodec.encode ad?))) ++ BitCodec.encode pl).length
    cases ad? <;> (simp only [List.length_append, encode_bv8_list_len,
      encode_option_none_len, encode_option_some_len, encode_plain_len, optBytesLen]; omega)
  have hctLen : ∀ (hdr : ℕ × Option Pt) (idx : ℕ) (ser : List (BitVec 8))
      (tag : BitVec 64) (salt : CryptoGames.Ratchet.LibsignalInst.Salt32),
      9 * ser.length ≤ (BitCodec.encode (hdr, (idx, ((ser, tag), salt)))).length := by
    intro hdr idx ser tag salt
    change _ ≤ (BitCodec.encode hdr ++ (BitCodec.encode idx ++
      ((BitCodec.encode ser ++ BitCodec.encode tag) ++ BitCodec.encode salt))).length
    simp only [List.length_append, encode_bv8_list_len]; omega
  rcases t with (((⟨p, ⟨⟨pn, pq, salt, ad?⟩, pl⟩, r⟩ |
    ⟨p, ⟨⟨pn0, pq0, salt0, ad0?⟩, pl0⟩, ⟨⟨pn1, pq1, salt1, ad1?⟩, pl1⟩, r⟩) |
    ⟨p, hdr, ⟨idx, ⟨ser, tag⟩, salt⟩⟩) | ⟨p, hdr, ⟨idx, ⟨ser, tag⟩, salt⟩⟩) | p
  · have hm := hmsgLen pn pq salt ad? pl
    dsimp only [fig8QueryFit, fsMCap, sessSendMaxF8, adaptQVal, fig8SmCodec, ReductionDsl.lpubV] at hfit ⊢
    change (false :: false :: false :: false :: (BitCodec.encode p ++
      (BitCodec.encode ((⟨pn, pq, salt, ad?⟩ : LibsignalMsgPublicPart), pl) ++ BitCodec.encode r))).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append] at hfit
    exact ⟨⟨by omega, by omega⟩, trivial⟩
  · have hm0 := hmsgLen pn0 pq0 salt0 ad0? pl0; have hm1 := hmsgLen pn1 pq1 salt1 ad1? pl1
    dsimp only [fig8QueryFit, fsMCap, sessSendMaxF8, adaptQVal, fig8SmCodec, ReductionDsl.lpubV] at hfit ⊢
    change (false :: false :: false :: true :: (BitCodec.encode p ++
      (BitCodec.encode ((⟨pn0, pq0, salt0, ad0?⟩ : LibsignalMsgPublicPart), pl0) ++
        (BitCodec.encode ((⟨pn1, pq1, salt1, ad1?⟩ : LibsignalMsgPublicPart), pl1) ++ BitCodec.encode r)))).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append] at hfit
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · have hc := hctLen hdr idx ser tag salt
    dsimp only [fig8QueryFit, adaptQVal, fig8SmCodec, fig8CtV, lctV, wireSaltCtV, fsWLen, sessQueryMaxF8] at hfit ⊢
    change (false :: false :: true ::
      (BitCodec.encode p ++ BitCodec.encode (hdr, (idx, ((ser, tag), salt))))).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append] at hfit
    exact ⟨Fig8RegimeSimCommon.optPtBitsLe_of_hPt hPt hdr.2, by omega⟩
  · have hc := hctLen hdr idx ser tag salt
    dsimp only [fig8QueryFit, adaptQVal, fig8SmCodec, fig8CtV, lctV, wireSaltCtV, fsWLen, sessQueryMaxF8] at hfit ⊢
    change (false :: true ::
      (BitCodec.encode p ++ BitCodec.encode (hdr, (idx, ((ser, tag), salt))))).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append] at hfit
    exact ⟨Fig8RegimeSimCommon.optPtBitsLe_of_hPt hPt hdr.2, by omega⟩
  · exact trivial

private theorem clamped_fig8_eq_of_le {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {qep : ℕ} (hqep : qep ≤ q + 4) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 =
      fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (qep + 1) q := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  rw [ite_eq_left_of_eq_true _ _ (eq_true hqep), v1SessionRedsHaltedRaw_eq]; dsimp only
  rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

private theorem clamped_fig8_eq_of_gt {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {qep : ℕ} (hqep : q + 4 < qep) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 =
      clampFig8CostedReds (q + 4 + 1)
        (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q)
        (dummyFig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam) := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.mpr hqep)), v1SessionRedsHaltedRaw_eq]
  dsimp only [clampSessionCostedReductions]
  rw [CryptoVerification.E2E.v1SessionRedsPaper_fig8]

theorem clamped_redFSPriv_eq_of_le {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {qep : ℕ} (hqep : qep ≤ q + 4) (i : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPriv i =
      (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (qep + 1) q).redFSPriv i := by
  rw [clamped_fig8_eq_of_le hqep]

theorem clamped_redFSPriv_eq_of_gt {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {qep : ℕ} (hqep : q + 4 < qep) (i : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPriv i =
      if i < q + 4 + 1 + 1 then (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q).redFSPriv i
      else dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt) := by
  rw [clamped_fig8_eq_of_gt hqep]; rfl

theorem clamped_redFSPrivCoin_eq_of_le {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {qep : ℕ} (hqep : qep ≤ q + 4) (i : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i =
      (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (qep + 1) q).redFSPrivCoin i := by
  rw [clamped_fig8_eq_of_le hqep]

theorem clamped_redFSPrivCoin_eq_of_gt {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {qep : ℕ} (hqep : q + 4 < qep) (i : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i =
      if i < q + 4 + 1 + 1 then (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q).redFSPrivCoin i
      else dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt) := by
  rw [clamped_fig8_eq_of_gt hqep]; rfl

end

private noncomputable def redFSPrivCore_fig8SimPkg
    {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (isCoin : Bool) (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (if isCoin then (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i
       else (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPriv i) := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin; let idOf := idsOf idA idB
  let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
  let qc := fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q
  have hfin : GsuppFiniteAll _ _ := fsCertAnsRe_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam
  have hQinVal := fig8QinOf_valFitsW (Pt := Pt) hWin hℓ hW
  have hBase : ∀ qep' : ℕ, qep' ≤ q + 5 → i < qep' + 1 →
      Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n q Ans qc
        (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
        (if isCoin then (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redFSPrivCoin i
         else (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redFSPriv i) := by
    intro qep' hqep' hi'
    have mc := fsMacroCerts_of_slice hWin hℓ hW hq32 hLaw hPt C K Dh encPt encT decT idOf lam hfin
    have hi2 : i < qep' + 2 := by omega
    let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
    have hTarget : (if isCoin then (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redFSPrivCoin i
        else (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redFSPriv i) =
      compileFsAtomic ℓ Pt C Dh encPt encT idOf lam (fsB0 q)
        (if isCoin then redFSPrivUniCoinProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
         else redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i) := by
      cases isCoin <;> (simp only [fsB0_eq, Bool.false_eq_true, ↓reduceIte]; rfl)
    rw [hTarget]; unfold compileFsAtomic
    refine Fig8SimPkg.guardRed (ℓ < 10 ^ 6) _ (fun _ => ?_) (fun _ =>
      (dummyRed_inlNone_fig8SimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) n q hfin qc _ hQinVal q).mono_bounds
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    have hXI : 560000 + (fig8XI ℓ q - 560000) ≤ fig8XI ℓ q := by
      have : 560000 ≤ fig8XI ℓ q := by
        dsimp only [fig8XI]
        exact le_trans (le_trans (by decide : 560000 ≤ 2 ^ 32 * 2) (Nat.mul_le_mul_left (2 ^ 32) (by omega))) (Nat.le_add_left _ _)
      omega
    have hPkg : ∀ (fin0 : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)) _ [FsEsSrcTy ℓ Pt, .bool] .bool)
        (hFin : ∀ (P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [FsEsSrcTy ℓ Pt, .bool]) → Prop),
          SessOK w (aEnc ℓ Pt) Ans (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W P
            (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxComp MB fin0)) (fun _ _ => True) fig8XF),
        Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n q Ans qc
          (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
          (compilePureAuxRed MB (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
            { (redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i) with finish := fin0 }) := by
      intro fin0 hFin
      let Rsrc' := { (redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i) with finish := fin0 }
      let R₁ := compilePureAuxRed MB (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) Rsrc'
      have hOps₁ : RedOps (fun o => fig8UnliftedOpB o = true) R₁ :=
        redOps_compilePureAuxRed _ _ Rsrc' (exprOps_ckaOpMacro idOf (fsB0 q)) (fun s => by cases s <;> trivial)
          (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ exprOps_fig8AdaptR trivial trivial
      let Reach₁ : ℕ → R₁.σ.denote → Prop := fun k s =>
        (FsEsInv qep' q n i (q - k) s.1 ∧ ExtEpochEs i s.1 ∧ s.2 = (idOf .A, idOf .B)) ∧ ValFitsW w (aEnc ℓ Pt) R₁.σ s
      refine Fig8SimPkg.of_sessOK hWin.1 hWin.2 hfin qc R₁ hOps₁ Reach₁ hQinVal (fun _ _ _ hR => hR.2) ?_ (fun k hk t ht => ?_) (fun _ _ => ?_)
      · exact (Fig8RegimeSimCommon.sessOK_withValFitsW (ckaCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (hw0 := hw0)
          idOf MB.opMacro MB.sampMacro MB.queryMacro Rsrc' (Pin := fun _ => True)
          (Qc := fun y => FsEsInv qep' q n i 0 y.2 ∧ ExtEpochEs i y.2)
          (Qout := fun y => FsEsInv qep' q n i (q - q) y.2.1 ∧ ExtEpochEs i y.2.1 ∧ y.2.2 = (idOf .A, idOf .B))
          (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hWin.1 hWin.2 RAMMacros.none idOf hfin qc)
          (redFSPrivUni_init_fs_sessOK hWin hq32 hqep' hi2 mc)
          (fun _ ⟨h1, h2, h3⟩ => by rw [Nat.sub_self]; exact ⟨h1, ⟨h2, h3⟩, rfl⟩))).conseq
          (fun _ h => h) (fun _ _ _ ⟨h1, hvf⟩ => ⟨h1, hvf.2⟩) hXI
      · let kStep := q - (k + 1); have hkStep : kStep ≤ q := Nat.sub_le _ _
        have hkSucc : kStep + 1 = q - k := by dsimp only [kStep]; omega
        let qencT := (fig8SmCodec ℓ Pt).qenc t
        let Pst : FsEs ℓ Pt → Prop := fun es => FsEsInv qep' q n i kStep es ∧ ExtEpochEs i es
        let FsHCtx : List (Ty (FsSig ℓ Pt)) := [FsEsSrcTy ℓ Pt, ckaSMQ _ _ _ _ _ _ _ _ _ _ _ _]
        let Pc : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) FsHCtx) → Prop :=
          fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal qencT ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)
        have hDisp := implUniEC_fs_esInv_sessOK hWin hℓ hW hq32 hPt hqep' hi2 hkStep
          (ExtVp := ExtEpochVp i) (fun _ h => h) mc
          (liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT) (I := fsaeadHeaderIface ℓ Pt)
            (hw0 := hw0) (A := Ans) (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W)
            (P := Pc) MB (Expr.var (Γ := FsHCtx) .zero) rfl (fun _ _ _ => trivial)
            (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2⟩))
          (liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT) (I := fsaeadHeaderIface ℓ Pt)
            (hw0 := hw0) (A := Ans) (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W)
            (P := Pc) MB (Expr.var (Γ := FsHCtx) (.succ .zero)) rfl (fun _ _ _ => trivial)
            (fun ρ hP _ => by
              rcases ρ with _ | ⟨_, _ | ⟨qv, _⟩⟩
              have hq : qv = adaptQVal qencT := hP.2.1
              rw [show (compilePureAuxExpr MB (Expr.var (Γ := FsHCtx) (.succ .zero))).eval
                (.cons _ (.cons qv _)) = qv from rfl, hq]
              exact adaptQVal_fsQin_bounds hPt t ht))
        have hExt := implUniEC_handle_extEpoch_post (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (idOf := idOf) (lam := lam) (B0 := fsB0 q) (hw0 := hw0)
          (A := Ans) (Γ0 := []) (P := fun ρ => Pc ρ ∧ Pc ρ) (q + 1) (fsB0 q) 1 qep'
          maxForwardJumps i (fun _ hP => ⟨hP.1.1.2, fsCacheExtInv_of_fsHsInv hP.1.1.1.2⟩)
        exact (Fig8RegimeSimCommon.sessOK_withValFitsW (ckaCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt) (hw0 := hw0) idOf MB.opMacro MB.sampMacro MB.queryMacro Rsrc'
          (Pst := Pst) (q := qencT)
          (Qc := fun _ out => (FsEsInv qep' q n i (q - k) out.2 ∧ ExtEpochEs i out.2) ∧
            Fig8RMatch t (adaptRVal out.1 qencT) ∧
            Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal out.1 qencT))
          (Qout := fun v => (FsEsInv qep' q n i (q - k) v.2.1 ∧ ExtEpochEs i v.2.1 ∧
            v.2.2 = (idOf .A, idOf .B)) ∧
            Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
          ((SessOK.and_post (P2 := Pc) hDisp hExt).conseq (fun _ h => ⟨h, h⟩)
            (fun _ out _ ⟨⟨hes', h1, h2, h3, h4, h5⟩, hext'⟩ => by
              rw [hkSucc] at hes'
              exact ⟨⟨hes', hext'⟩, fig8AdaptR_match_and_outBound t out.1 h1 h2 h3 h4 h5⟩)
            le_rfl)
          (fun _ _ _ _ ⟨⟨hes', hext'⟩, hm, hob⟩ => ⟨⟨hes', hext', rfl⟩, hm, hob⟩))).conseq
          (fun _ ⟨⟨⟨h1, h2, h3⟩, _⟩, hqEq⟩ => ⟨⟨h1, h2⟩, h3, hqEq⟩)
          (fun _ _ _ ⟨⟨hR, hm, hob⟩, hvf⟩ => ⟨⟨hR, hvf.2⟩, hm, hob⟩) le_rfl
      · exact (ckaCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (hw0 := hw0)
          idOf MB.opMacro MB.sampMacro MB.queryMacro Rsrc' (Pst := fun _ => True) (Qout := fun _ => True) (hFin _)).conseq
          (fun _ h => ⟨trivial, h.1.2.2⟩) (fun _ _ _ _ => trivial) le_rfl
    cases isCoin
    · exact hPkg _ fun P =>
        (redFSPrivUni_finish_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := Ans)
          (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W) (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
          (fits_const_le hWin.1 (by omega)) (fits_const_le hWin.1 (by omega)) (mc.samp_nonI_ok .bit (by decide)) (P := P)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [fig8XF]; norm_num)
    · exact hPkg _ fun P =>
        (redFSPrivUniCoin_finish_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := Ans)
          (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W) (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
          (mc.samp_nonI_ok .bit (by decide)) (P := P)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [fig8XF]; norm_num)
  by_cases hqep : qep ≤ q + 4
  · cases isCoin <;> simp only [Bool.false_eq_true, ↓reduceIte] at hBase ⊢
    · rw [clamped_redFSPriv_eq_of_le hqep]; exact hBase (qep + 1) (by omega) hi
    · rw [clamped_redFSPrivCoin_eq_of_le hqep]; exact hBase (qep + 1) (by omega) hi
  · have hDummy := (dummyFig8SmRed_fig8SimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) n q hfin qc _ hQinVal q).mono_bounds
      (Nat.zero_le (fig8XI ℓ q)) (Nat.zero_le (fig8XS ℓ n q)) (Nat.zero_le fig8XF)
    cases isCoin <;> simp only [Bool.false_eq_true, ↓reduceIte] at hBase ⊢
    · rw [clamped_redFSPriv_eq_of_gt (Nat.lt_of_not_ge hqep)]
      exact Fig8SimPkg.ite _ (fun hm => hBase (q + 4 + 1) (by omega) hm) (fun _ => hDummy)
    · rw [clamped_redFSPrivCoin_eq_of_gt (Nat.lt_of_not_ge hqep)]
      exact Fig8SimPkg.ite _ (fun hm => hBase (q + 4 + 1) (by omega) hm) (fun _ => hDummy)

public section

noncomputable def redFSPriv_fig8SimPkg
    {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPriv i) :=
  redFSPrivCore_fig8SimPkg hWin hℓ hq32 hW hLaw (by obtain ⟨k, hk, heq⟩ := hPtF; exact fun p => (heq p).le.trans hk)
    C K idA idB Dh encPt encT decT lam false i hi

noncomputable def redFSPrivCoin_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i) :=
  redFSPrivCore_fig8SimPkg hWin hℓ hq32 hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam true i hi

end

end Computational.Proofs.WordRAM.Session.Fig8RegimeSimFs
