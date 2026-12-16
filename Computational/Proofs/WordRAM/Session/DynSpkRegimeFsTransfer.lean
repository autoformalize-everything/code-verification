/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted  -- proof-setup: allow-public-import used in public slotSalt_encDecArm_nodes signature
public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.FsAtomicMacros  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.ReductionDsl.OpQueryPad  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
public import Computational.Proofs.WordRAM.Compile.Simulation  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Compile.TwoStage  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.ElimDynTransfer  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsSim1Inst  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsSimBase  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.FsSimSlotStep  -- proof-setup: allow-public-import slotLiftCOpq and slotCompileC appear in public slotSalt_encDecArm_nodes signature
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.WireSurjIso  -- proof-setup: allow-public-import used in public dynamic FS transfer signatures
public import Computational.Proofs.WordRAM.Session.WireTransport  -- proof-setup: allow-public-import used in public dynamic FS bridge signatures
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessRestCongr
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.FsQueryCaps
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompilePad
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Shared Dynamic FS Transfer, `1`-Lipschitz `compReq`, & Bridges (`Session/DynSpkRegimeFsTransfer`)

**Not trusted.** Compact shared transfer engine for dynamic FS congruence:
1. **`§1` `liftPadC` phase wrappers, `CompXBSum`/`exactX`/`compFitsW`/`compQFit` transfer**,
   and phase-map evaluation (`costedRed_eval_of_phase_map`, `twoStageRed_run_of_phase_map`);
2. **`§2` Unified `1`-Lipschitz `compReq` transfer** across both `fsEMF` and `fsEMF0`;
3. **`§3` FS macro `noLIdsC` certificates, dynamic 1-stage codecs, & `lWire` `cDepth`**;
4. **`§4` Shared query-bound, phase-step support, and `tGuard` bridges** reusing
   `AutoSessRestCongr` and `AutoSessBankedS2Core`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E.RAM (SessPrimArgs SlotG WireG advCls advDflt
  advWire coinCls coinDflt fsQ sessionRAMTimeMax)
open MainSecurity (BitCodec GameWireCodec OracleRangeCodec RAMMacros
  RAMSnapshot RAMWidthOK RAMWordWindow TwoStageWireSpec capDec)
open ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Mid
  Ops Sig TwoStageCostedReduction Ty Var atomicFsOps atomicSig coinOnlyBaseIface
  fsaeadPubCodec handlerImpl runFuel slotOtccaCodec)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsLWireRedAtomic lWireMacroBundle
  slotSwMacroBundle swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compWkTop1
  compilePureComp compilePureExpr compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec eqSaltExpr
  eqWireSignalHdrExpr fitPlainExpr idKeyLitExpr lHeaderExpr lIdsExpr opPtEncPk opPure
  optBytesEqExpr pkLitExpr saltOfSlotAdExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval Iface.addRest OpQTbl
  RestQ SampQTbl TEmbed guardQ inlRed liftC liftE liftRed qFree simulateQ_liftC_eval withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC padRestL sessDomIn)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ
  GuardedQueriesWithin compQFit wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (TargetAnswersInSInvQ compileRed2B
  tGuard tGuard_elim_stateful)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC
  reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif eval_reSampC)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_time_le
  flatTimeConst regQ_ge13 tyFlat)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_exactXSum
  exactXSum_inlR_eq exactXSum_le_of_compXBSum exactXSum_liftC_elimDynComp_noLIds_le
  gsuppFiniteAll_unpad inlR_renameM_comm noLIdsC_compilePureComp noLIdsC_liftStaticC
  noLIdsC_multiQueryMacroExt noLIdsC_multiSampMacroExt noLIdsC_reSampC noLIdsC_renameM
  noLIdsE_hybOpMacroExt noLIdsE_liftStaticE noLIdsE_renameM)
open Computational.Proofs.WordRAM.Session.AutoSessRestCongr (comp_queries_zero
  coup_support_of_implA_q eval_reSampC_probComp guardedQueriesWithin_map
  liftC_advCls_comp_queryBound liftC_coinCls_comp_queryBound
  support_capChalS_of_queryBound support_capChal_of_queryBound)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey
  defaultIdOf dynExtOps dynIdKeyE dynInTy dynPartyIdKeyE elimDynComp elimDynExpr
  instDynComp instDynExpr noLIdsC noLIdsE pureOpLiftFs qFree_elimDynExpr_eq ren2 ren3 ren4)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt lSaltMacroBundleExt multiMacroBundleExt
  prgZeroMacroBundleExt slotSwMacroBundleExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le lIdsRhsExtra)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_inlR
  compFitsW_inlR_iff compFitsW_renameM_iff compNodes_inlR compQFit_inlR_iff
  compQFit_renameM_iff cost_inlR eDepth eDepth_renameM exactX_inlR_eq exactX_renameM_eq
  gsupp_inlR_eq reSampC_elimDynComp reSampC_instDynComp reSampC_renameM unpadEC
  wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb
  compQFit_liftC_elimDynComp_iff cost_liftC_elimDynComp_le maxLIdsC pureOpEmbFs
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsLiftRest1 fsPadIface
  fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsDst fsFB fsHB
  serNatOKP_of_nwTSerCode)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsEMF fsEMF0)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum envRen)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI flatNSer ofNSerI)
open Computational.Proofs.WordRAM.Session.FsReSamp (coinOnlyBaseIfaceR fsCoinPadIfaceR
  fsSampFn wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (fsDelta inOK_of_len_le_slot)
open Computational.Proofs.WordRAM.Session.FsSim2Base (cDepth_liftC_le cDepth_reSampC
  mem_gsupp_bind_iff)
open Computational.Proofs.WordRAM.Session.FsSimBase (flatDesConst padDomCodec padPairCodec
  phaseDesCode_desOK_flat)
open Computational.Proofs.WordRAM.Session.FsSimW (AllTargetQueries RedHoles2NYBT
  answersInOpt_tGuard_encAnsPred compileRed2B_bind_eq_optNYT encAnsPred
  targetQueriesWithin_tGuard_of_all)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (ansOK_fsTbl_simAdv
  ansOK_fsTbl_simCoin)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.MapsCongr (ImplWFit advCoin)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_initN_des
  blockAt_initN_ser nativeRC)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (eval1_transport eval2_transport)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeFsTransfer

/-! ## §1. `liftPadC` Phase Wrappers, Transfers, & Phase-Map Evaluation -/

section LocalHelpers

private theorem expr_renameM_cost {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    (e.renameM ξ).cost = e.cost := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

private theorem comp_renameM_cost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) : (c.renameM ξ).cost = c.cost := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost, *]

private theorem nat_sSup_le {S : Set ℕ} {M : ℕ} (h : ∀ v ∈ S, v ≤ M) : sSup S ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le hne h

private theorem cast_op_qFree {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} (o : O.Op) {d c : Ty S}
    (hd : O.dom o = d) (hc : O.cod o = c) (a : Expr O Γ d) (ho : (tbl o).isSome = false) :
    qFree tbl (hc ▸ Expr.op o (hd ▸ a)) = qFree tbl a := by
  subst hd; subst hc; simp [qFree, ho]

private theorem cast_op_liftE_not_qFree {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {Γ Γ' : List (Ty S)} (o : O.Op)
    {d c : Ty S} (hd : O.dom o = d) (hc : O.cod o = c) (hΓ : d :: Γ = Γ') (a : Expr O Γ d)
    (z : Expr O Γ' d) (hz : z = hΓ ▸ .var .zero) (ho : (tbl o).isSome = false)
    (ha : qFree tbl a = false) :
    liftE I Emb tbl stbl (hc ▸ Expr.op o (hd ▸ a)) =
      .bind (liftE I Emb tbl stbl a) (.ret (hΓ ▸ (hc ▸ Expr.op o (hd ▸ z)))) := by
  subst hd; subst hc; subst hΓ; subst hz; simp [liftE, guardQ, qFree, ho, ha]

private theorem exprReq_mkPure {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (E : ExtCode O) (p : AtomicPureOp)
    {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt)) :
    exprReq E (L.mkPure p a) = E.opReq (emb.toOp p) (exprReq E a) := by
  have aux : ∀ {d c} (hd : O.dom (emb.toOp p) = d) (hc : O.cod (emb.toOp p) = c)
      (a' : Expr O Γ d),
      exprReq E (hc ▸ Expr.op (emb.toOp p) (hd ▸ a')) =
        E.opReq (emb.toOp p) (exprReq E a') := by
    rintro _ _ rfl rfl _; rfl
  rw [emb.mkPure_eq]; exact aux (emb.hdom p) (emb.hcod p) a

private theorem exprReq_renameM {S : Sig} {O : Ops S} (E : ExtCode O) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    exprReq E (e.renameM ξ) = exprReq E e :=
  Computational.Proofs.WordRAM.Session.FsSimSlotBase.exprReq_renameM E ξ e

private theorem compReq_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (E : ExtCode O) (EC : ExtCodeC O I) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    compReq E EC (c.renameM ξ) = compReq E EC c :=
  Computational.Proofs.WordRAM.Session.FsSimSlotBase.compReq_renameM E EC ξ c

private theorem compReq_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (E : ExtCode O) (EC : ExtCodeC O (Iface.addRest I Rt)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compReq E EC (Comp.inlR I Rt c) = compReq E (unpadEC I Rt EC) c := by
  intro Γ t c; induction c <;> simp only [Comp.inlR, compReq, unpadEC, *] <;> rfl

private theorem emb_qFree_pure {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (p : AtomicPureOp) :
    qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true := by
  rw [emb.mkPure_eq, cast_op_qFree tbl (emb.toOp p) (emb.hdom p) (emb.hcod p) _ (hTbl p)]
  rfl

private theorem liftE_mkPure_not_qFree {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false) (p : AtomicPureOp)
    {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt)) (ha : qFree tbl a = false) :
    liftE I Emb tbl stbl (L.mkPure p a) =
      .bind (liftE I Emb tbl stbl a) (.ret (L.mkPure p (.var .zero))) := by
  rw [emb.mkPure_eq p a, emb.mkPure_eq p (.var .zero)]
  exact cast_op_liftE_not_qFree I Emb tbl stbl (emb.toOp p) (emb.hdom p) (emb.hcod p) rfl a
    (.var .zero) rfl (hTbl p) ha

private theorem liftE_of_qFree_gen {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (hq : qFree tbl e = true) :
    liftE I Emb tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
    have hnone : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    simp only [liftE, hnone, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]

private theorem liftE_letE_rhs_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ : List (Ty S)} {u v : Ty S} (a : Expr O Γ u)
    (b : Expr O (u :: Γ) v) (ha : qFree tbl a = false) (hb : qFree tbl b = true) :
    liftE I Emb tbl stbl (.letE a b) = .bind (liftE I Emb tbl stbl a) (.ret b) := by
  simp [liftE, guardQ, qFree, ha, hb, liftE_of_qFree_gen I Emb tbl stbl b hb]

private def splitIdsEnv {ℓ : ℕ} {Pt : Type} :
    (Γ : List (Ty (atomicSig ℓ Pt))) → Env (Γ ++ [IdsT ℓ Pt]) →
      (IdentityKey × IdentityKey) × Env Γ
  | [], .cons ids .nil => (ids, .nil)
  | _ :: Γ, .cons x ρ => let p := splitIdsEnv Γ ρ; (p.1, .cons x p.2)

@[simp] private theorem splitIdsEnv_appendEnv {ℓ : ℕ} {Pt : Type} :
    ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (ρ : Env Γ) (ids : IdentityKey × IdentityKey),
      splitIdsEnv Γ (appendEnv ρ (.cons (t := IdsT ℓ Pt) ids .nil)) = (ids, ρ)
  | [], .nil, _ => rfl
  | _ :: Γ, .cons x ρ, ids => by
    change ((splitIdsEnv Γ (appendEnv ρ _)).1, Env.cons x (splitIdsEnv Γ (appendEnv ρ _)).2) = _
    rw [splitIdsEnv_appendEnv Γ ρ ids]

private theorem appendEnv_splitIdsEnv {ℓ : ℕ} {Pt : Type} :
    ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (ρ' : Env (Γ ++ [IdsT ℓ Pt])),
      appendEnv (splitIdsEnv Γ ρ').2 (.cons (t := IdsT ℓ Pt) (splitIdsEnv Γ ρ').1 .nil) = ρ'
  | [], .cons _ .nil => rfl
  | _ :: Γ, .cons x ρ => congrArg (Env.cons x) (appendEnv_splitIdsEnv Γ ρ)

private theorem maxLIdsC_reSampC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t),
      maxLIdsC (reSampC (O := dynExtOps O) f c) = maxLIdsC c := by
  intro Γ t c; induction c <;> simp only [reSampC, maxLIdsC, *] <;> rfl

end LocalHelpers

section LiftPadAndPhaseWrappers

@[expose] def liftPadC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (Rt : RestQ (atomicSig ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    Comp O (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt) Γ t :=
  Comp.inlR (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt
    (liftC (reSampI I f) Emb tbl (noStbl (reSampI I f)) (reSampC f c))

section ElimDynPhaseDefs
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
  {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}

@[expose] def elimDynRed_init {rIn aIn σ : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [rIn] (.prod aIn σ)) :
    Comp O I [dynInTy rIn] (.prod aIn (.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
    (.bind (Comp.renameM ren2 (elimDynComp L c))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))

@[expose] def elimDynRed_handle {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, Q] (.prod R σ)) :
    Comp O I [.prod σ (IdsT ℓ Pt), Q] (.prod R (.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (.bind (Comp.renameM ren3 (elimDynComp L c))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))

@[expose] def elimDynRed_finish {σ aOut out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut] out) :
    Comp O I [.prod σ (IdsT ℓ Pt), aOut] out :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (Comp.renameM ren3 (elimDynComp L c))))

@[expose] def elimDynRed2_handlePre {σ π Q R ch : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, Q] (.sum (.prod R σ) (.prod ch (.prod π σ)))) :
    Comp O I [.prod σ (IdsT ℓ Pt), Q]
      (.sum (.prod R (.prod σ (IdsT ℓ Pt))) (.prod ch (.prod π (.prod σ (IdsT ℓ Pt))))) :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (.bind (Comp.renameM ren3 (elimDynComp L c))
      (.caseSum .v0 (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
        (.ret (.inr (.pair (.fst .v0)
          (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))))))

@[expose] def elimDynRed2_resume {σ π rIn2 R : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, π, rIn2] (.prod R σ)) :
    Comp O I [.prod σ (IdsT ℓ Pt), π, rIn2] (.prod R (.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
    (.bind (Comp.renameM ren4 (elimDynComp L c))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4)))))))

@[expose] def elimDynRed2_finish {σ aOut rIn2 out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut, rIn2] out) :
    Comp O I [.prod σ (IdsT ℓ Pt), aOut, rIn2] out :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
    (Comp.renameM ren4 (elimDynComp L c)))))

end ElimDynPhaseDefs

section LiftPadRetRfl
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι ι' : Type}
  {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I)
  (Emb : TEmbed T T') (tbl : OpQTbl O T') (Rt : RestQ (atomicSig ℓ Pt) T')

private theorem liftPadC_ret_var {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (v : Var Γ t) : liftPadC I f Emb tbl Rt (.ret (.var v)) = .ret (.var v) := rfl

private theorem liftPadC_ret_fst {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (v : Var Γ (.prod a b)) :
    liftPadC I f Emb tbl Rt (.ret (.fst (.var v))) = .ret (.fst (.var v)) := rfl

private theorem liftPadC_ret_snd {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (v : Var Γ (.prod a b)) :
    liftPadC I f Emb tbl Rt (.ret (.snd (.var v))) = .ret (.snd (.var v)) := rfl

private theorem liftPadC_ret_pair3 {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)}
    (v₁ v₂ : Var Γ (.prod a b)) (v₃ : Var Γ c) :
    liftPadC I f Emb tbl Rt (.ret (.pair (.fst (.var v₁)) (.pair (.snd (.var v₂)) (.var v₃)))) =
      .ret (.pair (.fst (.var v₁)) (.pair (.snd (.var v₂)) (.var v₃))) := rfl

private theorem liftPadC_caseSum_pre {Γ : List (Ty (atomicSig ℓ Pt))}
    {R σ ch π c : Ty (atomicSig ℓ Pt)}
    (v₀ : Var Γ (.sum (.prod R σ) (.prod ch (.prod π σ))))
    (v₁ : Var (.prod R σ :: Γ) c) (v₂ : Var (.prod ch (.prod π σ) :: Γ) c) :
    liftPadC I f Emb tbl Rt (.caseSum (.var v₀)
        (.ret (.inl (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.var v₁)))))
        (.ret (.inr (.pair (.fst (.var .zero))
          (.pair (.fst (.snd (.var .zero))) (.pair (.snd (.snd (.var .zero))) (.var v₂))))))) =
      .caseSum (.var v₀)
        (.ret (.inl (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.var v₁)))))
        (.ret (.inr (.pair (.fst (.var .zero))
          (.pair (.fst (.snd (.var .zero))) (.pair (.snd (.snd (.var .zero))) (.var v₂)))))) := rfl

end LiftPadRetRfl

private theorem liftPadC_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (Rt : RestQ (atomicSig ℓ Pt) T')
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    liftPadC I f Emb tbl Rt (c.renameM ξ) = (liftPadC I f Emb tbl Rt c).renameM ξ := by
  dsimp only [liftPadC]
  rw [reSampC_renameM,
    Computational.Proofs.WordRAM.Session.SpkSessOKLib.liftC_renameM_eq
      (reSampI I f) Emb tbl (noStbl (reSampI I f)) (reSampC f c) ξ,
    inlR_renameM_comm]

@[simp] private theorem liftPadC_bind {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (Rt : RestQ (atomicSig ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)}
    (c : Comp O I Γ u) (k : Comp O I (u :: Γ) v) :
    liftPadC I f Emb tbl Rt (.bind c k) =
      .bind (liftPadC I f Emb tbl Rt c) (liftPadC I f Emb tbl Rt k) := rfl

section BindAndTransferHelpers
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem compXBSum_ret_zero (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ∀ ρ, exprExtra E e ρ = 0) :
    CompXBSum A E EC (.ret e) (fun _ => 0) :=
  .ret e (fun _ => 0) fun ρ => Nat.le_of_eq (he ρ)

private theorem compXBSum_bind_ret_zero {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u)
    (he : ∀ ρ, exprExtra E e ρ = 0) {Xk : Env (t :: Γ) → ℕ} (hk : CompXBSum A E EC k Xk) :
    CompXBSum A E EC (.bind (.ret e) k) (fun ρ => Xk (.cons (e.eval ρ) ρ)) :=
  .bind (.ret e) k (fun _ => 0) Xk _ (compXBSum_ret_zero A E EC e he) hk fun ρ =>
    ⟨Nat.zero_le _, fun x hx => by
      cases mem_gsupp_pure hx; simp only [Nat.zero_add]; exact le_rfl⟩

private theorem compXBSum_bind_zero_tail {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    {Xc : Env Γ → ℕ} (hc : CompXBSum A E EC c Xc) (hk : CompXBSum A E EC k (fun _ => 0)) :
    CompXBSum A E EC (.bind c k) Xc :=
  .bind c k Xc (fun _ => 0) Xc hc hk fun _ =>
    ⟨le_rfl, fun _ _ => by simp only [Nat.add_zero]; exact le_rfl⟩

private theorem compXBSum_caseSum_zero {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {a b t : Ty S} (e : Expr O Γ (.sum a b))
    (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t) (he : ∀ ρ, exprExtra E e ρ = 0)
    (hl : CompXBSum A E EC l (fun _ => 0)) (hr : CompXBSum A E EC r (fun _ => 0)) :
    CompXBSum A E EC (.caseSum e l r) (fun _ => 0) :=
  .caseSum e l r (fun _ => 0) (fun _ => 0) (fun _ => 0) hl hr fun ρ => by
    rw [he ρ]; cases e.eval ρ <;> exact le_rfl

private theorem exactX_bind_ret_zero (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u)
    (he : ∀ ρ, exprExtra E e ρ = 0) (ρ : Env Γ) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ exactX A E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX]; rw [he ρ, Nat.zero_add]
  refine nat_sSup_le ?_; rintro _ ⟨x, hx, rfl⟩; cases mem_gsupp_pure hx; exact le_rfl

private theorem exactX_bind_zero_tail (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (hk : ∀ x ρ, exactX A E EC k (.cons x ρ) = 0) (ρ : Env Γ) :
    exactX A E EC (.bind c k) ρ ≤ exactX A E EC c ρ := by
  dsimp only [exactX]
  refine (Nat.add_le_add_left (nat_sSup_le ?_) _).trans (Nat.add_zero _).le
  rintro _ ⟨x, _, rfl⟩; exact Nat.le_of_eq (hk x ρ)

private theorem gsupp_bind_map_pure (A : AnsPred I) {α β : Type}
    (m : OracleComp (unifSpec + wireSpec I) α) (f : α → β) :
    gsupp I A (m >>= fun x => pure (f x)) = f '' gsupp I A m := by
  ext v; simp only [mem_gsupp_bind_iff, Set.mem_image]
  refine ⟨fun ⟨x, hx, hv⟩ => ⟨x, hx, (mem_gsupp_pure hv).symm⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [gsupp]⟩

private theorem compFitsW_bind_ret {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} {t u : Ty S} {e : Expr O Γ t} {k : Comp O I (t :: Γ) u}
    {ρ : Env Γ} (he : exprFitsW w enc e ρ) (hv : ValFitsW w enc t (e.eval ρ))
    (hk : compFitsW w enc A k (.cons (e.eval ρ) ρ)) :
    compFitsW w enc A (.bind (.ret e) k) ρ :=
  ⟨he, fun _ h => by cases mem_gsupp_pure h; exact ⟨hv, hk⟩⟩

private theorem compQFit_bind_ret {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t u : Ty S} {e : Expr O Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ}
    (hk : compQFit A Q k (.cons (e.eval ρ) ρ)) : compQFit A Q (.bind (.ret e) k) ρ :=
  ⟨trivial, fun _ h => by cases mem_gsupp_pure h; exact hk⟩

theorem comp_renameM_eval_eq {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (h : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    (c.renameM ξ).eval ρ₂ = c.eval ρ₁ := by
  rw [← wireBridge_sound, ← wireBridge_sound, wireEval_renameM_eq ξ c h]

end BindAndTransferHelpers

private theorem ren2_get_env {ℓ : ℕ} {Pt : Type} {rIn : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (x : rIn.denote) :
    ∀ ⦃u⦄ (v : Var [rIn, IdsT ℓ Pt] u),
      (Env.cons x (.cons (idA, idB) (.cons ((idA, idB), x) .nil)) :
        Env [rIn, IdsT ℓ Pt, dynInTy rIn]).get (ren2 v) =
        (appendEnv (.cons x .nil) (.cons (idA, idB) .nil) : Env [rIn, IdsT ℓ Pt]).get v
  | _, .zero => rfl | _, .succ .zero => rfl

private theorem ren3_get_env {ℓ : ℕ} {Pt : Type} {σ a : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (s : σ.denote) (qv : a.denote) :
    ∀ ⦃u⦄ (v : Var [σ, a, IdsT ℓ Pt] u),
      (Env.cons s (.cons qv (.cons (idA, idB) (.cons (s, (idA, idB)) (.cons qv .nil)))) :
        Env [σ, a, IdsT ℓ Pt, .prod σ (IdsT ℓ Pt), a]).get (ren3 v) =
        (appendEnv (.cons s (.cons qv .nil)) (.cons (idA, idB) .nil) :
          Env [σ, a, IdsT ℓ Pt]).get v
  | _, .zero => rfl | _, .succ .zero => rfl | _, .succ (.succ .zero) => rfl

private theorem ren4_get_env {ℓ : ℕ} {Pt : Type} {σ π b : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (s : σ.denote) (pv : π.denote) (y : b.denote) :
    ∀ ⦃u⦄ (v : Var [σ, π, b, IdsT ℓ Pt] u),
      (Env.cons s (.cons pv (.cons y (.cons (idA, idB)
        (.cons (s, (idA, idB)) (.cons pv (.cons y .nil)))))) :
        Env [σ, π, b, IdsT ℓ Pt, .prod σ (IdsT ℓ Pt), π, b]).get (ren4 v) =
        (appendEnv (.cons s (.cons pv (.cons y .nil))) (.cons (idA, idB) .nil) :
          Env [σ, π, b, IdsT ℓ Pt]).get v
  | _, .zero => rfl | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl | _, .succ (.succ (.succ .zero)) => rfl

/-- Bundled dynamic-to-static phase transfer facts (`gsupp`, `compFitsW`, `compQFit`,
`cost`, `exactX`, and `CompXBSum`). -/
structure ElimDynTransfer {ℓ : ℕ} (w : ℕ) {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (Rt : RestQ (atomicSig ℓ Pt) T')
    (A : AnsPred (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (Q : ∀ g, ((Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt).dom g).denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O _) (idA idB : IdentityKey)
    {ΓD ΓS : List (Ty (atomicSig ℓ Pt))} {τD τS : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I ΓS τS)
    (cDyn : Comp O (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt) ΓD τD)
    (ρD : Env ΓD) (ρS : Env ΓS) (fMap : τS.denote → τD.denote) (cOff : ℕ)
    (envMap : Env ΓD → (IdentityKey × IdentityKey) × Env ΓS) : Prop where
  gsupp : gsupp _ A (wireEval cDyn ρD) =
    fMap '' gsupp _ A (wireEval (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) ρS)
  fits : EnvFitsW w (aEnc ℓ Pt) ρS →
    compFitsW w (aEnc ℓ Pt) A (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) ρS →
    compFitsW w (aEnc ℓ Pt) A cDyn ρD
  qfit : compQFit A Q (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) ρS →
    compQFit A Q cDyn ρD
  cost : cDyn.cost ≤
    (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).cost + 12 * maxLIdsC c + cOff
  exactX : exactX A E EC cDyn ρD ≤
    exactX A E EC (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) ρS +
      lIdsRhsExtra L E idA idB * maxLIdsC c
  xbSum : noLIdsC c = true → ∀ (X₀ : IdentityKey → IdentityKey → Env ΓS → ℕ),
    (∀ iA iB, CompXBSum A E EC (liftPadC I f Emb tbl Rt (instDynComp L iA iB c)) (X₀ iA iB)) →
    CompXBSum A E EC cDyn (fun ρ' => X₀ (envMap ρ').1.1 (envMap ρ').1.2 (envMap ρ').2)

section ElimDynTransferOps
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
  {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} {ι ι' : Type}
  {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T} {f : SampFn I}
  {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {Rt : RestQ (atomicSig ℓ Pt) T'}
  {A : AnsPred (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt)}
  {Q : ∀ g, ((Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt).dom g).denote → Prop}
  {E : ExtCode O} {EC : ExtCodeC O _} {idA idB : IdentityKey}

private theorem ElimDynTransfer.bindRet
    {ΓD ΓS : List (Ty (atomicSig ℓ Pt))} {u τD τS : Ty (atomicSig ℓ Pt)}
    {c : Comp (dynExtOps O) I ΓS τS} {k : Comp O _ (u :: ΓD) τD}
    {val : u.denote} {ρD : Env ΓD} {ρS : Env ΓS}
    {fMap : τS.denote → τD.denote} {cOff : ℕ}
    {envMap : Env (u :: ΓD) → (IdentityKey × IdentityKey) × Env ΓS}
    (hk : ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c k (.cons val ρD) ρS
      fMap cOff envMap)
    (e : Expr O ΓD u)
    (heV : EnvFitsW w (aEnc ℓ Pt) ρS → ValFitsW w (aEnc ℓ Pt) u val)
    (hval : e.eval ρD = val := by rfl)
    (heF : exprFitsW w (aEnc ℓ Pt) e ρD := by
      simp [exprFitsW, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
    (heX : ∀ ρ, exprExtra E e ρ = 0 := by intro _; rfl) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c (.bind (.ret e) k) ρD ρS fMap
      (cOff + e.cost + 2) (fun ρ' => envMap (.cons (e.eval ρ') ρ')) where
  gsupp := by cases hval; simp only [wireEval, pure_bind]; exact hk.gsupp
  fits hρ hStat := by cases hval; exact compFitsW_bind_ret heF (heV hρ) (hk.fits hρ hStat)
  qfit hQs := by cases hval; exact compQFit_bind_ret (hk.qfit hQs)
  cost := by have := hk.cost; simp only [Comp.cost]; omega
  exactX := by cases hval; exact (exactX_bind_ret_zero A E EC e k heX ρD).trans hk.exactX
  xbSum hno X₀ hX₀ := compXBSum_bind_ret_zero e k heX (hk.xbSum hno X₀ hX₀)

private theorem ElimDynTransfer.cast
    {ΓD ΓS : List (Ty (atomicSig ℓ Pt))} {τD τS : Ty (atomicSig ℓ Pt)}
    {c : Comp (dynExtOps O) I ΓS τS} {cDyn : Comp O _ ΓD τD}
    {ρD : Env ΓD} {ρS : Env ΓS} {fMap : τS.denote → τD.denote} {cOff cOff' : ℕ}
    {envMap envMap' : Env ΓD → (IdentityKey × IdentityKey) × Env ΓS}
    (h : ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c cDyn ρD ρS fMap cOff envMap)
    (hc : cOff ≤ cOff' := by simp [Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3])
    (he : ∀ ρ', envMap ρ' = envMap' ρ' := by intro _; rfl) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c cDyn ρD ρS fMap cOff' envMap' where
  gsupp := h.gsupp
  fits := h.fits
  qfit := h.qfit
  cost := h.cost.trans (by omega)
  exactX := h.exactX
  xbSum hno X₀ hX₀ := CompXBSum.mono (h.xbSum hno X₀ hX₀) fun ρ' => by rw [he ρ']

private theorem ElimDynTransfer.pairTail
    {ΓD ΓS : List (Ty (atomicSig ℓ Pt))} {a σ : Ty (atomicSig ℓ Pt)}
    {c : Comp (dynExtOps O) I ΓS (.prod a σ)} {cCore : Comp O _ ΓD (.prod a σ)}
    {ρD : Env ΓD} {ρS : Env ΓS} {cOff : ℕ}
    {envMap : Env ΓD → (IdentityKey × IdentityKey) × Env ΓS}
    (h : ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c cCore ρD ρS id cOff envMap)
    (vIds : Var ΓD (IdsT ℓ Pt)) (hvIds : ρD.get vIds = (idA, idB)) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c
      (.bind cCore (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.var (.succ vIds))))))
      ρD ρS (fun p => (p.1, (p.2, (idA, idB)))) (cOff + 9) envMap where
  gsupp := by
    have hEv : wireEval (.bind cCore (.ret (.pair (.fst .v0) (.pair (.snd .v0)
        (.var (.succ vIds)))))) ρD =
        wireEval cCore ρD >>= fun p => pure (p.1, (p.2, (idA, idB))) := by
      simp only [wireEval, Expr.eval, Expr.v0, Env.get, hvIds]
    rw [hEv, gsupp_bind_map_pure, h.gsupp, Set.image_id]
  fits hρ hStat := ⟨h.fits hρ hStat, fun p hp => by
    erw [h.gsupp, Set.image_id] at hp
    exact ⟨compFitsW_val w (aEnc ℓ Pt) A _ ρS hρ hStat p hp,
      by simp [compFitsW, exprFitsW, Expr.v0]⟩⟩
  qfit hQs := ⟨h.qfit hQs, fun _ _ => trivial⟩
  cost := by have := h.cost; simp only [Comp.cost, Expr.cost, Expr.v0]; omega
  exactX := (exactX_bind_zero_tail A E EC _ _ (fun _ _ => rfl) _).trans h.exactX
  xbSum hno X₀ hX₀ := compXBSum_bind_zero_tail _ _ (h.xbSum hno X₀ hX₀)
    (compXBSum_ret_zero A E EC _ fun _ => rfl)

end ElimDynTransferOps

section ElimDynPhaseTransfer
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
  {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
  (hWin : RAMWordWindow w)
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
  (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
  (Rt : RestQ (atomicSig ℓ Pt) T')
  (A : AnsPred (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
  (Q : ∀ g : (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt).Tag,
    ((Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt).dom g).denote → Prop)
  (hfin : GsuppFiniteAll _ A) (E : ExtCode O) (EC : ExtCodeC O _)
  (idA idB : IdentityKey)

omit [BitCodec Pt] in
include emb hTbl hfin in
private theorem compXBSum_liftPadC_elimDynComp_of_noLIds
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (hc : noLIdsC c = true)
    (X₀ : IdentityKey → IdentityKey → Env Γ → ℕ)
    (hX₀ : ∀ iA iB, CompXBSum A E EC
      (liftPadC I f Emb tbl Rt (instDynComp L iA iB c)) (X₀ iA iB)) :
    CompXBSum A E EC (liftPadC I f Emb tbl Rt (elimDynComp L c))
      (fun ρ' => let p := splitIdsEnv Γ ρ'; X₀ p.1.1 p.1.2 p.2) := by
  have hfin0 : GsuppFiniteAll (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f)))
      (fun g x => A (.inl g) x) :=
    gsuppFiniteAll_unpad (O := O) (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f)))
      Rt A hfin
  refine CompXBSum.mono (compXBSum_exactXSum hfin E EC _) fun ρ' => ?_
  rw [← appendEnv_splitIdsEnv Γ ρ']
  set iA := (splitIdsEnv Γ ρ').1.1; set iB := (splitIdsEnv Γ ρ').1.2
  set ρ := (splitIdsEnv Γ ρ').2
  simp only [splitIdsEnv_appendEnv]
  dsimp only [liftPadC]
  rw [reSampC_elimDynComp, exactXSum_inlR_eq]
  have h1 := exactXSum_liftC_elimDynComp_noLIds_le emb (reSampI I f) Emb tbl
    (noStbl (reSampI I f)) hTbl _ hfin0 E (unpadEC _ Rt EC) iA iB (reSampC f c)
    ((noLIdsC_reSampC f c).trans hc) ρ
  have h2 := exactXSum_le_of_compXBSum (hX₀ iA iB) ρ
  dsimp only [liftPadC] at h2
  rw [reSampC_instDynComp, exactXSum_inlR_eq] at h2
  exact h1.trans h2

include emb hWin hTbl hfin

private theorem elimDynCore_transfer {Γ Δ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ τ) (ρ : Env Γ) (ρ' : Env Δ)
    (ren : ∀ ⦃u⦄, Var (Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    (hRenGet : ∀ ⦃u⦄ (v : Var (Γ ++ [IdsT ℓ Pt]) u),
      ρ'.get (ren v) = (appendEnv ρ (.cons (idA, idB) .nil)).get v) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c
      ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren) ρ' ρ id 0
      (fun ρ'' => splitIdsEnv Γ (envRen ren ρ'')) := by
  have hfin0 : GsuppFiniteAll (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f)))
      (fun g x => A (.inl g) x) :=
    gsuppFiniteAll_unpad (O := O) (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f)))
      Rt A hfin
  exact
    { gsupp := by
        rw [Set.image_id, wireEval_renameM_eq ren _ hRenGet]; dsimp only [liftPadC]
        rw [reSampC_elimDynComp, reSampC_instDynComp, gsupp_inlR_eq, gsupp_inlR_eq,
          wireEval_liftC_elimDynComp_eq emb (reSampI I f) Emb tbl (noStbl (reSampI I f))
            hTbl idA idB (reSampC f c) ρ]
      fits := fun _ hStat => (compFitsW_renameM_iff w (aEnc ℓ Pt) A ren _ hRenGet).mpr <| by
        dsimp only [liftPadC] at hStat ⊢; rw [reSampC_elimDynComp]
        rw [reSampC_instDynComp] at hStat; rw [compFitsW_inlR_iff] at hStat ⊢
        exact compFitsW_liftC_elimDynComp emb hWin (reSampI I f) Emb tbl
          (noStbl (reSampI I f)) hTbl _ idA idB (reSampC f c) ρ hStat
      qfit := fun hQ => (compQFit_renameM_iff A Q ren _ hRenGet).mpr <| by
        dsimp only [liftPadC] at hQ ⊢; rw [reSampC_elimDynComp]
        rw [reSampC_instDynComp] at hQ; rw [compQFit_inlR_iff] at hQ ⊢
        exact (compQFit_liftC_elimDynComp_iff emb (reSampI I f) Emb tbl
          (noStbl (reSampI I f)) hTbl _ _ idA idB (reSampC f c) ρ).mpr hQ
      cost := by
        rw [comp_renameM_cost]; dsimp only [liftPadC]
        rw [cost_inlR, cost_inlR, reSampC_elimDynComp, reSampC_instDynComp, ← maxLIdsC_reSampC f c,
          Nat.add_zero]
        exact cost_liftC_elimDynComp_le emb (reSampI I f) Emb tbl
          (noStbl (reSampI I f)) hTbl idA idB (reSampC f c)
      exactX := by
        rw [exactX_renameM_eq A E EC ren _ hRenGet]; dsimp only [liftPadC]
        rw [reSampC_elimDynComp, reSampC_instDynComp, exactX_inlR_eq, exactX_inlR_eq,
          ← maxLIdsC_reSampC f c]
        exact exactX_liftC_elimDynComp_le emb (reSampI I f) Emb tbl
          (noStbl (reSampI I f)) hTbl _ hfin0 E _ idA idB (reSampC f c) ρ
      xbSum := fun hno X₀ hX₀ =>
        (compXBSum_liftPadC_elimDynComp_of_noLIds emb I f Emb tbl hTbl Rt A hfin E EC
          c hno X₀ hX₀).renameM ren }

theorem elimDynInit_transfer {rIn aIn σ : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [rIn] (.prod aIn σ)) (x : rIn.denote) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c
      (liftPadC I f Emb tbl Rt (elimDynRed_init L c))
      (.cons ((idA, idB), x) .nil) (.cons x .nil) (fun p => (p.1, (p.2, (idA, idB)))) 32
      (fun ρ' => ((ρ'.get .zero).1, .cons (ρ'.get .zero).2 .nil)) := by
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
    valFitsW_idsT (by have := hWin.1; omega) idA idB
  dsimp only [elimDynRed_init]; simp only [liftPadC_bind, liftPadC_renameM]
  exact (((elimDynCore_transfer emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB c (.cons x .nil)
      (.cons x (.cons (t := IdsT ℓ Pt) (idA, idB) (.cons (t := dynInTy rIn) ((idA, idB), x) .nil)))
      ren2 (ren2_get_env idA idB x)).pairTail (.succ .zero) rfl).bindRet (.snd .v1)
      (fun h => h.1)).bindRet (.fst .v0) (fun _ => hids) |>.cast

theorem elimDynHandle_transfer {σ tQ tR : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, tQ] (.prod tR σ)) (s : σ.denote) (qv : tQ.denote) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c
      (liftPadC I f Emb tbl Rt (elimDynRed_handle L c))
      (.cons (s, (idA, idB)) (.cons qv .nil)) (.cons s (.cons qv .nil))
      (fun p => (p.1, (p.2, (idA, idB)))) 32
      (fun ρ' => ((ρ'.get .zero).2, .cons (ρ'.get .zero).1 (.cons (ρ'.get (.succ .zero)) .nil))) := by
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
    valFitsW_idsT (by have := hWin.1; omega) idA idB
  dsimp only [elimDynRed_handle]; simp only [liftPadC_bind, liftPadC_renameM]
  exact ((((elimDynCore_transfer emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB c
      (.cons s (.cons qv .nil))
      (.cons s (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB)
        (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil)))))
      ren3 (ren3_get_env idA idB s qv)).pairTail (.succ (.succ .zero)) rfl).bindRet (.fst .v2)
      (fun h => h.1)).bindRet .v2 (fun h => h.2.1)).bindRet (.snd .v0) (fun _ => hids) |>.cast

theorem elimDynFinish1_transfer {σ aOut out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut] out) (s : σ.denote) (b : aOut.denote) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c
      (liftPadC I f Emb tbl Rt (elimDynRed_finish L c))
      (.cons (s, (idA, idB)) (.cons b .nil)) (.cons s (.cons b .nil)) id 32
      (fun ρ' => ((ρ'.get .zero).2, .cons (ρ'.get .zero).1 (.cons (ρ'.get (.succ .zero)) .nil))) := by
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
    valFitsW_idsT (by have := hWin.1; omega) idA idB
  dsimp only [elimDynRed_finish]; simp only [liftPadC_bind, liftPadC_renameM]
  exact ((((elimDynCore_transfer emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB c
      (.cons s (.cons b .nil))
      (.cons s (.cons b (.cons (t := IdsT ℓ Pt) (idA, idB)
        (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons b .nil)))))
      ren3 (ren3_get_env idA idB s b)).bindRet (.fst .v2) (fun h => h.1)).bindRet .v2
      (fun h => h.2.1)).bindRet (.snd .v0) (fun _ => hids)).cast

theorem elimDynHandlePre_transfer {σ π tQ tR ch : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, tQ] (.sum (.prod tR σ) (.prod ch (.prod π σ))))
    (s : σ.denote) (qv : tQ.denote) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c
      (liftPadC I f Emb tbl Rt (elimDynRed2_handlePre L c))
      (.cons (s, (idA, idB)) (.cons qv .nil)) (.cons s (.cons qv .nil))
      (Sum.map (fun p => (p.1, (p.2, (idA, idB))))
        (fun p => (p.1, (p.2.1, (p.2.2, (idA, idB)))))) 32
      (fun ρ' => ((ρ'.get .zero).2, .cons (ρ'.get .zero).1 (.cons (ρ'.get (.succ .zero)) .nil))) := by
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
    valFitsW_idsT (by have := hWin.1; omega) idA idB
  let ρk : Env [σ, tQ, IdsT ℓ Pt, .prod σ (IdsT ℓ Pt), tQ] :=
    .cons s (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB)
      (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons qv .nil))))
  have hCore := elimDynCore_transfer emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB c
    (.cons s (.cons qv .nil)) ρk ren3 (ren3_get_env idA idB s qv)
  have hTail : ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c
      (.bind ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren3)
        (.caseSum .v0 (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
          (.ret (.inr (.pair (.fst .v0)
            (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))))
      ρk (.cons s (.cons qv .nil))
      (Sum.map (fun p => (p.1, (p.2, (idA, idB))))
        (fun p => (p.1, (p.2.1, (p.2.2, (idA, idB)))))) 20
      (fun ρ'' => splitIdsEnv [σ, tQ] (envRen ren3 ρ'')) :=
    { gsupp := by
        have hEv : wireEval
            (.bind ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren3)
              (.caseSum .v0 (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
                (.ret (.inr (.pair (.fst .v0)
                  (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))) ρk =
            wireEval ((liftPadC I f Emb tbl Rt (elimDynComp L c)).renameM ren3) ρk >>=
              fun o => pure (Sum.map (fun p => (p.1, (p.2, (idA, idB))))
                (fun p => (p.1, (p.2.1, (p.2.2, (idA, idB))))) o) := by
          simp only [wireEval, Expr.eval, Expr.v0, Expr.v4, Env.get, ρk]
          congr 1; funext o; cases o <;> rfl
        rw [hEv, gsupp_bind_map_pure, hCore.gsupp, Set.image_id]
      fits := fun hρ hStat => ⟨hCore.fits hρ hStat, fun o ho => by
        erw [hCore.gsupp, Set.image_id] at ho
        refine ⟨compFitsW_val w (aEnc ℓ Pt) A _ _ hρ hStat o ho, trivial, ?_⟩
        rcases o with _ | _ <;> simp [compFitsW, exprFitsW, Expr.eval, Expr.v0, Expr.v4]⟩
      qfit := fun hQs => ⟨hCore.qfit hQs, fun o _ => by
        rcases o with _ | _ <;> simp [compQFit, Expr.eval, Expr.v0]⟩
      cost := by have := hCore.cost; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v4]; omega
      exactX := (exactX_bind_zero_tail A E EC _ _ (fun x _ => by
        rcases x with _ | _ <;> rfl) _).trans hCore.exactX
      xbSum := fun hno X₀ hX₀ => compXBSum_bind_zero_tail _ _ (hCore.xbSum hno X₀ hX₀)
        (compXBSum_caseSum_zero _ _ _ (fun _ => rfl)
          (compXBSum_ret_zero A E EC _ fun _ => rfl)
          (compXBSum_ret_zero A E EC _ fun _ => rfl)) }
  dsimp only [elimDynRed2_handlePre]; simp only [liftPadC_bind, liftPadC_renameM]
  exact (((hTail.bindRet (.fst .v2) (fun h => h.1)).bindRet .v2
    (fun h => h.2.1)).bindRet (.snd .v0) (fun _ => hids)).cast

theorem elimDynResume_transfer {σ π rIn2 tR : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, π, rIn2] (.prod tR σ))
    (s : σ.denote) (pv : π.denote) (y : rIn2.denote) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c
      (liftPadC I f Emb tbl Rt (elimDynRed2_resume L c))
      (.cons (s, (idA, idB)) (.cons pv (.cons y .nil))) (.cons s (.cons pv (.cons y .nil)))
      (fun p => (p.1, (p.2, (idA, idB)))) 32
      (fun ρ' => ((ρ'.get .zero).2, .cons (ρ'.get .zero).1
        (.cons (ρ'.get (.succ .zero)) (.cons (ρ'.get (.succ (.succ .zero))) .nil)))) := by
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
    valFitsW_idsT (by have := hWin.1; omega) idA idB
  dsimp only [elimDynRed2_resume]; simp only [liftPadC_bind, liftPadC_renameM]
  exact (((((elimDynCore_transfer emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB c
      (.cons s (.cons pv (.cons y .nil)))
      (.cons s (.cons pv (.cons y (.cons (t := IdsT ℓ Pt) (idA, idB)
        (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons pv (.cons y .nil)))))))
      ren4 (ren4_get_env idA idB s pv y)).pairTail (.succ (.succ (.succ .zero))) rfl).bindRet
      (.fst .v3) (fun h => h.1)).bindRet .v3 (fun h => h.2.1)).bindRet .v3
      (fun h => h.2.2.1)).bindRet (.snd .v0) (fun _ => hids) |>.cast

theorem elimDynFinish2_transfer {σ aOut rIn2 out : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, aOut, rIn2] out)
    (s : σ.denote) (b : aOut.denote) (y : rIn2.denote) :
    ElimDynTransfer (L := L) w I f Emb tbl Rt A Q E EC idA idB c
      (liftPadC I f Emb tbl Rt (elimDynRed2_finish L c))
      (.cons (s, (idA, idB)) (.cons b (.cons y .nil))) (.cons s (.cons b (.cons y .nil))) id 32
      (fun ρ' => ((ρ'.get .zero).2, .cons (ρ'.get .zero).1
        (.cons (ρ'.get (.succ .zero)) (.cons (ρ'.get (.succ (.succ .zero))) .nil)))) := by
  have hids : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
    valFitsW_idsT (by have := hWin.1; omega) idA idB
  dsimp only [elimDynRed2_finish]; simp only [liftPadC_bind, liftPadC_renameM]
  exact (((((elimDynCore_transfer emb hWin I f Emb tbl hTbl Rt A Q hfin E EC idA idB c
      (.cons s (.cons b (.cons y .nil)))
      (.cons s (.cons b (.cons y (.cons (t := IdsT ℓ Pt) (idA, idB)
        (.cons (t := .prod σ (IdsT ℓ Pt)) (s, (idA, idB)) (.cons b (.cons y .nil)))))))
      ren4 (ren4_get_env idA idB s b y)).bindRet (.fst .v3) (fun h => h.1)).bindRet .v3
      (fun h => h.2.1)).bindRet .v3 (fun h => h.2.2.1)).bindRet (.snd .v0) (fun _ => hids)).cast

end ElimDynPhaseTransfer

section ElimDynPhaseEval
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
  {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
  (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
  (Rt : RestQ (atomicSig ℓ Pt) T') (idA idB : IdentityKey)
include emb hTbl

private theorem liftPadC_elimDynComp_eval {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ) :
    (liftPadC I f Emb tbl Rt (elimDynComp L c)).eval (appendEnv ρ (.cons (idA, idB) .nil)) =
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)).eval ρ := by
  dsimp only [liftPadC]
  rw [Comp.inlR_eval, Comp.inlR_eval, ← wireBridge_sound, ← wireBridge_sound,
    reSampC_elimDynComp, reSampC_instDynComp,
    wireEval_liftC_elimDynComp_eq emb (reSampI I f) Emb tbl (noStbl (reSampI I f))
      hTbl idA idB (reSampC f c) ρ]

theorem liftPadC_elimDyn1_eval {rIn aIn σ Q R aOut out : Ty (atomicSig ℓ Pt)}
    (cI : Comp (dynExtOps O) I [rIn] (.prod aIn σ))
    (cH : Comp (dynExtOps O) I [σ, Q] (.prod R σ))
    (cF : Comp (dynExtOps O) I [σ, aOut] out) :
    (∀ x, (liftPadC I f Emb tbl Rt (elimDynRed_init L cI)).eval (.cons ((idA, idB), x) .nil) =
      (fun p => (p.1, (p.2, (idA, idB)))) <$>
        (liftPadC I f Emb tbl Rt (instDynComp L idA idB cI)).eval (.cons x .nil)) ∧
    (∀ s qv, (liftPadC I f Emb tbl Rt (elimDynRed_handle L cH)).eval
        (.cons (s, (idA, idB)) (.cons qv .nil)) =
      (fun p => (p.1, (p.2, (idA, idB)))) <$>
        (liftPadC I f Emb tbl Rt (instDynComp L idA idB cH)).eval (.cons s (.cons qv .nil))) ∧
    (∀ s b, (liftPadC I f Emb tbl Rt (elimDynRed_finish L cF)).eval
        (.cons (s, (idA, idB)) (.cons b .nil)) =
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB cF)).eval (.cons s (.cons b .nil))) :=
  ⟨fun x => by
    dsimp only [elimDynRed_init, Expr.v0, Expr.v1, Expr.v2]
    simp only [liftPadC_bind, liftPadC_renameM, liftPadC_ret_fst, liftPadC_ret_snd,
      liftPadC_ret_pair3, Comp.eval, Expr.eval, Env.get, pure_bind, map_eq_bind_pure_comp,
      Function.comp_def]
    rw [comp_renameM_eval_eq ren2 _ (ren2_get_env idA idB x),
      liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB cI _],
   fun s qv => by
    dsimp only [elimDynRed_handle, Expr.v0, Expr.v2, Expr.v3]
    simp only [liftPadC_bind, liftPadC_renameM, liftPadC_ret_var, liftPadC_ret_fst,
      liftPadC_ret_snd, liftPadC_ret_pair3, Comp.eval, Expr.eval, Env.get, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def]
    rw [comp_renameM_eval_eq ren3 _ (ren3_get_env idA idB s qv),
      liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB cH _],
   fun s b => by
    dsimp only [elimDynRed_finish, Expr.v0, Expr.v2]
    simp only [liftPadC_bind, liftPadC_renameM, liftPadC_ret_var, liftPadC_ret_fst,
      liftPadC_ret_snd, Comp.eval, Expr.eval, Env.get, pure_bind]
    rw [comp_renameM_eval_eq ren3 _ (ren3_get_env idA idB s b)]
    exact liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB cF _⟩

theorem liftPadC_elimDyn2_eval {σ π Q R ch rIn2 aOut out : Ty (atomicSig ℓ Pt)}
    (cPre : Comp (dynExtOps O) I [σ, Q] (.sum (.prod R σ) (.prod ch (.prod π σ))))
    (cRes : Comp (dynExtOps O) I [σ, π, rIn2] (.prod R σ))
    (cFin : Comp (dynExtOps O) I [σ, aOut, rIn2] out) :
    (∀ s qv, (liftPadC I f Emb tbl Rt (elimDynRed2_handlePre L cPre)).eval
        (.cons (s, (idA, idB)) (.cons qv .nil)) =
      Sum.map (fun p => (p.1, (p.2, (idA, idB))))
        (fun p => (p.1, (p.2.1, (p.2.2, (idA, idB))))) <$>
        (liftPadC I f Emb tbl Rt (instDynComp L idA idB cPre)).eval (.cons s (.cons qv .nil))) ∧
    (∀ s pv y, (liftPadC I f Emb tbl Rt (elimDynRed2_resume L cRes)).eval
        (.cons (s, (idA, idB)) (.cons pv (.cons y .nil))) =
      (fun p => (p.1, (p.2, (idA, idB)))) <$>
        (liftPadC I f Emb tbl Rt (instDynComp L idA idB cRes)).eval
          (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ s b y, (liftPadC I f Emb tbl Rt (elimDynRed2_finish L cFin)).eval
        (.cons (s, (idA, idB)) (.cons b (.cons y .nil))) =
      (liftPadC I f Emb tbl Rt (instDynComp L idA idB cFin)).eval
        (.cons s (.cons b (.cons y .nil)))) :=
  ⟨fun s qv => by
    dsimp only [elimDynRed2_handlePre, Expr.v0, Expr.v2, Expr.v4]
    simp only [liftPadC_bind, liftPadC_renameM, liftPadC_caseSum_pre, liftPadC_ret_var,
      liftPadC_ret_fst, liftPadC_ret_snd, Comp.eval, Expr.eval, Env.get, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def]
    rw [comp_renameM_eval_eq ren3 _ (ren3_get_env idA idB s qv),
      liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB cPre _]
    exact bind_congr fun o => by rcases o with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl,
   fun s pv y => by
    dsimp only [elimDynRed2_resume, Expr.v0, Expr.v3, Expr.v4]
    simp only [liftPadC_bind, liftPadC_renameM, liftPadC_ret_var, liftPadC_ret_fst,
      liftPadC_ret_snd, liftPadC_ret_pair3, Comp.eval, Expr.eval, Env.get, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def]
    rw [comp_renameM_eval_eq ren4 _ (ren4_get_env idA idB s pv y),
      liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB cRes _],
   fun s b y => by
    dsimp only [elimDynRed2_finish, Expr.v0, Expr.v3]
    simp only [liftPadC_bind, liftPadC_renameM, liftPadC_ret_var, liftPadC_ret_fst,
      liftPadC_ret_snd, Comp.eval, Expr.eval, Env.get, pure_bind]
    rw [comp_renameM_eval_eq ren4 _ (ren4_get_env idA idB s b y)]
    exact liftPadC_elimDynComp_eval emb I f Emb tbl hTbl Rt idA idB cFin _⟩

end ElimDynPhaseEval

theorem costedRed_eval_of_phase_map {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rInD rInS aIn aOut out : Ty S}
    (RD : CostedReduction O I G Cd rInD aIn aOut out)
    (RS : CostedReduction O I G Cd rInS aIn aOut out)
    (g : RS.σ.denote → RD.σ.denote) (xD : rInD.denote) (xS : rInS.denote)
    (hInit : RD.init.eval (.cons xD .nil) =
      (fun p => (p.1, g p.2)) <$> RS.init.eval (.cons xS .nil))
    (hStep : ∀ s qv, RD.handle.eval (.cons (g s) (.cons qv .nil)) =
      (fun p => (p.1, g p.2)) <$> RS.handle.eval (.cons s (.cons qv .nil)))
    (hFin : ∀ s b, RD.finish.eval (.cons (g s) (.cons b .nil)) =
      RS.finish.eval (.cons s (.cons b .nil)))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) :
    RD.eval Adv xD = RS.eval Adv xS := by
  have hLoop : ∀ {α : Type} (Z : OracleComp (unifSpec + G) α) (s : RS.σ.denote),
      (simulateQ RD.impl Z).run (g s) =
        (fun p => (p.1, g p.2)) <$> (simulateQ RS.impl Z).run s := by
    intro α Z; induction Z using OracleComp.inductionOn with
    | pure a => intro s; simp
    | query_bind qy mx ih =>
      intro s; dsimp only [CostedReduction.impl]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      rcases qy with u | t
      · simp only [handlerImpl, StateT.run_lift, bind_assoc, pure_bind, map_bind]
        exact bind_congr fun v => ih v s
      · simp only [handlerImpl, StateT.run_mk, hStep s (Cd.qenc t), map_bind,
          bind_map_left, bind_assoc, pure_bind]
        exact bind_congr fun q => ih (Cd.rdec t q.1) q.2
  unfold CostedReduction.eval; rw [hInit, bind_map_left]
  refine bind_congr fun ⟨a, s⟩ => ?_; dsimp only
  rw [hLoop (Adv a) s, bind_map_left]; exact bind_congr fun ⟨b, s'⟩ => hFin s' b

theorem twoStageRed_run_of_phase_map {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rInD rInS aIn aOut ch rIn2 out : Ty S}
    (RD : TwoStageCostedReduction O I G Cd rInD aIn aOut ch rIn2 out)
    (RS : TwoStageCostedReduction O I G Cd rInS aIn aOut ch rIn2 out)
    (hπ : RD.π = RS.π) (g : RS.σ.denote → RD.σ.denote) (xD : rInD.denote) (xS : rInS.denote)
    (hInit : RD.init.eval (.cons xD .nil) =
      (fun p => (p.1, g p.2)) <$> RS.init.eval (.cons xS .nil))
    (hPre : ∀ s qv, RD.handlePre.eval (.cons (g s) (.cons qv .nil)) =
      (fun o : (Cd.R.denote × RS.σ.denote) ⊕ (ch.denote × RS.π.denote × RS.σ.denote) =>
        match o with
        | .inl (r, s') => .inl (r, g s')
        | .inr (c, pv, s') => .inr (c, hπ ▸ pv, g s')) <$>
        RS.handlePre.eval (.cons s (.cons qv .nil)))
    (hCD : ∀ s b, RD.chDone.eval (.cons (g s) (.cons b .nil)) =
      RS.chDone.eval (.cons s (.cons b .nil)))
    (hRes : ∀ s (pv : RS.π.denote) y,
      RD.resume.eval (.cons (g s) (.cons (hπ ▸ pv) (.cons y .nil))) =
        (fun p => (p.1, g p.2)) <$> RS.resume.eval (.cons s (.cons pv (.cons y .nil))))
    (hPost : ∀ s qv, RD.handlePost.eval (.cons (g s) (.cons qv .nil)) =
      (fun p => (p.1, g p.2)) <$> RS.handlePost.eval (.cons s (.cons qv .nil)))
    (hFin : ∀ s b y, RD.finish.eval (.cons (g s) (.cons b (.cons y .nil))) =
      RS.finish.eval (.cons s (.cons b (.cons y .nil))))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (y : rIn2.denote) (q₁ q₂ : ℕ) (dflt : aOut.denote) :
    (RD.eval1 Adv xD q₁ dflt >>= fun o => RD.eval2 o.2 y q₂ dflt) =
      (RS.eval1 Adv xS q₁ dflt >>= fun o => RS.eval2 o.2 y q₂ dflt) := by
  have hRunFuel : ∀ {α : Type} (oa : OracleComp (unifSpec + G) α) (d₀ : α) (fuel : ℕ)
      (s : RS.σ.denote),
      runFuel (C := Cd) RD.handlePost d₀ oa fuel (g s) =
        (fun p => (p.1, g p.2)) <$> runFuel (C := Cd) RS.handlePost d₀ oa fuel s := by
    intro α oa d₀; induction oa using OracleComp.inductionOn with
    | pure a => intro fuel s; simp [runFuel]
    | query_bind qy k ih =>
      intro fuel s; simp only [runFuel, OracleComp.construct_query_bind]
      rcases qy with n | t
      · simp only [map_bind]; exact bind_congr fun u => ih u fuel s
      · cases fuel with
        | zero => simp
        | succ f =>
          simp only [hPost s (Cd.qenc t), bind_map_left, map_bind]
          exact bind_congr fun p => ih (Cd.rdec t p.1) f p.2
  let mapMidG : Mid G aOut.denote RS.π.denote RS.σ.denote ch.denote →
      Mid G aOut.denote RD.π.denote RD.σ.denote ch.denote
    | .done b s => .done b (g s)
    | .paused t c pv s k => .paused t c (hπ ▸ pv) (g s) k
  have hRun1 : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (s : RS.σ.denote),
      RD.run1 dflt oa fuel (g s) = mapMidG <$> RS.run1 dflt oa fuel s := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure a => intro fuel s; simp [TwoStageCostedReduction.run1, mapMidG]
    | query_bind qy k ih =>
      intro fuel s; simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind]
      rcases qy with n | t
      · simp only [map_bind]; exact bind_congr fun u => ih u fuel s
      · cases fuel with
        | zero => simp [mapMidG]
        | succ f =>
          simp only [hPre s (Cd.qenc t), bind_map_left, map_bind]
          refine bind_congr fun u => ?_
          rcases u with ⟨v, s1⟩ | ⟨c, pv, s1⟩
          · exact ih (Cd.rdec t v) f s1
          · simp [mapMidG]
  have hEval1 : RD.eval1 Adv xD q₁ dflt =
      (fun p => (p.1, mapMidG p.2)) <$> RS.eval1 Adv xS q₁ dflt := by
    dsimp only [TwoStageCostedReduction.eval1]; rw [hInit, bind_map_left, map_bind]
    refine bind_congr fun p => ?_
    rw [hRun1 (Adv p.1) q₁ p.2, bind_map_left, map_bind]
    refine bind_congr fun m => ?_
    rcases m with ⟨b, s'⟩ | ⟨t, c, pv, s', k⟩ <;> simp [mapMidG, hCD]
  have hEval2 : ∀ m, RD.eval2 (mapMidG m) y q₂ dflt = RS.eval2 m y q₂ dflt := by
    rintro (⟨b, s⟩ | ⟨t, c, pv, s, k⟩)
    · simp only [TwoStageCostedReduction.eval2, mapMidG, pure_bind]; exact hFin s b y
    · dsimp only [TwoStageCostedReduction.eval2, mapMidG]; rw [hRes s pv y, bind_map_left]
      refine bind_congr fun r => ?_
      rw [hRunFuel (k (Cd.rdec t r.1)) dflt q₂ r.2, bind_map_left]
      exact bind_congr fun q => hFin q.2 q.1 y
  rw [hEval1, bind_map_left]; exact bind_congr fun cm => hEval2 cm.2

end LiftPadAndPhaseWrappers

/-! ## §2. `1`-Lipschitz `compReq` Transfer (Unified for `fsEMF` & `fsEMF0`) -/

section OneLipCompReq

open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMReq)
open Computational.Proofs.WordRAM.Compile.CompFoldM (foldMReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl compLitAllTbl compLitK
  compMFTbl compMFTbl0 compMFTblX compPreKeyTbl)
open Computational.Proofs.WordRAM.Compile.CompMapM (mapMReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (anyMReq findMReq mkCompListHoles)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqTbl inlineE)
open Computational.Proofs.WordRAM.Compile.InlineBv512Lit (atomicBv512LitTbl)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (atomicDeconvTbl_covers_idKeyOfPbytes)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl atomicLitTbl_cases)
open Computational.Proofs.WordRAM.Compile.InlineOps (withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (atomicWordConvExtraTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicScalarEqTbl)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (BlobEqSpec)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (foldrBReq mapBReq)
open Computational.Proofs.WordRAM.Compile.Templates.ListSearch (anyBReq findBReq)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl)

private def tblStdReq {S : Sig} {O : Ops S} (t : InlineTbl O) : Prop :=
  ∀ o io, t o = some io → ∀ r, io.req r = max 2 (r + 1)

private theorem tblStdReq_orElse {S : Sig} {O : Ops S} {t₁ t₂ : InlineTbl O}
    (h₁ : tblStdReq t₁) (h₂ : tblStdReq t₂) : tblStdReq (t₁.orElse t₂) := fun o io h r => by
  unfold InlineTbl.orElse at h
  cases ht : t₁ o with
  | some io₁ => rw [ht] at h; injection h with h; subst h; exact h₁ o io₁ ht r
  | none => rw [ht] at h; exact h₂ o io h r

private theorem tblStdReq_blobEqTbl {S : Sig} {O : Ops S} (w : ℕ)
    {enc : (b : S.Base) → S.den b → List Bool} (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) :
    tblStdReq (blobEqTbl w spec?) :=
  fun o io h _ => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

private theorem tblStdReq_signalMsgParse (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    tblStdReq (atomicSignalMsgParseTbl ℓ Pt w) := fun o io h _ => by
  cases o <;> cases h <;> rfl

private theorem tblStdReq_lit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w k : ℕ) :
    tblStdReq (atomicLitTbl ℓ Pt w k) := fun o io h _ => by
  obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := atomicLitTbl_cases ℓ Pt w k o io h; rfl

private theorem tblStdReq_compMFTbl (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    tblStdReq (compMFTbl ℓ Pt w) := by
  dsimp only [compMFTbl, compMFTbl0, compLitAllTbl, compMFTblX, compPreKeyTbl,
    atomicL1bTbl, compBlobEqTbl, atomicScalarEqTbl]
  repeat' refine tblStdReq_orElse ?_ ?_
  all_goals first
    | exact tblStdReq_blobEqTbl w _
    | exact tblStdReq_lit ℓ Pt w _
    | (intro o io h _; cases o <;> cases h <;> rfl)
    | (intro o io h _
       cases o <;> simp only [atomicFixedLitTbl, atomicBv512LitTbl, atomicWordConvExtraTbl,
         reduceCtorEq] at h
       all_goals first | (cases h; rfl) | (split at h <;> (cases h; try rfl)))

private abbrev Lip1 (f : ℕ → ℕ) : Prop := ∀ a b, a ≤ b + 1 → f a ≤ f b + 1
private abbrev Lip2 (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ + 1 → b₁ ≤ b₂ + 1 → f a₁ b₁ ≤ f a₂ b₂ + 1
private abbrev Lip3 (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a₁ a₂ b₁ b₂ c₁ c₂, a₁ ≤ a₂ + 1 → b₁ ≤ b₂ + 1 → c₁ ≤ c₂ + 1 → f a₁ b₁ c₁ ≤ f a₂ b₂ c₂ + 1

private structure OneLipE {S : Sig} {O : Ops S} (E : ExtCode O) : Prop where
  op : ∀ o, Lip1 (E.opReq o)
  findB : ∀ k, Lip2 (E.findBReq k)
  anyB : ∀ k, Lip2 (E.anyBReq k)
  mapB : ∀ k, Lip2 (E.mapBReq k)
  foldrB : ∀ k, Lip3 (E.foldrBReq k)

private theorem oneLipE_sumInl_inline {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {O_rest : Ops (atomicSig ℓ Pt)} {t : InlineTbl (ReductionDsl.atomicPureOps ℓ Pt)}
    (ht : tblStdReq t) : OneLipE (ExtCode.sumInl O_rest (inlineE t)) where
  op o a b hab := by
    rcases o with o | _
    · dsimp only [ExtCode.sumInl, inlineE, withInlineE]
      cases hto : t o with
      | some io => simp only [ht o io hto a, ht o io hto b]; omega
      | none => exact hab
    · dsimp only [ExtCode.sumInl]; omega
  findB _ _ _ _ _ h1 h2 := by dsimp only [ExtCode.sumInl, inlineE, withInlineE, loopBase, findBReq]; omega
  anyB _ _ _ _ _ h1 h2 := by dsimp only [ExtCode.sumInl, inlineE, withInlineE, loopBase, anyBReq]; omega
  mapB _ _ _ _ _ h1 h2 := by dsimp only [ExtCode.sumInl, inlineE, withInlineE, loopBase, mapBReq]; omega
  foldrB _ _ _ _ _ _ _ h1 h2 h3 := by dsimp only [ExtCode.sumInl, inlineE, withInlineE, loopBase, foldrBReq]; omega

private theorem inlineE_opReq_of_covers {S : Sig} {O : Ops S} {t : InlineTbl O}
    (ht : tblStdReq t) {o : O.Op} (hc : t.Covers o) (r : ℕ) :
    (inlineE t).opReq o r = max 2 (r + 1) := by
  dsimp only [inlineE, withInlineE]
  cases h : t o with | none => exact absurd h hc | some io => exact ht o io h r

private theorem compMFTbl_covers_idKeyOfPbytes (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    (compMFTbl ℓ Pt w).Covers .idKeyOfPbytes :=
  InlineTbl.orElse_covers (.inr (InlineTbl.orElse_covers (.inr (InlineTbl.orElse_covers (.inr
    (InlineTbl.orElse_covers (.inr (InlineTbl.orElse_covers (.inl
      (atomicDeconvTbl_covers_idKeyOfPbytes ℓ Pt w))))))))))

private theorem compMFTbl_covers_pbytesLit32 (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {w : ℕ} (hw : 64 ≤ w) (v : List UInt8) (hv : v.length = 32) :
    (compMFTbl ℓ Pt w).Covers (.pbytesLit 32 v) := by
  have hcond : v.length ≤ compLitK ∧ 9 * v.length + 1 < 2 ^ w := by
    rw [hv]
    exact ⟨by decide,
      lt_of_lt_of_le (by decide : 9 * 32 + 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)⟩
  have hlit : (atomicLitTbl ℓ Pt w compLitK).Covers (.pbytesLit 32 v) := by
    simp only [InlineTbl.Covers, atomicLitTbl, hcond, and_self, ↓reduceIte]
    exact Option.some_ne_none _
  exact InlineTbl.orElse_covers (.inl (InlineTbl.orElse_covers (.inr
    (InlineTbl.orElse_covers (.inl hlit)))))

private structure OneLipEC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (EC : ExtCodeC O I) : Prop where
  ite : Lip3 EC.iteReq
  caseOpt : Lip3 EC.caseOptReq
  caseSum : Lip3 EC.caseSumReq
  sample : ∀ s, Lip1 (EC.sampleReq s)
  query : ∀ g, Lip1 (EC.queryReq g)
  iter : ∀ n, Lip2 (EC.iterReq n)
  findM : ∀ k, Lip2 (EC.findMReq k)
  anyM : ∀ k, Lip2 (EC.anyMReq k)
  mapM : ∀ k, Lip2 (EC.mapMReq k)
  consumeM : ∀ k, Lip3 (EC.consumeFirstMReq k)
  foldM : ∀ k, Lip3 (EC.foldMReq k)

private theorem oneLipEC_asm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sc : SampCode I) (qc : QueryCode I) :
    OneLipEC (asmExtCodeC (O := O) sc qc concreteCompMapCfmCode) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro; dsimp [Lip1, Lip2, Lip3, asmExtCodeC, concreteCompMapCfmCode,
      mkExtCodeC, mkCompListHoles, findMReq, anyMReq, mapMReq, consumeFirstMReq, foldMReq];
     intros; omega)

private theorem compReq_liftE_op_some {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (E : ExtCode O) (EC : ExtCodeC O (withOpQ I Emb tbl stbl))
    {Γ : List (Ty S)} (o : O.Op) (ho : (tbl o).isSome = true) (a : Expr O Γ (O.dom o)) :
    compReq E EC (liftE I Emb tbl stbl (.op o a)) =
      max 3 (max (compReq E EC (liftE I Emb tbl stbl a) + 1)
        (max 3 (max (EC.queryReq (.inl ⟨o, ho⟩) 1 + 1)
          (exprReq E ((tbl o).get ho).post + 2)) + 2)) := by
  let gq : (withOpQ I Emb tbl stbl).Tag := .inl ⟨o, ho⟩
  let q : Comp O (withOpQ I Emb tbl stbl) (O.dom o :: Γ) ((withOpQ I Emb tbl stbl).cod gq) :=
    .query gq (.var .zero)
  have hLift : liftE I Emb tbl stbl (.op o a) =
      .bind (liftE I Emb tbl stbl a) (.bind q (.ret (((tbl o).get ho).postE Γ))) := by
    dsimp only [liftE]; simp only [ho, ↓reduceDIte]; rfl
  rw [hLift]
  change max 3 (max (compReq E EC (liftE I Emb tbl stbl a) + 1)
    (max 3 (max (compReq E EC q + 1) (exprReq E (((tbl o).get ho).postE Γ) + 2)) + 2)) = _
  rw [show compReq E EC q = EC.queryReq (.inl ⟨o, ho⟩) 1 from rfl,
    show exprReq E (((tbl o).get ho).postE Γ) = exprReq E ((tbl o).get ho).post from
      exprReq_renameM E _ _]

section OneLipRec
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}
  (emb : PureOpEmb ℓ Pt O L) {E : ExtCode O}
  (hIdKey : ∀ r, E.opReq (emb.toOp .idKeyOfPbytes) r = max 2 (r + 1))
  (hPbytes : ∀ (v : List UInt8), v.length = 32 → ∀ r,
    E.opReq (emb.toOp (.pbytesLit 32 v)) r = max 2 (r + 1))
  (idA idB : IdentityKey)

include emb hIdKey hPbytes in
private theorem exprReq_elimDynExpr_le_of_noLIds (hE : OneLipE E) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps O) Γ t), noLIdsE e = true →
      exprReq E (elimDynExpr L e) ≤ exprReq E (instDynExpr L idA idB e) + 1 := by
  intro Γ t e hno; induction e with
  | findB k a b iha ihb | anyB k a b iha ihb | mapB k a b iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    first | exact hE.findB k _ _ _ _ (iha hno.1) (ihb hno.2)
          | exact hE.anyB k _ _ _ _ (iha hno.1) (ihb hno.2)
          | exact hE.mapB k _ _ _ _ (iha hno.1) (ihb hno.2)
  | foldrB k c a b ihc iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    exact hE.foldrB k _ _ _ _ _ _ (ihc hno.1.1) (iha hno.1.2) (ihb hno.2)
  | @op Γ₀ o a ih =>
    rcases o with o | (isB | odd)
    · exact hE.op o _ _ (ih hno)
    · have := ih hno; dsimp only [elimDynExpr, instDynExpr]
      rw [exprReq_mkPure emb E, exprReq_mkPure emb E, hIdKey,
        hPbytes _ (by simp [CryptoVerification.E2E.vecU8])]
      cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprReq] <;> omega
    · exact Bool.noConfusion hno
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have := ihc hno.1.1; have := iha hno.1.2; have := ihb hno.2
    simp only [elimDynExpr, instDynExpr, exprReq]; omega
  | _ => simp_all [noLIdsE, elimDynExpr, instDynExpr, exprReq] <;> omega

variable {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
  (stbl : SampQTbl I T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
  {EC : ExtCodeC O (withOpQ I Emb tbl stbl)}

include emb hTbl hIdKey hPbytes in
private theorem compReq_liftE_elimDynExpr_le_of_noLIds
    (hE : OneLipE E) (hEC : OneLipEC EC) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps O) Γ t), noLIdsE e = true →
      compReq E EC (liftE I Emb tbl stbl (elimDynExpr L e)) ≤
        compReq E EC (liftE I Emb tbl stbl (instDynExpr L idA idB e)) + 1 := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have hER := fun {Γ t} (x : Expr (dynExtOps O) Γ t) h =>
    exprReq_elimDynExpr_le_of_noLIds emb hIdKey hPbytes idA idB hE x h
  intro Γ t e hno; induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp [elimDynExpr, instDynExpr, liftE, compReq, exprReq]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    have := hER a hno; have := ih hno
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree,
      qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs with hq <;> simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, exprReq] <;> omega
  | letE a b iha ihb | add a b iha ihb | sub a b iha ihb | lt a b iha ihb
  | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb | cons a b iha ihb
  | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have := hER a hno.1; have := hER b hno.2; have := iha hno.1; have := ihb hno.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree,
      qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs with hq <;>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, exprReq, Comp.wk1,
        compReq_renameM] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have := hER c hno.1.1; have := hER a hno.1.2; have := hER b hno.2
    have hc := ihc hno.1.1; have ha := iha hno.1.2; have hb := ihb hno.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree,
      qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs with hq
    · simp only [hq, ↓reduceIte, compReq, exprReq]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, exprReq, Comp.wk1, compReq_renameM]
      first | (have := hEC.ite 1 1 _ _ _ _ (by omega) ha hb; omega)
            | (have := hEC.caseOpt 1 1 _ _ _ _ (by omega) ha hb; omega)
            | (have := hEC.caseSum 1 1 _ _ _ _ (by omega) ha hb; omega)
  | findB k a b iha ihb | anyB k a b iha ihb | mapB k a b iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have haE := hER a hno.1; have hbE := hER b hno.2; have ha := iha hno.1; have hb := ihb hno.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree,
      qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs with hq
    · simp only [hq, ↓reduceIte, compReq]
      first | exact hE.findB k _ _ _ _ haE hbE | exact hE.anyB k _ _ _ _ haE hbE
            | exact hE.mapB k _ _ _ _ haE hbE
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, compReq_renameM, exprReq]
      first | (have := hEC.findM k 1 1 _ _ (by omega) hb; omega)
            | (have := hEC.anyM k 1 1 _ _ (by omega) hb; omega)
            | (have := hEC.mapM k 1 1 _ _ (by omega) hb; omega)
  | foldrB k a b c iha ihb ihc =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have haE := hER a hno.1.1; have hbE := hER b hno.1.2; have hcE := hER c hno.2
    have := iha hno.1.1; have := ihb hno.1.2; have hc := ihc hno.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree,
      qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs with hq
    · simp only [hq, ↓reduceIte, compReq]; exact hE.foldrB k _ _ _ _ _ _ haE hbE hcE
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, Comp.wk2, compReq_renameM, exprReq]
      have := hEC.foldM k 1 1 1 1 _ _ (by omega) (by omega) hc; omega
  | tset c a b ihc iha ihb =>
    simp only [noLIdsE, Bool.and_eq_true] at hno
    have := hER c hno.1.1; have := hER a hno.1.2; have := hER b hno.2
    have := ihc hno.1.1; have := iha hno.1.2; have := ihb hno.2
    simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree,
      qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs with hq <;>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, Comp.wk1, Comp.wk2,
        compReq_renameM, exprReq] <;> omega
  | @op Γ₀ o a ih =>
    rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a ih hno ⊢
      by_cases ho : (tbl o).isSome = true
      · have := ih hno; dsimp only [elimDynExpr, instDynExpr]
        rw [compReq_liftE_op_some I Emb tbl stbl E EC o ho,
          compReq_liftE_op_some I Emb tbl stbl E EC o ho]; omega
      · have haE := hER a hno; have := ih hno; dsimp only [elimDynExpr, instDynExpr, liftE]
        simp only [ho, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree, Bool.not_false,
          Bool.true_and, qFree_elimDynExpr_eq L tbl hPure idA idB]
        split_ifs <;> simp only [compReq, exprReq]
        · exact hE.op o _ _ haE
        · omega
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree_gen I Emb tbl stbl _
            ((qFree_elimDynExpr_eq L tbl hPure idA idB _).trans hq),
          liftE_of_qFree_gen I Emb tbl stbl _ hq]
        exact hER (.op (Sum.inr (.idKey isB)) a) hno
      · have haF : qFree tbl (instDynExpr L idA idB a) = false := by
          have hqF := Bool.eq_false_iff.mpr hq; dsimp only [instDynExpr] at hqF
          rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        have := ih hno; dsimp only [elimDynExpr, instDynExpr]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _
            ((qFree_elimDynExpr_eq L tbl hPure idA idB a).trans haF) (by cases isB <;> rfl),
          liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _
            (by rwa [L.qFree_mkPure tbl hPure]),
          liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [compReq]
        rw [exprReq_mkPure emb E, exprReq_mkPure emb E, hIdKey,
          hPbytes _ (by simp [CryptoVerification.E2E.vecU8])]
        cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprReq] <;> omega
    · exact Bool.noConfusion hno

include emb hTbl hIdKey hPbytes in
private theorem compReq_liftC_elimDynComp_le_of_noLIds
    (hE : OneLipE E) (hEC : OneLipEC EC) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t), noLIdsC c = true →
      compReq E EC (liftC I Emb tbl stbl (elimDynComp L c)) ≤
        compReq E EC (liftC I Emb tbl stbl (instDynComp L idA idB c)) + 1 := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have hER := fun {Γ t} (x : Expr (dynExtOps O) Γ t) h =>
    exprReq_elimDynExpr_le_of_noLIds emb hIdKey hPbytes idA idB hE x h
  have hLR := fun {Γ t} (x : Expr (dynExtOps O) Γ t) h =>
    compReq_liftE_elimDynExpr_le_of_noLIds emb hIdKey hPbytes idA idB I Emb tbl stbl hTbl hE hEC x h
  intro Γ t c hno; induction c with
  | ret e => exact hLR e hno
  | bind _ _ ihc ihk =>
    simp only [noLIdsC, Bool.and_eq_true] at hno; have := ihc hno.1; have := ihk hno.2
    simp only [elimDynComp, instDynComp, liftC, compReq]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    simp only [noLIdsC, Bool.and_eq_true] at hno
    have hbE := hER b hno.1.1; have := hLR b hno.1.1; have hc := ihc hno.1.2; have hd := ihd hno.2
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs
    · simp only [compReq]
      first | exact hEC.ite _ _ _ _ _ _ hbE hc hd | exact hEC.caseOpt _ _ _ _ _ _ hbE hc hd
            | exact hEC.caseSum _ _ _ _ _ _ hbE hc hd
    · simp only [compReq, exprReq, Comp.wk1, compReq_renameM]
      first | (have := hEC.ite 1 1 _ _ _ _ (by omega) hc hd; omega)
            | (have := hEC.caseOpt 1 1 _ _ _ _ (by omega) hc hd; omega)
            | (have := hEC.caseSum 1 1 _ _ _ _ (by omega) hc hd; omega)
  | sample s e =>
    have heE := hER e hno; have := hLR e hno
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    by_cases hs : (stbl s).isSome = true <;> simp only [hs, Bool.false_eq_true, ↓reduceDIte] <;>
      (by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
       · simp only [hq, ↓reduceIte, compReq]
         first | exact hEC.query (.inr (.inl ⟨s, hs⟩)) _ _ heE | exact hEC.sample s _ _ heE
       · simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, exprReq]; omega)
  | query g e =>
    have heE := hER e hno; have := hLR e hno
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte, compReq]; exact hEC.query (.inr (.inr g)) _ _ heE
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compReq, exprReq]; omega
  | iter k e _ ih | findM k e _ ih | anyM k e _ ih | mapM k e _ ih =>
    simp only [noLIdsC, Bool.and_eq_true] at hno
    have heE := hER e hno.1; have := hLR e hno.1; have hb := ih hno.2
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs
    · simp only [compReq]
      first | exact hEC.iter k _ _ _ _ heE hb | exact hEC.findM k _ _ _ _ heE hb
            | exact hEC.anyM k _ _ _ _ heE hb | exact hEC.mapM k _ _ _ _ heE hb
    · simp only [compReq, compReq_renameM, exprReq]
      first | (have := hEC.iter k 1 1 _ _ (by omega) hb; omega)
            | (have := hEC.findM k 1 1 _ _ (by omega) hb; omega)
            | (have := hEC.anyM k 1 1 _ _ (by omega) hb; omega)
            | (have := hEC.mapM k 1 1 _ _ (by omega) hb; omega)
  | consumeFirstM k l p mk ih =>
    simp only [noLIdsC, Bool.and_eq_true] at hno
    have hlE := hER l hno.1.1; have hmkE := hER mk hno.2
    have := hLR l hno.1.1; have := hLR mk hno.2; have hp := ih hno.1.2
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs
    · simp only [compReq]; exact hEC.consumeM k _ _ _ _ _ _ hlE hp hmkE
    · simp only [compReq, compReq_renameM, exprReq]
      have := hEC.mapM k 1 1 _ _ (by omega)
        (show max 3 (max (compReq E EC (liftE I Emb tbl stbl (elimDynExpr L mk)) + 1)
          (max 3 (max (1 + 1) (1 + 2)) + 2)) ≤
          max 3 (max (compReq E EC (liftE I Emb tbl stbl (instDynExpr L idA idB mk)) + 1)
          (max 3 (max (1 + 1) (1 + 2)) + 2)) + 1 by omega)
      have := hEC.consumeM k 1 1 _ _
        (max 3 (max (max 2 (1 + 1) + 1) (max 2 (1 + 1) + 2)))
        (max 3 (max (max 2 (1 + 1) + 1) (max 2 (1 + 1) + 2))) (by omega)
        (show max 3 (max (max 2 (1 + 1) + 1)
            (compReq E EC (liftC I Emb tbl stbl (elimDynComp L p)) + 2)) ≤
          max 3 (max (max 2 (1 + 1) + 1)
            (compReq E EC (liftC I Emb tbl stbl (instDynComp L idA idB p)) + 2)) + 1 by omega)
        (by omega)
      omega
  | foldM k l z _ ih =>
    simp only [noLIdsC, Bool.and_eq_true] at hno
    have hlE := hER l hno.1.1; have hzE := hER z hno.1.2
    have := hLR l hno.1.1; have := hLR z hno.1.2; have hf := ih hno.2
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    split_ifs
    · simp only [compReq]; exact hEC.foldM k _ _ _ _ _ _ hlE hzE hf
    · simp only [compReq, Comp.wk1, compReq_renameM, exprReq]
      have := hEC.foldM k 1 1 1 1 _ _ (by omega) (by omega) hf; omega

end OneLipRec

/-- Unified `compReq` transfer across all 6 dynamic FS phases for both `fsEMF`
(`withSigParse = true`) and `fsEMF0` (`withSigParse = false`). -/
theorem compReq_elimDynPhases_fs_le_gen {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    (hw : 64 ≤ w) (C : Crypto) (encT : Pt → PublicKey) (withSigParse : Bool)
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed T T')
    (tbl : OpQTbl (atomicFsOps ℓ Pt C encT) T')
    (hTbl : ∀ p : AtomicPureOp, (tbl (.inl p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    (sc : SampCode (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (qc : QueryCode (Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt))
    (idA idB : IdentityKey) :
    let L := pureOpLiftFs ℓ Pt C encT
    let E := match withSigParse with
      | true => fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
      | false => fsEMF0 ℓ Pt C encT w
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let req {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) _ Γ t) := compReq E EC (liftPadC I f Emb tbl Rt c)
    (∀ {rIn aIn σ} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [rIn] (.prod aIn σ)),
      noLIdsC c = true → req (elimDynRed_init L c) ≤ req (instDynComp L idA idB c) + 32) ∧
    (∀ {σ Q R} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, Q] (.prod R σ)),
      noLIdsC c = true → req (elimDynRed_handle L c) ≤ req (instDynComp L idA idB c) + 32) ∧
    (∀ {σ aOut out} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, aOut] out),
      noLIdsC c = true → req (elimDynRed_finish L c) ≤ req (instDynComp L idA idB c) + 32) ∧
    (∀ {σ π Q R ch} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, Q]
        (.sum (.prod R σ) (.prod ch (.prod π σ)))),
      noLIdsC c = true → req (elimDynRed2_handlePre L c) ≤ req (instDynComp L idA idB c) + 32) ∧
    (∀ {σ π rIn2 R} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, π, rIn2] (.prod R σ)),
      noLIdsC c = true → req (elimDynRed2_resume L c) ≤ req (instDynComp L idA idB c) + 32) ∧
    (∀ {σ aOut rIn2 out} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, aOut, rIn2] out),
      noLIdsC c = true → req (elimDynRed2_finish L c) ≤ req (instDynComp L idA idB c) + 32) := by
  let emb := pureOpEmbFs ℓ Pt C encT; intro L E EC req
  have hmf := tblStdReq_compMFTbl ℓ Pt w
  have hsp := tblStdReq_orElse hmf (tblStdReq_signalMsgParse ℓ Pt w)
  have ⟨hE, hIdKey, hPbytes⟩ :
      OneLipE E ∧ (∀ r, E.opReq (emb.toOp .idKeyOfPbytes) r = max 2 (r + 1)) ∧
      (∀ (v : List UInt8), v.length = 32 → ∀ r,
        E.opReq (emb.toOp (.pbytesLit 32 v)) r = max 2 (r + 1)) := by
    cases withSigParse
    · exact ⟨oneLipE_sumInl_inline hmf,
        inlineE_opReq_of_covers hmf (compMFTbl_covers_idKeyOfPbytes ℓ Pt w),
        fun v hv => inlineE_opReq_of_covers hmf (compMFTbl_covers_pbytesLit32 ℓ Pt hw v hv)⟩
    · exact ⟨oneLipE_sumInl_inline hsp,
        inlineE_opReq_of_covers hsp
          (InlineTbl.orElse_covers (.inl (compMFTbl_covers_idKeyOfPbytes ℓ Pt w))),
        fun v hv => inlineE_opReq_of_covers hsp
          (InlineTbl.orElse_covers (.inl (compMFTbl_covers_pbytesLit32 ℓ Pt hw v hv)))⟩
  have hEC0 := oneLipEC_asm (O := atomicFsOps ℓ Pt C encT) sc qc
  have hEC : OneLipEC (unpadEC (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt EC) :=
    ⟨hEC0.ite, hEC0.caseOpt, hEC0.caseSum, hEC0.sample, fun g => hEC0.query (.inl g), hEC0.iter,
      hEC0.findM, hEC0.anyM, hEC0.mapM, hEC0.consumeM, hEC0.foldM⟩
  have hBase : ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t),
      noLIdsC c = true → req (elimDynComp L c) ≤ req (instDynComp L idA idB c) + 1 := fun c hc => by
    dsimp only [req, liftPadC]
    rw [compReq_inlR, compReq_inlR, reSampC_elimDynComp, reSampC_instDynComp]
    exact compReq_liftC_elimDynComp_le_of_noLIds emb hIdKey hPbytes idA idB (reSampI I f) Emb tbl
      (noStbl (reSampI I f)) hTbl hE hEC (reSampC f c) ((noLIdsC_reSampC f c).trans hc)
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_,
    fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  all_goals
    have := hBase c hc
    dsimp only [req, elimDynRed_init, elimDynRed_handle, elimDynRed_finish,
      elimDynRed2_handlePre, elimDynRed2_resume, elimDynRed2_finish,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at this ⊢
    simp only [liftPadC_bind, liftPadC_renameM, liftPadC_caseSum_pre, liftPadC_ret_var,
      liftPadC_ret_fst, liftPadC_ret_snd, liftPadC_ret_pair3]
    dsimp only [compReq, exprReq]
    rw [compReq_renameM]
    try rw [show ∀ a b, EC.caseSumReq 1 a b = max 4 (max 2 (max (a + 3) (b + 3))) from
      fun _ _ => rfl]
    omega

end OneLipCompReq

/-! ## §3. Macro `noLIdsC` Certificates, Dynamic 1-Stage Codecs, & `lWire` `cDepth` -/

section MacroCertsAndCodecs

private def srcOpCheckE {S : Sig} {O : Ops S} (p : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => srcOpCheckE p a
  | _, _, .op o a => p o && srcOpCheckE p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => srcOpCheckE p a && srcOpCheckE p b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b =>
    srcOpCheckE p c && srcOpCheckE p a && srcOpCheckE p b

private def srcOpCheckC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => srcOpCheckE p e
  | _, _, .bind c k => srcOpCheckC p c && srcOpCheckC p k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    srcOpCheckE p b && srcOpCheckC p c && srcOpCheckC p d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    srcOpCheckE p e && srcOpCheckC p b
  | _, _, .consumeFirstM _ l b mk => srcOpCheckE p l && srcOpCheckC p b && srcOpCheckE p mk
  | _, _, .foldM _ l z b => srcOpCheckE p l && srcOpCheckE p z && srcOpCheckC p b

private theorem noLIdsE_compilePureExpr_of_check {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (p : O₁.Op → Bool)
    (hp : ∀ o, p o = true → noLIdsE (M.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      srcOpCheckE p e = true → noLIdsE (compilePureExpr M e) = true := by
  intro Γ t e he; induction e with
  | op o a iha =>
    simp only [srcOpCheckE, Bool.and_eq_true] at he
    dsimp only [compilePureExpr, Expr.wkTop1, noLIdsE]
    rw [noLIdsE_renameM, iha he.2, hp o he.1]; rfl
  | _ => simp_all [srcOpCheckE, compilePureExpr, noLIdsE]

private theorem noLIdsC_compilePureComp_of_check {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (p : O₁.Op → Bool)
    (hp : ∀ o, p o = true → noLIdsE (M.opMacro o) = true)
    (hs : ∀ s, noLIdsC (M.sampMacro s) = true) (hq : ∀ g, noLIdsC (M.queryMacro g) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      srcOpCheckC p c = true → noLIdsC (compilePureComp M c) = true := by
  intro Γ t c hc
  induction c <;> simp_all [srcOpCheckC, compilePureComp, compWkTop1, noLIdsC, noLIdsC_renameM,
    noLIdsE_compilePureExpr_of_check M p hp]

private theorem noLIdsE_aead_ext {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (aeadKEncExprExt ℓ C encT) = true ∧ noLIdsE (aeadKDecExprExt ℓ C encT) = true ∧
    noLIdsE (aeadREncExprExt ℓ C encT) = true ∧ noLIdsE (aeadRDecExprExt ℓ C encT) = true := by
  have h1 : noLIdsE (aeadKEncExprExt ℓ C encT) = true := by
    dsimp only [aeadKEncExprExt, dynPartyIdKeyE, dynIdKeyE, noLIdsE]
    simp only [noLIdsE_liftStaticE, Bool.and_self]
  have h2 : noLIdsE (aeadKDecExprExt ℓ C encT) = true := by
    dsimp only [aeadKDecExprExt, dynPartyIdKeyE, dynIdKeyE, noLIdsE]
    simp only [noLIdsE_liftStaticE, Bool.and_self]
  exact ⟨h1, h2,
    by dsimp only [aeadREncExprExt, noLIdsE]
       simp only [noLIdsE_liftStaticE, noLIdsE_renameM, h1, Bool.and_self],
    by dsimp only [aeadRDecExprExt, noLIdsE]
       simp only [noLIdsE_liftStaticE, noLIdsE_renameM, h2, Bool.and_self]⟩

@[expose] def swNoIdsOf :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → Bool
  | .inr (.inr .idsOf) => false
  | _ => true

theorem noLIdsE_swOpMacroExt_of_noIdsOf {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) :
    ∀ o, swNoIdsOf o = true → noLIdsE (swOpMacroExt (Pt := Pt) ℓ C encT o) = true
  | .inl .enc, _ => (noLIdsE_aead_ext C encT).1
  | .inl .dec, _ => (noLIdsE_aead_ext C encT).2.1
  | .inr (.inl .enc), _ => (noLIdsE_aead_ext C encT).2.2.1
  | .inr (.inl .dec), _ => (noLIdsE_aead_ext C encT).2.2.2
  | .inr (.inr .idsOf), h => Bool.noConfusion h
  | .inl .saltOf, _ | .inl .eqAD, _ | .inl .eqM, _ | .inl .eqC, _ | .inl .eqSalt, _
  | .inr (.inl .saltOf), _ | .inr (.inl .eqAD), _ | .inr (.inl .eqM), _ | .inr (.inl .eqC), _
  | .inr (.inl .eqSalt), _ | .inr (.inr .hdrOf), _ | .inr (.inr .eqHdr), _
  | .inr (.inr .fitPlainOp), _ => noLIdsE_liftStaticE _

theorem hybPrgZeroExt_noLIds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) {Γ t} (c : Comp _ _ Γ t) :
    noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
  noLIdsC_compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
    (noLIdsE_hybOpMacroExt C encT)
    (by rintro ((e | ⟨⟩) | (_ | _ | ⟨_ | _⟩))
        · exact nomatch e
        all_goals exact noLIdsC_liftStaticC _)
    (fun g => nomatch g) c

theorem hybMultiExt_noLIds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) {Γ t} (c : Comp _ _ Γ t) :
    noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
  noLIdsC_compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
    (noLIdsE_hybOpMacroExt C encT) (noLIdsC_multiSampMacroExt C encT)
    (noLIdsC_multiQueryMacroExt C encT) c

theorem slotAndLSalt_noLIds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) (qR j : ℕ) :
    let Pss := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg C clampedProtoSignalCodec
      ℓ encT defaultIdOf 1 1
      (if CryptoGames.FSAEAD.Thm5.isLookaheadHop j then qR + (maxForwardJumps + 1) else qR)
      (j / 2) qR
    let Psw := CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg C clampedProtoSignalCodec
      ℓ encT defaultIdOf 1 1 (j / 2) qR
    let Pls := CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg C clampedProtoSignalCodec
      ℓ encT defaultIdOf 1 1
    let Msw := slotSwMacroBundleExt (Pt := Pt) ℓ C encT
    let Mls := lSaltMacroBundleExt (Pt := Pt) ℓ C encT
    (noLIdsC (compilePureComp Msw Pss.init) = true ∧
      noLIdsC (compilePureComp Msw Pss.handle) = true ∧
      noLIdsC (compilePureComp Msw Pss.finish) = true) ∧
    (noLIdsC (compilePureComp Msw Psw.init) = true ∧
      noLIdsC (compilePureComp Msw Psw.handle) = true ∧
      noLIdsC (compilePureComp Msw Psw.finish) = true) ∧
    (noLIdsC (compilePureComp Mls Pls.init) = true ∧
      noLIdsC (compilePureComp Mls Pls.handle) = true ∧
      noLIdsC (compilePureComp Mls Pls.finish) = true) := by
  intro Pss Psw Pls Msw Mls
  have hNoSw : ∀ {Γ t} (c : Comp _ _ Γ t),
      srcOpCheckC swNoIdsOf c = true → noLIdsC (compilePureComp Msw c) = true :=
    fun c hc => noLIdsC_compilePureComp_of_check Msw swNoIdsOf
      (noLIdsE_swOpMacroExt_of_noIdsOf C encT)
      (by rintro (⟨⟩ | (_ | _ | ⟨_ | _⟩))
          · exact noLIdsC_liftStaticC _
          · rfl
          · rfl
          · rfl
          · exact noLIdsC_liftStaticC _)
      (by rintro (_ | _) <;> rfl) c hc
  have hNoLs : ∀ {Γ t} (c : Comp _ _ Γ t),
      srcOpCheckC swNoIdsOf c = true → noLIdsC (compilePureComp Mls c) = true :=
    fun c hc => noLIdsC_compilePureComp_of_check Mls swNoIdsOf
      (noLIdsE_swOpMacroExt_of_noIdsOf C encT)
      (by rintro ((e | ⟨⟩) | (_ | _ | e))
          · exact nomatch e
          · exact noLIdsC_liftStaticC _
          · rfl
          · rfl
          · exact nomatch e)
      (by rintro ⟨⟩; rfl) c hc
  exact ⟨⟨hNoSw _ rfl, hNoSw _ rfl, hNoSw _ rfl⟩,
    ⟨hNoSw _ rfl, hNoSw _ rfl, hNoSw _ rfl⟩,
    ⟨hNoLs _ rfl, hNoLs _ rfl, hNoLs _ rfl⟩⟩

@[expose] def toUnitInRed {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (e₀ : Expr O [.unit] rIn) (R : CostedReduction O I G Cd rIn aIn aOut out) :
    CostedReduction O I G Cd .unit aIn aOut out where
  σ := R.σ
  init := .bind (.ret e₀) (Comp.renameM (fun ⦃_⦄ v => match v with | .zero => .zero) R.init)
  handle := R.handle
  finish := R.finish

section DynOneStageCodec
variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} {ιW κ : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
  {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
  (hWin : RAMWordWindow w) (E : ExtCode (atomicFsOps ℓ Pt C encT))
  (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I))
  (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I) G Cd
    (dynInTy .unit) .unit .bool .bool)
  (qDes : ℕ → List (MainSecurity.RAMInstr numRegs)) (qDesLen : ℕ)
  (hqD : ∀ o, (qDes o).length = qDesLen)
  (rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕
    TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [])
  (tD tS xMax : ℕ)

theorem desInit_dynOneStage {qep : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (htD : 2 ^ 17 ≤ tD) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := dynOneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 qDes qDesLen hqD rSer tD tS
    let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
    let xU : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
    let ws := (advWire ℓ Pt W g dU ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    ∃ InD : List Bool → (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote → Prop,
      DesOK (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax).init RL.init) 1
        (cc.desLen (dynInTy .unit)) (fsHB ℓ n) cc.tD (dynInTy .unit) InD ∧
      InD (ws.cIn.encode xU) xU ∧ InOK w (fsHB ℓ n) (ws.cIn.encode xU) := by
  intro hw0 _ _ cc dU xU ws
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hLenX : (BitCodec.encode xU).length = 512 := by
    change (BitCodec.encode (idA, idB) ++ BitCodec.encode ()).length = 512
    rw [List.length_append, encode_idKeyPair_length, encode_unit_length]; rfl
  refine ⟨fun bs v => bs = BitCodec.encode xU ∧ v = xU, ?_, ⟨rfl, rfl⟩, ?_⟩
  · have hblk := blockAt_initN_des w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax
    dsimp only [cc, dynOneStageGameCodecCode] at hblk ⊢
    rw [show tD = 3 + (tD - 3) by omega]
    refine phaseDesCode_desOK_flat hw0 hPt (dynInTy .unit) rfl rfl RAMMacros.none _ 1 (fsHB ℓ n)
      (tD - 3) (fun bs v => bs = BitCodec.encode xU ∧ v = xU) (fun bs v ⟨hbs, hv⟩ => ?_) hblk
    subst hbs; subst hv
    refine ⟨(sLayPt_layEnc (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ xU).symm,
      ⟨valFitsW_idsT (by omega) idA idB, trivial⟩, ?_⟩
    rw [hLenX]; dsimp only [dynInTy, IdsT, flatDesConst]; omega
  · refine inOK_of_len_le_slot hWin hℓ hW _ ?_
    change (BitCodec.encode xU).length ≤ sessQueryMaxSlot ℓ n
    rw [hLenX]; unfold sessQueryMaxSlot; omega

theorem serInit_dynOneStage (htS : 2 ^ 10 ≤ tS)
    (hlI : ∀ offs dst o, ((compileComp w E EC RL.init) offs dst o).length =
      compLen E EC RL.init) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let cc := dynOneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 qDes qDesLen hqD rSer tD tS
    let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
    let ws := (advWire ℓ Pt W g dU ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I))
    ∃ Out : List Bool → Unit → Prop,
      SerNatOKP (spec := wireSpec (fsPadIface ℓ Pt C encT W I)) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC
          (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax).init RL.init)
        (1 + cc.desLen (dynInTy .unit) + 5 + compLen E EC RL.init + 7 + 2) (cc.serLen .unit)
        (fsHB ℓ n) (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q)) cc.tS .unit (fun _ => True)
        (fun _ => True) Out ∧
      ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r := by
  intro hw0 _ _ cc dU ws
  let S0 := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  refine ⟨fun bs r => bs = S0.bits r, ?_, fun _ r _ => Subsingleton.elim _ r⟩
  have hblk := blockAt_initN_ser w E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xMax xMax xMax
    (hlI [1] fsDst (1 + cc.desLen (dynInTy .unit) + 5))
  dsimp only [cc, dynOneStageGameCodecCode] at hblk ⊢
  refine serNatOKP_of_nwTSerCode hw0 S0 (fun v _ => ?_) hblk
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [] v
  dsimp only [S0, ofNSerI, flatNSer]
  have h0 : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits v).length = 0 :=
    rfl
  have hc0 : flatTimeConst (S := atomicSig ℓ Pt) .unit [] = 0 := rfl
  rw [h0, hc0] at ht; omega

end DynOneStageCodec

section SlotArmAndLWire
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (slotLiftCOpq slotCompileC)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (srcTightCN srcTightEN exprNoOp
  srcExprN swOpB swOpN slotSwSB slotSwQB compNodes_liftC_le_tightCN tightCN_reSampC
  tightCN_compilePureComp_le swOpMacro_tightEN_le swOpMacro_exprNodes_le
  slotSwSampMacro_tightCN_le slotSwQueryMacro_tightCN_le)
open CryptoGames.Ratchet.LibsignalInst.Costed (ostTy saltSlotStTy slotRedEncC slotRedDecC
  otImplEncC otImplDecC slotSaltEncC slotSaltDecC querySlotEncC querySlotDecC leE slotKeyOfC
  sampleSlotMsgKeyC sampleSlotIdealC isSomeE eqSaltE saltOfE encKE encRE isSlotChalSaltE
  orE eqChalSomeE eqADE eqCE decKE decRE lWireRedProg lWireEncC lWireDecC wireSlotE
  queryWireEncC queryWireDecC idsOfE hdrOfE eqHdrE fitPlainE)

theorem slotSalt_encDecArm_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR k : ℕ) :
    compNodes (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedEncC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT idOf 1 1 k
        (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
        (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) ≤ 3500 ∧
    compNodes (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedDecC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT idOf 1 1 k
        (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR (Γ := Γ))
        (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) ≤ 3500 := by
  have hArm : ∀ {Γ t} (c : Comp _ _ Γ t),
      compNodes (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf c)) ≤
        srcTightCN swOpB swOpN slotSwSB slotSwQB c := fun c => by
    dsimp only [slotLiftCOpq, Computational.Proofs.WordRAM.Session.FsSimSlotBase.slotLiftC]
    rw [compNodes_inlR]
    refine (compNodes_liftC_le_tightCN _ _ (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Computational.Proofs.WordRAM.Session.FsSimSlotBase.fsTbl_postE_nodes
        (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
    rw [tightCN_reSampC]; dsimp only [slotCompileC]
    exact tightCN_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) _ _ _ _ _
      (swOpMacro_tightEN_le C encT idOf (SlotG Pt ℓ)) (swOpMacro_exprNodes_le C encT idOf)
      (slotSwSampMacro_tightCN_le C encT idOf) (slotSwQueryMacro_tightCN_le C encT idOf) _
  refine ⟨(hArm _).trans ?_, (hArm _).trans ?_⟩
  all_goals
    dsimp only [slotRedEncC, slotRedDecC, querySlotEncC, querySlotDecC, leE, isSlotChalSaltE,
      otImplEncC, otImplDecC, slotSaltEncC, slotSaltDecC, slotKeyOfC, sampleSlotMsgKeyC,
      sampleSlotIdealC, isSomeE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE, saltOfE, encKE, encRE,
      decKE, decRE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte,
      srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpB, swOpN, slotSwSB, slotSwQB]
    omega

private theorem cDepth_castHandle_local {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {I : Iface S T} {σ Q₁ R₁ Q₂ R₂ : Ty S}
    (hQ : Q₁ = Q₂) (hR : R₁ = R₂) (c : Comp O I [σ, Q₁] (.prod R₁ σ)) :
    cDepth (castHandle hQ hR c) = cDepth c := by subst hQ hR; rfl

private theorem fsSim2_eDepth_eq {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth e = eDepth e := by
  intro Γ t e; induction e <;>
    simp [Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth, eDepth, *]

private theorem fsSim2_cDepth_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth c = cDepth c := by
  intro Γ t c; induction c <;>
    simp [Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, cDepth, fsSim2_eDepth_eq, *]

theorem lWire_handle_cDepth {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) :
    cDepth (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR))).handle ≤
        400 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]
  rw [cDepth_inlR, ← fsSim2_cDepth_eq]
  have hpost : ∀ o (h : (fsTblAdv ℓ Pt C encT (WireG ℓ) o).isSome = true) Γ,
      Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth
        (((fsTblAdv ℓ Pt C encT (WireG ℓ) o).get h).postE Γ) ≤ 2 := fun o h Γ => by
    rw [fsSim2_eDepth_eq, show eDepth (((fsTblAdv ℓ Pt C encT (WireG ℓ) o).get h).postE Γ) =
        eDepth ((fsTblAdv ℓ Pt C encT (WireG ℓ) o).get h).post from eDepth_renameM _ _]
    rcases o with o | o | o
    · simp [fsTblAdv, Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none'] at h
    · cases o; show 1 ≤ 2; omega
    · cases o <;> (show 1 ≤ 2; omega)
  refine (cDepth_liftC_le _ _ _ hpost _).trans ?_
  rw [cDepth_reSampC, fsSim2_cDepth_eq]; dsimp only [fsLWireRedAtomic, compilePureRed]
  rw [cDepth_castHandle_local]
  dsimp only [lWireRedProg, lWireEncC, lWireDecC, wireSlotE, queryWireEncC, queryWireDecC,
    saltOfE, eqSaltE, idsOfE, hdrOfE, eqHdrE, fitPlainE, orE, lWireMacroBundle,
    compilePureComp, compilePureExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    Expr.v6, Expr.v7]
  simp only [cDepth, swOpMacro, Expr.wkTop1, compWkTop1, Comp.renameM, Expr.renameM, lIdsExpr,
    lHeaderExpr, saltOfSlotAdExpr, eqSaltExpr, eqWireSignalHdrExpr, optBytesEqExpr, fitPlainExpr,
    opPure, opPtEncPk, pkLitExpr, eDepth, Nat.reduceAdd]; decide

end SlotArmAndLWire

end MacroCertsAndCodecs

/-! ## §4. Shared Query-Bound, Support, & `tGuard` Bridges -/

section CouplingAndBridges

open Classical

private theorem simulateQ_inl_eq_liftM {ιW : Type} (W : OracleSpec ιW) {α : Type}
    (p : ProbComp α) :
    simulateQ (fun n => (liftM ((unifSpec + W).query (.inl n)) :
        OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) p =
      (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr fun u => ih u

private theorem support_simulateQ_liftM_probComp {ιW : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {α : Type} (oa : ProbComp α) :
    ∀ (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
        q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2 := by
  rw [← simulateQ_inl_eq_liftM W oa]
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs q hq
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq ⊢
    subst hq; exact ⟨rfl, hs⟩
  | query_bind n k ih =>
    intro s hs q hq
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, support_bind,
      Set.mem_iUnion, exists_prop] at hq ⊢
    obtain ⟨z, hz, hqk⟩ := hq
    obtain ⟨hq1, hq2⟩ := ih z.1 z.2 (hFit.coin_inv n s hs z hz) q hqk
    exact ⟨⟨z.1, by simp, hq1⟩, hq2⟩

private theorem withOpQ_fwdU_qb {S : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {sp : OracleSpec ι'} {O : Ops S} (I : Iface S T) (Emb : TEmbed T (unifSpec + sp))
    (tbl : OpQTbl O (unifSpec + sp)) (P : (unifSpec + sp).Domain → Prop) [DecidablePred P]
    (hnp : ∀ n, ¬ P (.inl n))
    (hFwd : ∀ n, simulateQ Emb.impl (I.fwdU n) = liftM ((unifSpec + sp).query (.inl n)))
    (n : ℕ) : IsQueryBoundP ((withOpQ I Emb tbl (noStbl I)).fwdU n) P 0 := by
  show IsQueryBoundP (simulateQ Emb.impl (I.fwdU n)) P 0; rw [hFwd n]
  change IsQueryBoundP (liftM ((unifSpec + sp).query (.inl n)) >>= pure) P 0
  rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (hnp n), fun _ => trivial⟩

theorem liftC_advCls_reSampC_queryBound {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)} (f : SampFn I)
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (htbl : ∀ o (hs : (tbl o).isSome = true) x,
      advCls ℓ Pt ιW 0 (((tbl o).get hs).q x) = false)
    (hIU : ∀ n, I.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl (reSampI I f))
        (reSampC f c)).eval ρ)
      (fun i => advCls ℓ Pt ιW j i = true) (![c.queries (fun _ => 1) (fun _ => 0), c.cost] j) := by
  intro j
  have h := liftC_advCls_comp_queryBound (I := reSampI I f) tbl hc1 htbl hIU (reSampC f c) ρ j
  fin_cases j
  · exact h.mono (Nat.le_of_eq (queries_reSampC f (fun _ => 1) (fun _ => 0) c))
  · exact h.mono (Nat.le_of_eq (cost_reSampC f c))

theorem liftC_coinCls_reSampC_queryBound {ℓ : ℕ} {Pt : Type} {S : Sig} {O : Ops S}
    {I : Iface S unifSpec} (f : SampFn I) (hEmpty : I.Tag → False)
    (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (hIU : ∀ n, I.fwdU n = (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    ∀ j : Fin 1, IsQueryBoundP
      ((liftC (reSampI I f) (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl (reSampI I f))
        (reSampC f c)).eval ρ)
      (fun i => coinCls ℓ Pt j i = true) (![c.cost] j) := fun j => by
  fin_cases j
  exact (liftC_coinCls_comp_queryBound (I := reSampI I f) hEmpty tbl hc1 hIU
    (reSampC f c) ρ 0).mono (Nat.le_of_eq (cost_reSampC f c))

private theorem liftC_cls_zero_queryBound {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {sp : OracleSpec ι'} {I : Iface S T} (Emb : TEmbed T (unifSpec + sp))
    (tbl : OpQTbl O (unifSpec + sp)) {k : ℕ} (cls : Fin k → (unifSpec + sp).Domain → Bool)
    (hnp : ∀ j n, cls j (.inl n) = false)
    (hFwd : ∀ n, simulateQ Emb.impl (I.fwdU n) = liftM ((unifSpec + sp).query (.inl n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ)
    (h0 : (liftC I Emb tbl (noStbl I) c).queries (fun _ => 1) (fun _ => 0) = 0) :
    ∀ j : Fin k, IsQueryBoundP ((liftC I Emb tbl (noStbl I) c).eval ρ) (fun i => cls j i = true) 0 :=
  fun j => by
    have hb := Comp.queryBound_eval (fun i => cls j i = true) (fun _ => 1) (fun _ => 0)
      (fun _ _ _ => Nat.le_refl 1)
      (withOpQ_fwdU_qb I Emb tbl (fun i => cls j i = true) (fun n => by simp [hnp j n]) hFwd)
      (liftC I Emb tbl (noStbl I) c) ρ
    rwa [h0] at hb

theorem liftC_advCls_zero_queryBound {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hIU : ∀ n, I.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ)
    (h0 : (liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) c).queries
      (fun _ => 1) (fun _ => 0) = 0) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) c).eval ρ)
      (fun i => advCls ℓ Pt ιW j i = true) (![0, 0] j) := fun j => by
  have hb := liftC_cls_zero_queryBound (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (advCls ℓ Pt ιW)
    (fun j _ => by fin_cases j <;> rfl) (fun n => by rw [hIU n, simulateQ_query]; rfl) c ρ h0 j
  fin_cases j <;> exact hb

theorem liftC_coinCls_zero_queryBound {ℓ : ℕ} {Pt : Type} {S : Sig} {O : Ops S}
    {I : Iface S unifSpec} (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hIU : ∀ n, I.fwdU n = (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ)
    (h0 : (liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) c).queries
      (fun _ => 1) (fun _ => 0) = 0) :
    ∀ j : Fin 1, IsQueryBoundP
      ((liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) c).eval ρ)
      (fun i => coinCls ℓ Pt j i = true) (![0] j) := fun j => by
  fin_cases j
  exact liftC_cls_zero_queryBound (coinEmb (sessPrimSpec ℓ Pt)) tbl (coinCls ℓ Pt)
    (fun j _ => by fin_cases j; rfl) (fun n => by rw [hIU n, simulateQ_query]; rfl) c ρ h0 0

private theorem phase_step_support_core {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I_mid : Iface S T} {Rt : RestQ S T} {σ : Type}
    (chal₀ : QueryImpl T (StateT σ ProbComp)) (Inv : ℕ → σ → Prop)
    (A : AnsPred (Iface.addRest I_mid Rt))
    (Q : ∀ g, ((Iface.addRest I_mid Rt).dom g).denote → Prop)
    (hAnsChal : AnswersInSInvQ (chal₀ ∘ₛ wireBridge (Iface.addRest I_mid Rt)) Q
      (fun _ => 0) A Inv)
    {ΓD ΓS : List (Ty S)} {tD tS : Ty S}
    (cD : Comp O (Iface.addRest I_mid Rt) ΓD tD) (ρD : Env ΓD)
    (cMid : Comp O I_mid ΓS tS) (ρS : Env ΓS) (fMap : tS.denote → tD.denote)
    (hEv : cD.eval ρD = fMap <$> (Comp.inlR I_mid Rt cMid).eval ρS)
    {α γ : Type} {Rel : α → γ → Prop} (m : tD.denote → γ)
    {X : OracleComp (unifSpec + wireSpec (Iface.addRest I_mid Rt)) α}
    (hC : Coup Rel (simulateQ (liftImpl (implA _ A)) X)
      (simulateQ (liftImpl (implA _ A)) (m <$> wireEval cD ρD)))
    (hQFit : compQFit A Q cD ρD) {s : σ} (hs : Inv 0 s)
    {p : α × σ}
    (hp : p ∈ support ((simulateQ (chal₀ ∘ₛ wireBridge (Iface.addRest I_mid Rt)) X).run s)) :
    ∃ yS : tS.denote,
      m (fMap yS) ∈ gsupp (Iface.addRest I_mid Rt) A (m <$> wireEval cD ρD) ∧
      (yS, p.2) ∈ support ((simulateQ chal₀ (cMid.eval ρS)).run s) ∧ Rel p.1 (m (fMap yS)) := by
  have hQW : GuardedQueriesWithin _ A Q (fun _ => 0) 0 (m <$> wireEval cD ρD) := by
    refine guardedQueriesWithin_map m _ 0 ?_
    have h1 := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) cD ρD hQFit
    rwa [comp_queries_zero] at h1
  obtain ⟨y, hgsupp, hqRaw, hRel⟩ :=
    coup_support_of_implA_q A Q (fun _ => 0) 0 _ Inv hAnsChal hC hQW hs hp
  rw [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hqRaw
  obtain ⟨⟨yD, s₁⟩, hRawW, hEq1⟩ := hqRaw
  simp only [Prod.mk.injEq] at hEq1; obtain ⟨rfl, rfl⟩ := hEq1
  rw [QueryImpl.simulateQ_compose, wireBridge_sound] at hRawW
  change (yD, p.2) ∈ support ((simulateQ chal₀ (cD.eval ρD)).run s) at hRawW
  rw [hEv, Comp.inlR_eval] at hRawW; erw [simulateQ_map, StateT.run_map] at hRawW
  rw [support_map, Set.mem_image] at hRawW
  obtain ⟨⟨yS, s₂⟩, hqS, hEq2⟩ := hRawW
  simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl⟩ := hEq2
  exact ⟨yS, hgsupp, hqS, hRel⟩

section SupportAndTargetBridges
variable {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem phase_step_adv_support {P : SessPrimArgs ℓ Pt}
    {ιW : Type} {W : OracleSpec ιW} [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hCoin : I.fwdU = advCoin W)
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hcW : CoinUnif (advCoin W) impl)
    (A : AnsPred (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)))
    (Q : ∀ g', ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).dom g').denote → Prop)
    (hAnsChal : AnswersInSInvQ
      (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
        wireBridge (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)))
      Q (fun _ => 0) A (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2))
    {ΓD ΓS : List (Ty (atomicSig ℓ Pt))} {tD tS : Ty (atomicSig ℓ Pt)}
    (cD : Comp (atomicFsOps ℓ Pt P.C P.encT) (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) ΓD tD)
    (ρD : Env ΓD) (cS : Comp (atomicFsOps ℓ Pt P.C P.encT) I ΓS tS) (ρS : Env ΓS)
    (fMap : tS.denote → tD.denote)
    (hEv : cD.eval ρD = fMap <$>
      (Comp.inlR (withOpQ (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)))
        (padRestL ℓ Pt W fsCov)
        (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f cS))).eval ρS)
    {α γ : Type} {Rel : α → γ → Prop} (m : tD.denote → γ)
    {X : OracleComp (unifSpec + wireSpec (fsPadIface ℓ Pt P.C P.encT W (reSampI I f))) α}
    (hC : Coup Rel
      (simulateQ (liftImpl (implA (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) A)) X)
      (simulateQ (liftImpl (implA (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) A))
        (m <$> wireEval cD ρD)))
    (hQFit : compQFit A Q cD ρD) (qv : Fin 2 → ℕ)
    (hQB : ∀ j : Fin 2, IsQueryBoundP
      ((liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f cS)).eval ρS)
      (fun i => advCls ℓ Pt ιW j i = true) (qv j))
    {bs : (Fin 2 → ℕ) × σ} (hmb : ∀ j : Fin 2, qv j ≤ bs.1 j) (hInvS : Inv bs.2)
    {p : α × ((Fin 2 → ℕ) × σ)}
    (hp : p ∈ support ((simulateQ
      (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
        wireBridge (fsPadIface ℓ Pt P.C P.encT W (reSampI I f))) X).run bs)) :
    ∃ yS : tS.denote,
      m (fMap yS) ∈ gsupp (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) A (m <$> wireEval cD ρD) ∧
      (yS, p.2.2) ∈ support ((simulateQ impl (cS.eval ρS)).run bs.2) ∧
      (∀ j : Fin 2, bs.1 j - qv j ≤ p.2.1 j) ∧ Rel p.1 (m (fMap yS)) := by
  obtain ⟨yS, hgsupp, hqS, hRel⟩ :=
    phase_step_support_core _ (fun _ bs' => Inv bs'.2) A Q hAnsChal cD ρD _ ρS fMap hEv m hC
      hQFit hInvS hp
  obtain ⟨hSim, hRem⟩ :=
    support_capChalS_of_queryBound (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
      _ qv bs.1 bs.2 hQB hmb (yS, p.2) hqS
  rw [QueryImpl.simulateQ_compose, simulateQ_liftC_eval (ansOK_fsTbl_simAdv P W (reSampI I f))]
    at hSim
  have hDeq : (simulateQ impl ((reSampC f cS).eval ρS)).run bs.2 =ᵈ
      (simulateQ impl (cS.eval ρS)).run bs.2 := by
    have hd := eval_reSampC f hf cS ρS; rw [hCoin] at hd; exact hd σ impl hcW bs.2
  rw [OracleComp.support_eq_of_evalDistEq hDeq] at hSim
  exact ⟨yS, hgsupp, hSim, hRem, hRel⟩

theorem phase_step_coin_support [BitCodec Pt] {P : SessPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
    (Q : ∀ g', ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dom g').denote → Prop)
    (hAnsChal : AnswersInSInvQ
      (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
        wireBridge (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
      Q (fun _ => 0) A (fun _ (_ : Fin 1 → ℕ) => True))
    {ΓD ΓS : List (Ty (atomicSig ℓ Pt))} {tD tS : Ty (atomicSig ℓ Pt)}
    (cD : Comp (atomicFsOps ℓ Pt P.C P.encT) (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) ΓD tD)
    (ρD : Env ΓD) (cS : Comp (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) ΓS tS)
    (ρS : Env ΓS) (fMap : tS.denote → tD.denote)
    (hEv : cD.eval ρD = fMap <$>
      (Comp.inlR (withOpQ (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)))
        (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw) cS))).eval ρS)
    {α γ : Type} {Rel : α → γ → Prop} (m : tD.denote → γ)
    {X : OracleComp (unifSpec + wireSpec (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)) α}
    (hC : Coup Rel
      (simulateQ (liftImpl (implA (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) A)) X)
      (simulateQ (liftImpl (implA (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) A))
        (m <$> wireEval cD ρD)))
    (hQFit : compQFit A Q cD ρD) (qv : Fin 1 → ℕ)
    (hQB : ∀ j : Fin 1, IsQueryBoundP
      ((liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
        (reSampC (fsSampFn ℓ Pt w hw) cS)).eval ρS)
      (fun i => coinCls ℓ Pt j i = true) (qv j))
    {b : Fin 1 → ℕ} (hmb : ∀ j : Fin 1, qv j ≤ b j) {p : α × (Fin 1 → ℕ)}
    (hp : p ∈ support ((simulateQ
      (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
        wireBridge (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)) X).run b)) :
    ∃ yS : tS.denote,
      m (fMap yS) ∈ gsupp (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) A (m <$> wireEval cD ρD) ∧
      yS ∈ support (cS.eval ρS) ∧ (∀ j : Fin 1, b j - qv j ≤ p.2 j) ∧ Rel p.1 (m (fMap yS)) := by
  obtain ⟨yS, hgsupp, hqS, hRel⟩ :=
    phase_step_support_core _ (fun _ _ => True) A Q hAnsChal cD ρD _ ρS fMap hEv m hC
      hQFit trivial hp
  obtain ⟨hSim, hRem⟩ :=
    support_capChal_of_queryBound (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin _ qv b hQB hmb
      (yS, p.2) hqS
  have hDeq := eval_reSampC_probComp (fsSampFn ℓ Pt w hw) (atomicSampR_deq w hw)
    (Computational.Proofs.WordRAM.Session.FsWireSurj.coinOnlyBaseIface_fwdU ℓ Pt) cS ρS
  rw [simulateQ_liftC_eval (ansOK_fsTbl_simCoin P (coinOnlyBaseIfaceR ℓ Pt w hw)),
    OracleComp.support_eq_of_evalDistEq hDeq] at hSim
  exact ⟨yS, hgsupp, hSim, hRem, hRel⟩

theorem targetAnswersInSInvQ_fsAdv2 (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [∀ t, Inhabited (W t)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {QT : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain → Prop}
    {A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I)}
    (hdflt : ∀ g' x', QT ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x') →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x'
        (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x'))))
    (hPrim : ∀ g' x', QT ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x') →
      (∃ pq, (fsPadIface ℓ Pt P.C P.encT W I).enc g' x' = .inr (.inl pq)) →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')),
        A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x' u))
    (hChal : ∀ g₀ x', QT (.inr (.inr (hI.toQ g₀ x'))) →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) :
    let J := fsPadIface ℓ Pt P.C P.encT W I
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
    TargetAnswersInSInvQ chal QT (fun _ => 0) (encAnsPred J A)
      (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let J := fsPadIface ℓ Pt P.C P.encT W I; dsimp only; intro _ i bs _ hqi hbs p hp
  change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j i = true ∧ bs.1 j = 0 then
      pure (advDflt ℓ Pt W i, bs)
    else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) i bs.1, q.2))) <$>
      ((impl ∘ₛ P.simAdv W) i).run bs.2)) at hp
  split_ifs at hp with hblk
  · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact ⟨fun g' x' he => by subst he; exact hdflt g' x' hqi, hbs⟩
  · rw [support_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; rw [QueryImpl.apply_compose] at hq
    rcases i with n | (pq | t)
    · change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl n)))).run bs.2) at hq
      rw [simulateQ_spec_query] at hq
      exact ⟨fun g' x' he => (by
        rw [(fsPadSurj ℓ Pt P.C P.encT W I hI).enc_eq g' x'] at he; cases he),
        hFit.coin_inv n bs.2 hbs q hq⟩
    · have hsim : P.simAdv W (.inr (.inl pq)) = liftM (P.impl pq) := rfl; rw [hsim] at hq
      obtain ⟨hq1, hq2⟩ := support_simulateQ_liftM_probComp hFit (P.impl pq) bs.2 hbs q hq
      refine ⟨fun g' x' he => ?_, hq2⟩
      have hpr : ∀ (i' : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain)
          (hi : J.enc g' x' = i') (u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i'),
          QT i' → (∃ pq', i' = .inr (.inl pq')) → u ∈ support (P.simAdv W i') →
          A g' x' (J.dec g' x' (hi ▸ u)) := by
        intro i' hi u hq' hpq hu; subst hi; exact hPrim g' x' hq' hpq u hu
      exact hpr (.inr (.inl pq)) he q.1 hqi ⟨pq, rfl⟩ (by rwa [hsim])
    · have hsim : P.simAdv W (.inr (.inr t)) = liftM ((unifSpec + W).query (.inr t)) := rfl
      rw [hsim, simulateQ_spec_query] at hq; obtain ⟨hwf, hinv⟩ := hFit.chal_fit t bs.2 hbs q hq
      refine ⟨fun g' x' he => ?_, hinv⟩
      rcases g' with (o | (⟨_, h⟩ | g₀)) | r
      · change ((fsTblAdv ℓ Pt P.C P.encT W o.1).get o.2).q x' = .inr (.inr t) at he
        rw [(fsCovAdv ℓ Pt P.C P.encT W).q_eq o.1 o.2 x'] at he; cases he
      · exact nomatch h
      · have he0 : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _
          rw [hI.enc_eq g₀ x']; rfl
        have ht : hI.toQ g₀ x' = t := by rw [he0] at he; injection he with he'; injection he'
        subst ht
        have hch : ∀ (d : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain)
            (dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range d → _)
            (hd : d = .inr (.inr (hI.toQ g₀ x')))
            (y : W.Range (hI.toQ g₀ x')),
            HEq dec (hI.ansBack g₀ x') → WFit (hI.toQ g₀ x') y →
            A (.inl (.inr (.inr g₀))) x' (dec (hd ▸ y)) := by
          intro d dec hd y hdec hwf'; subst hd; cases hdec; exact hChal g₀ x' hqi y hwf'
        exact hch _ (J.dec (.inl (.inr (.inr g₀))) x') he q.1
          ((fsPadSurj ℓ Pt P.C P.encT W I hI).dec_heq (.inl (.inr (.inr g₀))) x') hwf
      · change (.inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x'⟩) :
          (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) = .inr (.inr t) at he
        cases he

end SupportAndTargetBridges

theorem twoStage_run_tGuard_eq {S : Sig} {O : Ops S} {ι' κ : Type} {sp : OracleSpec ι'}
    {J : Iface S (unifSpec + sp)} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn : Ty S}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    {B w qF : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O J}
    (RD_lift : TwoStageCostedReduction O J G Cd rIn .unit .bool .unit .unit .bool)
    (rc : Computational.Proofs.WordRAM.Compile.CompileRed2.RedCode2)
    (ws : TwoStageWireSpec G sp sp (unifSpec + sp) rIn.denote Unit Unit Unit Bool Bool)
    (hIso : WireTransport.WireIso (wireSpec J) sp)
    (hCompat : ∀ q, simulateQ ws.bridge₁.toQueryImpl (hIso.impl q) =
      (wireBridgeT J).toQueryImpl q)
    (hBrEq : ws.bridge₂ = ws.bridge₁) (hDef : ws.cAOut.defaultVal = false)
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs → RD_lift.σ.denote → Prop}
    {InvP : G.Domain → RAMSnapshot numRegs → RD_lift.π.denote → RD_lift.σ.denote → Prop}
    {Reach1 Reach2 : ℕ → RD_lift.σ.denote → Prop}
    {ReachP : G.Domain → RD_lift.π.denote → RD_lift.σ.denote → Prop}
    {xIn : rIn.denote}
    (hh : RedHoles2NYBT B w RAMMacros.none enc A Q_in (fun _ => True) E EC RD_lift rc
      (ws.withBridges (wireBridgeT J) (wireBridgeT J)) Inv1 Inv2 InvP Reach1 Reach2 ReachP
      qF qF xIn)
    (hB : 28 ≤ B) (hwB : 23 * w + 30 ≤ 128 * B)
    {X : OracleComp (unifSpec + G) Bool} (hG : AllGameQueries Q_in X)
    {QT : (unifSpec + sp).Domain → Prop}
    (hQTD : AllTargetQueries QT (RD_lift.eval1 (fun _ => X) xIn qF false >>= fun o =>
      RD_lift.eval2 o.2 () qF false))
    {σ : Type} (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) (Inv : ℕ → σ → Prop)
    (hTargAns : TargetAnswersInSInvQ chal QT (fun _ => 0) (encAnsPred J A) Inv)
    {s₀ : σ} (hs₀ : Inv 0 s₀) :
    let Rram := compileRed2B B w E EC RD_lift rc
    (simulateQ chal (Rram.eval1 w RAMMacros.none ws (fun _ => X) xIn qF >>= fun o =>
        Rram.eval2 w RAMMacros.none ws o.2 () qF)).run s₀ =
      (simulateQ chal (RD_lift.eval1 (fun _ => X) xIn qF false >>= fun o =>
        RD_lift.eval2 o.2 () qF false)).run s₀ := by
  intro Rram
  have h1 := eval1_transport hIso (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := Rram)
    (wd := w) (M := RAMMacros.none) (w := ws) hCompat (fun _ => X) xIn qF
  have h2 := fun mid y => eval2_transport hIso (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
    (R := Rram) (wd := w) (M := RAMMacros.none) (w := ws) (hBrEq ▸ hCompat) mid y qF
  have hGuard0 := compileRed2B_bind_eq_optNYT RD_lift rc
    (ws.withBridges (wireBridgeT J) (wireBridgeT J)) Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF
    xIn hh hB hwB (wireBridgeT_toQueryImpl J) (wireBridgeT_toQueryImpl J)
    (tGuard (unifSpec + sp) (encAnsPred J A)) (answersInOpt_tGuard_encAnsPred J A)
    (fun _ => X) (fun _ => hG) (fun _ => pure ()) (fun _ _ _ => trivial)
  simp only [pure_bind] at hGuard0
  rw [show (ws.withBridges (wireBridgeT J) (wireBridgeT J)).cAOut.defaultVal = false from hDef]
    at hGuard0
  simp only [h1, h2]
  exact tGuard_elim_stateful chal QT (fun _ => 0) (encAnsPred J A) Inv 0 hTargAns false hGuard0
    (targetQueriesWithin_tGuard_of_all QT (encAnsPred J A) _ hQTD) s₀ hs₀

theorem reSampR2_guard_chDone_zero {Pr : Prop} [Decidable Pr]
    {S : Sig} {O : Ops S} {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} {f : SampFn I} {E : TEmbed T T'} {tbl : OpQTbl O T'} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dCh : Expr O [] ch) (dOut : Expr O [] out)
    (wt : (withOpQ (reSampI I f) E tbl (noStbl (reSampI I f))).Tag → ℕ)
    (h1 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f R.chDone)).queries
      wt (fun _ => 0) = 0)
    (h2 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampC f (dummyTwoStageRed (I := I) (C := Cd) (rIn := rIn) (aOut := aOut) (rIn2 := rIn2)
        dAIn dR dCh dOut).chDone)).queries wt (fun _ => 0) = 0) :
    (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampR2 f (guardTwoStageRed Pr R dAIn dR dCh dOut)).chDone).queries
      wt (fun _ => 0) = 0 := by
  by_cases hP : Pr
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut = R from by simp [guardTwoStageRed, hP]]
    exact h1
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut = dummyTwoStageRed dAIn dR dCh dOut from by
      simp [guardTwoStageRed, hP]]
    exact h2

theorem fsTblAdv_pure_false {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto}
    {encT : Pt → PublicKey} {ιW : Type} (W : OracleSpec ιW) (p : AtomicPureOp) :
    (fsTblAdv ℓ Pt C encT W ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false := by
  cases p <;> rfl

theorem fsTblCoin_pure_false {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto}
    {encT : Pt → PublicKey} (p : AtomicPureOp) :
    (fsTblCoin ℓ Pt C encT ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false := by
  cases p <;> rfl

@[expose, reducible] def tyInhabB {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base (.fin 0) | .base .ghostSt | .base .binSt => false
  | .base _ | .unit | .bool | .nat | .opt _ | .list _ => true
  | .prod a b | .sum a b => tyInhabB a && tyInhabB b
  | .tbl a => tyInhabB a

@[expose] def tyDflt {ℓ : ℕ} {Pt : Type} [Inhabited Pt] (encT : Pt → PublicKey) :
    (t : Ty (atomicSig ℓ Pt)) → tyInhabB t = true → t.denote
  | .base (.pbytes _), _ => [] | .base .pu32, _ => 0 | .base (.bytes _), _ => []
  | .base .u8, _ => 0 | .base .u32, _ => 0 | .base .u64, _ => 0
  | .base .bv128, _ => 0 | .base .bv256, _ => 0 | .base .bv512, _ => 0
  | .base (.fin 0), h | .base .ghostSt, h | .base .binSt, h => nomatch h
  | .base (.fin (_ + 1)), _ => ⟨0, Nat.zero_lt_succ _⟩ | .base .pk, _ => encT default
  | .base .idKey, _ => defaultIdKey
  | .base .plain, _ => ReductionDsl.AtomicPureOp.eval ℓ Pt .plainDefault ()
  | .base .pt, _ => default | .unit, _ => () | .bool, _ => false | .nat, _ => 0
  | .prod a b, h =>
    (tyDflt encT a (Bool.and_eq_true_iff.mp h).1, tyDflt encT b (Bool.and_eq_true_iff.mp h).2)
  | .sum a _, h => .inl (tyDflt encT a (Bool.and_eq_true_iff.mp h).1)
  | .opt _, _ => none | .list _, _ => [] | .tbl a, h => fun _ => tyDflt encT a h

@[expose] def dUnitE {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    Expr (atomicFsOps ℓ Pt C encT) [.unit] (dynInTy .unit) :=
  .pair (.pair (idKeyLitExpr ℓ Pt C encT defaultIdKey) (idKeyLitExpr ℓ Pt C encT defaultIdKey))
    .unit

end CouplingAndBridges

end Computational.Proofs.WordRAM.Session.DynSpkRegimeFsTransfer
