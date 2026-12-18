/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Arms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import ProofLib.Solvers

/-!
# Unified Halted-Kind Send, Receive, & SPQR Arm KCOK/KEOK Closures (`CompRegimeKindArms`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Consolidates all 20 above-V2
arm-closure `Ext=0` modules (`TrStageCall/Arm`, `TrArmKCOKProof`, `PostKemKEOK`, `SendArmClose`,
`DrSendKCOKProof`, `TrArmClose`, `ChArmClose`, `ChStageKCOKDrSend`, `CrArmKCOK`, `DlArm*`,
`DlPost*`, `DrReceiveKCOK`, `RecvTailKCOK`, `SpqrNegInitQryWitness`, `SpqrRecvGlueMain`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms

open OracleComp OracleSpec
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (bytesEqE e2eAfterCorrAllowedE
  e2eCorrAllowedE e2eCorrOKE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx
  e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE
  e2eInWindowE e2eLeakE e2eRecComp e2eRecCt e2eRecPos e2eRecTy smRCorrE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpCEps gpEp gpIsB gpLocId gpMk gpPend gpPqSt
  gpPrevCtr gpRcs gpRemId gpRk gpSc gpVer sendAddrsE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drReceiveC
  drRecvConsumeOutT drRecvMsgT)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendPostE drSendPreE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr
  liftE2EExpr_cost)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (trArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop haltedDrCrArmC haltedDrDlArmC haltedDrRecvTailC
  runLiftedCrCore runLiftedDlCore smRecvTailTy wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drTrSendStageC
  e2eSendStageOutTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (findRevHonestWireIdxAtomicE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (sessHTy)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renExpr)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed
  b64Take48ToB32E boolEqE e2eEmbed encRandBvE findRevHonestWireIdxE isHeaderReceivedV1E
  isKeysUnsampledV1E kemCoinsT kemOnDeliverPostE kemSentEntryT kemTrackT listNthOptB
  nextKemCoinsE pSet stepKemFailDeliverE stepPostKemSendE trE_c trE_e trE_sendCtr trE_sentB
  trE_st trMk)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork exprWork_le_add foldrX)
open Computational.Proofs.ReductionDsl.OpQuery (liftIface qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length
  encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp aExpr aExpr_sound
  sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks overrideHooks)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_bytes_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS compKindAnsPred
  compKindQueryCode compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpCod_dyn_layK_le
  e2eOpCod_layK_le e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits e2eOpSer_stk_le isDynAnsE2EOp
  isNonHmacSessOp isPow8E2EOp layKB layK_sLay_le sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (ChArmKCOK ChArmKCOK3
  CrArmKCOK3 DlArmKCOK3 DrReceiveKCOK DrSendKCOK EpMgmtPost FinishPre
  FinishSendKCOK GsTransWF IjArmKCOK3 KEOK.mono KEOK.pure_aExpr_cost_dep KEOK.snd
  KEOK.struct KindOK.post_and KindQDom NextCandKCOK PostKemKEOK RecvTailCtLe
  RecvTailKCOK3 SpqrQryOK SpqrRecvKCOKStmt SpqrRecvQry TrArmKCOK TrArmKCOK3 bLen candT dlAcc_keok
  drSendWct epMgmt_keok finB finishSend_kcok gsTransWF_cost_regimeA isStruct_noOps sat_shpOf
  sendArmKCOK_of_finishSend shpOf spqrAOp spqrAOp_tabled spqrKTag spqrRecvAddA spqrRecvBudget
  spqrRecvConstK spqrRecvCrkA spqrRecvGlueK spqrRecvJoinK spqrRecvPrepA spqrRecvResA spqrRecvSlope
  trArmKCOK_of_stage trInT trShpLoose wk1_drSendStageCallC_kcok_of xq17_io_op_cap_le
  xqOpK_aes256CbcDec xqOpK_checkRatchetKeyOnCurve xqOpK_signalMsgVerifyMac xqOpK_spqrBraidRecv)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (ArmShpIn ArmShpIn3
  ArmShpPost gsShpK trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCallExc
  compPureGateHooks compPureGateHooks_sound)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (DrMidWFK drHooks drIe drOO
  drRcShpK liftDrC)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (GsWFW ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (drSend_ghost drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.renComp KCOK.ret KCOK.sample_bv256 KEOK.caseSum KEOK.conseq
  KEOK.ghostStateJoin KEOK.ghostStateSplit KEOK.renExpr castExprTy_eq_self liftPureAtomicExpr
  liftPureAtomicOp lowerKindE_renameM mkPureOp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK (ijArmKCOK3_of
  rk_isSome)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK (DlGateOK DlRecOK
  blobEq_rec_le_w dlCB dlCBw dlGateOK_of_fits ghostSnap_pGet inTransit_mem
  keok_liftPure_aExpr_dyn loopX_le_of_mem)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (env_eta_cons)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (lowerKindE_snd_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (exprFitsW_pureifyExpr
  exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK pureifyExpr
  rkPureOpW rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.caseOpt KEOK.letE KEOK.pair KEOK.pure compKindQueryCode17 kindSessHShp kindSessHShp_le
  kindUniformShp kindUniformShp_le xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core (KEOK.tabledOpLay
  bits_le_of_le_pow fits_of_lt64 fits_opFitsK_of_le40
  kindBaseAbs sessDomSer_noNat_time_le tyFlatNoNat xq17_static_t24_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Arms (ChP1 DrSymQry KEOK.symTabledD
  SendGuardPre SymQryOK TrP4 chArmKCOK3_of_drSend chArmKCOK_of_drSend chC0 chC1 chEpE drConsumePureK
  drFinishPureK drGhostJoinK drGhostSplitK drGlueSlope drPrePureK drRecvChainSetup_keok
  drRecvConsume_kcok drRecvFinish_keok drRecvPre_keok drSetupPureK eval_optBytes32Lit_le
  pureBnd_optBytes32Lit symAOp symAOp_tabled symKTag toQ_sym_le trArgE trC0 trC1
  trStage_kcok_of_rec)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core (KCOK.mono KEOK.spqrTabledD
  PureBnd dlBraidRecv_toQ_len spqrSend_kcok_of xq17_chainStep_sharp_1024
  xq17_spqrChainAddEpoch_sharp_6p1M xq17_spqrChainFromVn_sharp_6p1M
  xq17_spqrChainNextKey_sharp_1024 xq17_spqrChainNextKey_sharp_6p1M
  xq17_spqrNegotiateInit_sharp_6p1M)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Arms (bFixK bqKem768Decaps17
  bqKem768Encaps1_17 bqKem768Encaps2_17 bqKem768FromSeed17 bqKem768ValidPk17 encRandC errInitE
  finalE fix1275KCOK_of_hPt honestExch_kcok_xq17 hxEqW initSwapE nextCandB nextCandCondC
  nextCandKCOK_of)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessOpFlat sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat sessExcB
  sessPureHooks sessPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostJoinPartsShpW
  ghostSnapPartsShpW)
open CryptoVerification.E2E (serializedPartyAddresses)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open SessionPrim (SessOp)
open _root_.CryptoGames.SM (boolEq leN maxN maxOptE orE otherE posSender sendsInE)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512
  Env Expr IdKey Ops PK PlainT Ty U32 U64 U8 Var atomicE2EOps atomicPureOps atomicSig bits
  drRecvChainT drSenderChainT e2eKeyIndTargetIface ghostPartsT recvResultT signalHdrT)
open _root_.SignalPqxdh (Setup keyIndSpec)

section SharedHelpers
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

private abbrev AO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private abbrev KI (S : Setup) (ℓ : ℕ) (Pt : Type) := e2eKeyIndTargetIface S ℓ Pt

private abbrev QC17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) :=
  compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)

private theorem kLe {Γ t} {P : Env Γ → Prop} {c : _root_.ReductionDsl.Comp (AO ℓ MP) (KI S ℓ Pt) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P c Q B) (hle : B ≤ B') :
    KCOK S ℓ w cap MP hWin qc Q_dom P c Q B' :=
  KCOK.conseq h (fun _ h _ => h) (fun _ _ _ _ h => h) hle

private theorem kTriv {Γ t} {P : Env Γ → Prop} {c : _root_.ReductionDsl.Comp (AO ℓ MP) (KI S ℓ Pt) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P c Q B) (hle : B ≤ B') :
    KCOK S ℓ w cap MP hWin qc Q_dom P c (fun _ _ => True) B' :=
  KCOK.conseq h (fun _ h _ => h) (fun _ _ _ _ _ => trivial) hle

private theorem keLe {Γ t} {P : Env Γ → Prop} {e : Expr (AO ℓ MP) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hle : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B' :=
  KEOK.conseq h (fun _ h _ => h) (fun _ _ _ _ h => h) hle

private theorem keT {Γ t} {P : Env Γ → Prop} {e : Expr (AO ℓ MP) Γ t}
    (hs : CompRegimeKindCore.isStruct e = true := by rfl) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun _ _ => True) 0 :=
  KEOK.struct _ hs fun _ _ => trivial

private theorem kRetT {Γ t} {P : Env Γ → Prop} {e : Expr (AO ℓ MP) Γ t}
    (hs : CompRegimeKindCore.isStruct e = true := by rfl) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.ret e) (fun _ _ => True) 0 :=
  KCOK.ret (keT hs)

private theorem kBind0 {Γ a b B} {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → b.denote → Prop} {e : Expr (AO ℓ MP) Γ a}
    {k : _root_.ReductionDsl.Comp (AO ℓ MP) (KI S ℓ Pt) (a :: Γ) b}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Qa 0)
    (hk : KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      k (fun ρ' y => Q (envTl ρ') y) B) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.bind (.ret e) k) Q B :=
  kLe (KCOK.bind (KCOK.ret he) hk) (Nat.le_of_eq (Nat.zero_add _))

private def wk1 {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {Δ : List (Ty S₀)} :
    ∀ ⦃u⦄, Var [a] u → Var (a :: Δ) u
  | _, .zero => .zero

private def wk2 {S₀ : _root_.ReductionDsl.Sig} {a b : Ty S₀} {Δ : List (Ty S₀)} :
    ∀ ⦃u⦄, Var [a, b] u → Var (a :: b :: Δ) u
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero

private def wk3 {S₀ : _root_.ReductionDsl.Sig} {a b c : Ty S₀} {Δ : List (Ty S₀)} :
    ∀ ⦃u⦄, Var [a, b, c] u → Var (a :: b :: c :: Δ) u
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero
  | _, .succ (.succ .zero) => .succ (.succ .zero)

private theorem keok_wk1 {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P0 : Env [a] → Prop} {e : Expr (AO ℓ MP) [a] t} {Q0 : Env [a] → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B) {P' : Env (a :: Δ) → Prop}
    {Q' : Env (a :: Δ) → t.denote → Prop} (hP : ∀ x ρ, P' (.cons x ρ) → P0 (.cons x .nil))
    (hQ : ∀ x ρ y, Q0 (.cons x .nil) y → Q' (.cons x ρ) y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr (fun v => wk1 v) e) Q' B :=
  KEOK.renExpr (fun v => wk1 v) h fun (.cons x ρ) hp' hρ' =>
    ⟨.cons x .nil, hP x ρ hp', ⟨hρ'.1, trivial⟩,
      (fun _ v => by cases v with | zero => rfl | succ v => exact nomatch v), hQ x ρ⟩

private theorem keok_wk2 {Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P0 : Env [a, b] → Prop} {e : Expr (AO ℓ MP) [a, b] t} {Q0 : Env [a, b] → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B) {P' : Env (a :: b :: Δ) → Prop}
    {Q' : Env (a :: b :: Δ) → t.denote → Prop}
    (hP : ∀ x y ρ, P' (.cons x (.cons y ρ)) → P0 (.cons x (.cons y .nil)))
    (hQ : ∀ x y ρ z, Q0 (.cons x (.cons y .nil)) z → Q' (.cons x (.cons y ρ)) z) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr (fun v => wk2 v) e) Q' B :=
  KEOK.renExpr (fun v => wk2 v) h fun (.cons x (.cons y ρ)) hp' hρ' =>
    ⟨.cons x (.cons y .nil), hP x y ρ hp', ⟨hρ'.1, hρ'.2.1, trivial⟩,
      (fun _ v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => exact nomatch v),
      hQ x y ρ⟩

private theorem keok_wk3 {Δ : List (Ty (atomicSig ℓ Pt))} {a b c t : Ty (atomicSig ℓ Pt)}
    {P0 : Env [a, b, c] → Prop} {e : Expr (AO ℓ MP) [a, b, c] t} {Q0 : Env [a, b, c] → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B) {P' : Env (a :: b :: c :: Δ) → Prop}
    {Q' : Env (a :: b :: c :: Δ) → t.denote → Prop}
    (hP : ∀ x y z ρ, P' (.cons x (.cons y (.cons z ρ))) → P0 (.cons x (.cons y (.cons z .nil))))
    (hQ : ∀ x y z ρ r, Q0 (.cons x (.cons y (.cons z .nil))) r → Q' (.cons x (.cons y (.cons z ρ))) r) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr (fun v => wk3 v) e) Q' B :=
  KEOK.renExpr (fun v => wk3 v) h fun (.cons x (.cons y (.cons z ρ))) hp' hρ' =>
    ⟨.cons x (.cons y (.cons z .nil)), hP x y z ρ hp', ⟨hρ'.1, hρ'.2.1, hρ'.2.2.1, trivial⟩,
      (fun _ v => by
        cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => exact nomatch v),
      hQ x y z ρ⟩

private theorem xq17_static_cap_le [Inhabited Pt]
    (o : (AO ℓ MP).Op) (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    {C R N Bq : ℕ} (hC : e2eOpGuardCap ℓ o ≤ C) (hR : e2eOpRawExt ℓ o 0 ≤ R)
    (hB : 321 * N + 10001 * (C + 1) + 2 * R + 1920 + 5506 ≤ Bq)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ N) :
    (QC17 S ℓ Pt MP w hWin).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq := by
  have hw192 : w ≤ 192 := hWin.2
  dsimp only [QC17]
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) o ho hdynF hpowF x
  dsimp only at h1
  have hk := e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho
  have hmul : (layK (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) ≤
      10001 * (C + 1) := by bound_solve
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      _ + _ + 10 * w + 5500 at h1
  have := Nat.mul_le_mul_left 321 hqlen; omega

private theorem xq17_io_54_le [Inhabited Pt]
    (o : (AO ℓ MP).Op) (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hio : CompRegimeKindPhaseBase.isIOOp o = true) {K N Bq : ℕ}
    (hK : CompRegimeKindCore.xqOpK ℓ o = K)
    (hB : 54 * N + 3400 * ℓ + K ≤ Bq)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ N) :
    (QC17 S ℓ Pt MP w hWin).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq ∧ True := by
  dsimp only [QC17]
  have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin o ho hio x
  rw [hK] at h1; have := Nat.mul_le_mul_left 54 hqlen; exact ⟨by omega, trivial⟩

private theorem pb_atomic_rk (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {Ba Bo : ℕ} (o : AtomicPureOp)
    (ea : Expr (AO ℓ MP) Γ (o.dom ℓ Pt)) (ha : PureBnd ℓ w Pt MP ea P Ba)
    (hfit : ∀ ρ, P ρ → ValFitsW w (aEnc ℓ Pt) (o.cod ℓ Pt) (o.eval ℓ Pt (ea.eval ρ)))
    (hio : ∀ ρ, P ρ → (atomicPureOps ℓ Pt).ioW o (ea.eval ρ) ≤ 2 ^ 40)
    (hwork : ∀ ρ, P ρ → 1600 * o.cost ℓ + 1600 * compSz ℓ Pt w o (ea.eval ρ) ≤ Bo) :
    PureBnd ℓ w Pt MP (.op (Sum.inl (Sum.inl o) : (AO ℓ MP).Op) ea) P (Ba + Bo) :=
  PureBnd.atomicOp hWin (Bo := Bo) o ea ha hfit hio fun ρ h =>
    (rkPureOpW_le_1600 ℓ Pt w o (ea.eval ρ)).trans (hwork ρ h)

end SharedHelpers

section S_TrArmKCOKProof
@[expose] def trArmB (Wct : ℕ → ℕ) (BSt : ℕ → ℕ → ℕ → ℕ) (BFin : ℕ → ℕ → ℕ → ℕ)
    (ℓ q qep : ℕ) : ℕ :=
  BSt ℓ q qep + BFin ℓ q (Wct ℓ)

theorem trArmKCOK3_of_slots {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : KindQDom S ℓ w Pt MP hWin}
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
    (hℓ : ℓ < 10 ^ 6) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost) :
    TrArmKCOK3 S ℓ Pt MP w hWin cap qc Q_dom
      (trArmB Wct (fun ℓ _ _ => 6 + Bds ℓ) (finB BCand BPost)) := by
  intro K u k_sh q qep hcap huK hk_sh hu144 hk_sh144 hFq Γ P gsE shE argE Bin hin
  have hq : Fits w (q + k_sh + 2 ^ 33) := by bound_solve [Fits]
  have hF33 : Fits w (K + 2 ^ 33) := by bound_solve [Fits]
  have hF : Fits w (q + (2 + 1) + K + 2 ^ 33) := by bound_solve [Fits]
  have hFe : Fits w (qep + (2 + 1) + K + 2 ^ 33) := by bound_solve [Fits]
  have hFu : Fits w (u + 1) := by simp only [Fits] at hFq ⊢; omega
  let T0 := Ty.prod (gsAtomicTy ℓ Pt) (Ty.prod (sessHTy ℓ Pt) (trArgAtomicTy ℓ Pt))
  let εR : Env (liftCtx (Pt := Pt) (trC0 ℓ)) →
      Shp (liftTy (Pt := Pt) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
        (.opt CryptoVerification.E2E.Costed.BV512)))) := fun ρ => shpOf (aEnc ℓ Pt) _ (envHd ρ).2
  let εT : Env (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) →
      AEnv (liftCtx (Pt := Pt) ([] : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))) := fun _ => .nil
  have hSt : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (trC0 ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) (envHd ρ).1 ∧ GsWFW u (envHd ρ).1)
      (liftE2ECoinComp (KI S ℓ Pt) rfl
        (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep))
      (fun _ y => ∀ v, y = some v → bLen ℓ Pt v.2.1 ≤ Wct ℓ) (6 + Bds ℓ) :=
    kLe (trStage_kcok_of_rec K 0 q (2 + 1) qep hPt hF33 hF εR εT
      (fun | .cons _ .nil, h => ⟨h.1, sat_shpOf (aEnc ℓ Pt) _ _ rfl, trivial⟩)
      (epMgmt_keok (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))
        rfl K (2 + 1) qep hPt hFe fun _ h => h.1.1)
      (fun _ s1 h => (h s1 rfl).1.1)
      (wk1_drSendStageCallC_kcok_of hSend hFu hu144 fun ρ h _ => by
        obtain ⟨⟨h1, hq⟩, heq⟩ := h
        rw [heq]; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
        have hs := (hq _ rfl).2
        simp only [trArgE, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hs ⊢
        rw [hs]; split <;> [exact h1.1.2.2; exact h1.1.2.1])
      (fun _ _ _ hv => nomatch hv)
      (fun _ _ h _ hv => by cases hv; exact h.2.2)) (by omega)
  refine kLe (trArmKCOK_of_stage q (2 + 1) qep
    (sendArmKCOK_of_finishSend (k := k_sh) (q := q) (Ba := 0) (B2 := 0) hin
      (R0 := fun ρ : Env (T0 :: Γ) => P (envTl ρ) ∧ ArmShpIn3 ℓ K u k_sh (envHd ρ).1 (envHd ρ).2.1)
      (fun _ _ hp hx => ⟨hp, hx⟩)
      (KEOK.struct (Q := fun (ρ : Env (T0 :: Γ)) (y : (Ty.prod (gsAtomicTy ℓ Pt) (trArgAtomicTy ℓ Pt)).denote) =>
          y.1 = (envHd ρ).1) (.pair (.fst .v0) (.snd (.snd .v0))) rfl fun (.cons _ _) _ => rfl)
      (fun _ x h hx => by show Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1; rw [hx]; exact h.2.1)
      hSt
      (R2 := fun ρ : Env (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: T0 :: Γ) =>
        (P (envTl (envTl ρ)) ∧ ArmShpIn3 ℓ K u k_sh (envHd (envTl ρ)).1 (envHd (envTl ρ)).2.1) ∧
        (∀ v, envHd ρ = some v → bLen ℓ Pt v.2.1 ≤ Wct ℓ))
      (fun _ _ _ h0 _ hs => ⟨h0, hs⟩)
      (KEOK.struct (Q := fun (ρ : Env (liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: T0 :: Γ))
            (y : (sendJoinedTy ℓ Pt).denote) =>
          y.1 = envHd ρ ∧ y.2.1 = (envHd (envTl ρ)).1 ∧ y.2.2.1 = (envHd (envTl ρ)).2.1)
        (.pair .v0 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))) rfl
        fun (.cons _ (.cons _ _)) _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ h ⟨h1, _, h3⟩ => ⟨by rw [h3]; exact h.1.2.2, by rw [h1]; exact h.2⟩)
      (finishSend_kcok S ℓ Pt MP w hWin cap qc Q_dom hℓ hCand hPost Wct) hcap hk_sh144 hq))
    (by simp only [trArmB]; omega)
end S_TrArmKCOKProof

section S_PostKemKEOK
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (pGet)
@[expose] def postKemB (BqBraid : ℕ) (ℓ _q : ℕ) : ℕ := BqBraid + (4000 * ℓ + 600000000)

private theorem spqrBraidSend_toQ_len_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend)).denote)
    (hv1 : (aEnc ℓ Pt (.bytes 32) x.1).length ≤ 18 * ℓ + 2 ^ 21) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length ≤ 18 * ℓ + 2 ^ 22 := by
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrBraidSend) (spqrAOp_tabled S ℓ Pt MP .spqrBraidSend) rfl x)
  have hp := congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.spqr .spqrBraidSend))
    (sessDomTy ℓ Pt (.spqr .spqrBraidSend)) rfl x)
  have hpre : ([false, true] ++ sessOpTagBits (.spqr .spqrBraidSend)).length ≤ 22 := by
    have := sessOpTagBits_len_le (.spqr .spqrBraidSend) rfl; rw [List.length_append]; show 2 + _ ≤ 22; omega
  have hdom : (((sessDomTy ℓ Pt (.spqr .spqrBraidSend)).bitCodec (sessDom_noTbl _)).encode x).length =
      (aEnc ℓ Pt (.bytes 32) x.1).length + (BitCodec.encode x.2).length := List.length_append
  have hlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length =
      ([false, true] ++ sessOpTagBits (.spqr .spqrBraidSend)).length +
      (((sessDomTy ℓ Pt (.spqr .spqrBraidSend)).bitCodec (sessDom_noTbl _)).encode x).length :=
    hb.symm.trans (hp.trans List.length_append)
  rw [hlen, hdom, encode_bv_length x.2]; omega

private theorem xq17_spqrBraidSend_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend)).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x)).length ≤ 18 * ℓ + 2 ^ 22) :
    (QC17 S ℓ Pt MP w hWin).XQ (spqrKTag S ℓ Pt MP w hWin .spqrBraidSend) x + 6 ≤
      321 * (18 * ℓ + 2 ^ 22) + 12000000000 :=
  xq17_static_cap_le (spqrAOp ℓ MP .spqrBraidSend) (spqrAOp_tabled S ℓ Pt MP .spqrBraidSend) rfl rfl
    (C := 2 ^ 20) (R := 2 ^ 20) le_rfl le_rfl (by bound_solve) x hqlen

private abbrev BraidAnsT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (B 32) (.prod U64 (.prod (.opt (.prod U64 BV256)) (B 64)))

private abbrev PackT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (kemTrackT ℓ Pt) (.prod .bool (.prod BV512 (candT ℓ Pt)))

private abbrev SomeCtx (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  [BraidAnsT ℓ Pt, PackT ℓ Pt]

section LooseShapes
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

omit [BitCodec Pt] in
private theorem trShpK_le_loose (k : ℕ) :
    Shp.Le (kemTrackT ℓ Pt) (trShpK ℓ Pt k) (trShpLoose ℓ Pt k) :=
  kindUniformShp_le (by bound_solve) (by bound_solve) (Nat.le_succ k)
    (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)) _

private theorem sat_bytes_cap20 (w' : ℕ+) (x : (B (ℓ := ℓ) (Pt := Pt) w').denote)
    (hx : (aEnc ℓ Pt (.bytes w') x).length ≤ 2 ^ 20) :
    Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) w') (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) x := by
  have hlen : 9 * x.length + 1 ≤ 2 ^ 20 := aEnc_bytes_length ℓ Pt w' x ▸ hx
  have hblk : (x.length + (w' : ℕ) - 1) / (w' : ℕ) ≤ x.length := by
    rcases Nat.eq_zero_or_pos x.length with h0 | hpos
    · rw [h0]; exact (Nat.div_eq_of_lt (by have := w'.pos; omega)).le
    · exact Nat.div_le_of_le_mul (by
        have := Nat.mul_le_mul_left ((w' : ℕ) - 1) hpos
        have : (w' : ℕ) * x.length = ((w' : ℕ) - 1) * x.length + x.length := by
          conv_lhs => rw [← Nat.sub_add_cancel w'.pos, Nat.add_mul, Nat.one_mul]
        omega)
  exact ⟨by show (x.length + (w' : ℕ) - 1) / (w' : ℕ) ≤ 2 * ℓ + 2 ^ 18; bound_solve, by bound_solve⟩

private theorem sat_bv_l (b : AtomicSort) (hb : ∀ x, AtomicSort.blocks ℓ Pt b x ≤ 2)
    (he : ∀ x, (aEnc ℓ Pt b x).length ≤ 512) (x : (Ty.base (S := atomicSig ℓ Pt) b).denote) :
    Sat (aEnc ℓ Pt) (.base b) (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) x :=
  ⟨by have := hb x; show AtomicSort.blocks ℓ Pt b x ≤ 2 * ℓ + 2 ^ 18; bound_solve,
   by have := he x; show (aEnc ℓ Pt b x).length ≤ 18 * ℓ + 2 ^ 22; bound_solve⟩

private theorem sat_bv512_l (s : BitVec 512) :
    Sat (aEnc ℓ Pt) BV512 (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) s :=
  sat_bv_l .bv512 (fun _ => le_rfl) (fun x => by change (BitCodec.encode x).length ≤ 512; rw [encode_bv_length]) s

private theorem sat_bv256_l (r : BitVec 256) :
    Sat (aEnc ℓ Pt) BV256 (2 * ℓ + 2 ^ 18, 18 * ℓ + 2 ^ 22) r :=
  sat_bv_l .bv256 (fun _ => Nat.le_succ 1) (fun x => by change (BitCodec.encode x).length ≤ 512; rw [encode_bv_length]; omega) r

private theorem sat_cand_loose {L N : ℕ} (cd : (candT ℓ Pt).denote) :
    Sat (aEnc ℓ Pt) (candT ℓ Pt) (kindUniformShp (2 * ℓ + 2 ^ 18) (18 * ℓ + 2 ^ 22) L N _) cd := by
  rcases cd with _ | ⟨s, r⟩
  · exact trivial
  · exact ⟨sat_bv512_l s, sat_bv256_l r⟩

private theorem sat_trCand_loose {k : ℕ} (tr : (kemTrackT ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr) (cd : (candT ℓ Pt).denote) :
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (trShpLoose ℓ Pt k)
      (tr.1, tr.2.1, tr.2.2.1, tr.2.2.2.1, tr.2.2.2.2.1, cd) :=
  let hm := sat_mono (aEnc ℓ Pt) _ _ _ tr (trShpK_le_loose k) h
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, sat_cand_loose cd⟩

private theorem sat_trFull_loose {k K : ℕ} (tr : (kemTrackT ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr) (qb : Bool) (c' : (kemCoinsT ℓ Pt).denote)
    (newV1 : (B (ℓ := ℓ) (Pt := Pt) 32).denote) (hv1 : (aEnc ℓ Pt (.bytes 32) newV1).length ≤ 2 ^ 20)
    (ep : BitVec 64) (pay : (B (ℓ := ℓ) (Pt := Pt) 64).denote)
    (hpay : (aEnc ℓ Pt (.bytes 64) pay).length ≤ 2 ^ 20) (ctr : BitVec 32) (epIdx : ℕ)
    (cd : (candT ℓ Pt).denote) :
    let st' := (if qb = true then tr.2.2.1.1 else newV1, if qb = true then newV1 else tr.2.2.1.2)
    let ctrQ := if qb = true then tr.2.2.2.2.1.2 else tr.2.2.2.2.1.1
    let upd := fun j => if j = epIdx then ctrQ epIdx + 1 else ctrQ j
    let sc' := (if qb = true then tr.2.2.2.2.1.1 else upd, if qb = true then upd else tr.2.2.2.2.1.2)
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (trShpLoose ℓ Pt k)
      (tr.1, c', st', (tr.2.2.2.1 ++ [((ep, pay), ctr)]).take K, sc', cd) := by
  intro st' ctrQ upd sc'
  have hm := sat_mono (aEnc ℓ Pt) _ _ _ tr (trShpK_le_loose k) h
  have hc' : Sat (aEnc ℓ Pt) (kemCoinsT ℓ Pt)
      (kindUniformShp (2 * ℓ + 2 ^ 18) (18 * ℓ + 2 ^ 22) (k + 1) (k + 1 + 2 ^ 32) _) c' := by
    rcases c' with _ | s | ⟨s, r⟩
    · exact trivial
    · exact sat_bv512_l s
    · exact ⟨sat_bv512_l s, sat_bv256_l r⟩
  have hupd : ∀ (f : ℕ → ℕ), (∀ j, f j ≤ k + 2 ^ 32) →
      ∀ j, (if j = epIdx then f epIdx + 1 else f j) ≤ k + 1 + 2 ^ 32 := fun f hf j => by
    have := hf epIdx; have := hf j; split <;> bound_solve
  refine ⟨hm.1, hc', ?_, ⟨(List.length_take_le' _ _).trans (by
      rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ h.2.2.2.1.1), ?_⟩,
    ?_, sat_cand_loose cd⟩
  · cases qb <;> simp only [st', Bool.false_eq_true, ↓reduceIte]
    · exact ⟨sat_bytes_cap20 32 newV1 hv1, hm.2.2.1.2⟩
    · exact ⟨hm.2.2.1.1, sat_bytes_cap20 32 newV1 hv1⟩
  · intro x hx; rcases List.mem_append.1 (List.mem_of_mem_take hx) with hx | hx
    · exact hm.2.2.2.1.2 x hx
    · rw [List.mem_singleton] at hx; subst hx
      exact ⟨⟨sat_bv_l .u64 (fun _ => Nat.le_succ 1) (fun x => by change (BitCodec.encode x).length ≤ 512; rw [encode_bv_length]; omega) ep,
        sat_bytes_cap20 64 pay hpay⟩,
        sat_bv_l .u32 (fun _ => Nat.le_succ 1) (fun x => by change (BitCodec.encode x).length ≤ 512; rw [encode_bv_length]; omega) ctr⟩
  · have hsc := h.2.2.2.2.1
    cases qb <;> simp only [sc', upd, ctrQ, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hupd _ hsc.1, fun j => (hsc.2 j).trans (Nat.add_le_add_right (Nat.le_succ k) _)⟩
    · exact ⟨fun j => (hsc.1 j).trans (Nat.add_le_add_right (Nat.le_succ k) _), hupd _ hsc.2⟩

end LooseShapes

section PureSomeArm
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

local notation "AE" => Expr (AO ℓ MP)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private theorem pb_fitsB (hWin : RAMWordWindow w) (m : ℕ+) (bs : (B (ℓ := ℓ) (Pt := Pt) m).denote)
    (h : bs.length ≤ 2 ^ 30) : ValFitsW w (aEnc ℓ Pt) (B m) bs :=
  fits_of_lt64 hWin (by rw [aEnc_bytes_length]; bound_solve)

private theorem pb_v1TagEq (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (tag : BitVec 8)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (ea : AE Γ (B 32))
    (ha : PureBnd ℓ w Pt MP ea P 0)
    (hLen : ∀ ρ, P ρ → (aEnc ℓ Pt (.bytes 32) (ea.eval ρ)).length ≤ 18 * ℓ + 2 ^ 21) :
    PureBnd ℓ w Pt MP ((EMB).pureE (.bytesEq 1 1)
      (.pair ((EMB).pureE (.bytesTakeK 32 1) ea) ((EMB).pureE (.bytesLit 1 [tag]) .unit)))
      P (200 * ℓ + 20000000) := by
  have htk : PureBnd ℓ w Pt MP ((EMB).pureE (.bytesTakeK 32 1) ea) P (200 * ℓ + 19000000) :=
    (pb_atomic_rk hWin (Bo := 200 * ℓ + 19000000) (.bytesTakeK 32 1) ea ha
      (fun ρ _ => pb_fitsB hWin 1 _ ((List.length_take_le 1 _).trans (by decide)))
      (fun ρ h => by
        have := aEnc_bytes_length ℓ Pt 32 (ea.eval ρ) ▸ hLen ρ h; have := List.length_take_le 1 (ea.eval ρ)
        change ((ea.eval ρ).length + 31) / 32 + 1 + (((List.take 1 (ea.eval ρ)).length + 31) / 32 + 1) ≤ 2 ^ 40; bound_solve)
      (fun ρ h => by
        have := aEnc_bytes_length ℓ Pt 32 (ea.eval ρ) ▸ hLen ρ h; have := List.length_take_le 1 (ea.eval ρ)
        dsimp only [atomicPureOps, Ops.ioW, Ty.io, AtomicPureOp.cost, AtomicPureOp.eval,
          AtomicSort.io, PNat.val_ofNat, compSz]; omega)).mono (by omega)
  have hlit : PureBnd ℓ w Pt MP ((EMB).pureE (.bytesLit 1 [tag]) .unit) P 12000 :=
    (PureBnd.ofStatic hWin _ rfl).mono (by simp only [List.length_singleton]; decide)
  exact (PureBnd.atomicOp hWin (Bo := 50000) (.bytesEq 1 1) _ (htk.pair hlit) (fun _ _ => trivial)
    (fun ρ _ => by
      have := List.length_take_le 1 (ea.eval ρ)
      change (1 + (((List.take 1 (ea.eval ρ)).length + 31) / 32 + 1) + ((1 + 31) / 32 + 1)) + 1 ≤ 2 ^ 40; bound_solve)
    (fun ρ _ => by
      have ht := List.length_take_le 1 (ea.eval ρ)
      have hbl := blobEqExtra_bytes_le w (List.take 1 (ea.eval ρ)) [tag]
      have hmin : min (List.take 1 (ea.eval ρ)).length ([tag] : List (BitVec 8)).length / w ≤ 1 :=
        (Nat.div_le_self _ _).trans (Nat.min_le_right _ _)
      exact hbl.trans (by simp only [List.length_singleton] at hmin ⊢; omega))).mono (by omega)

private theorem pb_encRandBv (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (ea : AE Γ BV512) (ha : PureBnd ℓ w Pt MP ea P 0) :
    PureBnd ℓ w Pt MP ((EMB).pureE .bytesToBv256
      ((EMB).pureE (.bytesTakeK 64 32) ((EMB).pureE .bv512ToBytes64 ea))) P 500000 := by
  have h1 : PureBnd ℓ w Pt MP ((EMB).pureE .bv512ToBytes64 ea) P 200000 :=
    (pb_atomic_rk hWin (Bo := 200000) .bv512ToBytes64 ea ha
      (fun ρ _ => pb_fitsB hWin 64 _ (by
        change (CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ)).length ≤ 2 ^ 30
        rw [CryptoVerification.LibsignalSpqrV1.coinBytes_length]; decide))
      (fun ρ _ => by
        have h := CryptoVerification.LibsignalSpqrV1.coinBytes_length (ea.eval ρ)
        change 2 + ((CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ)).length + 31) / 32 + 1 ≤ 2 ^ 40; bound_solve)
      (fun ρ _ => by
        have h := CryptoVerification.LibsignalSpqrV1.coinBytes_length (ea.eval ρ)
        change 1600 * 64 + 1600 * (2 + (((CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ)).length + 31) / 32 + 1)) ≤ 200000
        omega)).mono (by omega)
  have h2 : PureBnd ℓ w Pt MP ((EMB).pureE (.bytesTakeK 64 32) ((EMB).pureE .bv512ToBytes64 ea)) P 400000 :=
    pb_atomic_rk hWin (Bo := 200000) (.bytesTakeK 64 32) _ h1
      (fun ρ _ => pb_fitsB hWin 32 _ ((List.length_take_le 32 _).trans (by decide)))
      (fun ρ _ => by
        have h := CryptoVerification.LibsignalSpqrV1.coinBytes_length (ea.eval ρ)
        have ht := List.length_take_le 32 (CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ))
        change ((CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ)).length + 31) / 32 + 1 +
          (((List.take 32 (CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ))).length + 31) / 32 + 1) ≤ 2 ^ 40
        bound_solve)
      (fun ρ _ => by
        have h := CryptoVerification.LibsignalSpqrV1.coinBytes_length (ea.eval ρ)
        have ht := List.length_take_le 32 (CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ))
        change 1600 * 96 + 1600 * (((CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ)).length + 31) / 32 + 1 +
          (((List.take 32 (CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ))).length + 31) / 32 + 1)) ≤ 200000
        omega)
  exact pb_atomic_rk hWin (Bo := 100000) .bytesToBv256 _ h2
    (fun _ _ => fits_of_lt64 hWin (by change (BitCodec.encode (α := BitVec 256) _).length < 2 ^ 64; rw [encode_bv_length]; decide))
    (fun ρ _ => by
      have ht := List.length_take_le 32 (CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ))
      change (((List.take 32 (CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ))).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40
      bound_solve)
    (fun ρ _ => by
      have ht := List.length_take_le 32 (CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ))
      change 1600 * 32 + 1600 * ((((List.take 32 (CryptoVerification.LibsignalSpqrV1.coinBytes (ea.eval ρ))).length + 31) / 32 + 1) + 1) ≤ 100000
      omega)

private def postKemSomeGen (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Δ : List (Ty (atomicSig ℓ Pt))) :
    Expr (AO ℓ MP) (BraidAnsT ℓ Pt :: PackT ℓ Pt :: Δ) (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
  let emb := e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let tr1 : Expr _ _ (kemTrackT ℓ Pt) := .fst .v1
  let q1 : Expr _ _ .bool := .fst (.snd .v1)
  let epIdx := Expr.sub (emb.pureE .u64ToNat (.fst (.snd .v0))) (.nat 1)
  let ctrTblQ := pGet (trE_sendCtr tr1) q1
  let n1 := Expr.add (.tget ctrTblQ epIdx) (.nat 1)
  let newEntry : Expr _ _ (kemSentEntryT ℓ Pt) :=
    .pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) (emb.pureE .u32OfNat n1)
  let trFull := trMk (trE_e tr1) (nextKemCoinsE emb (trE_c tr1) (pGet (trE_st tr1) q1) (.fst (.snd (.snd .v1))))
    (pSet (trE_st tr1) q1 (.fst .v0)) (.appendL (q + 1) (trE_sentB tr1) (.cons newEntry .nil))
    (pSet (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)) (.snd (.snd (.snd .v1)))
  let trCandOnly1 := trMk (trE_e tr1) (trE_c tr1) (trE_st tr1) (trE_sentB tr1) (trE_sendCtr tr1) (.snd (.snd (.snd .v1)))
  .pair trFull trCandOnly1

private theorem postKemSome_keok {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : KindQDom S ℓ w Pt MP hWin}
    (k q : ℕ) (hℓ : ℓ < 10 ^ 6) (hk144 : k + 1 ≤ 2 ^ 144) (hFq : Fits w (q + k + 2 ^ 33))
    {P : Env (SomeCtx ℓ Pt) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (BraidAnsT ℓ Pt) (ofCapAndNat (2 ^ 20) 0 (BraidAnsT ℓ Pt)) (envHd ρ) ∧
      Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd (envTl ρ)).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (postKemSomeGen ℓ Pt MP q [])
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧ Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2)
      (4000 * ℓ + 600000000) := by
  have hF1 : Fits w 1 := fits_of_lt64 hWin (by decide)
  have hFq1 : Fits w (q + 1) := by bound_solve [Fits]
  let tr1 : AE (SomeCtx ℓ Pt) (kemTrackT ℓ Pt) := .fst .v1
  let q1 : AE (SomeCtx ℓ Pt) .bool := .fst (.snd .v1)
  let epIdx : AE (SomeCtx ℓ Pt) .nat := .sub ((EMB).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1)
  let ctrTblQ : AE (SomeCtx ℓ Pt) (.tbl .nat) := pGet (trE_sendCtr tr1) q1
  let n1 : AE (SomeCtx ℓ Pt) .nat := .add (.tget ctrTblQ epIdx) (.nat 1)
  have hN1Le : ∀ ρ, P ρ → n1.eval ρ ≤ k + 2 ^ 32 + 1 := by
    rintro (_ | ⟨v0, _ | ⟨⟨tr, qb, r0, c0⟩, ⟨⟩⟩⟩) hPr
    have htr := (hP _ hPr).2
    have hCtrQ : (if qb = true then tr.2.2.2.2.1.2 else tr.2.2.2.2.1.1)
        (epIdx.eval (.cons v0 (.cons (tr, qb, r0, c0) .nil))) ≤ k + 2 ^ 32 := by
      split_ifs <;> [exact htr.2.2.2.2.1.2 _; exact htr.2.2.2.2.1.1 _]
    exact Nat.add_le_add_right hCtrQ 1
  have hCtr : PureBnd ℓ w Pt MP ctrTblQ P 0 := PureBnd.zw hWin _ rfl
  have hU64 : PureBnd ℓ w Pt MP ((EMB).pureE .u64ToNat (.fst (.snd .v0))) P 200000 :=
    (pb_atomic_rk hWin (Bo := 200000) .u64ToNat (.fst (.snd .v0)) (PureBnd.zw hWin _ rfl)
      (fun _ _ => fits_of_lt64 hWin (BitVec.isLt _))
      (fun ρ _ => by
        have hb : bits (ρ.get .zero).2.1.toNat ≤ 65 := bits_le_of_le_pow (Nat.le_of_lt (BitVec.isLt _))
        change 1 + (bits (ρ.get .zero).2.1.toNat / 256 + 1) ≤ 2 ^ 40; bound_solve)
      (fun ρ _ => by
        have hb : bits (ρ.get .zero).2.1.toNat ≤ 65 := bits_le_of_le_pow (Nat.le_of_lt (BitVec.isLt _))
        change 1600 * 64 + 1600 * (1 + (bits (ρ.get .zero).2.1.toNat / 256 + 1)) ≤ 200000; omega)).mono (by omega)
  have hEp : PureBnd ℓ w Pt MP epIdx P 200000 :=
    ⟨⟨hU64.1, trivial⟩, fun ρ hPr => ⟨⟨(hU64.2 ρ hPr).1, hF1⟩, by
      have := (hU64.2 ρ hPr).2; dsimp only [epIdx, exprWork, pureifyExpr, exprUnInl] at *; omega⟩⟩
  have hTget : PureBnd ℓ w Pt MP (.tget ctrTblQ epIdx) P 200000 :=
    ⟨⟨hCtr.1, hEp.1⟩, fun ρ hPr => ⟨⟨(hCtr.2 ρ hPr).1, (hEp.2 ρ hPr).1⟩, by
      have := (hCtr.2 ρ hPr).2; have := (hEp.2 ρ hPr).2
      dsimp only [exprWork, pureifyExpr, exprUnInl] at *; omega⟩⟩
  have hN1 : PureBnd ℓ w Pt MP n1 P 200000 :=
    (PureBnd.add hTget (PureBnd.nat 1 hF1) fun ρ hPr =>
      lt_of_le_of_lt (hN1Le ρ hPr) (lt_of_le_of_lt (by show k + 2 ^ 32 + 1 ≤ q + k + 2 ^ 33; omega) hFq)).mono (by omega)
  have hN1Bits : ∀ ρ, P ρ → bits (n1.eval ρ) ≤ 146 := fun ρ hPr =>
    bits_le_of_le_pow (k := 145) (Nat.le_trans (hN1Le ρ hPr) (show k + 2 ^ 32 + 1 ≤ 2 ^ 145 by omega))
  have hU32 : PureBnd ℓ w Pt MP ((EMB).pureE .u32OfNat n1) P (200000 + 10000) :=
    pb_atomic_rk hWin (Bo := 10000) .u32OfNat n1 hN1
      (fun _ _ => fits_of_lt64 hWin (by change (BitCodec.encode (α := BitVec 32) _).length < 2 ^ 64; rw [encode_bv_length]; decide))
      (fun ρ hPr => by have hb := hN1Bits ρ hPr; change (bits (n1.eval ρ) / 256 + 1) + 1 ≤ 2 ^ 40; bound_solve)
      (fun ρ hPr => by have hb := hN1Bits ρ hPr; change 1600 * 1 + 1600 * ((bits (n1.eval ρ) / 256 + 1) + 1) ≤ 10000; omega)
  have hCoins : PureBnd ℓ w Pt MP (nextKemCoinsE EMB (trE_c tr1) (pGet (trE_st tr1) q1) (.fst (.snd (.snd .v1))))
      P (400 * ℓ + 45000000) := by
    have hv1 : ∀ ρ, P ρ → (aEnc ℓ Pt (.bytes 32) ((pGet (trE_st tr1) q1).eval ρ)).length ≤ 18 * ℓ + 2 ^ 21 := by
      rintro (_ | ⟨_, _ | ⟨⟨tr, qb, _, _⟩, ⟨⟩⟩⟩) hPr
      dsimp only [pGet, trE_st, tr1, q1, Expr.v1, Expr.eval, Env.get]
      cases qb <;> [exact (hP _ hPr).2.2.2.1.1.2; exact (hP _ hPr).2.2.2.1.2.2]
    dsimp only [nextKemCoinsE, isKeysUnsampledV1E, isHeaderReceivedV1E, encRandBvE]
    refine PureBnd.mono (B₁ := 0 + (0 + max ((200 * ℓ + 20000000) + max 0 0)
      (0 + max ((200 * ℓ + 20000000) + max (0 + 500000) 0) 0))) ?_ (by omega)
    refine PureBnd.letE (PureBnd.zw hWin _ rfl) ?_
    refine PureBnd.caseSum (PureBnd.zw hWin _ rfl) ?_ ?_
    · refine PureBnd.ite (pb_v1TagEq hWin hℓ 0x0a#8 (.fst (.snd .v1)) (PureBnd.zw hWin _ rfl) ?_)
        (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl)
      intro ρ h; match ρ, h with
      | .cons _ (.cons _ ρ), ⟨⟨hPr, heq⟩, _⟩ =>
        simp only [Expr.v1, Expr.eval, Env.get, envHd, envTl] at heq hPr ⊢; rw [heq]; exact hv1 ρ hPr
    · refine PureBnd.caseSum (PureBnd.zw hWin _ rfl) ?_ (PureBnd.zw hWin _ rfl)
      refine PureBnd.ite (pb_v1TagEq hWin hℓ 0x3a#8 (.fst (.snd .v2)) (PureBnd.zw hWin _ rfl) ?_)
        (PureBnd.pair (PureBnd.zw hWin _ rfl) (pb_encRandBv hWin (.snd (.snd .v2)) (PureBnd.zw hWin _ rfl)))
        (PureBnd.zw hWin _ rfl)
      intro ρ h; match ρ, h with
      | .cons _ (.cons _ (.cons _ ρ)), ⟨⟨⟨hPr, heq⟩, _⟩, _⟩ =>
        simp only [Expr.v2, Expr.eval, Env.get, envHd, envTl] at heq hPr ⊢; rw [heq]; exact hv1 ρ hPr
  have hTset : PureBnd ℓ w Pt MP (.tset ctrTblQ epIdx n1) P (200000 + 200000) :=
    ⟨⟨hCtr.1, hEp.1, hN1.1⟩, fun ρ hp => ⟨⟨(hCtr.2 ρ hp).1, (hEp.2 ρ hp).1, (hN1.2 ρ hp).1⟩,
      Nat.add_le_add (Nat.add_le_add (hCtr.2 ρ hp).2 (hEp.2 ρ hp).2) (hN1.2 ρ hp).2⟩⟩
  have hPsetCtr : PureBnd ℓ w Pt MP (pSet (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)) P (200000 + 200000) :=
    (PureBnd.letE (PureBnd.pair (PureBnd.zw hWin _ rfl) (PureBnd.pair (PureBnd.zw hWin _ rfl) hTset))
      (PureBnd.zw hWin _ rfl)).mono (by omega)
  have hSentB : PureBnd ℓ w Pt MP (.appendL (q + 1) (trE_sentB tr1)
      (.cons (.pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) ((EMB).pureE .u32OfNat n1)) .nil))
      P (200000 + 10000) :=
    (PureBnd.appendL (q + 1) hFq1 (PureBnd.zw hWin _ rfl)
      (PureBnd.cons (PureBnd.pair (PureBnd.zw hWin _ rfl) hU32) (PureBnd.zw hWin .nil rfl)
        fun _ _ => by simpa [Expr.eval] using hF1)).mono (by omega)
  refine ((PureBnd.pair (PureBnd.pair (PureBnd.zw hWin _ rfl)
      (PureBnd.pair hCoins (PureBnd.pair (PureBnd.zw hWin _ rfl)
        (PureBnd.pair hSentB (PureBnd.pair hPsetCtr (PureBnd.zw hWin _ rfl))))))
      (PureBnd.zw hWin _ rfl)).mono (by omega)).toKEOK_post ?_
  rintro (_ | ⟨v, _ | ⟨⟨tr, qb, rq, cd'⟩, ⟨⟩⟩⟩) hp0
  obtain ⟨hv, htr⟩ := hP _ hp0
  dsimp only [postKemSomeGen, pGet, pSet, trMk, trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr,
    Expr.v0, Expr.v1, Expr.eval, Env.get]
  exact ⟨sat_trFull_loose tr htr qb _ v.1 hv.1.2 v.2.1 v.2.2.2 hv.2.2.2.2 _ _ cd', sat_trCand_loose tr htr cd'⟩

end PureSomeArm

section MainCert

private def postKemBodyGen (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Δ : List (Ty (atomicSig ℓ Pt))) :
    Expr (AO ℓ MP) (PackT ℓ Pt :: Δ) (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
  let emb := e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let tr0 : Expr _ _ (kemTrackT ℓ Pt) := .fst .v0
  let trCandOnly := trMk (trE_e tr0) (trE_c tr0) (trE_st tr0) (trE_sentB tr0) (trE_sendCtr tr0)
    (.snd (.snd (.snd .v0)))
  .caseOpt (.snd (emb.spqrE .spqrBraidSend (.pair (pGet (trE_st tr0) (.fst (.snd .v0))) (.fst (.snd (.snd .v0))))))
    (.pair trCandOnly trCandOnly) (postKemSomeGen ℓ Pt MP q Δ)

section MainHelpers
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "K" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "AE" => Expr (AO ℓ MP)

private theorem keok_snd_nq {Γ a b} {P : Env Γ → Prop} {ea : AE Γ (.prod a b)}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.snd ea) = false)
    {Q : Env Γ → b.denote → Prop} {Ba : ℕ} (ha : K P ea (fun ρ p => Q ρ p.2) Ba) :
    K P (.snd ea) Q Ba := by
  unfold KEOK at ha ⊢; rw [lowerKindE_snd_nq S ℓ MP w (hwPos hWin) ea hq]
  exact (ha.bind (KindOK.ret _ _ _ (e := .snd (.var .zero)) (B := 0) (fun _ _ _ => trivial)
    (fun | .cons _ _, ⟨_, hq'⟩, _ => hq') (fun _ _ _ => le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem postKemBody_keok_closed [Inhabited Pt] [Zero Pt] {BqBraid : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend (18 * ℓ + 2 ^ 22) BqBraid)
    (k q : ℕ) (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 17)
    (hk144 : k + 1 ≤ 2 ^ 144) (hFq : Fits w (q + k + 2 ^ 33)) :
    K (fun ρ₁ : Env [PackT ℓ Pt] => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ₁).1)
      (postKemBodyGen ℓ Pt MP q [])
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧ Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2)
      (postKemB BqBraid ℓ q) := by
  unfold postKemBodyGen postKemB
  refine KEOK.caseOpt (Be := BqBraid) (Bbody := 4000 * ℓ + 600000000)
    (Qe := fun _ (o : Option (BraidAnsT ℓ Pt).denote) =>
      ∀ a, o = some a → Sat (aEnc ℓ Pt) (BraidAnsT ℓ Pt) (ofCapAndNat (2 ^ 20) 0 (BraidAnsT ℓ Pt)) a)
    ?he ?hn ?hs
  case he =>
    refine keok_snd_nq rfl (keLe (KEOK.tabledOpLay (hWin := hWin) hℓ (by bound_solve)
        (spqrAOp ℓ MP .spqrBraidSend) (spqrAOp_tabled S ℓ Pt MP .spqrBraidSend) rfl _
        (Qa := fun _ p => (aEnc ℓ Pt (.bytes 32) p.1).length ≤ 18 * ℓ + 2 ^ 21) (Ba := 0) (Bq := BqBraid) (Bpost := 0)
        (KEOK.struct _ rfl (fun ρ hp => match ρ, hp with
          | .cons ⟨tr, qb, _, _⟩ .nil, hp => by
            dsimp only [pGet, trE_st, Expr.v0, Expr.eval, Env.get]
            cases qb <;> [exact hp.2.2.1.1.2; exact hp.2.2.1.2.2]))
        (fun _ p _ hp => hBraid p (spqrBraidSend_toQ_len_le S ℓ w Pt MP hWin p hp))
        (fun _ _ y _ _ _ _ _ _ hsy => ⟨trivial, fun a ha => by rcases y with ⟨_, o⟩; subst ha; exact hsy.2, le_rfl⟩)) (by omega))
  case hn =>
    exact KEOK.struct _ rfl fun | .cons ⟨tr, _, _, cd⟩ .nil, hp => ⟨sat_trCand_loose tr hp.1 cd, sat_trCand_loose tr hp.1 cd⟩
  case hs =>
    exact postKemSome_keok k q hℓ hk144 hFq fun | .cons v (.cons _ .nil), hp => ⟨hp.2 v rfl, hp.1⟩

end MainHelpers

private theorem stepPostKemSendE_eq_letE {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Γ : List (Ty (atomicSig ℓ Pt))) :
    stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
      (Γ := candT ℓ Pt :: trInT ℓ Pt :: Γ) (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0 =
    .letE (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.pair (.snd (.snd .v1)) .v0)))
      (postKemBodyGen ℓ Pt MP q (candT ℓ Pt :: trInT ℓ Pt :: Γ)) := rfl

private theorem keok_of_eq {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {Γ t} {P : Env Γ → Prop} {e₁ e₂ : Expr (AO ℓ MP) Γ t} (he : e₁ = e₂)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : KEOK S ℓ w cap MP hWin qc Q_dom P e₂ Q B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e₁ Q B := he ▸ h

private theorem postKemBodyGen_renameM {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (q : ℕ)
    (Δ : List (Ty (atomicSig ℓ Pt))) :
    (postKemBodyGen ℓ Pt MP q []).renameM (wk1 (Δ := Δ)) = postKemBodyGen ℓ Pt MP q Δ := rfl

private theorem keok_of_renameM {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {e₁ : Expr (AO ℓ MP) Γ t} {e₂ : Expr (AO ℓ MP) Δ t} (he : e₁.renameM ξ = e₂)
    {P₁ : Env Γ → Prop} {P₂ : Env Δ → Prop} {Q₁ : Env Γ → t.denote → Prop} {Q₂ : Env Δ → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P₁ e₁ Q₁ B)
    (hmap : ∀ ρ', P₂ ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P₁ ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ u (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ ∀ y, Q₁ ρ y → Q₂ ρ' y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P₂ e₂ Q₂ B := by
  refine he ▸ ?_; unfold KEOK; rw [lowerKindE_renameM]; exact h.renameM ξ hmap

private theorem env_get_v1 {S₀ : _root_.ReductionDsl.Sig} {a b : Ty S₀} {Γ : List (Ty S₀)}
    (ρ : Env (a :: b :: Γ)) : ρ.get (.succ .zero) = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

private theorem envFitsW_hd {S₀ : _root_.ReductionDsl.Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {a : Ty S₀} {Δ : List (Ty S₀)}
    {ρ : Env (a :: Δ)} (h : EnvFitsW w enc ρ) : EnvFitsW w enc (.cons (envHd ρ) .nil) := by
  cases ρ; exact ⟨h.1, trivial⟩

private theorem wk1_env_get {S₀ : _root_.ReductionDsl.Sig} {a : Ty S₀} {Δ : List (Ty S₀)}
    (ρ : Env (a :: Δ)) : ∀ {u} (v : Var [a] u), ρ.get (wk1 v) = (Env.cons (envHd ρ) .nil).get v
  | _, .zero => by cases ρ; rfl

theorem postKem_keok (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : KindQDom S ℓ w Pt MP hWin) (BqBraid : ℕ)
    (_hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend (18 * ℓ + 2 ^ 22) BqBraid) :
    PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom (postKemB BqBraid) := by
  intro k q hℓ hcap hk144 hFq Γ P hP
  refine keok_of_eq (stepPostKemSendE_eq_letE MP q Γ) ?_
  refine KEOK.mono (KEOK.letE (Ba := 0) (Bb := postKemB BqBraid ℓ q)
    (Qa := fun _ (x : (PackT ℓ Pt).denote) => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) x.1)
    (KEOK.struct _ rfl fun ρ hp => by
      dsimp only [Expr.v0, Expr.v1, Expr.eval]; rw [env_get_v1]; exact hP ρ hp) ?_) (Nat.zero_add _).le
  exact keok_of_renameM (wk1 (Δ := candT ℓ Pt :: trInT ℓ Pt :: Γ))
    (postKemBodyGen_renameM MP q (candT ℓ Pt :: trInT ℓ Pt :: Γ))
    (postKemBody_keok_closed (hWin := hWin) hBraid k q hℓ hcap hk144 hFq)
    (fun ρ' hp' hρ' => ⟨.cons (envHd ρ') .nil, hp'.2, envFitsW_hd hρ', fun _ v => wk1_env_get ρ' v, fun _ hy => hy⟩)

end MainCert
end S_PostKemKEOK

section S_SendArmClose
@[expose] def drSendBds (ℓ : ℕ) : ℕ := 9000 * ℓ + 43000000000
@[expose] def bqBraidSend17 (ℓ : ℕ) : ℕ := 321 * (18 * ℓ + 2 ^ 22) + 12000000000
@[expose] def postKemB17 (ℓ _q : ℕ) : ℕ := bqBraidSend17 ℓ + (4000 * ℓ + 600000000)
@[expose] def sendArmHandleBudget (_ℓ q _qep : ℕ) : ℕ := 51000 * (346 * q + 4275000)

private theorem sendArmBudget17_close_of_le {BCand BPost : ℕ → ℕ → ℕ} {ℓ q : ℕ}
    (hℓ : ℓ ≤ 999999) (hCand : BCand ℓ q ≤ 4000 * ℓ + 35000000000)
    (hPost : BPost ℓ q ≤ postKemB17 ℓ q) :
    6 + drSendBds ℓ + BCand ℓ q + BPost ℓ q ≤ 51000 * (346 * q + 4275000) := by
  bound_solve [drSendBds, postKemB17, bqBraidSend17]
end S_SendArmClose

section S_DrSendKCOKProof
@[reducible] private def drSenderChainShpK (ℓ : ℕ) (Pt : Type) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) :=
  (((2, 256), (1, 256)), ((1, 256), (1, 32)))

section SendToQ
variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)

private theorem toQ_chainStep_le (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (symKTag S ℓ Pt MP w hWin .chainStep) x)).length ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .chainStep rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 × BitVec 32 := x
    change (BitCodec.encode x0.1 ++ BitCodec.encode x0.2).length + 22 ≤ 1024
    simp only [List.length_append, encode_bv_length]; decide)

private theorem toQ_deriveMsgKeys_le (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (symKTag S ℓ Pt MP w hWin .deriveMsgKeys) x)).length ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .deriveMsgKeys rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 × BitVec 32 × Option (BitVec 256) := x
    have hopt : (((Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt))).bitCodec trivial).encode x0.2.2).length ≤ 257 := by
      cases x0.2.2 with
      | none => change ([false] : List Bool).length ≤ 257; simp
      | some k => change (true :: BitCodec.encode k).length ≤ 257; rw [List.length_cons, encode_bv_length]
    change (BitCodec.encode x0.1 ++ (BitCodec.encode x0.2.1 ++
      ((Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt))).bitCodec trivial).encode x0.2.2)).length + 22 ≤ 1024
    simp only [List.length_append, encode_bv_length]; omega)

private theorem toQ_aes256CbcEnc_le (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (symKTag S ℓ Pt MP w hWin .aes256CbcEnc) x)).length ≤ 8 * ℓ + 512 :=
  toQ_sym_le S ℓ w Pt MP hWin .aes256CbcEnc rfl rfl rfl (8 * ℓ + 512) x (by
    rcases x with ⟨k, iv, pt⟩
    have hpt : (aEnc ℓ Pt .plain pt).length = 8 * ℓ := encode_plain_length (x := pt)
    have hk : (BitCodec.encode (α := BitVec 256) k).length = 256 := encode_bv_length k
    have hiv : (BitCodec.encode (α := BitVec 128) iv).length = 128 := encode_bv_length iv
    change (BitCodec.encode (α := BitVec 256) k ++ (BitCodec.encode (α := BitVec 128) iv ++ aEnc ℓ Pt .plain pt)).length + 22 ≤ 8 * ℓ + 512
    simp only [List.length_append]; omega)

private theorem toQ_signalMsgEncode_le (x)
    (hct : bLen ℓ Pt x.2.1 ≤ 9 * ℓ + 1024) (hpq : bLen ℓ Pt x.2.2.1 ≤ 865)
    (haddr : ∀ a, x.2.2.2.1 = some a → bLen ℓ Pt a ≤ 1153) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (symKTag S ℓ Pt MP w hWin .signalMsgEncode) x)).length ≤ 9 * ℓ + 8192 :=
  toQ_sym_le S ℓ w Pt MP hWin .signalMsgEncode rfl rfl rfl (9 * ℓ + 8192) x (by
    rcases x with ⟨⟨ver, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩
    dsimp only at hct hpq haddr
    have had : (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode addr?).length ≤ 1154 := by
      cases addr? with
      | none => change ([false] : List Bool).length ≤ 1154; simp
      | some a =>
          have ha := haddr a rfl; unfold bLen at ha
          change (true :: aEnc ℓ Pt (.bytes 32) a).length ≤ 1154; rw [List.length_cons]; omega
    unfold bLen at hct hpq
    have hv := encode_bv_length ver
    have hrk := encode_publicKey_length rk
    have hctr := encode_bv_length ctr
    have hpc := encode_bv_length prevCtr
    have hi1 := encode_identityKey_len idS
    have hi2 := encode_identityKey_len idR
    have hmk := encode_bv_length macKey
    change ((BitCodec.encode ver ++ (BitCodec.encode rk ++ (BitCodec.encode ctr ++ BitCodec.encode prevCtr))) ++
      (aEnc ℓ Pt (.bytes 32) ct ++ (aEnc ℓ Pt (.bytes 32) pqMsg ++
        (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode addr? ++
          (BitCodec.encode idS ++ (BitCodec.encode idR ++ BitCodec.encode macKey)))))).length + 22 ≤ 9 * ℓ + 8192
    simp only [List.length_append]; omega)
end SendToQ

private theorem keok_failPair {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT) (hg : PureBnd ℓ w Pt MP (liftE2EExpr gE) P 0) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (.pair gE (e2ePureOp (.bytesLit 32 []) .unit))) (fun _ _ => True) 300000 :=
  ((PureBnd.pair hg (PureBnd.ofStatic hWin _ rfl)).mono (by norm_num)).toKEOK_post fun _ _ => trivial

private theorem drSendPreE_keok {S : Setup} {ℓ w cap epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (hgS : CompRegimeKindCore.isStruct (liftE2EExpr (Pt := Pt) gE) = true)
    {Ba : ℕ} (hg : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr gE) (fun _ g => GhostSnapWFW epMax g) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drSendPreE gE))
      (fun _ o => ∀ v, o = some v →
        Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
          Sat (aEnc ℓ Pt) drSenderChainT (drSenderChainShpK ℓ Pt) v.2.1)
      (Ba + 6800250000) := by
  unfold drSendPreE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Bb := 250000)
      (KEOK.ghostStateSplit hWin (by bound_solve) (by bound_solve [Fits])
        (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ hgS)) hg)
      (((PureBnd.ofStatic hWin _ rfl).mono (by decide)).toKEOK_post fun (.cons parts _) h v hv => by
        have hsc? := h.2.2.2.2.2.2.2.2.2.2.1
        simp only [gpSc, gpRemId, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd] at hv hsc?
        cases hsc : parts.2.2.2.2.2.2.2.2.2.1 with
        | none => rw [hsc] at hv; cases hv
        | some sc =>
            rw [hsc] at hv hsc?; dsimp only at hv; split_ifs at hv
            cases hrem : parts.2.2.2.1 with
            | none => rw [hrem] at hv; cases hv
            | some remId => rw [hrem] at hv; cases hv; exact ⟨h.2, hsc?⟩)) (by omega)

private theorem drSendPostE_keok {S : Setup} {ℓ w cap epMax : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {BqStep BqMk BqEnc BqMsg : ℕ}
    (hStep : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqStep)
    (hMk : SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqMk)
    (hEnc : SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcEnc (8 * ℓ + 512) BqEnc)
    (hMsg : SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgEncode (9 * ℓ + 8192) BqMsg)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (mE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PlainT)
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (scE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.drSenderChainT)
    (remIdE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.IdKey)
    (pqOutE : Expr (drOO ℓ MP) Γ (.prod (CryptoVerification.E2E.Costed.B 32)
      (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32))))
    (hTopS : CompRegimeKindCore.isStruct (liftE2EExpr (Pt := Pt)
      (.pair (.pair gE mE) (.pair partsE (.pair scE (.pair remIdE pqOutE))))) = true)
    (hInv : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) ((liftE2EExpr partsE).eval ρ) ∧
      Sat (aEnc ℓ Pt) drSenderChainT (drSenderChainShpK ℓ Pt) ((liftE2EExpr scE).eval ρ) ∧
      Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) ((liftE2EExpr pqOutE).eval ρ).1 ∧
      bLen ℓ Pt ((liftE2EExpr pqOutE).eval ρ).2.2 ≤ 865) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drSendPostE gE mE partsE scE remIdE pqOutE))
      (fun _ _ => True) (1701000000 + BqStep + BqMk + BqEnc + BqMsg) := by
  let topT : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (.prod CryptoVerification.E2E.Costed.GhostStT CryptoVerification.E2E.Costed.PlainT)
      (.prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.drSenderChainT
        (.prod CryptoVerification.E2E.Costed.IdKey (.prod (CryptoVerification.E2E.Costed.B 32)
          (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32))))))
  unfold drSendPostE; dsimp only [liftE2EExpr]
  refine KEOK.mono (B := 0 + ((0 + BqStep) + max 300000 ((0 + BqMk) + ((0 + 1700000000) + ((100000 + ((0 + BqEnc) + 600000)) + BqMsg))))) ?_ (by omega)
  refine KEOK.letE (a := liftTy (Pt := Pt) topT) (Qa := fun _ t0 =>
      Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) t0.2.1 ∧
      Sat (aEnc ℓ Pt) drSenderChainT (drSenderChainShpK ℓ Pt) t0.2.2.1 ∧
      Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) t0.2.2.2.2.1 ∧ bLen ℓ Pt t0.2.2.2.2.2.2 ≤ 865)
    (KEOK.struct _ hTopS hInv) ?_
  refine KEOK.caseOpt (Qe := fun _ _ => True)
    (KEOK.symTabledD hWin hℓ hcap .chainStep rfl hStep _ (Ba := 0) keT
      (fun _ x _ _ => toQ_chainStep_le S ℓ w Pt MP hWin x) (fun _ _ _ _ _ _ => trivial))
    (KEOK.mono (keok_failPair hWin (.fst (.fst .v0)) (PureBnd.zw hWin _ rfl)) (le_max_left _ _)) ?_
  refine KEOK.mono (B := (0 + BqMk) + ((0 + 1700000000) + ((100000 + ((0 + BqEnc) + 600000)) + BqMsg))) ?_ (le_max_right _ _)
  refine KEOK.letE (Qa := fun _ _ => True)
    (KEOK.symTabledD hWin hℓ hcap .deriveMsgKeys rfl hMk _ (Ba := 0) keT
      (fun _ x _ _ => toQ_deriveMsgKeys_le S ℓ w Pt MP hWin x) (fun _ _ _ _ _ _ => trivial)) ?_
  refine KEOK.conseq (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    (Ba := 0 + 1700000000) (Bb := (100000 + ((0 + BqEnc) + 600000)) + BqMsg) ?hJoin ?hWire)
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) le_rfl
  case hJoin =>
    rw [show ∀ {Γ₀} (a : Expr (drOO ℓ MP) Γ₀ CryptoVerification.E2E.Costed.ghostPartsT),
        liftE2EExpr (Pt := Pt) (e2ePureOp .ghostStateJoin a) =
          Expr.op (O := AO ℓ MP) (.inl (.inl .ghostStateJoin)) (liftE2EExpr (Pt := Pt) a) from
      fun _ => (castExprTy_eq_self _ _).trans (congrArg (Expr.op (O := AO ℓ MP) (.inl (.inl .ghostStateJoin))) (castExprTy_eq_self _ _))]
    refine KEOK.conseq (KEOK.ghostStateJoin hWin hEp ?hPure (PureBnd.toKEOK_post ?hPb ?hPost))
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) le_rfl
    case hPure =>
      dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs,
        sendsInE, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2]
      simp [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps]
    case hPb =>
      dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs, sendsInE, liftE2EExpr]
      refine (PureBnd.pair (PureBnd.zw hWin _ rfl) (PureBnd.pair (PureBnd.zw hWin _ rfl)
        (PureBnd.pair (PureBnd.zw hWin _ rfl) (PureBnd.pair (PureBnd.zw hWin _ rfl)
          (PureBnd.pair (PureBnd.zw hWin _ rfl) (PureBnd.pair (PureBnd.zw hWin _ rfl)
            (PureBnd.pair (PureBnd.zw hWin _ rfl) (PureBnd.pair
              (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl)
                (PureBnd.add (PureBnd.zw hWin _ rfl) (PureBnd.nat 1 (fits_of_lt64 hWin (by decide)))
                  (fun
                    | .cons _ (.cons _ (.cons t0 _)), h =>
                      lt_of_le_of_lt (Nat.add_le_add_right (h.1.1.2.1.2.2.2.2.2.2.2.1 : t0.2.1.2.2.2.2.2.2.2.1 ≤ epMax) 1) hFep)))
              (PureBnd.zw hWin _ rfl))))))))).mono (by decide)
    case hPost =>
      intro (.cons _ (.cons _ (.cons t0 _))) h; obtain ⟨hs, hsc, hpq, _⟩ := h.1.1.2
      dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs,
        Expr.v1, Expr.v2, liftE2EExpr, liftVar, Expr.eval, ghostJoinPartsShpW, ghostSnapPartsShpW] at hs ⊢
      simp only [Env.get]
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        (by split_ifs; exact Nat.le_succ_of_le hs.2.2.2.2.2.2.2.1; exact Nat.succ_le_succ hs.2.2.2.2.2.2.2.1),
        ⟨hs.2.2.2.2.2.2.2.2.1.1, fun e he => (hs.2.2.2.2.2.2.2.2.1.2 e he).trans (Nat.le_succ epMax)⟩,
        ⟨hsc.1, ⟨le_rfl, (encode_bv_length _).le⟩, ⟨le_rfl, (encode_bv_length _).le⟩⟩,
        hs.2.2.2.2.2.2.2.2.2.2.1, hpq⟩
  case hWire =>
    rw [show ∀ {Γ₀} (a : Expr (drOO ℓ MP) Γ₀ (CryptoVerification.E2E.Costed.E2ECryptoOp.dom ℓ .signalMsgEncode)),
        liftE2EExpr (Pt := Pt) (e2eCryptoOp .signalMsgEncode a) =
          Expr.op (O := AO ℓ MP) (symAOp ℓ MP .signalMsgEncode) (liftE2EExpr (Pt := Pt) a) from
      fun _ => (castExprTy_eq_self _ _).trans (congrArg (Expr.op (O := AO ℓ MP) (symAOp ℓ MP .signalMsgEncode)) (castExprTy_eq_self _ _))]
    refine KEOK.symTabledD hWin hℓ hcap .signalMsgEncode rfl hMsg _
      (Qa := fun _ x => bLen ℓ Pt x.2.1 ≤ 9 * ℓ + 1024 ∧ (bLen ℓ Pt x.2.2.1 ≤ 865 ∧
        ∀ a, x.2.2.2.1 = some a → bLen ℓ Pt a ≤ 1153))
      (Ba := 100000 + ((0 + BqEnc) + 600000)) ?hArg
      (fun _ x _ ⟨hct, hpq, had⟩ => toQ_signalMsgEncode_le S ℓ w Pt MP hWin x hct hpq had) (fun _ _ _ _ _ _ => trivial)
    case hArg =>
      refine KEOK.conseq (KEOK.pair (a := signalHdrT)
        (b := .prod (B 32) (.prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256)))))
        (Qa := fun _ _ => True)
        (Qb := fun _ y => bLen ℓ Pt y.1 ≤ 9 * ℓ + 1024 ∧ (bLen ℓ Pt y.2.1 ≤ 865 ∧
          ∀ a, y.2.2.1 = some a → bLen ℓ Pt a ≤ 1153)) (Ba := 100000) (Bb := (0 + BqEnc) + 600000) ?hHdr
        (KEOK.pair (a := B 32) (b := .prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256))))
          (Qa := fun _ x => bLen ℓ Pt x ≤ 9 * ℓ + 1024)
          (Qb := fun _ y => bLen ℓ Pt y.1 ≤ 865 ∧ ∀ a, y.2.1 = some a → bLen ℓ Pt a ≤ 1153)
          (Ba := 0 + BqEnc) (Bb := 600000) ?hCt ?hTail)) (fun _ h _ => h) (fun _ _ _ _ h => h.2) le_rfl
      case hHdr =>
        exact ((PureBnd.pair (PureBnd.u8OfNat hWin (PureBnd.ofStatic hWin _ rfl)
            fun _ _ => lt_trans (BitVec.isLt _) (by norm_num)) (PureBnd.zw hWin _ rfl)).mono (by decide)).toKEOK_post fun _ _ => trivial
      case hCt =>
        exact KEOK.symTabledD hWin hℓ hcap .aes256CbcEnc rfl hEnc _ (Ba := 0) keT
          (fun _ x _ _ => toQ_aes256CbcEnc_le S ℓ w Pt MP hWin x) (fun _ _ _ _ _ hsy => hsy.2)
      case hTail =>
        refine PureBnd.toKEOK_post ?_ fun (.cons _ (.cons _ (.cons t0 _))) h => by
          refine ⟨h.1.1.2.2.2.2, fun a ha => ?_⟩
          dsimp only [sendAddrsE, gpPend, gpIsB, Expr.v2, liftE2EExpr, liftVar, Expr.eval] at ha
          simp only [Env.get] at ha
          cases hpend : t0.2.1.2.2.2.2.2.2.1 <;> simp only [hpend, Bool.false_eq_true, ↓reduceIte] at ha
          · cases ha
          · cases hisb : t0.2.1.1 <;> simp only [hisb, Bool.false_eq_true, ↓reduceIte] at ha
            · exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B) _ a ha
            · exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A) _ a ha
        dsimp only [sendAddrsE, liftE2EExpr]
        exact (PureBnd.pair (PureBnd.zw hWin _ rfl)
          (PureBnd.pair (PureBnd.ite (PureBnd.zw hWin _ rfl) (PureBnd.ite (PureBnd.zw hWin _ rfl)
            (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A))
            (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B)))
            (PureBnd.zw hWin _ rfl)) (PureBnd.zw hWin _ rfl))).mono (by omega)

private theorem drSendKCOK_of {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {BqBraid BqFromVn BqAdd BqNk BqStep BqMk BqEnc BqMsg : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend 1050000 BqBraid)
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNk)
    (hStep : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqStep)
    (hMk : SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqMk)
    (hEnc : SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcEnc (8 * ℓ + 512) BqEnc)
    (hMsg : SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgEncode (9 * ℓ + 8192) BqMsg)
    {Bds : ℕ → ℕ}
    (hBds : 19205000000 + BqBraid + BqFromVn + BqAdd + BqNk + BqStep + BqMk + BqEnc + BqMsg ≤ Bds ℓ) :
    DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds drSendWct := by
  intro epMax hFep hEp Γ P e Be he
  have hBase : KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e)) (fun _ _ => True) (Be + Bds ℓ) := by
    unfold drSendC; dsimp only [liftDrC, liftE2ECoinComp]
    refine KCOK.mono (B := Be + ((0 + 6800250000) + ((0 + 10700000000 + BqBraid + BqFromVn + BqAdd + BqNk) +
      (0 + (1701000000 + BqStep + BqMk + BqEnc + BqMsg))))) ?_ (by omega)
    refine KCOK.bind (a := liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
        (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)))
      (Qa := fun _ x => GhostSnapWFW epMax x.1) (KCOK.ret he) ?_
    refine KCOK.caseOpt (a := liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT CryptoVerification.E2E.Costed.IdKey)))
      (Qe := fun _ o => ∀ v, o = some v →
        Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧ Sat (aEnc ℓ Pt) drSenderChainT (drSenderChainShpK ℓ Pt) v.2.1)
      (Bbody := (0 + 10700000000 + BqBraid + BqFromVn + BqAdd + BqNk) + (0 + (1701000000 + BqStep + BqMk + BqEnc + BqMsg)))
      (drSendPreE_keok hWin hFep hEp (.fst .v0) rfl (KEOK.struct _ rfl fun (.cons _ _) h => h.2))
      (KCOK.mono (KCOK.ret (keok_failPair hWin (.fst .v0) (PureBnd.zw hWin _ rfl))) (by omega)) ?_
    refine KCOK.bind (a := liftTy (Pt := Pt) (.opt (.prod (CryptoVerification.E2E.Costed.B 32)
        (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32)))))
      (Qa := fun _ y => ∀ v, y = some v →
        Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) v.1 ∧ bLen ℓ Pt v.2.2 ≤ 865)
      (spqrSend_kcok_of hWin hℓ hcap hPt hBraid hFromVn hAdd hNk (.pair (gpPqSt (.fst .v0)) (.snd (.snd .v1)))
        (KEOK.struct _ rfl fun (.cons pre (.cons _ _)) h => (h.2 pre rfl).1.2.2.2.2.2.2.2.2.2.2.2.2)) ?_
    refine KCOK.caseOpt (a := liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.B 32)
        (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32))))
      (Qe := fun _ y => ∀ v, y = some v →
        Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) v.1 ∧ bLen ℓ Pt v.2.2 ≤ 865)
      (Bbody := 1701000000 + BqStep + BqMk + BqEnc + BqMsg)
      (KEOK.struct _ rfl fun (.cons _ _) h => h.2)
      (KCOK.mono (KCOK.ret (keok_failPair hWin (.fst .v2) (PureBnd.zw hWin _ rfl))) (by omega)) ?_
    exact KCOK.ret (drSendPostE_keok hWin hℓ hcap hFep hEp hStep hMk hEnc hMsg
      (.fst .v3) (.fst (.snd .v3)) (.fst .v2) (.fst (.snd .v2)) (.snd (.snd .v2)) .v0 rfl
      fun (.cons pq (.cons _ (.cons pre (.cons _ _)))) h =>
        ⟨(h.1.1.2 pre rfl).1, (h.1.1.2 pre rfl).2, (h.2 pq rfl).1, (h.2 pq rfl).2⟩)
  let P' : Env (liftCtx (Pt := Pt) Γ) → Prop := fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
  have hGhost := drSend_ghost (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin)
    (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) (P := P') hEp e fun ρ ⟨hp, hρ⟩ x hx => he.sok.post ρ hp hρ x hx
  have hWire := drSend_wire (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (cap := cap) (P := P') hWin e
  exact KCOK.conseq (KindOK.post_and hBase
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ drSendWct ℓ)
      fun ρ hp hρ y hy => ⟨hGhost ρ ⟨hp, hρ⟩ y hy, by
        have hw := hWire ρ ⟨hp, hρ⟩ y hy; unfold bLen drSendWct; rw [aEnc_bytes_length ℓ Pt 32 y.2]; omega⟩)
    (fun _ h _ => h) (fun _ _ _ _ h => h.2) le_rfl

private theorem xq17_dyn_noNat_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (AO ℓ MP).Op) (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true) (hpowF : isPow8E2EOp o = false)
    (hser : ∀ x, (e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.bits x).length + 900)
    {Kmul Rconst Bq N : ℕ}
    (hMul : (layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) ≤ Kmul)
    (hraw : ∀ n, e2eOpRawExt ℓ o n ≤ n + Rconst) (hArith : Kmul + 51 * N + 2 * Rconst + 2060 ≤ Bq)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ N) :
    (QC17 S ℓ Pt MP w hWin).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have ht24 := hser x
  rw [congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w o ho hnh x)] at ht24
  have hst := e2eOpSer_stk_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh
  have hr := hraw (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length
  dsimp only [QC17]
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq
  simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte]
  unfold ndesTD; dsimp only [compKindBij] at ht24 hst hMul hq hr ⊢; omega

theorem drSendKCOK_17_true {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    DrSendKCOK S ℓ w cap Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) drSendBds drSendWct := by
  have hDynSym : ∀ (so : AtomicSymOp) (hnh : isNonHmacE2EOp (symAOp ℓ MP so) = true)
      (hp : isPow8E2EOp (symAOp ℓ MP so) = false) (hf : sessOpFlat (.sym so) = true)
      (hnhS : isNonHmacSessOp (.sym so) = true) (hn : tyFlatNoNat (sessDomTy ℓ Pt (.sym so)) = true)
      (hd : isDynAnsE2EOp (symAOp ℓ MP so) = true) (Km Rc Bq N : ℕ),
      (e2eOpGuardCap ℓ (symAOp ℓ MP so) + 1) * 186 ≤ Km → (∀ n, e2eOpRawExt ℓ (symAOp ℓ MP so) n ≤ n + Rc) →
      Km + 51 * N + 2 * Rc + 2060 ≤ Bq →
      SymQryOK S ℓ w Pt MP hWin (QC17 S ℓ Pt MP w hWin) (fun _ _ => True) so N Bq :=
    fun so hnh hp hf hnhS hn hd Km Rc Bq N hKm hRc hAr x hx =>
      ⟨xq17_dyn_noNat_le S ℓ w Pt MP hWin (symAOp ℓ MP so) (symAOp_tabled S ℓ Pt MP so) hnh hp
        (fun y => sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.sym so) hf hnhS hn y)
        (Kmul := Km) (Rconst := Rc)
        ((Nat.mul_le_mul_right _ (Nat.add_le_add_right
          (e2eOpCod_dyn_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) _ _ hd) 1)).trans (by rw [Nat.mul_comm]; exact hKm))
        hRc hAr x hx, trivial⟩
  refine drSendKCOK_of hWin hℓ hcap hPt
    (BqBraid := 1010000000) (BqFromVn := 351960000) (BqAdd := 19081100000) (BqNk := 330222000)
    (BqStep := 839296) (BqMk := 1300000) (BqEnc := 2200 * ℓ + 1000000) (BqMsg := 3900 * ℓ + 3000000)
    ?hBraid
    (fun x hx => ⟨xq17_spqrChainFromVn_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP _) x hx, trivial⟩)
    (fun x hx => ⟨xq17_spqrChainAddEpoch_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP _) x hx, trivial⟩)
    (fun x hx => ⟨xq17_spqrChainNextKey_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP _) x hx, trivial⟩)
    (fun x hx => ⟨xq17_chainStep_sharp_1024 S ℓ w Pt MP hWin (symAOp_tabled S ℓ Pt MP _) x hx, trivial⟩)
    ?hMk
    (hDynSym .aes256CbcEnc rfl rfl rfl rfl rfl rfl (186 * (9 * ℓ + 1025)) (18 * ℓ + 2 ^ 18) _ _
      (by change (9 * ℓ + 1024 + 1) * 186 ≤ _; omega) (fun n => by change n + 18 * ℓ + 2 ^ 18 ≤ _; omega) (by bound_solve))
    (hDynSym .signalMsgEncode rfl rfl rfl rfl rfl rfl (186 * (18 * ℓ + 8193)) (18 * ℓ + 2 ^ 18) _ _
      (by change (18 * ℓ + 8192 + 1) * 186 ≤ _; omega) (fun n => by change n + 18 * ℓ + 2 ^ 18 ≤ _; omega) (by bound_solve))
    (by bound_solve [drSendBds])
  · intro x hx
    have h := xq17_static_t24_le S ℓ w Pt MP hWin (spqrAOp ℓ MP .spqrBraidSend) (spqrAOp_tabled S ℓ Pt MP _)
      rfl rfl (fun _ => rfl) x
      (sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.spqr .spqrBraidSend) rfl rfl rfl x)
      900 ((layK_sLay_le ℓ Pt _ _).trans (by
        dsimp only [spqrAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
          modelRawTbl, e2eRawTbl, AtomicSpqrKemOp.cod, B, U64, BV256, layKB]; omega))
    have hcap1 : e2eOpGuardCap ℓ (spqrAOp ℓ MP .spqrBraidSend) = 2 ^ 20 := rfl
    have hraw1 : e2eOpRawExt ℓ (spqrAOp ℓ MP .spqrBraidSend) 0 = 2 ^ 20 := rfl
    have hw := hWin.2; rw [hcap1, hraw1] at h
    exact ⟨by dsimp only [CompRegimeKindCore.spqrKTag, CompRegimeKindV2Core.kBij, CompRegimeKindV2Core.kQC17] at h hx ⊢; omega, trivial⟩
  · intro x hx
    have h := xq17_static_t24_le S ℓ w Pt MP hWin (symAOp ℓ MP .deriveMsgKeys) (symAOp_tabled S ℓ Pt MP _)
      rfl rfl (fun _ => rfl) x
      (sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.sym .deriveMsgKeys) rfl rfl rfl x)
      900 ((layK_sLay_le ℓ Pt _ _).trans (by
        dsimp only [symAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
          modelRawTbl, e2eRawTbl, AtomicSymOp.cod, BV256, BV128, U32, layKB]; omega))
    have hcap1 : e2eOpGuardCap ℓ (symAOp ℓ MP .deriveMsgKeys) = 1024 := rfl
    have hraw1 : e2eOpRawExt ℓ (symAOp ℓ MP .deriveMsgKeys) 0 = 2 ^ 17 := rfl
    have hw := hWin.2; rw [hcap1, hraw1] at h
    exact ⟨by dsimp only [symKTag, CompRegimeKindV2Core.kBij, CompRegimeKindV2Core.kQC17] at h hx ⊢; omega, trivial⟩
end S_DrSendKCOKProof

section S_TrChArmClose
theorem trArm_hBraid17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    SpqrQryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)
      .spqrBraidSend (18 * ℓ + 2 ^ 22) (321 * (18 * ℓ + 2 ^ 22) + 12000000000) :=
  fun x hx => ⟨xq17_spqrBraidSend_le S ℓ w Pt MP hWin x hx, trivial⟩

@[expose] def trArmBHon (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) : ℕ :=
  bqKem768FromSeed17 + bqKem768Encaps1_17 + bqKem768ValidPk17 + bFixK ℓ Pt MP +
    (bqKem768Encaps2_17 + bqKem768Decaps17 + hxEqW)

theorem trArm_nextCand17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    NextCandKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (nextCandB (trArmBHon ℓ Pt MP)) :=
  nextCandKCOK_of S ℓ Pt MP w hWin cap _ _ _ (honestExch_kcok_xq17 S ℓ Pt MP w hWin cap (fix1275KCOK_of_hPt hPt))

theorem trArm_candB_le (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) (q : ℕ) :
    nextCandB (trArmBHon ℓ Pt MP) ℓ q ≤ 4000 * ℓ + 35000000000 := by
  have hFix : bFixK ℓ Pt MP ≤ 31200000000 := by
    unfold bFixK; simp only [errInitE, initSwapE, finalE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
    dsimp only [ReductionDsl.atomicE2EOps, ReductionDsl.atomicAdapterOps, ReductionDsl.Ops.sum,
      ReductionDsl.atomicPureOps, Sum.elim, AtomicPureOp.cost]; decide
  unfold nextCandB nextCandCondC encRandC trArmBHon bqKem768FromSeed17
    bqKem768Encaps1_17 bqKem768ValidPk17 bqKem768Encaps2_17 bqKem768Decaps17 hxEqW; omega

theorem postKem17_le_postKemB17 (ℓ q : ℕ) :
    postKemB (321 * (18 * ℓ + 2 ^ 22) + 12000000000) ℓ q ≤ postKemB17 ℓ q := le_rfl

theorem trArmKCOK_17_cap17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    TrArmKCOK S ℓ Pt MP w hWin (2 ^ 17)
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      sendArmHandleBudget := by
  have h0 := trArmKCOK3_of_slots hℓ hPt (drSendKCOK_17_true hWin hℓ (by decide) hPt)
    (trArm_nextCand17 S ℓ Pt MP w hWin (2 ^ 17) hPt)
    (postKem_keok S ℓ Pt MP w hWin (2 ^ 17) _ _ _ hPt (trArm_hBraid17 S ℓ w Pt MP hWin))
  intro k q qep hcap hk hFq Γ P gsE shE argE Bin hin
  have hle := sendArmBudget17_close_of_le (by omega) (trArm_candB_le ℓ Pt MP q) (postKem17_le_postKemB17 ℓ q)
  exact kLe (h0 k k k q qep hcap le_rfl le_rfl hk hk hFq Γ P gsE shE argE Bin hin)
    (by dsimp only [trArmB, finB, sendArmHandleBudget]; omega)

theorem chArmKCOK17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 30)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    ChArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      sendArmHandleBudget := by
  have h0 := chArmKCOK_of_drSend (drSendKCOK_17_true hWin (by omega) hcap hPt)
    (finishSend_kcok S ℓ Pt MP w hWin cap _ _ (by omega) (trArm_nextCand17 S ℓ Pt MP w hWin cap hPt)
      (postKem_keok S ℓ Pt MP w hWin cap _ _ _ hPt (trArm_hBraid17 S ℓ w Pt MP hWin)) drSendWct) hPt
  intro k q qep hcap' hk hFq Γ P gsE shE argE Bin hin
  have hle := sendArmBudget17_close_of_le hℓ (trArm_candB_le ℓ Pt MP q) (postKem17_le_postKemB17 ℓ q)
  exact kLe (h0 k q qep hcap' hk hFq Γ P gsE shE argE Bin hin) (by dsimp only [finB, sendArmHandleBudget]; omega)
end S_TrChArmClose

section S_CrArmKCOK
open _root_.CryptoGames.SM (pGet)
section Core

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}

private abbrev crCtx (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]

private def crEps6 (k : ℕ) (ρ6 : Env (crCtx ℓ Pt)) : AEnv (crCtx ℓ Pt) :=
  .cons () (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ6)))
    (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ6))))
      (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl ρ6)))))
        (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl (envTl ρ6))))).2)
          (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2) .nil)))))

private def CrCorePre (k : ℕ) (ρ6 : Env (crCtx ℓ Pt)) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1

omit [DecidableEq Pt] [Zero Pt] in
private theorem envSat_crEps6 (k : ℕ) (ρ6 : Env (crCtx ℓ Pt)) (h : CrCorePre k ρ6) :
    EnvSat (aEnc ℓ Pt) (crEps6 k ρ6) ρ6 := by
  match ρ6, h with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨h4, h5⟩ =>
    exact ⟨trivial, sat_shpOf _ _ _ rfl, sat_shpOf _ _ _ rfl, sat_shpOf _ _ _ rfl,
      ⟨h4, sat_shpOf _ _ _ rfl⟩, ⟨h5, sat_shpOf _ _ _ rfl⟩, trivial⟩

local macro "cr_unfold_ops" : tactic =>
  `(tactic| simp only [ExprOps, liftE2EExpr, orE, boolEq, leN, maxN, otherE, sendsInE, pGet,
    posSender, maxOptE, e2eGsWin, e2eGsSt, e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE,
    e2eAfterCorrAllowedE, e2eLeakE, e2eRecPos, e2eRecComp, e2eGsChall, e2eGsTrans, e2eGsMk, e2eGsB,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, smRCorrE,
    Expr.v0, Expr.v1, and_self])

private theorem crCore_kcok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KCOK S ℓ w cap MP hWin qc Q_dom (CrCorePre k)
      (liftE2ECoinComp (KI S ℓ Pt) rfl (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ _ => True) (27200 * (75 * q + 1000)) := by
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine kTriv (KCOK.bind (Bc := 0) (Qb := fun _ _ => True)
      (Qa := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .bool)).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1)
      (KCOK.ret (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨h4, _⟩ => h4))
      (KCOK.ite (Qb := fun _ _ => True) (Q := fun _ _ => True)
        (KEOK.pure_aExpr_cost_dep hWin 16000 0 3839 0 27200 (sessPureHooks ℓ Pt)
          (sessPureHooks_sound ℓ Pt hPt) (fun ρ => .cons (gsShpK ℓ Pt k, ()) (crEps6 k (envTl ρ)))
          _ ?pr ?er ?okr ?cwr le_rfl (fun _ _ _ _ => trivial))
        (kLe kRetT (Nat.zero_le _))
        (KCOK.ret (KEOK.pure_aExpr_cost_dep hWin 16000 0 3839 0 27200 (sessPureHooks ℓ Pt)
          (sessPureHooks_sound ℓ Pt hPt) (fun ρ => .cons (gsShpK ℓ Pt k, ()) (crEps6 k (envTl ρ)))
          _ ?pb ?eb ?okb ?cwb le_rfl (fun _ _ _ _ => trivial))))) ?hB
  case pr | pb => cr_unfold_ops
  case cwr | cwb =>
    exact Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core.exprOps_pureifyExpr_of _ _ _ (by cr_unfold_ops)
  case er => intro | .cons _ ρ6, ⟨h, hg⟩, _ => exact ⟨⟨hg, trivial⟩, envSat_crEps6 k ρ6 h⟩
  case eb => intro | .cons _ ρ6, ⟨⟨h, hg⟩, _⟩, _ => exact ⟨⟨hg, trivial⟩, envSat_crEps6 k ρ6 h⟩
  case okr | okb =>
    intro ρ _ _
    dsimp only [orE, boolEq, leN, maxN, otherE, sendsInE, pGet, posSender, maxOptE, e2eGsWin,
      e2eGsSt, e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE, e2eAfterCorrAllowedE, e2eLeakE,
      e2eRecPos, e2eRecComp, e2eGsChall, e2eGsTrans, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx,
      e2eGsTL, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, smRCorrE, Expr.v0, Expr.v1]
    dsimp only [liftE2EExpr]
    dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr,
      Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl]
    dsimp only [aExpr, AEnv.get, crEps6, gsShpK, kindUniformShp, liftVar, liftTy]
    and_intros
    all_goals first | trivial | (simp only [Fits] at hFq ⊢; omega) |
      (simp only [AEnv.get, Shp.max, Fits, max_self] at hFq ⊢; omega)
  case hB =>
    rw [liftE2EExpr_cost, liftE2EExpr_cost]
    have hb0 : ReductionDsl.bits 0 = 1 := by decide
    have hb1 : ReductionDsl.bits 1 = 1 := by decide
    have hb2 : ReductionDsl.bits 2 = 2 := by decide
    have hb10 : ReductionDsl.bits 10 = 4 := by decide
    simp only [orE, boolEq, leN, maxN, otherE, sendsInE, pGet, posSender, maxOptE, e2eGsWin,
      e2eGsSt, e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE, e2eAfterCorrAllowedE, e2eLeakE,
      e2eRecPos, e2eRecComp, e2eGsChall, e2eGsTrans, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx,
      e2eGsTL, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, smRCorrE, Expr.v0, Expr.v1,
      Expr.cost, hb0, hb1, hb2, hb10, Nat.reduceAdd, (by decide : max 3 4 = 4)]
    omega

private theorem runLiftedCrCore_kcok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (AO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {crArgE : Expr (AO ℓ MP) Γ .bool} {B0 : ℕ}
    (hgs : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE crArgE)
      (fun _ x => Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1) B0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (runLiftedCrCore (KI S ℓ Pt) rfl q gsE crArgE)
      (fun _ _ => True) (B0 + 27200 * (75 * q + 1000)) := by
  unfold runLiftedCrCore
  refine kLe (KCOK.bind (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1) (KCOK.ret hgs) ?_) (Nat.le_refl _)
  refine kBind0 (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1) (KEOK.struct _ rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  refine kBind0 (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1) (KEOK.struct _ rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  refine kBind0 keT (kBind0 keT (kBind0 keT (kBind0 keT ?_)))
  refine KCOK.renComp wk6Ren (crCore_kcok k q hPt hFq) fun
    | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
        ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h2⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, hf =>
      ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), ⟨h3, h2⟩,
        ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, trivial⟩,
        CompRegimeKindDrSem.get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

private theorem crArmKCOK3_of_hPt (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    CrArmKCOK3 S ℓ Pt MP w hWin cap qc Q_dom (fun _ q => 27200 * (75 * q + 1000)) := by
  intro K u k_sh q _ hFq Γ P gsE shE argE Bin hin
  unfold haltedDrCrArmC
  exact kTriv (KCOK.bind (Qb := fun _ _ => True)
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) .bool)).denote) => ArmShpIn3 ℓ K u k_sh x.1 x.2.1)
    (KCOK.ret hin) (KCOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (runLiftedCrCore_kcok K q hPt hFq (B0 := 0) (KEOK.struct _ rfl fun | .cons _ _, ⟨_, hx⟩ => hx.1.1)) kRetT)) (by dsimp only; omega)

end Core
end S_CrArmKCOK

section S_DlArmKCOK
open _root_.CryptoGames.SM (pGet)
open CryptoVerification.E2E.Costed (BV256 GhostStT PlainT)
section Core

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}

private abbrev dlCtx (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]

private def dlEps5 (k : ℕ) (ρ5 : Env (dlCtx ℓ Pt)) : AEnv (dlCtx ℓ Pt) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ5))
    (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ5)))
      (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ5))))
        (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl ρ5)))).2)
          (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl (envTl ρ5))))).2) .nil))))

private def DlCorePre (K u Wc R : ℕ) (ρ5 : Env (dlCtx ℓ Pt)) : Prop :=
  (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd (envTl (envTl (envTl ρ5)))).1 ∧
    GsWFW u (envHd (envTl (envTl (envTl ρ5)))).1 ∧ bLen ℓ Pt (envHd ρ5).2 ≤ Wc ∧
    DlRecOK R (envHd (envTl (envTl (envTl ρ5)))).1) ∧
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd (envTl (envTl (envTl (envTl ρ5))))).1

omit [DecidableEq Pt] [Zero Pt] in
private theorem envSat_dlEps5 (K u Wc R : ℕ) (ρ5 : Env (dlCtx ℓ Pt)) (h : DlCorePre K u Wc R ρ5) :
    EnvSat (aEnc ℓ Pt) (dlEps5 K ρ5) ρ5 := by
  match ρ5, h with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))), ⟨⟨h3, _, _⟩, h4⟩ =>
    exact ⟨sat_shpOf _ _ _ rfl, sat_shpOf _ _ _ rfl, sat_shpOf _ _ _ rfl,
      ⟨h3, sat_shpOf _ _ _ rfl⟩, ⟨h4, sat_shpOf _ _ _ rfl⟩, trivial⟩

private theorem dlCore_kcok (K u q Wc L R : ℕ) (Bdr : ℕ → ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (huK : u ≤ K) (hFq : Fits w (q + K + 2 ^ 33))
    (hu144 : u + 1 ≤ 2 ^ 144) (hFc : Fits w (16 * w * (Wc + 64)))
    (hgate : DlGateOK ℓ Pt w L Wc) (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr) :
    KCOK S ℓ w cap MP hWin qc Q_dom (DlCorePre K u Wc R)
      (liftE2ECoinComp (KI S ℓ Pt) rfl (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ _ => True) (q * dlCBw w R + Bdr Wc + 6) := by
  have hFu : Fits w (u + 1) := by simp only [Fits] at hFq ⊢; omega
  simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine kTriv (KCOK.bind (Bc := 0) (Qb := fun _ _ => True)
      (Qa := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1)
      (KCOK.ret (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))), ⟨⟨h3, hW, hc⟩, _⟩ => ⟨h3, hW, hc⟩))
      (KCOK.ite (Bb := 0) (Qb := fun _ _ => True) (Q := fun _ _ => True)
        (KEOK.struct _ rfl fun _ _ => trivial) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
        (KCOK.caseOpt (Q := fun _ _ => True) (Be := q * dlCBw w R)
          (Qe := fun _ (o : Option (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) =>
            ∀ r, o = some r → r.1.2.1 ≤ K + 2 ^ 32 ∧ r.1.2.2 ≤ K + 2 ^ 32)
          ?intr (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
          (KCOK.bind (KCOK.sample_bv256 hWin)
            (KCOK.bind (Bc := Bdr Wc)
              (Qa := fun _ (y : Option (liftTy (Pt := Pt) (.prod GhostStT (.prod .nat (.prod .nat PlainT)))).denote) =>
                ∀ v, y = some v → GhostSnapWFW (u + 1) v.1 ∧ v.2.1 ≤ u + 1 ∧ v.2.2.1 ≤ 2 ^ 32) ?drc
              (KCOK.caseOpt (Q := fun _ _ => True)
                (Qe := fun _ (y : Option (liftTy (Pt := Pt) (.prod GhostStT (.prod .nat (.prod .nat PlainT)))).denote) =>
                  ∀ v, y = some v → GhostSnapWFW (u + 1) v.1 ∧ v.2.1 ≤ u + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
                (KEOK.struct (B := 0) _ rfl fun ρ hp v h => by rw [env_eta_cons ρ] at h; exact hp.2 v h)
                (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) (KCOK.ret (B := 0) ?acc))))))) (by omega)
  case intr =>
    refine keok_liftPure_aExpr_dyn L 0 3839 0 (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
      (Γ := [.prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (fun ρ => .cons (gsShpK ℓ Pt K, shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (dlEps5 K (envTl ρ)))
      (e2eInTransitE q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))) ?hpI ?ein ?okin ?dynin ?postin
    case hpI =>
      simp only [ExprOps, IsInlE2EOp, boolEq, otherE, posSender, e2eRecPos, e2eRecCt, e2eGsTrans,
        e2eInTransitE, bytesEqE, Expr.v0, Expr.v1, e2ePureOp, and_self]
    case ein =>
      intro | .cons _ ρ5, ⟨⟨h, hg, _⟩, _⟩, _ => exact ⟨⟨hg, sat_shpOf _ _ _ rfl⟩, envSat_dlEps5 K u Wc R ρ5 h⟩
    case okin =>
      intro ρ hp _
      dsimp only [boolEq, otherE, posSender, e2eRecPos, e2eRecCt, e2eGsTrans, e2eInTransitE,
        bytesEqE, Expr.v0, Expr.v1, e2ePureOp, liftPureAtomicExpr, liftPureAtomicOp, mkPureOp,
        aExpr, AEnv.get, dlEps5, gsShpK, kindUniformShp, liftVar, liftTy]
      refine ⟨⟨trivial, trivial, trivial⟩, by simp only [Fits] at hFq ⊢; omega, trivial,
        ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ?_⟩
      simp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks]
      match ρ, hp with
      | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨⟨_, _, _, hc, _⟩, _⟩ =>
        simp only [AEnv.get_zero, AEnv.get_succ]; dsimp only [envHd, envTl, shpOf]; exact hgate _ hc
    case dynin =>
      intro ρ hp _; rcases ρ with _ | ⟨x, ρ5⟩; rcases hp with ⟨⟨_, _, _, _, hR⟩, _⟩
      dsimp only [boolEq, otherE, posSender, e2eRecPos, e2eRecCt, e2eGsTrans, e2eInTransitE,
        bytesEqE, Expr.v0, Expr.v1, e2ePureOp, liftPureAtomicExpr, liftPureAtomicOp, mkPureOp]
      simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Nat.zero_add, Nat.add_zero]
      dsimp only [Expr.eval, liftVar, Env.get]
      refine loopX_le_of_mem q (dlCBw w R) _ _ fun r hr => ?_
      have hb := blobEq_rec_le_w (w := w) R r.2.2.1 x.2.2 (hR r hr)
      dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.rkPureOpW]
      rwa [max_self, Nat.zero_add]
    case postin =>
      intro ρ hp _ _ r hr; rw [env_eta_cons ρ] at hr
      have hrec := hp.1.2.1.2.2.2.2.2.2.1.2 r (inTransit_mem
        (Γ := [.prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
        q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) _ hr)
      exact ⟨hrec.1.2.1, hrec.1.2.2⟩
  case acc =>
    exact dlAcc_keok K q hPt hFq fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), ⟨⟨⟨⟨⟨⟨_, hg, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => hg
  case drc =>
    refine KCOK.conseq (hDr u Wc hFu hu144 hFc
      [BV256, e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ] _
      (.pair (pGet (e2eGsSt (.fst .v2)) (.fst (.snd .v2))) (.pair (.snd (.snd .v2)) .v0)) 0
      (KEOK.struct _ rfl fun ρ hp => match ρ, hp with
        | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨_, _, hW, hc, _⟩, _⟩, _⟩, _⟩ => ⟨ghostSnap_pGet _ _ hW, hc⟩))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)

private theorem runLiftedDlCore_kcok (K u q Wc L R : ℕ) (Bdr : ℕ → ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (huK : u ≤ K) (hFq : Fits w (q + K + 2 ^ 33))
    (hu144 : u + 1 ≤ 2 ^ 144) (hFc : Fits w (16 * w * (Wc + 64)))
    (hgate : DlGateOK ℓ Pt w L Wc) (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (AO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {dlArgE : Expr (AO ℓ MP) Γ (.prod .bool (B 32))} {B0 : ℕ}
    (hgs : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE dlArgE)
      (fun _ x => Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1) B0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (runLiftedDlCore (KI S ℓ Pt) rfl q gsE dlArgE)
      (fun _ _ => True) (B0 + (q * dlCBw w R + Bdr Wc + 6)) := by
  unfold runLiftedDlCore
  refine kLe (KCOK.bind (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1)
    (KCOK.ret hgs) ?_) (Nat.le_refl _)
  refine kBind0 (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ DlRecOK R x.1)
    (KEOK.struct _ rfl fun | .cons _ _, ⟨_, hx⟩ => ⟨hx.1, hx.2.1, hx.2.2.2⟩) ?_
  refine kBind0 (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ DlRecOK R x.1)
    (KEOK.struct _ rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  refine kBind0 keT (kBind0 keT (kBind0 (Qa := fun _ (x : (Ty.prod .bool (B 32)).denote) => bLen ℓ Pt x.2 ≤ Wc)
    (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), ⟨⟨⟨⟨⟨_, ho⟩, _⟩, _⟩, _⟩, _⟩ => ho.2.2.1) ?_))
  refine KCOK.renComp wk5Ren (dlCore_kcok K u q Wc L R Bdr hPt huK hFq hu144 hFc hgate hDr) fun
    | .cons b (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _))))),
        ⟨⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, _⟩, _⟩, hb⟩, hf =>
      ⟨.cons b (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil)))), ⟨⟨h2.1, h2.2.1, hb, h2.2.2⟩, h1.1⟩,
        ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, trivial⟩,
        CompRegimeKindDrSem.get_wk5Ren b r2 r1 a2 a1 _, fun _ hy => hy⟩

end Core
end S_DlArmKCOK

section S_DlPostKEOK
section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}

private theorem keok_pure_aExpr_dyn (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} (ε : Env Γ → AEnv Γ)
    (e : Expr (AO ℓ MP) Γ t) (hpure : ExprOps IsPureE2EOp e) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (pureifyExpr e hpure)).2)
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hpure) ρ ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  KEOK.pure e hpure (fun ρ hp hρ => (aExpr_sound w (aEnc ℓ Pt) _ (compPureGateHooks_sound w L G Nb K H hH)
      (pureifyExpr e hpure) (ε ρ) ρ (henv ρ hp hρ) (hok ρ hp hρ)).1) hpost hdyn

omit [DecidableEq Pt] [Zero Pt] in
private theorem foldrX_le_of_mem {α β : Type} (f : α → β → β) (g : α → β → ℕ) (c : ℕ) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, ∀ acc, g x acc ≤ c) → foldrX f g xs z ≤ xs.length * c
  | [], _, _ => Nat.zero_le _
  | x :: xs, z, h => by
      have := foldrX_le_of_mem f g c xs z fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self (xs.foldr f z)
      simp only [foldrX, List.length_cons, Nat.succ_mul]; omega

private theorem frGate_of_fits (w Wc : ℕ) (c : (atomicSig ℓ Pt).den (.bytes 32))
    (hc : bLen ℓ Pt c ≤ Wc) (hF : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23))) :
    Fits w (opFitsK * w * ((sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
        ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) +
      2 ^ w * compPureCallExc (2 * ℓ + 2 ^ 22) 0 3839 0 (sessPureHooks ℓ Pt) (.bytesEq 32 32)
        ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) + 1)) := by
  have hexc : compPureCallExc (2 * ℓ + 2 ^ 22) 0 3839 0 (sessPureHooks ℓ Pt) (.bytesEq 32 32)
      ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) = 0 := by
    simp only [compPureCallExc, sessExcB]; omega
  have hio : (sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
      ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) ≤
      2 * (2 * ℓ + 130000) + 2 * AtomicSort.blocks ℓ Pt (.bytes 32) c + 4 := by
    simp only [sessPureHooks, overrideHooks, genOpHooks, fitB, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.cost, Ty.ioCap, B, atomicSig, AtomicSort.ioCap, ite_self, PNat.val_ofNat]; omega
  have hl := aEnc_bytes_length ℓ Pt 32 c
  have hblk : AtomicSort.blocks ℓ Pt (.bytes 32) c = (c.length + 32 - 1) / 32 := rfl
  simp only [bLen] at hc hio; rw [hexc, Nat.mul_zero, Nat.add_zero]
  have hmul := Nat.mul_le_mul_left (16 * w) (show (sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
      ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1), (AtomicSort.blocks ℓ Pt (.bytes 32) c, (aEnc ℓ Pt (.bytes 32) c).length)) + 1 ≤
      Wc + 4 * ℓ + 2 ^ 23 by omega)
  exact lt_of_le_of_lt (by simpa only [opFitsK] using hmul) hF

private abbrev dlTripT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (B 32)))

private def frEps (k : ℕ) (ρ : Env [dlTripT ℓ Pt]) : AEnv [dlTripT ℓ Pt] :=
  .cons (gsShpK ℓ Pt k, (kindSessHShp ℓ k, shpOf (aEnc ℓ Pt) _ (envHd ρ).2.2)) .nil

private def FrPre (k Wc : ℕ) (ρ : Env [dlTripT ℓ Pt]) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd ρ).1 ∧
    Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) (envHd ρ).2.1 ∧ ShTrackWF ℓ (envHd ρ).2.1 ∧
    bLen ℓ Pt (envHd ρ).2.2.2 ≤ Wc

private theorem findRev_min_keok (k q Wc : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) (hF : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23))) :
    KEOK S ℓ w cap MP hWin qc Q_dom (FrPre k Wc)
      (findRevHonestWireIdxAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) q
        (.snd (.fst (.snd .v0))) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
      (fun _ _ => True) (q * (dlCBw w (2 * ℓ + 130000) + 100)) := by
  refine keok_pure_aExpr_dyn (2 * ℓ + 2 ^ 22) 0 3839 0 (sessPureHooks ℓ Pt)
    (sessPureHooks_sound ℓ Pt hPt) (frEps k) _ ?hp ?henv ?hok ?hdyn (fun _ _ _ => trivial)
  case hp =>
    simp [findRevHonestWireIdxAtomicE, findRevHonestWireIdxE, boolEqE, Expr.v0, Expr.v1, Expr.v2, ExprOps, IsPureE2EOp]
  case henv =>
    intro | .cons _ .nil, ⟨h1, h2, _, _⟩, _ => exact ⟨⟨h1, h2, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩
  case hok =>
    intro ρ hp _; rcases ρ with _ | ⟨x, ⟨⟩⟩; rcases hp with ⟨_, _, _, hc⟩
    simp only [findRevHonestWireIdxAtomicE, findRevHonestWireIdxE, boolEqE, Expr.v0, Expr.v1, Expr.v2]
    dsimp only [pureifyExpr, exprUnInl, aExpr, AEnv.get, frEps, gsShpK, kindSessHShp, kindUniformShp]
    and_intros
    all_goals try first | trivial | (simp only [Fits] at hFq ⊢; omega)
    refine Or.inr ⟨trivial, fun j hj => ?_⟩
    simp only [AEnv.get_zero, AEnv.get_succ]
    dsimp only [envHd, shpOf, AEnv.get, Shp.max, Shp.addMul, Shp.sub, Shp.Le, Shp.zero, compPureGateHooks]
    have hg := frGate_of_fits (ℓ := ℓ) w Wc x.2.2.2 hc hF
    have hjq : j < q := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    clear hj; and_intros
    all_goals try first | exact True.intro |
      (simp only [Fits, Nat.zero_add, Nat.zero_max, Nat.max_zero, Nat.max_self,
        Nat.add_sub_cancel_left, Nat.mul_one] at hFq ⊢; omega)
    exact hg
  case hdyn =>
    intro ρ h _; match ρ, h with
    | .cons x .nil, ⟨_, _, ⟨_, hR⟩, _⟩ =>
      simp only [findRevHonestWireIdxAtomicE, findRevHonestWireIdxE, boolEqE, Expr.v0, Expr.v1, Expr.v2]
      dsimp only [pureifyExpr, exprUnInl, exprWork]; simp only [Nat.zero_add, Nat.add_zero]; dsimp only [Expr.eval, Env.get]
      refine (foldrX_le_of_mem _ _ (dlCBw w (2 * ℓ + 130000)) _ _ fun r hr acc => ?_).trans
        (Nat.mul_le_mul (List.length_take_le _ _) (Nat.le_add_right _ _))
      rcases acc with ⟨_ | _, n⟩
      · dsimp only [Option.elim, rkPureOpW]; simp only [max_self, Nat.add_zero]
        exact blobEq_rec_le_w (w := w) (2 * ℓ + 130000) r.1 x.2.2.2 (hR r (List.mem_of_mem_take hr))
      · exact Nat.zero_le _

end Leaves
end S_DlPostKEOK

section S_DlArmFullKCOK
@[expose] def dlArmB (w : ℕ) (Bdr Bpost : ℕ → ℕ) (ℓ q Wc : ℕ) : ℕ :=
  q * (dlCBw w (2 * ℓ + 130000) + 100) + (q * dlCBw w (2 * ℓ + 130000) + Bdr Wc + 6) + Bpost q

theorem dlArmB_eq (w : ℕ) (Bdr Bpost : ℕ → ℕ) (ℓ q Wc : ℕ) :
    dlArmB w Bdr Bpost ℓ q Wc = q * (2 * dlCBw w (2 * ℓ + 130000) + 100) + (Bdr Wc + 6) + Bpost q := by
  unfold dlArmB
  generalize dlCBw w (2 * ℓ + 130000) = c
  generalize Bdr Wc = b1
  generalize Bpost q = b2
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm q 2 c, Nat.two_mul (q * c)]
  omega

theorem dlCBw_mono (w : ℕ) {R R' : ℕ} (h : R ≤ R') : dlCBw w R ≤ dlCBw w R' := by bound_solve [dlCBw]
end S_DlArmFullKCOK

section S_DlPostTrKEOK
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (pGet)
@[expose] def dlRebC (ℓ : ℕ) : ℕ := 1600 * (2 * ℓ + 2 ^ 19)
@[expose] def dlBraidW (ℓ : ℕ) : ℕ := 18 * ℓ + 951
@[expose] def dlArgC (ℓ : ℕ) : ℕ := 1600 * (2 * ℓ + 2 ^ 18)
@[expose] def dlPostB (ℓ q Bq : ℕ) : ℕ := dlArgC ℓ + Bq + dlRebC ℓ + 0 * q

private abbrev stepT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (kemTrackT ℓ Pt) (.prod .bool .nat)
private abbrev recvSomeT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (.prod (U64 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt)))) (B (ℓ := ℓ) (Pt := Pt) 32)
private def entShpK (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (kemSentEntryT ℓ Pt) :=
  kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) k (k + 2 ^ 32) (kemSentEntryT ℓ Pt)

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "AE" => Expr (AO ℓ MP)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

include hWin in
omit [DecidableEq Pt] [Zero Pt] in
private theorem b64Take48_pb (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (e : AE Γ (B 64)) (he : PureBnd ℓ w Pt MP e P 0)
    (hsuf : ∀ ρ, P ρ → bLen ℓ Pt (e.eval ρ) ≤ 18 * ℓ + 2 ^ 21) :
    PureBnd ℓ w Pt MP (b64Take48ToB32E EMB e) P (1600 * (ℓ / 16 + 7500)) := by
  have hA : ∀ suf : List (BitVec 8), (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length ≤ 96 :=
    fun _ => List.length_take_le _ _
  have hD : ∀ suf : List (BitVec 8), ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3).length ≤ 96 :=
    fun suf => by rw [List.length_drop]; have := hA suf; omega
  have hb3 : _root_.ReductionDsl.bits 3 ≤ 3 := bits_le_of_le_pow (k := 2) (by norm_num)
  dsimp only [b64Take48ToB32E]
  refine (pb_atomic_rk hWin (Bo := 1600 * 60) (.bytesDrop 32) _
    (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
      (pb_atomic_rk hWin (Bo := 1600 * (ℓ / 16 + 7400)) .spqrAssembleMsg _
        (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) he))
        (fun ρ _ => fits_of_lt64 hWin (by
          have := hA (e.eval ρ)
          change (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, e.eval ρ))).length < 2 ^ 64
          rw [aEnc_bytes_length]; bound_solve))
        (fun ρ h => by
          have hs : 9 * (e.eval ρ).length + 1 ≤ 18 * ℓ + 2 ^ 21 := (aEnc_bytes_length ℓ Pt 64 _) ▸ hsuf ρ h
          have ha := hA (e.eval ρ)
          change 1 + 1 + (1 + 1 + (((e.eval ρ).length + 31) / 32 + 1)) +
            (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, e.eval ρ)).length + 31) / 32 + 1) ≤ 2 ^ 40; bound_solve)
        (fun ρ h => by
          have hs : 9 * (e.eval ρ).length + 1 ≤ 18 * ℓ + 2 ^ 21 := (aEnc_bytes_length ℓ Pt 64 _) ▸ hsuf ρ h
          have ha := hA (e.eval ρ)
          change 1600 * 6 + 1600 * (1 + 1 + (1 + 1 + (((e.eval ρ).length + 31) / 32 + 1)) +
            (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, e.eval ρ)).length + 31) / 32 + 1)) ≤ _; bound_solve)))
    (fun ρ _ => fits_of_lt64 hWin (by
      have := hD (e.eval ρ)
      change (aEnc ℓ Pt (.bytes 32) ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, e.eval ρ)).drop 3)).length < 2 ^ 64
      rw [aEnc_bytes_length]; bound_solve))
    (fun ρ _ => by
      have ha := hA (e.eval ρ); have hd := hD (e.eval ρ)
      change 1 + (_root_.ReductionDsl.bits 3 / 256 + 1) +
        (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, e.eval ρ)).length + 31) / 32 + 1) +
        ((((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, e.eval ρ)).drop 3).length + 31) / 32 + 1) ≤ 2 ^ 40; bound_solve)
    (fun ρ _ => by
      have ha := hA (e.eval ρ); have hd := hD (e.eval ρ)
      change 1600 * 33 + 1600 * (1 + (_root_.ReductionDsl.bits 3 / 256 + 1) +
        (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, e.eval ρ)).length + 31) / 32 + 1) +
        ((((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, e.eval ρ)).drop 3).length + 31) / 32 + 1)) ≤ _; bound_solve)).mono (by omega)

omit [DecidableEq Pt] [Zero Pt] in
private theorem reb_min_keok (k : ℕ) (hℓ : ℓ < 10 ^ 6) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt])
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd (envTl (envTl ρ))).1 ∧
        Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd (envTl ρ)))
      (let newV1 := Expr.snd .v0; let mEp2 := Expr.fst (.fst .v1); let mSuf2 := b64Take48ToB32E EMB (.snd (.fst .v1))
       let tr2 := Expr.fst .v2; let q2 := Expr.fst (.snd .v2); let e2 := trE_e tr2; let c2 := trE_c tr2
       let v1Pair' := pSet (trE_st tr2) q2 newV1; let rest2 := Expr.snd (.snd (.snd tr2))
       let eNext := (EMB).pureE .u64Add (.pair e2 ((EMB).pureE (.u64Lit 1#64) .unit))
       let isNoneNext := Expr.and ((EMB).pureE .u64Eq (.pair mEp2 eNext))
         ((EMB).pureE (.bytesEq 32 32) (.pair mSuf2 ((EMB).pureE (.bytesLit 32 [0#8]) .unit)))
       let isBoth := Expr.caseSum c2 (.bool false) (.caseSum .v0 (.bool false) (.bool true))
       let advance := Expr.and isNoneNext isBoth
       (.pair (.ite advance eNext e2) (.pair (.ite advance (.inl .unit) c2) (.pair v1Pair' rest2)) :
         AE [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] (kemTrackT ℓ Pt)))
      (fun _ _ => True) (dlRebC ℓ) := by
  let P0 : Env [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd (envTl (envTl ρ))).1 ∧
    Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd (envTl ρ))
  have hSuf := b64Take48_pb (MP := MP) (hWin := hWin) (P := P0) hℓ (.snd (.fst .v1)) (PureBnd.zw hWin _ rfl)
    (fun (.cons _ (.cons _ _)) h => h.2.1.2.2)
  have hEq : PureBnd ℓ w Pt MP
      ((EMB).pureE (.bytesEq 32 32) (.pair (b64Take48ToB32E EMB (.snd (.fst .v1))) ((EMB).pureE (.bytesLit 32 [0#8]) .unit)) :
        AE [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] .bool)
      P0 ((1600 * (ℓ / 16 + 7500) + 60800) + 200000) := by
    refine PureBnd.atomicOp hWin (.bytesEq 32 32) _ (PureBnd.pair hSuf (PureBnd.ofStatic hWin _ rfl))
      (fun _ _ => trivial) (fun ρ _ => ?_) (fun ρ _ => ?_)
    · have hA : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, (ρ.get (.succ .zero)).1.2)).length ≤ 96 := List.length_take_le _ _
      have hD : ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, (ρ.get (.succ .zero)).1.2)).drop 3).length ≤ 96 := by rw [List.length_drop]; omega
      change 1 + (((((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, (ρ.get (.succ .zero)).1.2)).drop 3).length + 31) / 32 + 1)) +
        ((([0#8] : List (BitVec 8)).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40; simp only [List.length_singleton]; bound_solve
    · have hA : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, (ρ.get (.succ .zero)).1.2)).length ≤ 96 := List.length_take_le _ _
      have hD : ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, (ρ.get (.succ .zero)).1.2)).drop 3).length ≤ 96 := by rw [List.length_drop]; omega
      have hbl := blobEqExtra_bytes_le w ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, (ρ.get (.succ .zero)).1.2)).drop 3) [0#8]
      have hmin : min ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, (ρ.get (.succ .zero)).1.2)).drop 3).length
          ([0#8] : List (BitVec 8)).length / w ≤ 1 := (Nat.div_le_self _ _).trans (Nat.min_le_right _ _)
      exact hbl.trans (by simp only [List.length_singleton] at hmin ⊢; omega)
  refine (PureBnd.mono (PureBnd.pair
    (PureBnd.ite (Bc := 1600 * (ℓ / 16 + 7500) + 300000) ?hA (PureBnd.ofStatic hWin _ rfl) (PureBnd.zw hWin _ rfl))
    (PureBnd.pair (PureBnd.ite (Bc := 1600 * (ℓ / 16 + 7500) + 300000) ?hA (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl))
      (PureBnd.pair (PureBnd.zw hWin _ rfl) (PureBnd.zw hWin _ rfl)))) (by bound_solve [dlRebC])).toKEOK_post fun _ _ => trivial
  case hA =>
    exact PureBnd.mono (PureBnd.and (Bb := 0) (PureBnd.and (Ba := 30000) ((PureBnd.ofStatic hWin _ rfl).mono (by omega)) hEq) (PureBnd.zw hWin _ rfl)) (by omega)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem foldr_snd_mem {α β : Type} (g : α → β × Option α → β × Option α)
    (hg : ∀ y acc, (g y acc).2 = some y ∨ (g y acc).2 = acc.2) (z : β × Option α) :
    ∀ (l : List α) (v : α), (l.foldr g z).2 = some v → v ∈ l ∨ z.2 = some v
  | [], _, h => Or.inr h
  | a :: l, v, h => by
      rw [List.foldr_cons] at h
      rcases hg a (l.foldr g z) with h1 | h1
      · rw [h1] at h; cases h; exact Or.inl List.mem_cons_self
      · rw [h1] at h; exact (foldr_snd_mem g hg z l v h).imp (List.mem_cons_of_mem a) id

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem foldr_one_add_zero {α : Type} :
    ∀ l : List α, l.foldr (fun _ acc => 1 + acc) 0 = l.length
  | [] => rfl
  | _ :: l => by rw [List.foldr_cons, foldr_one_add_zero l, List.length_cons]; omega

omit [DecidableEq Pt] [Zero Pt] in
private theorem nth_min_keok (k q : ℕ) (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := [stepT ℓ Pt])
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd ρ).1)
      (listNthOptB q (trE_sentB (.fst .v0)) (.snd (.snd .v0)) : AE [stepT ℓ Pt] _)
      (fun _ o => ∀ x, o = some x → Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) x) 0 := by
  have hFle : ∀ m, m ≤ q + k + 2 ^ 33 → Fits w m := fun m hm => lt_of_le_of_lt hm hFq
  have h0 : ExprOps (fun _ => False) (listNthOptB q (trE_sentB (.fst .v0)) (.snd (.snd .v0)) : AE [stepT ℓ Pt] _) := by
    simp [listNthOptB, trE_sentB, ExprOps, Expr.v0, Expr.v1, Expr.v2]
  have hpure : ExprOps IsPureE2EOp _ := ExprOps.mono (fun _ hf => hf.elim) _ h0
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun ρ hp _ => ?_) (fun ρ _ _ => ?_)
  · rw [exprFitsW_pureifyExpr]; rcases ρ with _ | ⟨⟨tr, _, _⟩, _⟩
    simp only [listNthOptB, trE_sentB, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get,
      foldr_one_add_zero, true_and, and_true, hFle q (by omega), hFle 0 (by omega), hFle 1 (by omega)]
    exact ⟨fun _ _ _ => hFle _ (by have := List.length_take_le q tr.2.2.2.1; simp only [List.length_drop]; omega),
      fun _ _ _ => by split <;> trivial⟩
  · intro x hx; rcases ρ with _ | ⟨⟨tr, _, _⟩, _⟩
    simp only [listNthOptB, trE_sentB, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at hx
    rcases foldr_snd_mem _ (fun _ _ => by dsimp only; split <;> simp) _ _ x hx with h | h
    · exact hp.2.2.2.1.2 x (List.mem_of_mem_take h)
    · cases h
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]

omit [DecidableEq Pt] [Zero Pt] in
private theorem arg_min_keok (k : ℕ) (hℓ : ℓ < 10 ^ 6) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := [kemSentEntryT ℓ Pt, stepT ℓ Pt])
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd (envTl ρ)).1 ∧
        Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd ρ))
      (.pair (pGet (trE_st (.fst .v1)) (.fst (.snd .v1))) (.pair (.fst (.fst .v0)) (b64Take48ToB32E EMB (.snd (.fst .v0)))) :
        AE [kemSentEntryT ℓ Pt, stepT ℓ Pt] (AtomicSpqrKemOp.dom ℓ Pt .spqrBraidRecv))
      (fun _ x => bLen ℓ Pt x.1 ≤ 18 * ℓ + 2 ^ 21 ∧ bLen ℓ Pt x.2.2 ≤ 865) (dlArgC ℓ) := by
  have hSuf := b64Take48_pb (MP := MP) (hWin := hWin)
    (P := fun ρ : Env [kemSentEntryT ℓ Pt, stepT ℓ Pt] =>
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd (envTl ρ)).1 ∧
      Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd ρ))
    hℓ (.snd (.fst .v0)) (PureBnd.zw hWin _ rfl) (fun (.cons _ _) h => h.2.1.2.2)
  exact ((PureBnd.pair (PureBnd.zw hWin _ rfl) (PureBnd.pair (PureBnd.zw hWin _ rfl) hSuf)).mono
    (by bound_solve [dlArgC])).toKEOK_post
    (Q := fun _ (x : (AtomicSpqrKemOp.dom ℓ Pt .spqrBraidRecv).denote) => bLen ℓ Pt x.1 ≤ 18 * ℓ + 2 ^ 21 ∧ bLen ℓ Pt x.2.2 ≤ 865)
    fun | .cons ⟨⟨_, suf⟩, _⟩ (.cons ⟨tr, qB, _⟩ _), h => ⟨by
      dsimp only [pGet, trE_st, Expr.eval, Expr.v0, Expr.v1, Env.get, envHd, envTl]
      cases qB <;> [exact h.1.2.2.1.1.2; exact h.1.2.2.1.2.2], by
      dsimp only [bLen, b64Take48ToB32E, e2eEmbed, Expr.eval, Expr.v0, Expr.v1, Env.get,
        CompRegimeKindV2Core.KAOp, atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
        _root_.ReductionDsl.Ops.sum, Sum.elim, _root_.ReductionDsl.atomicPureOps]
      change (aEnc ℓ Pt (.bytes 32) ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3)).length ≤ 865
      rw [aEnc_bytes_length, List.length_drop]
      have : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length ≤ 96 := List.length_take_le _ _
      omega⟩

omit [DecidableEq Pt] in
private theorem kemOnDeliverPost_keok (Bq : ℕ) (_hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hℓ : ℓ < 10 ^ 6) (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (dlBraidW ℓ + 2 ^ 21) Bq)
    (k q : ℕ) (hcap : cap ≤ 2 ^ 17) (hFq : Fits w (q + k + 2 ^ 33))
    (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (qBE : AE Γ .bool) (jOptE : AE Γ (.opt .nat)) (rrOptE : AE Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : AE Γ (kemTrackT ℓ Pt)) (Bin : ℕ)
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair qBE (.pair jOptE (.pair rrOptE trE)))
      (fun _ x => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 x.2.2.2) Bin) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (kemOnDeliverPostAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        q qBE jOptE rrOptE trE) (fun _ _ => True) (Bin + dlPostB ℓ q Bq) := by
  unfold kemOnDeliverPostAtomicE kemOnDeliverPostE
  refine KEOK.letE hin ?_
  refine KEOK.mono (KEOK.caseOpt (Be := 0) (Bbody := dlPostB ℓ q Bq) (Qe := fun _ _ => True)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial) ?_) (by omega)
  refine KEOK.mono (KEOK.caseSum (Be := 0) (Bbody := dlPostB ℓ q Bq) (Qe := fun _ _ => True)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial) ?_) (by omega)
  refine KEOK.mono (KEOK.caseOpt (Be := 0) (Bbody := dlPostB ℓ q Bq) (Qe := fun _ _ => True)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial) ?_) (by omega)
  unfold stepKemFailDeliverE; dsimp only
  refine KEOK.mono (KEOK.letE (Ba := 0) (Bb := dlPostB ℓ q Bq) (a := stepT ℓ Pt)
    (Qa := fun _ (x : (stepT ℓ Pt).denote) => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 x.1)
    (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons _ (.cons _ _)))) h => h.1.1.1.2) ?_) (by omega)
  refine KEOK.mono (KEOK.caseOpt (Be := 0) (Bbody := dlPostB ℓ q Bq)
    (keok_wk1 (nth_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc) (Q_dom := Q_dom) k q hFq)
      (Q' := fun _ o => ∀ x, o = some x → Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) x)
      (fun _ _ h => h.2) (fun _ _ _ h => h)) (KEOK.struct _ rfl fun _ _ => trivial) ?_) (by omega)
  have : Inhabited Pt := ⟨0⟩
  refine KEOK.mono (KEOK.caseOpt (Be := dlArgC ℓ + Bq) (Bbody := dlRebC ℓ)
    (KEOK.snd (KEOK.snd (KEOK.spqrTabledD hWin hℓ (by omega) .spqrBraidRecv hQry _ (Q := fun _ _ => True)
      (keok_wk2 (arg_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc) (Q_dom := Q_dom) k hℓ)
        (Q' := fun _ x => bLen ℓ Pt x.1 ≤ 18 * ℓ + 2 ^ 21 ∧ bLen ℓ Pt x.2.2 ≤ 865)
        (fun _ _ _ h => ⟨h.1.2, h.2 _ rfl⟩) (fun _ _ _ _ h => h))
      (fun _ x _ hx => by have := dlBraidRecv_toQ_len S ℓ w Pt MP hWin x; unfold dlBraidW; omega)
      (fun _ _ _ _ _ _ => trivial)))) (KEOK.struct _ rfl fun _ _ => trivial)
    (keok_wk3 (reb_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc) (Q_dom := Q_dom) k hℓ)
      (fun _ _ _ _ h => ⟨h.1.1.2, h.1.2 _ rfl⟩) (fun _ _ _ _ _ h => h)))
    (by unfold dlPostB; omega)

end Leaves
end S_DlPostTrKEOK

section S_DlArmCloseKCOK
theorem dlArmKCOK3_close {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hℓ : ℓ < 10 ^ 6) (Bdr : ℕ → ℕ) (Bq : ℕ)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (dlBraidW ℓ + 2 ^ 21) Bq) :
    DlArmKCOK3 S ℓ Pt MP w hWin cap qc Q_dom (dlArmB w Bdr (fun q => dlPostB ℓ q Bq)) := by
  intro K u k_sh q Wc hcap huK hk_sh hu144 hFq hF Γ P gsE shE argE Bin hin
  have hFc : Fits w (16 * w * (Wc + 64)) := by bound_solve [Fits]
  unfold haltedDrDlArmC
  refine kLe (KCOK.bind (KCOK.ret hin) ?_)
    (B := Bin + (q * (dlCBw w (2 * ℓ + 130000) + 100) +
      ((0 + (q * dlCBw w (2 * ℓ + 130000) + Bdr Wc + 6)) + (0 + (0 + ((0 + dlPostB ℓ q Bq) + 0))))))
    (by dsimp only [dlArmB]; omega)
  have hfr := findRev_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc) (Q_dom := Q_dom) K q Wc hPt hFq hF
  refine KCOK.bind (Qa := fun _ _ => True) (KCOK.ret ?_) ?_
  · refine KEOK.renExpr (Γ := [dlTripT ℓ Pt]) (Δ := dlTripT ℓ Pt :: Γ) (fun v => wk1 v) hfr
      (P' := fun ρ' => P (envTl ρ') ∧ (ArmShpIn3 ℓ K u k_sh (envHd ρ').1 (envHd ρ').2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ').2.2.2).length ≤ Wc ∧ GsTransWF ℓ (envHd ρ').1))
      (Q' := fun _ _ => True) fun (.cons x _) ⟨_, ⟨⟨hgs, _⟩, ⟨hsh, hwf⟩⟩, hc, _⟩ hρ' =>
        ⟨.cons x .nil, ⟨hgs, sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ hk_sh) hsh, hwf, hc⟩,
          ⟨hρ'.1, trivial⟩, (fun _ v => by cases v with | zero => rfl | succ v => exact nomatch v), fun _ _ => trivial⟩
  refine KCOK.bind (Qa := fun _ _ => True)
    (runLiftedDlCore_kcok K u q Wc (2 * ℓ + 2 ^ 22) (2 * ℓ + 130000) Bdr hPt huK hFq hu144 hFc (dlGateOK_of_fits w Wc hF) hDr (B0 := 0)
      (KEOK.struct _ rfl fun | .cons _ (.cons _ _), ⟨⟨_, ⟨⟨hgs, hwfw⟩, _⟩, hc, hT⟩, _⟩ => ⟨hgs, hwfw, hc, hT⟩)) ?_
  exact kTriv (KCOK.ret (KEOK.pair keT (KEOK.pair keT
    (KEOK.pair (kemOnDeliverPost_keok Bq hPt hℓ hQry K q hcap hFq _ _ _ _ _ _ 0 (KEOK.struct _ rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, ⟨_, ⟨hsh, _⟩⟩, _, _⟩, _⟩, _⟩ =>
        (sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ hk_sh) hsh).1)) keT)))) le_rfl

theorem dlPostB_le {ℓ q Bq : ℕ} (hℓ : ℓ ≤ 999999) : dlPostB ℓ q Bq ≤ 7658284800 + Bq := by
  unfold dlPostB dlArgC dlRebC; omega
end S_DlArmCloseKCOK

section S_DrReceiveKCOK
@[expose] def BqBraid17 (ℓ W : ℕ) : ℕ := 54 * W + 3400 * ℓ + 10602166033

theorem spqrQryOK_braidRecv_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    ∀ W : ℕ, SpqrQryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) .spqrBraidRecv (W + 2 ^ 21) (BqBraid17 ℓ W) :=
  fun _ x hx => xq17_io_54_le (hWin := hWin) (spqrAOp ℓ MP .spqrBraidRecv) (spqrAOp_tabled S ℓ Pt MP .spqrBraidRecv) rfl
    (xqOpK_spqrBraidRecv ℓ) (by bound_solve [BqBraid17]) x hx

private def BqMac17 (ℓ W : ℕ) : ℕ := 54 * W + 3400 * ℓ + 12573457
private def BqDec17 (ℓ W : ℕ) : ℕ := 54 * W + 3400 * ℓ + 2107578

@[expose] def drReceiveBudget17 (ℓ W : ℕ) : ℕ := 201 * W + 10264 * ℓ + 136169165324

private theorem spqrRecvQry_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    SpqrRecvQry S ℓ w Pt MP hWin (QC17 S ℓ Pt MP w hWin) (fun _ _ => True)
      598900000 351960000 19081100000 877296 330222000 (BqBraid17 ℓ) :=
  ⟨fun x hx => ⟨xq17_spqrNegotiateInit_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) x hx, trivial⟩,
   fun x hx => ⟨xq17_spqrChainFromVn_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP .spqrChainFromVn) x hx, trivial⟩,
   fun x hx => ⟨xq17_spqrChainAddEpoch_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP .spqrChainAddEpoch) x hx, trivial⟩,
   fun x hx => ⟨xq17_spqrChainNextKey_sharp_1024 S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP .spqrChainNextKey) x hx, trivial⟩,
   fun x hx => ⟨xq17_spqrChainNextKey_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP .spqrChainNextKey) x hx, trivial⟩,
   spqrQryOK_braidRecv_xq17 S ℓ w Pt MP hWin⟩

private theorem drSymQry_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    DrSymQry S ℓ w Pt MP hWin (QC17 S ℓ Pt MP w hWin) (fun _ _ => True)
      12000000 12000000 839296 12000000 (BqMac17 ℓ) (BqDec17 ℓ) :=
  ⟨fun x hx => ⟨xq17_static_cap_le (symAOp ℓ MP .sessionRootCreateChain) (symAOp_tabled S ℓ Pt MP _) rfl rfl (C := 1024) (R := 2 ^ 17) le_rfl le_rfl (by bound_solve) x hx, trivial⟩,
   fun x hx => ⟨xq17_static_cap_le (symAOp ℓ MP .sessionKeyPairGen) (symAOp_tabled S ℓ Pt MP _) rfl rfl (C := 1024) (R := 2 ^ 17) (N := 1024) le_rfl le_rfl (by bound_solve) x (hx.trans (by decide)), trivial⟩,
   fun x hx => ⟨xq17_chainStep_sharp_1024 S ℓ w Pt MP hWin (symAOp_tabled S ℓ Pt MP .chainStep) x hx, trivial⟩,
   fun x hx => ⟨xq17_static_cap_le (symAOp ℓ MP .deriveMsgKeys) (symAOp_tabled S ℓ Pt MP _) rfl rfl (C := 1024) (R := 2 ^ 17) (N := 1024) le_rfl le_rfl (by bound_solve) x (hx.trans (by decide)), trivial⟩,
   fun _ x hx => xq17_io_54_le (symAOp ℓ MP .signalMsgVerifyMac) (symAOp_tabled S ℓ Pt MP _) rfl (xqOpK_signalMsgVerifyMac ℓ) (by bound_solve [BqMac17]) x hx,
   fun _ x hx => xq17_io_54_le (symAOp ℓ MP .aes256CbcDec) (symAOp_tabled S ℓ Pt MP _) rfl (xqOpK_aes256CbcDec ℓ) (by bound_solve [BqDec17]) x hx⟩

theorem drReceiveKCOK_xq17 (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 30) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hSpqr : SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)) :
    DrReceiveKCOK S ℓ w cap Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) (drReceiveBudget17 ℓ) := by
  have hℓ6 : ℓ < 10 ^ 6 := by omega
  obtain ⟨hRoot, hKpg, hCs, hDmk, hMac, hDec⟩ := drSymQry_xq17 S ℓ w Pt MP hWin
  intro epMax W_c hepFit1 hep144 hWFit Γ P e Be he
  have hepFit : Fits w epMax := by bound_solve [Fits]
  have hep144_0 : epMax ≤ 2 ^ 144 := by bound_solve
  let Bspqr := spqrRecvBudget 598900000 351960000 19081100000 877296 330222000 (BqBraid17 ℓ) W_c
  let Bpre := drGlueSlope * W_c + 64 * ℓ + drGhostSplitK + drPrePureK
  let Bset := 2 * 12000000 + 12000000 + drSetupPureK
  let Bcons := 25001 * 839296 + drConsumePureK
  let Bfin := 12000000 + BqMac17 ℓ W_c + BqDec17 ℓ W_c + drGhostJoinK + drFinishPureK
  let tIn : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.GhostStT (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)
  let tPreE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.IdKey (drRecvMsgT ℓ))
  let tSetE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) := .prod (drRatchetMidT ℓ) (drChainActiveT ℓ)
  let tConsE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32) (.list CryptoVerification.E2E.Costed.drRecvChainT)
  let tPqE : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) := .prod (CryptoVerification.E2E.Costed.B 32) (.opt CryptoVerification.E2E.Costed.BV256)
  dsimp only [drReceiveC, drHooks, spqrDslHooks, liftDrC, liftE2ECoinComp]
  refine KCOK.mono (KCOK.bind (Bc := Be) (Bk := Bpre + (Bset + (Bcons + (0 + ((0 + Bspqr) + (0 + Bfin)))))) (KCOK.ret he) ?_) (by
    dsimp only [Bspqr, Bpre, Bset, Bcons, Bfin]
    bound_solve [drReceiveBudget17, spqrRecvBudget, spqrRecvConstK, spqrRecvJoinK, spqrRecvGlueK,
      spqrRecvResA, spqrRecvAddA, spqrRecvCrkA, spqrRecvPrepA, spqrRecvSlope, BqBraid17, BqMac17,
      BqDec17, drGlueSlope, drGhostSplitK, drGhostJoinK, drPrePureK, drSetupPureK, drConsumePureK, drFinishPureK])
  refine KCOK.caseOpt (a := liftTy (Pt := Pt) tPreE)
    (Qe := fun _ y => ∀ pre, y = some pre →
      Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) pre.1 ∧ bLen ℓ Pt pre.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt pre.2.2.2.2.2 ≤ W_c)
    (Be := Bpre) (Bbody := Bset + (Bcons + (0 + ((0 + Bspqr) + (0 + Bfin)))))
    (KEOK.mono (drRecvPre_keok hepFit hep144_0 hWFit (Γ := tIn :: Γ) (.fst .v0) (.fst (.snd .v0)) (Bg := 0) (Bc := 0)
        (KEOK.struct _ rfl fun (.cons ⟨_, _⟩ _) h => h.2.1) (KEOK.struct _ rfl fun (.cons ⟨_, _, _⟩ _) h => h.2.2)) (by dsimp only [Bpre]; omega))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h)) ?_
  refine KCOK.caseOpt (a := liftTy (Pt := Pt) tSetE)
    (Qe := fun _ y => ∀ s, y = some s → DrMidWFK ℓ Pt (epMax + 1) s.1 ∧ s.2.2.length ≤ 2000)
    (Be := Bset) (Bbody := Bcons + (0 + ((0 + Bspqr) + (0 + Bfin))))
    (KEOK.mono (drRecvChainSetup_keok hℓ6 hcap hepFit1 hRoot hKpg (Γ := tPreE :: tIn :: Γ)
        (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd .v1)) (Bp := 0) (Bth := 0) (Brc := 0)
        (KEOK.struct _ rfl fun (.cons pre _) h => (h.2 pre rfl).1) keT keT) (by dsimp only [Bset]; omega))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h)) ?_
  refine KCOK.bind (a := liftTy (Pt := Pt) (drRecvConsumeOutT ℓ))
    (Qa := fun _ y => ∀ (p : (liftTy (Pt := Pt) tConsE).denote), y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
    (Bc := Bcons) (Bk := 0 + ((0 + Bspqr) + (0 + Bfin)))
    (KCOK.mono (drRecvConsume_kcok hℓ6 hcap hCs (Γ := tSetE :: tPreE :: tIn :: Γ)
        (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd (.fst .v0))))) (.snd .v0)
        (Bth := 0) (Bctr := 0) (Brcs := 0) (Bact := 0) keT keT
        (KEOK.struct _ rfl fun (.cons s _) h => (h.2 s rfl).1.1) (KEOK.struct _ rfl fun (.cons s _) h => (h.2 s rfl).2))
      (by dsimp only [Bcons]; omega)) ?_
  refine KCOK.caseOpt (a := liftTy (Pt := Pt) tConsE)
    (Qe := fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
    (Be := 0) (Bbody := (0 + Bspqr) + (0 + Bfin)) (KEOK.struct _ rfl fun (.cons _ _) h => h.2)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h)) ?_
  refine KCOK.bind (a := liftTy (Pt := Pt) (.opt tPqE))
    (Qa := fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (_root_.ReductionDsl.B 32) (.opt _root_.ReductionDsl.BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
    (Bc := 0 + Bspqr) (Bk := 0 + Bfin)
    (hSpqr hℓ6 hcap hPt 598900000 351960000 19081100000 877296 330222000 (BqBraid17 ℓ) (spqrRecvQry_xq17 S ℓ w Pt MP hWin) W_c hWFit
      (tConsE :: drRecvConsumeOutT ℓ :: tSetE :: tPreE :: tIn :: Γ) _
      (.pair (gpPqSt (.fst .v3)) (.snd (.snd (.snd (.snd (.snd .v3)))))) 0
      (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons _ (.cons pre _)))) h => by
        have hpre := h.1.1.1.2 pre rfl
        dsimp only [gpPqSt, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get]
        exact ⟨hpre.1.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2⟩)) ?_
  refine KCOK.caseOpt (a := liftTy (Pt := Pt) tPqE)
    (Qe := fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (_root_.ReductionDsl.B 32) (.opt _root_.ReductionDsl.BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
    (Be := 0) (Bbody := Bfin) (KEOK.struct _ rfl fun (.cons _ _) h => h.2)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h)) ?_
  exact KCOK.ret (KEOK.mono
    (drRecvFinish_keok hℓ6 hcap hep144 hDmk (hMac W_c) (hDec W_c)
      (Γ := tPqE :: .opt tPqE :: tConsE :: drRecvConsumeOutT ℓ :: tSetE :: tPreE :: tIn :: Γ)
      (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) .v2 .v0
      (Bc := 0) (Bp := 0) (Brem := 0) (Bctr := 0) (Bct := 0) (Bmid := 0) (Bcons := 0) (Bpq := 0)
      (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons ⟨_, _, _⟩ _)))))), h => h.1.1.1.1.1.1.2.2)
      (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons pre _))))), h => (h.1.1.1.1.1.2 pre rfl).1)
      keT keT
      (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons pre _))))), h => (h.1.1.1.1.1.2 pre rfl).2.1)
      (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons s _)))), h => (h.1.1.1.1.2 s rfl).1)
      (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons co _)), h => h.1.1.2 co rfl)
      (KEOK.struct _ rfl fun | .cons _ _, h => h.2.1))
    (by dsimp only [Bfin]; omega))
end S_DrReceiveKCOK

section S_RecvTailKCOK
@[expose] def recvTailBudget (BDl : ℕ → ℕ → ℕ → ℕ) (BIj : ℕ → ℕ → ℕ → ℕ → ℕ) (BCr : ℕ → ℕ → ℕ) (ℓ q qep Wc : ℕ) : ℕ :=
  max (BDl ℓ q Wc) (max (BIj ℓ q qep Wc) (BCr ℓ q))

@[expose] def BqRk17 (ℓ Wc : ℕ) : ℕ := 54 * Wc + 3400 * ℓ + 12355729
@[expose] def ijArmBudget17 (ℓ q _qep Wc : ℕ) : ℕ := q * dlCB (2 * ℓ + 130000) + BqRk17 ℓ Wc + 6 + drReceiveBudget17 ℓ Wc
@[expose] def crArmBudget17 (_ℓ q : ℕ) : ℕ := 27200 * (75 * q + 1000)

theorem ijArmBudget17_eq (ℓ q qep Wc : ℕ) :
    ijArmBudget17 ℓ q qep Wc = q * dlCB (2 * ℓ + 130000) + 255 * Wc + 13664 * ℓ + 136181521059 := by
  unfold ijArmBudget17 BqRk17 drReceiveBudget17; omega

theorem recvTailBudget17_close_le {BDl : ℕ → ℕ → ℕ → ℕ} {ℓ q qep Wc : ℕ} (hℓ : ℓ ≤ 999999)
    (hDl : BDl ℓ q Wc ≤ 51000 * (346 * q + 4275000) + 201 * Wc) :
    recvTailBudget BDl ijArmBudget17 crArmBudget17 ℓ q qep Wc ≤ 51000 * (346 * q + 4275000) + 255 * Wc := by
  have hq : q * dlCB (2 * ℓ + 130000) ≤ q * (51000 * 82) :=
    Nat.mul_le_mul_left q (gsTransWF_cost_regimeA ℓ (by omega))
  have hIj := ijArmBudget17_eq ℓ q qep Wc; bound_solve [recvTailBudget, crArmBudget17]

private theorem recvTailKCOK3_of_arms {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {BDl : ℕ → ℕ → ℕ → ℕ} {BIj : ℕ → ℕ → ℕ → ℕ → ℕ} {BCr : ℕ → ℕ → ℕ}
    (hDl : DlArmKCOK3 S ℓ Pt MP w hWin cap qc Q_dom BDl)
    (hIj : IjArmKCOK3 S ℓ Pt MP w hWin cap qc Q_dom BIj)
    (hCr : CrArmKCOK3 S ℓ Pt MP w hWin cap qc Q_dom BCr) :
    RecvTailKCOK3 S ℓ Pt MP w hWin cap qc Q_dom (recvTailBudget BDl BIj BCr) := by
  intro K u k_sh q qep Wc hcap huK hk_sh hu144 hFq hFc Γ P gsE shE tailE Bin hin
  have hFq_dl : Fits w (q + K + 2 ^ 33) := by bound_solve [Fits]
  let BR := recvTailBudget BDl BIj BCr ℓ q qep Wc
  unfold haltedDrRecvTailC
  refine kLe (KCOK.bind (Bc := Bin) (Bk := 0 + BR) (KCOK.ret hin) ?_) (by dsimp only [BR]; omega)
  refine KCOK.caseSum_pure (by simp [ExprOps, Expr.v0]) (Qe := fun _ s1 => RecvTailCtLe ℓ Pt Wc s1)
    (Q := fun _ _ => True) (Be := 0) (Bbody := BR)
    (KEOK.struct (B := 0) _ rfl fun | .cons _ _, h => h.2.2.2) ?_ ?_
  · exact kTriv (hDl K u k_sh q Wc hcap huK hk_sh hu144 hFq_dl hFc _ _ (.fst (.fst .v1)) (.snd (.fst .v1)) .v0 0
      (KEOK.struct _ rfl fun | .cons _ (.cons _ _), h => ⟨h.1.2.1, h.2, h.1.2.2.1⟩)) (by bound_solve [BR, recvTailBudget])
  · refine kTriv (KCOK.caseSum_pure (by simp [ExprOps, Expr.v0]) (Qe := fun _ s2 => RecvTailCtLe ℓ Pt Wc (.inr s2))
        (Q := fun _ _ => True) (Be := 0) (Bbody := BR)
        (KEOK.struct (B := 0) _ rfl fun | .cons _ _, h => h.2) ?_ ?_) (by omega)
    · exact kTriv (hIj K u k_sh q qep Wc hcap huK hk_sh hu144 hFq hFc _ _ (.fst (.fst .v2)) (.snd (.fst .v2)) .v0 0
        (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ _)), h => ⟨h.1.1.2.1, h.2, h.1.1.2.2.1⟩)) (by bound_solve [BR, recvTailBudget])
    · exact kTriv (hCr K u k_sh q hcap hFq_dl _ _ (.fst (.fst .v2)) (.snd (.fst .v2)) .v0 0
        (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ _)), h => h.1.1.2.1)) (by bound_solve [BR, recvTailBudget])

theorem recvTailKCOK3_xq17_of_dl (S : Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [DecidableEq Pt] [Inhabited Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hWin : RAMWordWindow w) (cap : ℕ) (hℓ : ℓ ≤ 999999) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {BDl : ℕ → ℕ → ℕ → ℕ}
    (hDl : DlArmKCOK3 S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) BDl)
    (hSpqr : SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)) :
    RecvTailKCOK3 S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (recvTailBudget BDl ijArmBudget17 crArmBudget17) := by
  refine recvTailKCOK3_of_arms hDl ?_ (crArmKCOK3_of_hPt hPt)
  intro K u k_sh q qep Wc hcap huK hk_sh hu144 hFq hFc Γ P gsE shE argE Bin hin
  have hDr := drReceiveKCOK_xq17 S ℓ w cap Pt MP hWin hℓ (by bound_solve) hPt hSpqr
  refine ijArmKCOK3_of (drReceiveBudget17 ℓ) (BqRk17 ℓ) (by omega) (fun Wc' x hx => ?_)
    hPt hDr K u k_sh q qep Wc hcap huK hk_sh hu144 hFq hFc Γ P gsE shE argE Bin hin
  let opRk : (AO ℓ MP).Op := .inl (.inr .checkRatchetKeyOnCurve)
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w opRk (rk_isSome (S := S) MP) rfl x)
  have hp := congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.curve .checkRatchetKeyOnCurve)) (sessDomTy ℓ Pt (.curve .checkRatchetKeyOnCurve)) rfl x)
  have ht := sessOpTagBits_len_le (.curve .checkRatchetKeyOnCurve) rfl
  have hlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨opRk, rk_isSome (S := S) MP⟩)) x)).length ≤ Wc' + 64 := by
    have hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨opRk, rk_isSome (S := S) MP⟩)) x)).length =
        ([false, true] ++ sessOpTagBits (.curve .checkRatchetKeyOnCurve)).length + (aEnc ℓ Pt (.bytes 32) x).length :=
      hb.symm.trans (hp.trans List.length_append)
    rw [List.length_append] at hq; bound_solve
  exact xq17_io_54_le (hWin := hWin) opRk (rk_isSome (S := S) MP) rfl (xqOpK_checkRatchetKeyOnCurve ℓ)
    (by bound_solve [BqRk17]) x hlen
end S_RecvTailKCOK

abbrev spqrQryOK_negInit_xq17_sharp := @CompRegimeKindV2Core.spqrQryOK_negInit_xq17_sharp
abbrev spqrRecvKCOK := @CompRegimeKindV2Core.spqrRecvKCOK

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms
