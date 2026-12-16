/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`e2eSamIfNec512C`, `e2eStepACoinSamplers` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSim
-- proof-setup: allow-public-import (`e2eGsTy`, `e2eSafeChE`, `e2eRecordE`, `e2eGsB` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
-- proof-setup: allow-public-import (`drRatchetMidT`, `drRecvPreE`, `drRecvChainSetupE`, `drRecvConsumeC`, `drRecvFinishE` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
-- proof-setup: allow-public-import (`liftE2EExpr` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`drTrSendStageC`, `drChSendStageC`, `drSendStageCallC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
-- proof-setup: allow-public-import (`liftCtx`, `liftVar` in exported statements)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`e2eEmbed`, `honestExchangeFailsC` in exported statements)
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
-- proof-setup: allow-public-import (`e2eOpGuardCap` in exported `KEOK.symTabledD`)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`drIe`, `drOO`, `liftDrC`, `bLen`, `DrSendKCOK`, `FinishSendKCOK`, `ChArmKCOK`, `Fix1275KCOK`, `NextCandKCOK`, `SpqrQryOK`)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
-- proof-setup: allow-public-import (`drRcShpK`, `DrMidWFK` reused in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
-- proof-setup: allow-public-import (`gsShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp
-- proof-setup: allow-public-import (`PureBnd` in exported hook lemmas)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core
-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`envHd`, `envTl` in exported statements)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
-- proof-setup: allow-public-import (`ofCapAndNat` in exported `KEOK.symTabledD`)
public import Computational.Proofs.WordRAM.Session.SessLiftSOK
-- proof-setup: allow-public-import (`GhostSnapWFW`, `ghostSnapPartsShpW` in exported signatures)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.Auto.Analyzer
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import ProofLib.Solvers

/-!
# Unified V2 DR, Stage, Ch-Arm, & TR-Arm Certificates (`CompRegimeKindV2Arms`)

Untrusted, proofs only (`std3` axioms, `0` option raises). Consolidates
`HaltedKindV2Dr` and `HaltedKindV2Tr` into one compact arm-certificate module.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Arms

open _root_.CryptoGames.SM (boolEq healedByE leN orE pGet pSet posEpoch posEq posIdx posSender)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSpqrKemOp AtomicSymOp B BV256 BV512 Comp Env Expr Ops
  PK Ty U32 Var atomicE2EOps atomicPureOps atomicSig bits drRecvChainT ghostPartsT)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoGames.LibsignalSession (IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed renaming
  B → cB, BV256 → cBV256, BV512 → cBV512, U32 → cU32, PK → cPK, IdKey → cIdKey,
  PlainT → cPlainT, GhostStT → cGhostStT, ghostPartsT → cGhostPartsT,
  drRecvChainT → cDrRecvChainT, drSenderChainT → cDrSenderChainT
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open Computational.Proofs.E2E.Dsl.DrSessionSim (e2eSamIfNec512C e2eStepACoinSamplers)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eCompContainsE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt
  e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecordE
  e2eSafeChE e2eSendOKE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC drop1BE expectedAddrsE
  findChainWithIdx5E getDZero5E gpCEps gpEp gpIsB gpLocId gpMk gpRcs gpRemId gpVer optBytes32LitE
  pushEvict5E replaceFirstChain5E sessionVersionEffE takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drRecvAfterAdvE
  drRecvChainSetupE drRecvConsumeC drRecvDhStepE drRecvFinishE drRecvPreE drRecvTakeSkippedE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy emptyTargetE2EIface
  liftE2ECoinComp liftE2EExpr liftE2EExpr_cost liftE2EOp liftPureOp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (chArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drSendStageCallC
  drTrSendStageC e2eChInTy e2eCoinsBadT e2eSendCallInTy e2eSendStageOutTy e2eTrInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renComp renExpr wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed boolEqE
  boolOrE bytes2EqLitE e2eEmbed ekSideIsAE encRandBvE honestExchangeFailsC isHeaderReceivedV1E
  issue1275FixEsC issue1275ScanStepE nextKemCandC swapChunk64StepC swapPairsStep64E trE_c trE_e
  trE_st)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase renaming pGet → kPGet
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (liftIface withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs NatAbs)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel PostTrue
  RelTrue autoExprRel_fst autoExprRel_ite_simple autoExprRel_lt autoExprRel_nat
  autoExprRel_op_hook autoExprRel_pair autoExprRel_snd autoExprRel_var shpBaseAbs)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv AEnv.get_succ AEnv.get_zero EnvSat
  OpHooks Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpCod_adm e2eOpGuardCap
  e2eOpRawExt e2eOpSer isDynAnsE2EOp isNonHmacSessOp isPow8E2EOp layKB layK_sLay_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (ChArmKCOK ChArmKCOK3
  DrSendKCOK FinishSendKCOK Fix1275KCOK KEOK.mono KEOK.not KEOK.pure_aExpr_cost_dep KEOK.struct
  NextCandKCOK SpqrQryOK bLen chArmKCOK_of_stage drIe drOO epMgmt_keok isStruct isStruct_noOps
  liftDrC sat_shpOf sendArmKCOK_of_finishSend shpOf spqrAOp spqrAOp_tabled spqrKTag trInT
  wk1_drSendStageCallC_kcok_of)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (DrMidWFK GsWFW drRcShpK)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK (keok_liftPure_aExpr_dyn
  keok_orE)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (ArmShpIn3 gsShpK trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (liftE2EExpr_renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core (AExpr KACtx KAOp KATy
  KCOK.mono KECtx KEOK.ofStatic_true KEOK.some KEOK.spqrTabledD KETy KindQC KindQDom PureBnd kBij
  kIface kQC17 kRaw kTgt bits_le_of_le_pow fits_of_lt64 fits_opFitsK_of_le40 foldr_inv_len
  isZeroWork keok_of_autoExprOKRel kindBaseAbs mk_static_xq17_le sessOp_toQ_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw
  compPureGateHooks)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.iter_pure KCOK.renComp KCOK.ret KCOK.sample_bv512 KEOK.conseq
  KEOK.ghostStateJoin KEOK.ghostStateSplit KEOK.ite KEOK.renExpr KEOK.signalMsgParse
  isPure_liftE2E liftPureAtomicExpr pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW
  rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.caseOpt KEOK.letE KEOK.pair KEOK.tabledOp kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eKeyIndTargetIfaceR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer prefixedFlatSer_bits
  regQ_ge13 sessDomTy sessDom_noTbl sessOpTagBits tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat sessPureHooks
  sessPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostJoinPartsShpW
  ghostSnapPartsShpW)

local notation "bEnc" => BitCodec.encode
local notation "TR" => (fun _ _ => True)
local notation "kT" => KEOK.struct (Q := TR) (B := 0) _ rfl (fun _ _ => trivial)
local notation "kTm" => KEOK.mono kT (Nat.zero_le _)
local notation "kcT" => KCOK.mono (KCOK.ret kT) (Nat.zero_le _)
local notation "kSt" => KEOK.struct (B := 0) _ rfl

/-! ## §1. Symmetric Op Premises, Shapes, Wire-Length Bounds & `DrSessionSimHooks` -/

abbrev symAOp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (op : AtomicSymOp) : (KAOp ℓ MP).Op :=
  .inr (.inr (.inl op))

theorem symAOp_tabled (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (op : AtomicSymOp) : (kRaw S ℓ Pt MP (symAOp ℓ MP op)).isSome = true := rfl

abbrev symKTag (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) (op : AtomicSymOp) : (kIface S ℓ w Pt MP hWin).Tag :=
  .inl (.inl ⟨symAOp ℓ MP op, symAOp_tabled S ℓ Pt MP op⟩)

section QueryPremises
variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (qc : KindQC S ℓ w Pt MP hWin)
  (Q_dom : KindQDom S ℓ w Pt MP hWin)

@[expose] def SymQryOK (op : AtomicSymOp) (N Bq : ℕ) : Prop :=
  ∀ x : ((kIface S ℓ w Pt MP hWin).dom (symKTag S ℓ Pt MP w hWin op)).denote,
    (bEnc ((kBij S ℓ w Pt MP hWin).toQ (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N →
    qc.XQ (symKTag S ℓ Pt MP w hWin op) x + 6 ≤ Bq ∧ Q_dom (symKTag S ℓ Pt MP w hWin op) x

@[expose] def DrSymQry (BqRoot BqKpg BqCs BqDmk : ℕ) (BqMac BqDec : ℕ → ℕ) : Prop :=
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionRootCreateChain 2048 BqRoot ∧
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionKeyPairGen 1024 BqKpg ∧
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqCs ∧
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqDmk ∧
  (∀ W : ℕ, SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgVerifyMac (W + 4096) (BqMac W)) ∧
  (∀ W : ℕ, SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcDec (W + 1024) (BqDec W))
end QueryPremises

private theorem sat_bv256_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 256) :
    Sat (aEnc ℓ Pt) BV256 (1, 256) v :=
  ⟨le_rfl, by change (bEnc v).length ≤ 256; rw [encode_bv_length]⟩

private theorem sat_u32_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 32) :
    Sat (aEnc ℓ Pt) U32 (1, 32) v :=
  ⟨le_rfl, by change (bEnc v).length ≤ 32; rw [encode_bv_length]⟩

private theorem sat_bv512_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 512) :
    Sat (aEnc ℓ Pt) BV512 (2, 512) v :=
  ⟨le_rfl, by change (bEnc v).length ≤ 512; rw [encode_bv_length]⟩

private theorem sat_pk_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : PublicKey) :
    Sat (aEnc ℓ Pt) PK (2, 256) v :=
  ⟨le_rfl, by change (bEnc v).length ≤ 256; rw [encode_publicKey_length]⟩

private theorem sat_drRc_of_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) (hlen : rc.2.2.length ≤ 2000) :
    Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc :=
  ⟨sat_pk_any rc.1,
   match rc.2.1 with | none => trivial | some ck => ⟨sat_bv256_any ck.1, sat_u32_any ck.2⟩,
   hlen, fun mk _ => ⟨sat_bv256_any mk.1, sat_u32_any mk.2⟩⟩

theorem KEOK.symTabledD {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {qc : KindQC S ℓ w Pt MP hWin} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {Γ : KACtx ℓ Pt} (op : AtomicSymOp) (hnh : isNonHmacE2EOp (symAOp ℓ MP op) = true) {N Bq Ba : ℕ}
    (hQry : SymQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : AExpr ℓ MP Γ ((KAOp ℓ MP).dom (symAOp ℓ MP op))) {P : Env Γ → Prop}
    {Qa : Env Γ → ((KAOp ℓ MP).dom (symAOp ℓ MP op)).denote → Prop}
    {Q : Env Γ → ((KAOp ℓ MP).cod (symAOp ℓ MP op)).denote → Prop}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x →
      (bEnc ((kBij S ℓ w Pt MP hWin).toQ (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (kIface S ℓ w Pt MP hWin).cod (symKTag S ℓ Pt MP w hWin op)
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (symAOp ℓ MP op)) 0 codT) y → Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (symAOp ℓ MP op) a) Q (Ba + Bq) :=
  KEOK.mono (KEOK.tabledOp hWin hℓ hcap (symAOp ℓ MP op) (symAOp_tabled S ℓ Pt MP op) hnh a
    (Ba := Ba) (Bq := Bq) (Bpost := 0) ha (fun ρ x hP hx => hQry x (hqlen ρ x hP hx))
    (fun ρ x y hP _ hx _ _ hsy => ⟨trivial, hQ ρ x y hP hx hsy, le_rfl⟩)) (by omega)

section SymToQ
variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)

theorem toQ_sym_le (op : AtomicSymOp) (hnh : isNonHmacE2EOp (symAOp ℓ MP op) = true)
    (hnhS : isNonHmacSessOp (.sym op) = true) (hflat : tyFlat (sessDomTy ℓ Pt (.sym op)) = true)
    (N : ℕ) (x : ((kIface S ℓ w Pt MP hWin).dom (symKTag S ℓ Pt MP w hWin op)).denote)
    (hdom : (((sessDomTy ℓ Pt (.sym op)).bitCodec (sessDom_noTbl (.sym op))).encode x).length + 22 ≤ N) :
    (bEnc ((kBij S ℓ w Pt MP hWin).toQ (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N :=
  (sessOp_toQ_len_le S ℓ w Pt MP hWin (.sym op) (symAOp ℓ MP op) (symAOp_tabled S ℓ Pt MP op)
    hnh hnhS rfl x ((congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.sym op)) (sessDomTy ℓ Pt (.sym op)) hflat x)).trans
    List.length_append)).trans (by dsimp only [symKTag]; omega)

private abbrev symQLen (op : AtomicSymOp)
    (x : ((kIface S ℓ w Pt MP hWin).dom (symKTag S ℓ Pt MP w hWin op)).denote) : ℕ :=
  (bEnc ((kBij S ℓ w Pt MP hWin).toQ (symKTag S ℓ Pt MP w hWin op) x)).length

private theorem opt_codec_len_le {t : Ty (atomicSig ℓ Pt)} {h : t.NoTbl}
    {N : ℕ} (o : Option t.denote)
    (ho : ∀ x, o = some x → ((t.bitCodec h).encode x).length ≤ N) :
    (((Ty.opt t).bitCodec h).encode o).length ≤ N + 1 := by
  cases o with
  | none => change 1 ≤ N + 1; omega
  | some x => change (true :: (t.bitCodec h).encode x).length ≤ N + 1; have := ho x rfl; simp only [List.length_cons]; omega

private theorem toQ_root_le (x) : symQLen S ℓ w Pt MP hWin .sessionRootCreateChain x ≤ 2048 :=
  toQ_sym_le S ℓ w Pt MP hWin .sessionRootCreateChain rfl rfl rfl 2048 x (by
    let x0 : BitVec 256 × PublicKey × BitVec 256 := x
    change (bEnc x0.1 ++ (bEnc x0.2.1 ++ bEnc x0.2.2)).length + 22 ≤ 2048
    have := encode_bv_length x0.1; have := encode_publicKey_length x0.2.1
    have := encode_bv_length x0.2.2; simp only [List.length_append]; bound_solve)

private theorem toQ_kpg_le (x) : symQLen S ℓ w Pt MP hWin .sessionKeyPairGen x ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .sessionKeyPairGen rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 := x
    change (bEnc x0).length + 22 ≤ 1024; rw [encode_bv_length]; omega)

private theorem toQ_cs_le (x) : symQLen S ℓ w Pt MP hWin .chainStep x ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .chainStep rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 × BitVec 32 := x
    change (bEnc x0.1 ++ bEnc x0.2).length + 22 ≤ 1024
    have := encode_bv_length x0.1; have := encode_bv_length x0.2; simp only [List.length_append]; bound_solve)

private theorem toQ_dmk_le (x) : symQLen S ℓ w Pt MP hWin .deriveMsgKeys x ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .deriveMsgKeys rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 × BitVec 32 × Option (BitVec 256) := x
    have ho := opt_codec_len_le (ℓ := ℓ) (Pt := Pt) (t := BV256) (h := trivial) (N := 256) x0.2.2
      fun k _ => (encode_bv_length k).le
    change (bEnc x0.1 ++ (bEnc x0.2.1 ++
      ((Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt))).bitCodec trivial).encode x0.2.2)).length + 22 ≤ 1024
    have := encode_bv_length x0.1; have := encode_bv_length x0.2.1; simp only [List.length_append]; bound_solve)

private theorem toQ_mac_le (W : ℕ) (x) (hc : bLen ℓ Pt x.1 ≤ W)
    (had : ∀ bs, x.2.1 = some bs → bLen ℓ Pt bs ≤ 1153) :
    symQLen S ℓ w Pt MP hWin .signalMsgVerifyMac x ≤ W + 4096 :=
  toQ_sym_le S ℓ w Pt MP hWin .signalMsgVerifyMac rfl rfl rfl (W + 4096) x (by
    let x0 : Bytes × Option Bytes × IdentityKey × IdentityKey × BitVec 256 := x
    have ho := opt_codec_len_le (ℓ := ℓ) (Pt := Pt) (t := B 32) (h := trivial) (N := 1153) x0.2.1 had
    change (aEnc ℓ Pt (.bytes 32) x0.1 ++
      (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode x0.2.1 ++
      (bEnc x0.2.2.1 ++ (bEnc x0.2.2.2.1 ++ bEnc x0.2.2.2.2)))).length + 22 ≤ W + 4096
    have := encode_identityKey_len x0.2.2.1; have := encode_identityKey_len x0.2.2.2.1
    have := encode_bv_length x0.2.2.2.2
    change (aEnc ℓ Pt (.bytes 32) x0.1).length ≤ W at hc; simp only [List.length_append]; bound_solve)

private theorem toQ_dec_le (W : ℕ) (x) (hct : bLen ℓ Pt x.2.2 ≤ W) :
    symQLen S ℓ w Pt MP hWin .aes256CbcDec x ≤ W + 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .aes256CbcDec rfl rfl rfl (W + 1024) x (by
    let x0 : BitVec 256 × BitVec 128 × Bytes := x
    change (bEnc x0.1 ++ (bEnc x0.2.1 ++ aEnc ℓ Pt (.bytes 32) x0.2.2)).length + 22 ≤ W + 1024
    have := encode_bv_length x0.1; have := encode_bv_length x0.2.1
    change (aEnc ℓ Pt (.bytes 32) x0.2.2).length ≤ W at hct; simp only [List.length_append]; bound_solve)
end SymToQ

section Hooks
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

local notation "PB" => PureBnd ℓ w Pt MP
local notation "LE" => liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
  (decT := MP.sp.decT) (encT := MP.sp.encT)
local notation "dOO" => drOO ℓ MP
local notation "lΓ" => liftCtx (Pt := Pt)
local notation "aE" => aEnc ℓ Pt

theorem eval_optBytes32Lit_le {Γ : KECtx ℓ} (opt : Option Bytes)
    (hopt : ∀ bs ∈ opt, bs.length ≤ 128) (ρ : Env (lΓ Γ)) :
    ∀ bs, (LE (optBytes32LitE opt)).eval ρ = some bs → bLen ℓ Pt bs ≤ 1153 := by
  cases opt with
  | none => intro _ h; cases h
  | some bs0 =>
    intro bs h
    dsimp only [optBytes32LitE, e2ePureOp, liftE2EExpr, liftE2EOp, liftPureOp, castExprTy,
      Expr.eval, atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps, Ops.sum, Sum.elim,
      atomicPureOps, AtomicPureOp.eval] at h
    cases h; have hbs := hopt bs0 rfl; dsimp only [bLen]; rw [aEnc_bytes_length]; bound_solve

private theorem foldr_mem_inv {α β : Type} (f : α → β → β) (z : β) (Q : α → Prop)
    (Inv : ℕ → β → Prop) (hz : Inv 0 z)
    (hstep : ∀ x m acc, Q x → Inv m acc → Inv (m + 1) (f x acc)) :
    ∀ xs : List α, (∀ x ∈ xs, Q x) → Inv xs.length (xs.foldr f z)
  | [], _ => hz
  | x :: xs, hq =>
    hstep x xs.length (xs.foldr f z) (hq x List.mem_cons_self)
      (foldr_mem_inv f z Q Inv hz hstep xs fun y hy => hq y (List.mem_cons_of_mem x hy))

section HooksW
variable (hWin : RAMWordWindow w)
include hWin
local notation "pbZ" => PureBnd.zw hWin _ rfl
local notation "pbS" => PureBnd.ofStatic hWin _ rfl

private theorem fits_of_le_lt {n m K : ℕ} (h1 : n ≤ m) (h2 : m < K) (hK : K < 2 ^ 63) :
    Fits w (n + 1) := fits_of_lt64 hWin (by omega)

theorem pureBnd_optBytes32Lit {Γ : KECtx ℓ}
    {P : Env (lΓ Γ) → Prop} (opt : Option Bytes) (hopt : ∀ bs ∈ opt, bs.length ≤ 128) :
    PB (LE (optBytes32LitE opt)) P 300000 := by
  cases opt with
  | none => unfold optBytes32LitE; dsimp only [liftE2EExpr]; exact (pbZ).mono (by decide)
  | some bs =>
    have hbs := hopt bs rfl
    unfold optBytes32LitE; dsimp only [e2ePureOp, liftE2EExpr, castExprTy]
    exact PureBnd.some ((PureBnd.atomicOp hWin (Bo := 300000) (.bytesLit 32 bs) _ pbZ
      (fun _ _ => fits_of_lt64 hWin (by change (aE (.bytes 32) bs).length < 2 ^ 64; rw [aEnc_bytes_length]; bound_solve))
      (fun _ _ => by change 1 + ((bs.length + 31) / 32 + 1) ≤ 2 ^ 40; bound_solve)
      (fun _ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
        change 1600 * (32 + bs.length) + 1600 * (1 + ((bs.length + 31) / 32 + 1)) ≤ 300000
        bound_solve))).mono (by omega))

private theorem pb_cons_lt {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt} {P : Env Γ → Prop}
    {ex : AExpr ℓ MP Γ t} {el : AExpr ℓ MP Γ (.list t)} {K : ℕ} (hK : K < 2 ^ 63)
    (hlen : ∀ ρ, P ρ → ∃ m < K, (el.eval ρ).length ≤ m)
    (hx : isZeroWork ex = true := by rfl) (hl : isZeroWork el = true := by rfl) :
    PB (.cons ex el) P (0 + 0) :=
  PureBnd.cons (PureBnd.zw hWin _ hx) (PureBnd.zw hWin _ hl) fun ρ hP =>
    let ⟨_, hm, hi⟩ := hlen ρ hP; fits_of_le_lt hWin hi hm hK

private theorem pureBnd_drop1B5 {Γ : KECtx ℓ} {t : KETy ℓ} {P : Env (lΓ Γ) → Prop}
    {xs : Expr dOO Γ (.list t)} {Bxs : ℕ} (hxs : PB (LE xs) P Bxs) :
    PB (LE (drop1BE 5 xs)) P Bxs := by
  unfold drop1BE; dsimp only [liftE2EExpr]
  exact (PureBnd.snd (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide))
    (Inv := fun _ m (acc : List (liftTy (Pt := Pt) t).denote × List (liftTy (Pt := Pt) t).denote) =>
      acc.1.length ≤ m ∧ acc.2.length ≤ m)
    hxs pbZ (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun _ _ m _ _ _ ⟨h1, _⟩ => ⟨Nat.succ_le_succ h1, h1.trans (Nat.le_succ m)⟩)
    (PureBnd.pair (pb_cons_lt hWin (K := 5) (by decide) fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h; exact ⟨m, hm, hi.1⟩) pbZ))).mono (by omega)

private theorem pureBnd_pushEvict5 {Γ : KECtx ℓ} {t : KETy ℓ} {P : Env (lΓ Γ) → Prop}
    {xs : Expr dOO Γ (.list t)} {x : Expr dOO Γ t} {Bxs Bx : ℕ}
    (hxs : PB (LE xs) P Bxs) (hx : PB (LE x) P Bx) :
    PB (LE (pushEvict5E xs x)) P (Bxs + Bx) := by
  unfold pushEvict5E; dsimp only [liftE2EExpr]
  exact (PureBnd.letE (PureBnd.pair hxs hx) (PureBnd.appendL 5 (fits_of_lt64 hWin (by decide))
    (PureBnd.ite pbS pbZ (pureBnd_drop1B5 hWin pbZ))
    (PureBnd.cons pbZ pbZ (fun _ _ => fits_of_lt64 hWin (by change 0 + 1 < 2 ^ 64; decide))))).mono (by omega)

private theorem pureBnd_getDZero5 {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    {cEps : Expr dOO Γ (.list .nat)} {idx : Expr dOO Γ .nat} {Bc Bi : ℕ}
    (hc : PB (LE cEps) P Bc) (hi : PB (LE idx) P Bi) (hi5 : ∀ ρ, P ρ → (LE idx).eval ρ ≤ 5) :
    PB (LE (getDZero5E cEps idx)) P (Bc + Bi) := by
  unfold getDZero5E; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hc hi) (PureBnd.ite pbS
    (PureBnd.snd (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide)) (Inv := fun _ _ _ => True)
      (PureBnd.take (PureBnd.add pbZ pbS fun (.cons ⟨fst, i⟩ ρ0) ⟨hP, hEq⟩ => by
        have h5 : i ≤ 5 := by change (fst, i) = ((LE cEps).eval ρ0, (LE idx).eval ρ0) at hEq; cases hEq; exact hi5 ρ0 hP
        exact fits_of_lt64 hWin (lt_of_le_of_lt (Nat.add_le_add_right h5 1) (by decide : 5 + 1 < 2 ^ 64))) pbZ)
      pbZ (fun _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) pbZ)) pbZ)).mono (by omega)

private theorem pureBnd_findChainWithIdx5 {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    {rcs : Expr dOO Γ (.list cDrRecvChainT)} {their : Expr dOO Γ cPK} {Brcs Bth : ℕ}
    (hrcs : PB (LE rcs) P Brcs) (hth : PB (LE their) P Bth) :
    PB (LE (findChainWithIdx5E rcs their)) P (Brcs + Bth + 100000) := by
  unfold findChainWithIdx5E; dsimp only [liftE2EExpr]
  exact (PureBnd.letE (PureBnd.pair hrcs hth)
    (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide))
      (Inv := fun _ m (acc : ℕ × Option (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) => acc.1 ≤ m)
      pbZ pbZ (fun _ _ => le_rfl)
      (fun _ _ _ _ _ _ hacc => by dsimp only [Expr.eval, Env.get]; split; exact Nat.zero_le _; exact Nat.succ_le_succ hacc)
      (PureBnd.ite pbS pbZ (PureBnd.pair (PureBnd.add pbZ pbS fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h; exact fits_of_le_lt hWin hi hm (by decide)) pbZ)))).mono (by omega)

private theorem pureBnd_replaceFirstChain5 {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    {rcs : Expr dOO Γ (.list cDrRecvChainT)} {their : Expr dOO Γ cPK}
    {newRc : Expr dOO Γ cDrRecvChainT} {Brcs Bth Bnew : ℕ}
    (hrcs : PB (LE rcs) P Brcs) (hth : PB (LE their) P Bth) (hnew : PB (LE newRc) P Bnew) :
    PB (LE (replaceFirstChain5E rcs their newRc)) P (Brcs + Bth + Bnew + 100000) := by
  unfold replaceFirstChain5E; dsimp only [liftE2EExpr]
  exact (PureBnd.letE (PureBnd.pair hrcs (PureBnd.pair hth hnew))
    (PureBnd.snd (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide))
      (Inv := fun _ m (acc : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote ×
          List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) => acc.1.length ≤ m ∧ acc.2.length ≤ m)
      pbZ pbZ (fun _ _ => ⟨le_rfl, le_rfl⟩)
      (fun _ _ _ _ _ _ ⟨h1, h2⟩ => by
        dsimp only [Expr.eval, Env.get]; refine ⟨Nat.succ_le_succ h1, ?_⟩
        split; exact Nat.succ_le_succ h1; exact Nat.succ_le_succ h2)
      (PureBnd.pair (pb_cons_lt hWin (K := 5) (by decide) fun ρ h => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h; exact ⟨m, hm, hi.1⟩)
        (PureBnd.ite pbS (pb_cons_lt hWin (K := 5) (by decide) fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h; exact ⟨m, hm, hi.1⟩)
          (pb_cons_lt hWin (K := 5) (by decide) fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h; exact ⟨m, hm, hi.2⟩)))))).mono (by omega)

private theorem pureBnd_takeSkippedFromList {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    {mks : Expr dOO Γ (.list (.prod cBV256 cU32))} {targetCtr : Expr dOO Γ cU32}
    {Bmks Bctr : ℕ} (hmks : PB (LE mks) P Bmks) (hctr : PB (LE targetCtr) P Bctr) :
    PB (LE (takeSkippedFromListE mks targetCtr)) P (Bmks + Bctr + 40000000) := by
  unfold takeSkippedFromListE; dsimp only [liftE2EExpr]
  exact (PureBnd.letE (PureBnd.pair hmks hctr) (PureBnd.letE
    (PureBnd.foldrB_inv 2000 (fits_of_lt64 hWin (by decide))
      (Inv := fun _ m (acc : Option (BitVec 256 × BitVec 32) ×
          List (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32)) =>
        acc.2.1.length ≤ m ∧ acc.2.2.length ≤ m)
      pbZ pbZ (fun _ _ => ⟨le_rfl, le_rfl⟩)
      (fun _ _ m _ _ _ ⟨h1, h2⟩ => by
        dsimp only [Expr.eval, Env.get]; split
        · exact ⟨Nat.succ_le_succ h1, h1.trans (Nat.le_succ m)⟩
        · exact ⟨Nat.succ_le_succ h1, Nat.succ_le_succ h2⟩)
      (PureBnd.ite pbS
        (PureBnd.pair pbZ (PureBnd.pair (pb_cons_lt hWin (K := 2000) (by decide) fun ρ h => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h; exact ⟨m, hm, hi.1⟩) pbZ))
        (PureBnd.pair pbZ (PureBnd.pair (pb_cons_lt hWin (K := 2000) (by decide) fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h; exact ⟨m, hm, hi.1⟩)
          (pb_cons_lt hWin (K := 2000) (by decide) fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨m, hm, _, hi⟩ := h; exact ⟨m, hm, hi.2⟩))))) pbZ)).mono (by omega)
end HooksW

omit [BitCodec Pt] in
private theorem eval_pushEvict5_inv {Γ : KECtx ℓ} {t : KETy ℓ}
    (xs : Expr dOO Γ (.list t)) (x : Expr dOO Γ t) (Q : (liftTy (Pt := Pt) t).denote → Prop)
    (ρ : Env (lΓ Γ)) (hxs : ∀ z ∈ (LE xs).eval ρ, Q z) (hx : Q ((LE x).eval ρ)) :
    ((LE (pushEvict5E xs x)).eval ρ).length ≤ 5 ∧ ∀ y ∈ (LE (pushEvict5E xs x)).eval ρ, Q y := by
  simp only [pushEvict5E, drop1BE, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, Env.get]
  refine ⟨List.length_take_le 5 _, fun y hy => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hy) with h1 | h2
  · split at h1
    · exact hxs y h1
    · exact (foldr_mem_inv (fun a (acc : List _ × List _) => (a :: acc.1, acc.1)) ([], []) Q
        (fun _ acc => (∀ z ∈ acc.1, Q z) ∧ (∀ z ∈ acc.2, Q z))
        ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        (fun a _ _ ha ⟨h1, _⟩ => ⟨fun z hz => (List.mem_cons.1 hz).elim (· ▸ ha) (h1 z), h1⟩)
        (((LE xs).eval ρ).take 5) (fun z hz => hxs z (List.mem_of_mem_take hz))).2 y h1
  · exact (List.mem_cons.1 h2).elim (· ▸ hx) (fun h => nomatch h)

omit [BitCodec Pt] in
private theorem eval_getDZero5_le {epMax : ℕ} {Γ : KECtx ℓ}
    (cEps : Expr dOO Γ (.list .nat)) (idx : Expr dOO Γ .nat) (ρ : Env (lΓ Γ))
    (hc : ∀ e ∈ (LE cEps).eval ρ, e ≤ epMax) : (LE (getDZero5E cEps idx)).eval ρ ≤ epMax := by
  simp only [getDZero5E, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, Env.get]
  split
  · exact foldr_mem_inv (fun x (acc : Bool × ℕ) => if acc.1 then acc else (true, x)) (false, 0)
      (fun e => e ≤ epMax) (fun _ acc => acc.2 ≤ epMax) (Nat.zero_le _)
      (fun _ _ _ hx hacc => by split <;> assumption)
      (((LE cEps).eval ρ).take ((LE idx).eval ρ + 1) |>.take 5)
      (fun e he => hc e (List.mem_of_mem_take (List.mem_of_mem_take he)))
  · exact Nat.zero_le _

private theorem eval_findChainWithIdx5_inv {Γ : KECtx ℓ}
    (rcs : Expr dOO Γ (.list cDrRecvChainT)) (their : Expr dOO Γ cPK) (ρ : Env (lΓ Γ))
    (hrcs : Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) ((LE rcs).eval ρ)) :
    ((LE (findChainWithIdx5E rcs their)).eval ρ).1 ≤ 5 ∧
    ∀ rc, ((LE (findChainWithIdx5E rcs their)).eval ρ).2 = some rc →
      Sat aE drRecvChainT (drRcShpK ℓ Pt) rc := by
  dsimp only [findChainWithIdx5E, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  have hf := foldr_mem_inv (fun x (acc : ℕ × Option (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
      if (x.1 == (LE their).eval ρ) = true then (0, some x) else (acc.1 + 1, acc.2))
    (0, none) (fun rc => Sat aE drRecvChainT (drRcShpK ℓ Pt) rc)
    (fun m acc => acc.1 ≤ m ∧ ∀ rc, acc.2 = some rc → Sat aE drRecvChainT (drRcShpK ℓ Pt) rc)
    ⟨le_rfl, fun _ h => by cases h⟩
    (fun x _ _ hx ⟨hm, hrc⟩ => by
      split
      · exact ⟨Nat.zero_le _, fun _ h => by cases h; exact hx⟩
      · exact ⟨Nat.succ_le_succ hm, hrc⟩)
    (((LE rcs).eval ρ).take 5) (fun rc hrc => hrcs.2 rc (List.mem_of_mem_take hrc))
  exact ⟨hf.1.trans (List.length_take_le 5 _), hf.2⟩

private theorem eval_replaceFirstChain5_sat {Γ : KECtx ℓ}
    (rcs : Expr dOO Γ (.list cDrRecvChainT)) (their : Expr dOO Γ cPK)
    (newRc : Expr dOO Γ cDrRecvChainT) (ρ : Env (lΓ Γ))
    (hrcs : Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) ((LE rcs).eval ρ))
    (hnew : Sat aE drRecvChainT (drRcShpK ℓ Pt) ((LE newRc).eval ρ)) :
    Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt)
      ((LE (replaceFirstChain5E rcs their newRc)).eval ρ) := by
  dsimp only [replaceFirstChain5E, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  have hf := foldr_mem_inv (fun x (acc : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote ×
        List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
      (x :: acc.1, if (x.1 == (LE their).eval ρ) = true then (LE newRc).eval ρ :: acc.1 else x :: acc.2))
    ([], []) (fun rc => Sat aE drRecvChainT (drRcShpK ℓ Pt) rc)
    (fun m acc => acc.1.length ≤ m ∧ acc.2.length ≤ m ∧
      (∀ rc ∈ acc.1, Sat aE drRecvChainT (drRcShpK ℓ Pt) rc) ∧
      (∀ rc ∈ acc.2, Sat aE drRecvChainT (drRcShpK ℓ Pt) rc))
    ⟨le_rfl, le_rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun x _ _ hx ⟨h1, h2, hq1, hq2⟩ => by
      refine ⟨Nat.succ_le_succ h1, ?_, fun c hc => (List.mem_cons.1 hc).elim (· ▸ hx) (hq1 c), ?_⟩
      · split; exact Nat.succ_le_succ h1; exact Nat.succ_le_succ h2
      · split <;> intro c hc <;> rcases List.mem_cons.1 hc with rfl | hc'
        · exact hnew
        · exact hq1 c hc'
        · exact hx
        · exact hq2 c hc')
    (((LE rcs).eval ρ).take 5) (fun rc hrc => hrcs.2 rc (List.mem_of_mem_take hrc))
  exact ⟨hf.2.1.trans (List.length_take_le 5 _), hf.2.2.2⟩

omit [BitCodec Pt] in
private theorem eval_takeSkippedFromList_len {Γ : KECtx ℓ}
    (mks : Expr dOO Γ (.list (.prod cBV256 cU32))) (targetCtr : Expr dOO Γ cU32) (ρ : Env (lΓ Γ)) :
    ((LE (takeSkippedFromListE mks targetCtr)).eval ρ).2.length ≤ 2000 := by
  dsimp only [takeSkippedFromListE, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  exact (foldr_inv_len (fun (x : BitVec 256 × BitVec 32)
        (acc : Option (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32)) =>
      if (x.2 == (LE targetCtr).eval ρ) = true then (some x, x :: acc.2.1, acc.2.1)
      else (acc.1, x :: acc.2.1, x :: acc.2.2))
    (none, [], []) (fun m acc => acc.2.1.length ≤ m ∧ acc.2.2.length ≤ m) ⟨le_rfl, le_rfl⟩
    (fun _ m _ ⟨h1, h2⟩ => by
      split
      · exact ⟨Nat.succ_le_succ h1, h1.trans (Nat.le_succ m)⟩
      · exact ⟨Nat.succ_le_succ h1, Nat.succ_le_succ h2⟩)
    (((LE mks).eval ρ).take 2000)).2.trans (List.length_take_le 2000 _)
end Hooks

/-! ## §2. `drReceiveC` Stage `KEOK` / `KCOK` Certificates -/

@[expose] def drGlueSlope : ℕ := 23
@[expose] def drGhostSplitK : ℕ := 6800000000
@[expose] def drGhostJoinK : ℕ := 1700000000
@[expose] def drPrePureK : ℕ := 1000000
@[expose] def drSetupPureK : ℕ := 10000000
@[expose] def drConsumePureK : ℕ := 2000000000
@[expose] def drFinishPureK : ℕ := 2000000

section StageProofs
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom
local notation "PB" => PureBnd ℓ w Pt MP
local notation "LE" => liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
  (decT := MP.sp.decT) (encT := MP.sp.encT)
local notation "dOO" => drOO ℓ MP
local notation "lΓ" => liftCtx (Pt := Pt)
local notation "lT" => liftTy (Pt := Pt)
local notation "aE" => aEnc ℓ Pt
local notation "pbZ" => PureBnd.zw hWin _ rfl
local notation "pbS" => PureBnd.ofStatic hWin _ rfl
local notation "SYMQ" => SymQryOK S ℓ w Pt MP hWin qc Q_dom
local notation "kOS" => KEOK.ofStatic_true hWin _ rfl (by decide)

private theorem keokNone {Γ : KACtx ℓ Pt} {a : KATy ℓ Pt} {P : Env Γ → Prop}
    {Q : Env Γ → a.denote → Prop} {B : ℕ} :
    KE P (.none : AExpr ℓ MP Γ (.opt a)) (fun ρ y => ∀ v, y = some v → Q ρ v) B :=
  KEOK.mono (kSt fun _ _ _ h => nomatch h) (Nat.zero_le B)

private theorem kcokNone {Γ : KACtx ℓ Pt} {a : KATy ℓ Pt} {P : Env Γ → Prop}
    {Q : Env Γ → a.denote → Prop} {B : ℕ} :
    KC P (.ret (.none : AExpr ℓ MP Γ (.opt a))) (fun ρ y => ∀ v, y = some v → Q ρ v) B :=
  KCOK.mono (B := 0) (KCOK.ret (kSt fun _ _ _ h => nomatch h)) (Nat.zero_le B)

private theorem symSimple_keok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (op : AtomicSymOp) (hnh : isNonHmacE2EOp (symAOp ℓ MP op) = true) {N Bq : ℕ}
    (hQry : SYMQ op N Bq) {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    (a : AExpr ℓ MP Γ ((KAOp ℓ MP).dom (symAOp ℓ MP op)))
    (hs : isStruct a = true) (hq : ∀ x, symQLen S ℓ w Pt MP hWin op x ≤ N) :
    KE P (.op (symAOp ℓ MP op) a) TR Bq :=
  KEOK.mono (KEOK.symTabledD hWin hℓ hcap op hnh hQry a (Qa := TR) (Ba := 0)
    (KEOK.struct a hs fun _ _ => trivial) (fun _ x _ _ => hq x) (fun _ _ _ _ _ _ => trivial)) (by omega)

theorem drRecvPre_keok {epMax W_c : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    (hWFit : Fits w (16 * w * (W_c + 64))) {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (gE : Expr dOO Γ cGhostStT) (cE : Expr dOO Γ (cB 32)) {Bg Bc : ℕ}
    (hg : KE P (LE gE) (fun _ g => GhostSnapWFW epMax g) Bg)
    (hc : KE P (LE cE) (fun _ c => bLen ℓ Pt c ≤ W_c) Bc) :
    KE P (LE (drRecvPreE gE cE))
      (fun _ y => ∀ v, y = some v → Sat aE ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
        bLen ℓ Pt v.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt v.2.2.2.2.2 ≤ W_c)
      (Bg + Bc + (drGlueSlope * W_c + 64 * ℓ + drGhostSplitK + drPrePureK)) := by
  have hWFit32 : Fits w (16 * w * (W_c + 32)) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by bound_solve)) hWFit
  unfold drRecvPreE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Bb := (23 * W_c + 64 * ℓ + 100000) + (6800000000 + 130000))
    (KEOK.pair hg hc) ?_) (by unfold drGlueSlope drGhostSplitK drPrePureK; omega)
  refine KEOK.caseOpt (a := lT CryptoVerification.E2E.Costed.signalParsedT)
    (Qe := fun _ y => ∀ p, y = some p → bLen ℓ Pt p.2.1 ≤ W_c ∧ bLen ℓ Pt p.2.2.1 ≤ W_c)
    (Be := 23 * W_c + 64 * ℓ + 100000) (Bbody := 6800000000 + 130000)
    (KEOK.conseq (KEOK.signalMsgParse hWin hWFit32 (Lbit := W_c) (Ba := 0) (by exact trivial)
      (kSt fun (.cons ⟨_, _⟩ _) h => h.2.2))
      (fun _ h _ => h) (fun _ _ _ _ hy p hp => ⟨(hy p hp).2.1, (hy p hp).2.2.1⟩) (by omega))
    keokNone ?_
  refine KEOK.letE (Qa := fun _ parts => Sat aE ghostPartsT (ghostSnapPartsShpW epMax) parts)
    (Ba := 6800000000) (Bb := 130000)
    (KEOK.mono (KEOK.ghostStateSplit hWin hep144 hepFit (Ba := 0) (by exact trivial)
      (kSt fun (.cons _ (.cons ⟨_, _⟩ _)) h => h.1.2.1)) (by omega)) ?_
  exact KEOK.ite (Bc := 130000) (Bbody := 0)
    (by dsimp only [sessionVersionEffE, gpVer, liftE2EExpr]; exact kOS)
    (KEOK.caseOpt (Qe := TR) (Be := 0) (Bbody := 0) kT keokNone
      (kSt fun (.cons _ (.cons _ (.cons parsed _))) h v hv => by
        obtain ⟨⟨⟨_, hp0⟩, hparts⟩, _⟩ := h; have hp' := hp0 parsed rfl; cases hv
        exact ⟨hparts, hp'.1, hp'.2⟩))
    keokNone (fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩)

private theorem drRecvDhStep_keok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {epMax BqRoot BqKpg : ℕ} (hepFit1 : Fits w (epMax + 1))
    (hRoot : SYMQ .sessionRootCreateChain 2048 BqRoot) (hKpg : SYMQ .sessionKeyPairGen 1024 BqKpg)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (partsE : Expr dOO Γ cGhostPartsT)
    (theirE : Expr dOO Γ cPK) (rcCoinsE : Expr dOO Γ cBV256)
    (hPair : KE P (LE (.pair partsE (.pair theirE rcCoinsE)))
      (fun _ y => Sat aE ghostPartsT (ghostSnapPartsShpW epMax) y.1) 0) :
    KE P (LE (drRecvDhStepE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)
      (2 * BqRoot + BqKpg + 5000000) := by
  unfold drRecvDhStepE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Bb := 0 + (BqRoot + (BqKpg + (BqRoot + 100000)))) hPair ?_) (by omega)
  refine KEOK.caseOpt (Qe := TR) (Bbody := BqRoot + (BqKpg + (BqRoot + 100000))) kT keokNone ?_
  refine KEOK.caseOpt (Qe := TR) (Bbody := BqKpg + (BqRoot + 100000))
    (symSimple_keok hℓ hcap .sessionRootCreateChain rfl hRoot _ rfl (toQ_root_le S ℓ w Pt MP hWin)) keokNone ?_
  refine KEOK.letE (Qa := TR) (Bb := BqRoot + 100000)
    (symSimple_keok hℓ hcap .sessionKeyPairGen rfl hKpg _ rfl (toQ_kpg_le S ℓ w Pt MP hWin)) ?_
  refine KEOK.caseOpt (Qe := TR) (Bbody := 100000)
    (symSimple_keok hℓ hcap .sessionRootCreateChain rfl hRoot _ rfl (toQ_root_le S ℓ w Pt MP hWin)) keokNone ?_
  let Γ5 : KECtx ℓ :=
    .prod cBV256 cBV256 :: .prod cPK cBV256 :: .prod cBV256 cBV256 :: cDrSenderChainT ::
    .prod cGhostPartsT (.prod cPK cBV256) :: Γ
  let topE : Expr dOO Γ5 _ := .var (.succ (.succ (.succ (.succ .zero))))
  let zeroE : Expr dOO Γ5 _ := e2ePureOp (.u32Lit 0#32) .unit
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    have hEpAdd : PB (LE (.add (gpEp (.fst topE)) (.nat 1) : Expr dOO Γ5 .nat))
        (fun ρ5 : Env (lΓ Γ5) => Sat aE ghostPartsT (ghostSnapPartsShpW epMax)
          (envHd (envTl (envTl (envTl (envTl ρ5))))).1) 0 := by
      dsimp only [gpEp, topE, liftE2EExpr, liftVar]
      refine PureBnd.add pbZ (PureBnd.nat 1 (fits_of_lt64 hWin (by decide))) fun ρ5 h => ?_
      rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x4, _⟩⟩⟩⟩⟩
      exact lt_of_le_of_lt (Nat.succ_le_succ (h.2.2.2.2.2.2.2.1 : x4.1.2.2.2.2.2.2.2.1 ≤ epMax)) hepFit1
    exact (PureBnd.some (PureBnd.pair
      (PureBnd.pair pbZ (PureBnd.pair pbS (PureBnd.pair pbS (PureBnd.pair
        (pureBnd_pushEvict5 hWin (Γ := Γ5) (xs := gpRcs (.fst topE))
          (x := .pair (.fst (.snd topE)) (.pair (.some (.pair (.snd .v2) zeroE)) .nil))
          (by dsimp only [gpRcs, topE, liftE2EExpr, liftVar]; exact pbZ)
          (by dsimp only [topE, zeroE, e2ePureOp, liftE2EExpr, liftVar, castExprTy]; exact pbS))
        (PureBnd.pair (hEpAdd.conseq (fun _ h => h.1.1.1.1.2) le_rfl)
          (PureBnd.pair (hEpAdd.conseq (fun _ h => h.1.1.1.1.2) le_rfl)
            (pureBnd_pushEvict5 hWin (Γ := Γ5) (xs := gpCEps (.fst topE))
              (x := .add (gpEp (.fst topE)) (.nat 1))
              (by dsimp only [gpCEps, topE, liftE2EExpr, liftVar]; exact pbZ)
              (hEpAdd.conseq (fun _ h => h.1.1.1.1.2) le_rfl)))))))) pbS)).mono (by omega)
  case hpost =>
    intro ρ5 h v hv; dsimp only [Expr.eval] at hv; cases hv; dsimp only [DrMidWFK]
    rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩⟩
    have hp := h.1.1.1.1.2
    have hep1 : parts.2.2.2.2.2.2.2.1 + 1 ≤ epMax + 1 := Nat.succ_le_succ hp.2.2.2.2.2.2.2.1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Nat.zero_le 2000⟩
    · exact eval_pushEvict5_inv (MP := MP) (Γ := Γ5) (gpRcs (.fst topE))
        (.pair (.fst (.snd topE)) (.pair (.some (.pair (.snd .v2) zeroE)) .nil))
        (fun rc => Sat aE drRecvChainT (drRcShpK ℓ Pt) rc) _ hp.2.2.2.2.2.2.2.2.2.2.1.2
        (sat_drRc_of_len _ (by dsimp only [liftE2EExpr, Expr.eval]; exact Nat.zero_le _))
    · simpa only [gpEp, liftE2EExpr, liftVar, Expr.eval, Env.get] using hep1
    · simpa only [gpEp, liftE2EExpr, liftVar, Expr.eval, Env.get] using hep1
    · exact eval_pushEvict5_inv (MP := MP) (Γ := Γ5) (gpCEps (.fst topE))
        (.add (gpEp (.fst topE)) (.nat 1)) (fun e => e ≤ epMax + 1) _
        (fun e he => (hp.2.2.2.2.2.2.2.2.1.2 e he).trans (Nat.le_succ epMax))
        (by simpa only [gpEp, topE, liftE2EExpr, liftVar, Expr.eval, Env.get] using hep1)

theorem drRecvChainSetup_keok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {epMax BqRoot BqKpg : ℕ} (hepFit1 : Fits w (epMax + 1))
    (hRoot : SYMQ .sessionRootCreateChain 2048 BqRoot) (hKpg : SYMQ .sessionKeyPairGen 1024 BqKpg)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (partsE : Expr dOO Γ cGhostPartsT)
    (theirE : Expr dOO Γ cPK) (rcCoinsE : Expr dOO Γ cBV256) {Bp Bth Brc : ℕ}
    (hp : KE P (LE partsE) (fun _ p => Sat aE ghostPartsT (ghostSnapPartsShpW epMax) p) Bp)
    (hth : KE P (LE theirE) TR Bth) (hrc : KE P (LE rcCoinsE) TR Brc) :
    KE P (LE (drRecvChainSetupE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)
      (Bp + Bth + Brc + (2 * BqRoot + BqKpg + drSetupPureK)) := by
  unfold drRecvChainSetupE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Bb := 100000 + (0 + (0 + (2 * BqRoot + BqKpg + 5000000))))
    (KEOK.pair hp (KEOK.pair hth hrc)) ?_) (by unfold drSetupPureK; omega)
  let Γ1 : KECtx ℓ := .prod cGhostPartsT (.prod cPK cBV256) :: Γ
  refine KEOK.letE (a := lT (.prod .nat (.opt cDrRecvChainT)))
    (Qa := fun _ found => found.1 ≤ 5 ∧ ∀ rc, found.2 = some rc → Sat aE drRecvChainT (drRcShpK ℓ Pt) rc)
    (Bb := 0 + (0 + (2 * BqRoot + BqKpg + 5000000)))
    ((pureBnd_findChainWithIdx5 hWin (Γ := Γ1) pbZ pbZ).mono (by omega)
      |>.toKEOK_post fun (.cons ⟨_, _⟩ _) h =>
      eval_findChainWithIdx5_inv (MP := MP) (Γ := Γ1) (gpRcs (.fst .v0)) (.fst (.snd .v0)) _
        h.2.1.2.2.2.2.2.2.2.2.2.2.1) ?_
  refine KEOK.caseOpt (a := lT cDrRecvChainT)
    (Qe := fun _ y => ∀ rc, y = some rc → Sat aE drRecvChainT (drRcShpK ℓ Pt) rc)
    (Bbody := 0 + (2 * BqRoot + BqKpg + 5000000)) (kSt fun (.cons _ _) h => h.2.2)
    (KEOK.mono (drRecvDhStep_keok hℓ hcap hepFit1 hRoot hKpg
      (Γ := .prod .nat (.opt cDrRecvChainT) :: Γ1) (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1))
      (kSt fun (.cons _ (.cons ⟨_, _⟩ _)) h => h.1.1.2.1)) (by omega)) ?_
  refine KEOK.caseOpt (Qe := TR) (Bbody := 2 * BqRoot + BqKpg + 5000000) kT keokNone ?_
  let Γ4 : KECtx ℓ := .prod cBV256 cU32 :: cDrRecvChainT :: .prod .nat (.opt cDrRecvChainT) :: Γ1
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    exact (PureBnd.some (PureBnd.pair
      (PureBnd.pair pbZ (PureBnd.pair pbZ (PureBnd.pair pbZ (PureBnd.pair pbZ (PureBnd.pair pbZ (PureBnd.pair
        (pureBnd_getDZero5 hWin (Γ := Γ4) (cEps := gpCEps (.fst .v3)) (idx := .fst .v2)
          (by dsimp only [gpCEps, Expr.v3, liftE2EExpr, liftVar]; exact pbZ)
          (by dsimp only [Expr.v2, liftE2EExpr, liftVar]; exact pbZ)
          fun ρ4 h => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.1.1.2.1) pbZ)))))) pbZ)).mono (by omega)
  case hpost =>
    intro ρ4 h v hv; dsimp only [Expr.eval] at hv; cases hv; dsimp only [DrMidWFK]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
      exact h.1.1.1.2.1.2.2.2.2.2.2.2.2.2.2.1
    · rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
      exact (h.1.1.1.2.1.2.2.2.2.2.2.2.1 : parts.2.2.2.2.2.2.2.1 ≤ epMax).trans (Nat.le_succ epMax)
    · exact (eval_getDZero5_le (MP := MP) (Γ := Γ4) (gpCEps (.fst .v3)) (.fst .v2) ρ4
        (by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
            exact h.1.1.1.2.1.2.2.2.2.2.2.2.2.1.2)).trans (Nat.le_succ epMax)
    · rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
      have hc0 := h.1.1.1.2.1.2.2.2.2.2.2.2.2.1
      exact ⟨hc0.1, fun e he => (hc0.2 e he).trans (Nat.le_succ epMax)⟩
    · rcases ρ4 with _ | ⟨_, _ | ⟨rc, _ | ⟨_, _⟩⟩⟩; exact (h.1.2 rc rfl).2.2.1

private theorem drRecvTakeSkipped_keok {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (theirE : Expr dOO Γ cPK) (msgCtrE : Expr dOO Γ cU32) (rcs1E : Expr dOO Γ (.list cDrRecvChainT))
    (activeE : Expr dOO Γ (drChainActiveT ℓ))
    (hP : ∀ ρ, P ρ → Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) ((LE rcs1E).eval ρ))
    (hPair : PB (LE (.pair (.pair theirE msgCtrE) (.pair rcs1E activeE))) P 0) :
    KE P (LE (drRecvTakeSkippedE theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p → Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2) 50000000 := by
  let Γ1 : KECtx ℓ := .prod (.prod cPK cU32) (.prod (.list cDrRecvChainT) (drChainActiveT ℓ)) :: Γ
  let Γ3 : KECtx ℓ := .prod cBV256 cU32 :: .prod (.opt (.prod cBV256 cU32)) (.list (.prod cBV256 cU32)) :: Γ1
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    unfold drRecvTakeSkippedE; dsimp only [liftE2EExpr]
    exact (PureBnd.letE hPair (PureBnd.letE (pureBnd_takeSkippedFromList hWin (Γ := Γ1) pbZ pbZ)
      (PureBnd.caseOpt pbZ pbZ
        (PureBnd.some (PureBnd.pair pbZ (pureBnd_replaceFirstChain5 hWin (Γ := Γ3) pbZ pbZ pbZ)))))).mono (by omega)
  case hpost =>
    intro ρ hPρ p hp; unfold drRecvTakeSkippedE at hp
    simp only [liftE2EExpr, liftVar, Expr.v0, Expr.eval, Env.get] at hp
    let ρ1 : Env (lΓ Γ1) := .cons (((LE theirE).eval ρ, (LE msgCtrE).eval ρ), ((LE rcs1E).eval ρ, (LE activeE).eval ρ)) ρ
    let sk := (LE (takeSkippedFromListE (Γ := Γ1) (.snd (.snd (.snd .v0))) (.snd (.fst .v0)))).eval ρ1
    have hsk_len := eval_takeSkippedFromList_len (MP := MP) (Γ := Γ1) (.snd (.snd (.snd .v0))) (.snd (.fst .v0)) ρ1
    have hsk_eq : (LE (takeSkippedFromListE (Γ := Γ1) (.snd (.snd (.snd .v0))) (.snd (.fst .v0)))).eval ρ1 = sk := rfl
    dsimp only [Expr.v0, ρ1] at hsk_eq; rw [hsk_eq] at hp
    cases hsk1 : sk.1 with
    | none => simp only [hsk1] at hp; cases hp
    | some k =>
      simp only [hsk1] at hp; cases hp
      exact eval_replaceFirstChain5_sat (MP := MP) (Γ := Γ3) (.fst (.snd .v2)) (.fst (.fst .v2))
        (.pair (.fst (.fst .v2)) (.pair (.some (.fst (.snd (.snd .v2)))) (.snd .v1)))
        (.cons k (.cons sk ρ1)) (hP ρ hPρ) (sat_drRc_of_len _ hsk_len)

private theorem advanceSingleChain_kcok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqCs : ℕ} (hCs : SYMQ .chainStep 1024 BqCs)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (ckInit : Expr dOO Γ (.prod cBV256 cU32))
    (mksInit : Expr dOO Γ (.list (.prod cBV256 cU32))) (targetCtr : Expr dOO Γ cU32)
    (hmks_len : ∀ ρ, P ρ → ((LE mksInit).eval ρ).length ≤ 2000)
    (hArgs : PB (LE (.pair targetCtr (.some (.pair ckInit mksInit)))) P 0) :
    KC P (liftDrC S ℓ MP (advanceSingleChainC (drIe ℓ) ckInit mksInit targetCtr))
      (fun _ y => ∀ p, y = some p → p.2.length ≤ 2000) (25000 * (BqCs + 20000)) := by
  dsimp only [advanceSingleChainC, liftDrC, liftE2ECoinComp, liftE2EExpr]
  refine KCOK.mono (KCOK.bind (a := lT (.prod .nat (.prod cU32 (.opt (drChainActiveT ℓ)))))
    (Qa := fun _ x => x.1 = 2000 ∧ ∀ (p : (lT (drChainActiveT ℓ)).denote), x.2.2 = some p → p.2.length ≤ 2000)
    (Bc := 0) (Bk := 0 + 25000 * (BqCs + 20000))
    (KCOK.ret ((PureBnd.pair pbS hArgs).mono (by omega)
      |>.toKEOK_post fun ρ hP => ⟨rfl, fun p hp => by cases hp; exact hmks_len ρ hP⟩)) ?_) (by omega)
  let tInit := Ty.prod .nat (.prod (cU32 (ℓ := ℓ)) (.opt (drChainActiveT ℓ)))
  refine KCOK.iter_pure 25000 (e := LE (.snd (.snd .v0) : Expr dOO (tInit :: Γ) (.opt (drChainActiveT ℓ))))
    (hpe := trivial)
    (Inv := fun _ _ acc => ∀ (p : (lT (drChainActiveT ℓ)).denote), acc = some p → p.2.length ≤ 2000)
    (Be := 0) (Bb := BqCs + 20000) (fits_of_lt64 hWin (by decide)) (kSt fun (.cons _ _) h => h.2.2)
    (fun _ _ => KCOK.ret (KEOK.mono (KEOK.caseOpt (a := lT (drChainActiveT ℓ))
      (Qe := fun _ acc => ∀ p, acc = some p → p.2.length ≤ 2000) (Be := 0) (Bbody := 20000 + BqCs)
      (kSt fun (.cons _ _) h => h.2) keokNone
      (KEOK.ite (Bc := 20000) (Bbody := BqCs) kOS
        (KEOK.mono (KEOK.caseOpt (Qe := TR) (Be := BqCs) (Bbody := 0)
          (symSimple_keok hℓ hcap .chainStep rfl hCs _ rfl (toQ_cs_le S ℓ w Pt MP hWin)) keokNone
          (PureBnd.toKEOK_post ((PureBnd.some (PureBnd.pair pbZ (PureBnd.take pbZ
              (PureBnd.cons pbZ pbZ fun ρ4 h => by
                rcases ρ4 with _ | ⟨_, _ | ⟨p0, _⟩⟩
                simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h ⊢
                exact fits_of_lt64 hWin (by have := h.1.2 p0 rfl; omega))))).mono (by omega))
            fun ρ4 h p hp => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x0, _⟩⟩⟩⟩; cases hp
              simp only [Expr.v0, Expr.v1, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h ⊢
              rw [h.1.1.1.2.1]; exact List.length_take_le 2000 _)) (by omega))
        (KEOK.mono (kSt fun (.cons p0 _) h p hp => by cases hp; exact h.2 p0 rfl) (Nat.zero_le BqCs))
        (fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩))) (by omega)))

private theorem drRecvAfterAdv_keok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqCs : ℕ} (hCs : SYMQ .chainStep 1024 BqCs)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (theirE : Expr dOO Γ cPK)
    (rcs1E : Expr dOO Γ (.list cDrRecvChainT)) (advPairE : Expr dOO Γ (drChainActiveT ℓ))
    (hPair : KE P (LE (.pair theirE (.pair rcs1E advPairE)))
      (fun _ y => Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) y.2.1 ∧ y.2.2.2.length ≤ 2000) 0) :
    KE P (LE (drRecvAfterAdvE theirE rcs1E advPairE))
      (fun _ y => ∀ p, y = some p → Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
      (BqCs + 200000) := by
  unfold drRecvAfterAdvE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE (Bb := BqCs + 100000) hPair ?_) (by omega)
  refine KEOK.caseOpt (Qe := TR) (Bbody := 100000)
    (symSimple_keok hℓ hcap .chainStep rfl hCs _ rfl (toQ_cs_le S ℓ w Pt MP hWin)) keokNone ?_
  let Γ2 : KECtx ℓ := .prod (.prod cBV256 cU32) cBV256 :: .prod cPK (.prod (.list cDrRecvChainT) (drChainActiveT ℓ)) :: Γ
  exact (PureBnd.some (PureBnd.pair pbZ (pureBnd_replaceFirstChain5 hWin (Γ := Γ2) pbZ pbZ pbZ))).mono (by omega)
    |>.toKEOK_post fun (.cons _ (.cons ⟨_, _, _⟩ _)) h p hp => by
      cases hp
      exact eval_replaceFirstChain5_sat (MP := MP) (Γ := Γ2) (.fst (.snd .v1)) (.fst .v1)
        (.pair (.fst .v1) (.pair (.some (.fst .v0)) (.snd (.snd (.snd .v1))))) _
        h.1.2.1 (sat_drRc_of_len _ h.1.2.2)

theorem drRecvConsume_kcok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqCs : ℕ} (hCs : SYMQ .chainStep 1024 BqCs)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (theirE : Expr dOO Γ cPK)
    (msgCtrE : Expr dOO Γ cU32) (rcs1E : Expr dOO Γ (.list cDrRecvChainT))
    (activeE : Expr dOO Γ (drChainActiveT ℓ)) {Bth Bctr Brcs Bact : ℕ}
    (hth : KE P (LE theirE) TR Bth) (hctr : KE P (LE msgCtrE) TR Bctr)
    (hrcs : KE P (LE rcs1E) (fun _ rcs => Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs) Brcs)
    (hact : KE P (LE activeE) (fun _ act => act.2.length ≤ 2000) Bact) :
    KC P (liftDrC S ℓ MP (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p → Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
      (Bth + Bctr + Brcs + Bact + (25001 * BqCs + drConsumePureK)) := by
  dsimp only [drRecvConsumeC, liftDrC, liftE2ECoinComp]
  let Γ1 : KECtx ℓ := .prod (.prod cPK cU32) (.prod (.list cDrRecvChainT) (drChainActiveT ℓ)) :: Γ
  refine KCOK.mono (KCOK.bind
    (Bk := 20000 + (80000 + (25000 * (BqCs + 20000) + (0 + (BqCs + 50000000)))))
    (KCOK.ret (KEOK.pair (KEOK.pair hth hctr) (KEOK.pair hrcs hact))) ?_) (by unfold drConsumePureK; omega)
  refine KCOK.ite (Qb := TR) (Bbody := 80000 + (25000 * (BqCs + 20000) + (0 + (BqCs + 50000000))))
    (by dsimp only [e2ePureOp, liftE2EExpr]; exact kOS)
    (KCOK.mono (KCOK.ret (drRecvTakeSkipped_keok (Γ := Γ1)
      (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0))
      (fun (.cons ⟨_, _, _⟩ _) h => h.1.2.2.1) pbZ)) (by omega)) ?_
  refine KCOK.ite (Qb := TR) (Bbody := 25000 * (BqCs + 20000) + (0 + (BqCs + 50000000)))
    (by dsimp only [e2ePureOp, liftE2EExpr]; exact kOS) kcokNone ?_
  exact KCOK.bind (a := lT (.opt (drChainActiveT ℓ)))
    (Qa := fun _ y => ∀ (p : (lT (drChainActiveT ℓ)).denote), y = some p → p.2.length ≤ 2000)
    (Bk := 0 + (BqCs + 50000000))
    (advanceSingleChain_kcok hℓ hcap hCs (Γ := Γ1) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
      (.snd (.fst .v0)) (fun (.cons ⟨_, _, _⟩ _) h => h.1.1.2.2.2) pbZ)
    (KCOK.caseOpt (a := lT (drChainActiveT ℓ))
      (Qe := fun _ y => ∀ p, y = some p → p.2.length ≤ 2000) (Bbody := BqCs + 50000000)
      (kSt fun (.cons _ _) h => h.2) kcokNone
      (KCOK.mono (KCOK.ret (drRecvAfterAdv_keok hℓ hcap hCs
        (Γ := drChainActiveT ℓ :: .opt (drChainActiveT ℓ) :: Γ1) (.fst (.fst .v2)) (.fst (.snd .v2)) .v0
        (kSt fun (.cons adv (.cons _ (.cons ⟨_, _, _⟩ _))) h => ⟨h.1.1.1.1.2.2.1, h.2 adv rfl⟩))) (by omega)))

private theorem sat_join_of_parts {epMax : ℕ}
    (p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) (m : (lT (drRatchetMidT ℓ)).denote)
    (rcs : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) (pq : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hp : Sat aE ghostPartsT (ghostSnapPartsShpW epMax) p) (hm : DrMidWFK ℓ Pt (epMax + 1) m)
    (hrcs : Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs)
    (hpq : Sat aE (B 32) (11000, 9 * 352000 + 1) pq) :
    Sat aE ghostPartsT (ghostJoinPartsShpW (epMax + 1))
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, m.1, m.2.1, false,
       m.2.2.2.2.1, m.2.2.2.2.2.2, m.2.2.1, rcs, pq) :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, sat_bv256_any _, sat_u32_any _, trivial, hm.2.1, hm.2.2.2,
    match m.2.2.1 with
    | none => trivial
    | some sc => ⟨⟨sat_pk_any sc.1.1, sat_bv256_any sc.1.2⟩, ⟨sat_bv256_any sc.2.1, sat_u32_any sc.2.2⟩⟩,
    hrcs, hpq⟩

theorem drRecvFinish_keok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {epMax W_c BqDmk : ℕ} {BqMac BqDec : ℕ → ℕ} (hep144 : epMax + 1 ≤ 2 ^ 144)
    (hDmk : SYMQ .deriveMsgKeys 1024 BqDmk)
    (hMac : SYMQ .signalMsgVerifyMac (W_c + 4096) (BqMac W_c))
    (hDec : SYMQ .aes256CbcDec (W_c + 1024) (BqDec W_c))
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (cE : Expr dOO Γ (cB 32))
    (partsE : Expr dOO Γ cGhostPartsT) (remIdE : Expr dOO Γ cIdKey) (msgCtrE : Expr dOO Γ cU32)
    (msgCtE : Expr dOO Γ (cB 32)) (midE : Expr dOO Γ (drRatchetMidT ℓ))
    (consOutE : Expr dOO Γ (.prod (.prod cBV256 cU32) (.list cDrRecvChainT)))
    (pqOutE : Expr dOO Γ (.prod (cB 32) (.opt cBV256))) {Bc Bp Brem Bctr Bct Bmid Bcons Bpq : ℕ}
    (hc : KE P (LE cE) (fun _ c => bLen ℓ Pt c ≤ W_c) Bc)
    (hp : KE P (LE partsE) (fun _ p => Sat aE ghostPartsT (ghostSnapPartsShpW epMax) p) Bp)
    (hrem : KE P (LE remIdE) TR Brem) (hctr : KE P (LE msgCtrE) TR Bctr)
    (hct : KE P (LE msgCtE) (fun _ ct => bLen ℓ Pt ct ≤ W_c) Bct)
    (hmid : KE P (LE midE) (fun _ m => DrMidWFK ℓ Pt (epMax + 1) m) Bmid)
    (hcons : KE P (LE consOutE) (fun _ co => Sat aE (.list drRecvChainT) (5, drRcShpK ℓ Pt) co.2) Bcons)
    (hpq : KE P (LE pqOutE) (fun _ pq => Sat aE (B 32) (11000, 9 * 352000 + 1) pq.1) Bpq) :
    KE P (LE (drRecvFinishE cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE))
      (fun _ y => ∀ v, y = some v → GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc + Bp + Brem + Bctr + Bct + Bmid + Bcons + Bpq +
        (BqDmk + BqMac W_c + BqDec W_c + drGhostJoinK + drFinishPureK)) := by
  unfold drRecvFinishE; dsimp only [liftE2EExpr]
  refine KEOK.mono (KEOK.letE
    (Bb := BqDmk + ((300000 + BqMac W_c) + (BqDec W_c + (1700000000 + 60000))))
    (KEOK.pair (KEOK.pair hc hp)
      (KEOK.pair (KEOK.pair hrem (KEOK.pair hctr hct)) (KEOK.pair hmid (KEOK.pair hcons hpq)))) ?_)
    (by unfold drGhostJoinK drFinishPureK; omega)
  refine KEOK.letE (Qa := TR) (Bb := (300000 + BqMac W_c) + (BqDec W_c + (1700000000 + 60000)))
    (symSimple_keok hℓ hcap .deriveMsgKeys rfl hDmk _ rfl (toQ_dmk_le S ℓ w Pt MP hWin)) ?_
  refine KEOK.ite (Bbody := BqDec W_c + (1700000000 + 60000))
    (KEOK.symTabledD hWin hℓ hcap .signalMsgVerifyMac rfl hMac _
      (Qa := fun _ x => bLen ℓ Pt x.1 ≤ W_c ∧ ∀ bs, x.2.1 = some bs → bLen ℓ Pt bs ≤ 1153) (Ba := 300000)
      (PureBnd.toKEOK_post (by
        dsimp only [expectedAddrsE, liftE2EExpr]
        exact (PureBnd.pair pbZ (PureBnd.pair (PureBnd.ite pbZ
          (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B))
          (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A))) pbZ)).mono (by omega))
        fun (.cons _ (.cons ⟨⟨_, parts0⟩, _⟩ _)) h => by
          refine ⟨h.1.2.1.1, fun bs hbs => ?_⟩
          dsimp only [expectedAddrsE, gpIsB, Expr.v1, liftE2EExpr, liftVar, castExprTy, Expr.eval] at hbs
          simp only [Env.get] at hbs
          cases hb : parts0.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbs
          · exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A) _ bs hbs
          · exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B) _ bs hbs)
      (fun _ x _ ⟨hc0, had0⟩ => toQ_mac_le S ℓ w Pt MP hWin W_c x hc0 had0) (fun _ _ _ _ _ _ => trivial))
    ?_ keokNone (fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩)
  refine KEOK.caseOpt (Qe := TR) (Bbody := 1700000000 + 60000)
    (KEOK.mono (KEOK.symTabledD hWin hℓ hcap .aes256CbcDec rfl hDec _
      (Qa := fun _ x => bLen ℓ Pt x.2.2 ≤ W_c) (Ba := 0)
      (kSt fun (.cons _ (.cons ⟨_, ⟨_, _, _⟩, _⟩ _)) h => h.1.2.2.1.2.2)
      (fun _ x _ hct0 => toQ_dec_le S ℓ w Pt MP hWin W_c x hct0) (fun _ _ _ _ _ _ => trivial)) (by omega))
    keokNone ?_
  refine KEOK.conseq (KEOK.some (KEOK.pair (Qa := fun _ g => GhostSnapWFW (epMax + 1) g)
      (Qb := fun _ (y : ℕ × ℕ × (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).denote) =>
        y.1 ≤ epMax + 1 ∧ y.2.1 ≤ 2 ^ 32) (Ba := 1700000000) (Bb := 60000) ?hJoin ?hTail))
    (fun _ h _ => h) (fun _ _ _ _ ⟨_, hEq, hp⟩ v hv => by rw [hEq] at hv; cases hv; exact ⟨hp.1, hp.2.1, hp.2.2⟩) (by omega)
  case hJoin =>
    exact KEOK.conseq (KEOK.ghostStateJoin hWin hep144
      (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl)) (Ba := 0)
      (kSt fun (.cons _ (.cons _ (.cons vtop _))) h => by
        obtain ⟨⟨_, hparts0⟩, _, hmid0, hcons0, hpq0⟩ := h.1.1.2
        dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, Expr.v2, liftE2EExpr, liftVar, Expr.eval, Env.get]
        exact sat_join_of_parts vtop.1.2 vtop.2.2.1 vtop.2.2.2.1.2 vtop.2.2.2.2.1 hparts0 hmid0 hcons0 hpq0))
      (fun _ h _ => h) (fun _ _ _ _ hg => hg.1) (by omega)
  case hTail =>
    exact ((PureBnd.pair pbZ (PureBnd.pair (PureBnd.add pbS pbS fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨vtop, _⟩⟩⟩
      exact fits_of_lt64 hWin (by change vtop.2.1.2.1.toNat + 1 < 2 ^ 64; have := vtop.2.1.2.1.isLt; omega))
      pbZ)).mono (by decide)).toKEOK_post fun (.cons _ (.cons _ (.cons vtop _))) h =>
        ⟨h.1.1.2.2.2.1.2.2.1, vtop.2.1.2.1.isLt⟩
end StageProofs

/-! ## §3. Send/Tr/Ch Stage Guard, Leaves, Stage `KCOK`s & Ch-Arm `KCOK` -/

section StageAux
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : KindQC S ℓ w Pt MP hWin} {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom
local notation "LE" => liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
  (decT := MP.sp.decT) (encT := MP.sp.encT)
local notation "dOO" => drOO ℓ MP
local notation "lΓ" => liftCtx (Pt := Pt)
local notation "lCC" => liftE2ECoinComp (kTgt S ℓ Pt) rfl
local notation "aE" => aEnc ℓ Pt
local notation "lT" => liftTy (Pt := Pt)

abbrev sendInCtx (ℓ : ℕ) (X : KETy ℓ) (Γ' : KECtx ℓ) : KECtx ℓ :=
  .prod (e2eGsTy ℓ) (.prod .bool X) :: Γ'

@[expose] def SendGuardPre {X : KETy ℓ} {Γ' : KECtx ℓ} (k : ℕ)
    (εR : Env (lΓ (sendInCtx ℓ X Γ')) → Shp (lT (.prod .bool X)))
    (εT : Env (lΓ Γ') → AEnv (lΓ Γ')) (ρ : Env (lΓ (sendInCtx ℓ X Γ'))) : Prop :=
  Sat aE _ (gsShpK ℓ Pt k) (envHd ρ).1 ∧ Sat aE _ (εR ρ) (envHd ρ).2 ∧
    EnvSat aE (εT (envTl ρ)) (envTl ρ)

private theorem sendGuard_keok {X : KETy ℓ} {Γ' : KECtx ℓ} (k L : ℕ)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (εR : Env (lΓ (sendInCtx ℓ X Γ')) → Shp (lT (.prod .bool X)))
    (εT : Env (lΓ Γ') → AEnv (lΓ Γ')) {P : Env (lΓ (sendInCtx ℓ X Γ')) → Prop}
    (hP : ∀ ρ, P ρ → SendGuardPre k εR εT ρ) :
    KE P (LE (orE (.not (e2eSendOKE (.fst (.v0 : Expr dOO (sendInCtx ℓ X Γ') _)) (.fst (.snd .v0))))
        (e2eGsWin (.fst (.v0 : Expr dOO (sendInCtx ℓ X Γ') _))))) TR 0 := by
  refine keok_orE (Pt := Pt) (Qa := TR) (Qb := TR) (Ba := 0) (Bb := 0) _ _ ?_ kT
  refine CompRegimeKindCore.KEOK.not (Qa := TR) (Q := TR) ?_ fun _ _ _ _ => trivial
  refine keok_liftPure_aExpr_dyn (Q := TR) (B := 0) L 0 3839 0 (sessPureHooks ℓ Pt)
    (sessPureHooks_sound ℓ Pt hPt) (fun ρ => .cons (gsShpK ℓ Pt k, εR ρ) (εT (envTl ρ)))
    (e2eSendOKE (.fst (.v0 : Expr dOO (sendInCtx ℓ X Γ') _)) (.fst (.snd .v0)))
    (by simp only [ExprOps, e2eSendOKE, e2eGsEpoch, Expr.v0, and_self])
    (fun ρ hp _ => by match ρ, hP ρ hp with | .cons _ _, ⟨hg, hR, hT⟩ => exact ⟨⟨hg, hR⟩, hT⟩)
    (fun _ _ _ => by
      dsimp only [e2eSendOKE, e2eGsEpoch, Expr.v0, liftPureAtomicExpr,
        HaltedKindDrSimSOKD.liftPureAtomicOp, HaltedKindDrSimSOKD.mkPureOp, aExpr, AEnv.get,
        gsShpK, kindUniformShp, liftVar, liftTy]
      simp only [Fits] at hF33 ⊢; and_intros <;> first | trivial | omega)
    (fun _ _ _ => by
      dsimp only [e2eSendOKE, e2eGsEpoch, Expr.v0, liftPureAtomicExpr,
        HaltedKindDrSimSOKD.liftPureAtomicOp, HaltedKindDrSimSOKD.mkPureOp]
      simp only [exprWork, Nat.add_zero, le_refl]) (fun _ _ _ _ => trivial)

private abbrev CoinsBadD (ℓ : ℕ) (Pt : Type) : Type :=
  (liftTy (Pt := Pt) (.prod cBV512 .bool : KETy ℓ)).denote

omit [DecidableEq Pt] [Zero Pt] in
private theorem samIfNec512_kcok {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (optR : Expr dOO Γ (.opt cBV512))
    {Qe : Env (lΓ Γ) → Option (lT cBV512).denote → Prop} {Be : ℕ} (hopt : KE P (LE optR) Qe Be) :
    KC P (lCC (e2eSamIfNec512C (e2eStepACoinSamplers ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
          (emptyTargetE2EIface ℓ)) optR))
      (fun _ (y : CoinsBadD ℓ Pt) => Sat aE BV512 (2, 512) y.1) (Be + 6) := by
  dsimp only [e2eSamIfNec512C, liftE2ECoinComp]
  exact KCOK.caseOpt (Qe := Qe) (Q := fun _ (y : CoinsBadD ℓ Pt) => Sat aE BV512 (2, 512) y.1) hopt
    (KCOK.mono (KCOK.bind (Bc := 6) (Bk := 0) (Qa := TR)
      (Qb := fun _ (y : CoinsBadD ℓ Pt) => Sat aE BV512 (2, 512) y.1)
      (KCOK.conseq (KCOK.sample_bv512 hWin) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) le_rfl)
      (KCOK.ret (KEOK.struct _ rfl fun _ _ => sat_bv512_any _))) (by omega))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => sat_bv512_any _))

private theorem keok_liftPure_zero_post (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound aE)
    {Γ : KECtx ℓ} {t : KETy ℓ} {P : Env (lΓ Γ) → Prop} {Q : Env (lΓ Γ) → (lT t).denote → Prop}
    (ε : Env (lΓ Γ) → AEnv (lΓ Γ)) (e : Expr dOO Γ t) (hp : ExprOps IsInlE2EOp e)
    (henv : ∀ ρ, P ρ → EnvFitsW w aE ρ → EnvSat aE (ε ρ) ρ) (hok : ∀ ρ, P ρ → EnvFitsW w aE ρ →
      (aExpr w (compPureGateHooks w 0 0 3839 0 H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hcw : ExprOps (fun o => compPureCw ℓ Pt 0 0 3839 0 o ≤ 0 * (atomicPureOps ℓ Pt).cost o)
      (liftPureAtomicExpr (Pt := Pt) e hp))
    (hpost : ∀ ρ, P ρ → Q ρ ((LE e).eval ρ)) : KE P (LE e) Q 0 := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  exact KEOK.pure_aExpr_cost_dep hWin 0 0 3839 0 0 H hH ε (LE e) hp' henv
    (fun ρ h0 hρ => by rw [heq]; exact hok ρ h0 hρ) (by rw [heq]; exact hcw)
    (by rw [liftE2EExpr_cost]; exact (Nat.zero_mul _).le) (fun ρ hp0 _ _ => hpost ρ hp0)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def drop1Ren {S₀ : _root_.ReductionDsl.Sig} {a x : Ty S₀} {Δ : List (Ty S₀)} {u} :
    Var (a :: Δ) u → Var (a :: x :: Δ) u
  | .zero => .zero | .succ v => .succ (.succ v)

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_drop1 {a x : KETy ℓ} {Δ : KECtx ℓ} {t : KETy ℓ}
    {P0 : Env (lΓ (a :: Δ)) → Prop} {P' : Env (lΓ (a :: x :: Δ)) → Prop}
    {Q : Env (lΓ (a :: Δ)) → (lT t).denote → Prop}
    {Q' : Env (lΓ (a :: x :: Δ)) → (lT t).denote → Prop}
    {eFull : Expr dOO (a :: x :: Δ) t} (e : Expr dOO (a :: Δ) t)
    (heq : eFull = renExpr (drop1Ren (x := x)) e) {B : ℕ} (hmin : KE P0 (LE e) Q B)
    (hP : ∀ x0 x1 ρ, P' (.cons x0 (.cons x1 ρ)) → P0 (.cons x0 ρ))
    (hQ : ∀ x0 x1 ρ y, Q (.cons x0 ρ) y → Q' (.cons x0 (.cons x1 ρ)) y) :
    KE P' (LE eFull) Q' B := by
  rw [heq, liftE2EExpr_renExpr _ (drop1Ren (x := x)) (drop1Ren (x := lT x)) (fun v => by cases v <;> rfl)]
  exact KEOK.renExpr (drop1Ren (x := lT x)) hmin fun (.cons x0 (.cons x1 ρ)) hp' hρ' =>
    ⟨.cons x0 ρ, hP x0 x1 ρ hp', ⟨hρ'.1, hρ'.2.2⟩, (fun _ v => by cases v <;> rfl), hQ x0 x1 ρ⟩

abbrev trSendOutT (ℓ : ℕ) : KETy ℓ := .prod cGhostStT (cB 32)
abbrev trC0 (ℓ : ℕ) : KECtx ℓ := [e2eTrInTy ℓ]
abbrev trC1 (ℓ : ℕ) : KECtx ℓ := e2eCoinsBadT ℓ :: trC0 ℓ
abbrev trC2 (ℓ : ℕ) : KECtx ℓ := e2eGsTy ℓ :: trC1 ℓ
abbrev trC3 (ℓ : ℕ) : KECtx ℓ := e2eSendCallInTy ℓ :: trC2 ℓ
abbrev trC4 (ℓ : ℕ) : KECtx ℓ := trSendOutT ℓ :: trC3 ℓ

@[expose] def trEpE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (Δ qep : ℕ) :
    Expr (drOO ℓ MP) (trC1 ℓ) (.opt (e2eGsTy ℓ)) :=
  e2eEpMgmtE Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)

@[expose] def trArgE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    Expr (drOO ℓ MP) (trC2 ℓ) (e2eSendCallInTy ℓ) :=
  .pair .v0 (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.fst .v1)))

@[expose] def TrP1 (Rs : Env (lΓ (trC0 ℓ)) → Prop) (ρ : Env (lΓ (trC1 ℓ))) : Prop :=
  Rs (envTl ρ) ∧ Sat aE BV512 (2, 512) (envHd ρ).1

@[expose] def TrP3 (Rs : Env (lΓ (trC0 ℓ)) → Prop)
    (QEp : Env (lΓ (trC1 ℓ)) → Option (lT (e2eGsTy ℓ)).denote → Prop) (ρ : Env (lΓ (trC3 ℓ))) : Prop :=
  (TrP1 Rs (envTl (envTl ρ)) ∧ QEp (envTl (envTl ρ)) (some (envHd (envTl ρ)))) ∧
    envHd ρ = (LE (trArgE ℓ MP)).eval (envTl ρ)

@[expose] def TrP4 (Rs : Env (lΓ (trC0 ℓ)) → Prop)
    (QEp : Env (lΓ (trC1 ℓ)) → Option (lT (e2eGsTy ℓ)).denote → Prop)
    (QC : Env (lΓ (trC3 ℓ)) → (lT (trSendOutT ℓ)).denote → Prop) (ρ : Env (lΓ (trC4 ℓ))) : Prop :=
  TrP3 (MP := MP) Rs QEp (envTl ρ) ∧ QC (envTl ρ) (envHd ρ)

private abbrev recMinCtx (ℓ : ℕ) (X : KETy ℓ) : KECtx ℓ :=
  [trSendOutT ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool X)]

private def recMinEps {X : KETy ℓ} (k : ℕ) (ρ : Env (lΓ (recMinCtx ℓ X))) :
    AEnv (lΓ (recMinCtx ℓ X)) :=
  .cons (shpOf aE _ (envHd ρ)) (.cons (gsShpK ℓ Pt (k + 1))
    (.cons (shpOf aE _ (envHd (envTl (envTl ρ))))
      (.cons (gsShpK ℓ Pt k, shpOf aE _ (envHd (envTl (envTl (envTl ρ)))).2) .nil)))

private abbrev recMinE {X : KETy ℓ} (q Δ : ℕ) (msgE : Expr dOO (recMinCtx ℓ X) cPlainT) (isCh : Bool) :
    Expr dOO (recMinCtx ℓ X) (e2eGsTy ℓ) :=
  e2eRecordE q Δ .v1 (.fst (.snd .v3)) (.fst .v0)
    (.pair (.fst (.snd .v3)) (.pair (pGet (e2eGsEpoch .v1) (.fst (.snd .v3)))
      (.add (pGet (e2eGsIdx .v1) (.fst (.snd .v3))) (.nat 1))))
    msgE (.snd .v0) (.bool isCh)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem exprOps_false_lift {Γ : KECtx ℓ} {t : KETy ℓ} (e : Expr dOO Γ t)
    (h : ExprOps (fun _ => False) e) : ExprOps (fun _ => False) (LE e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | nil | none => exact trivial
  | fst _ ih | snd _ ih | not _ ih | some _ ih | inl _ ih | inr _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | len _ ih | tconst _ ih => exact ih h
  | pair _ _ iha ihb | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb
  | eqN _ _ iha ihb | and _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
  | mapB _ _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb | foldrB _ _ _ _ ihc iha ihb => exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | op _ _ => exact h.1.elim

local macro "rec_unfold" : tactic => `(tactic|
  dsimp only [recMinE, orE, posSender, posEpoch, boolEq, healedByE, leN, pGet, pSet, posEq, posIdx,
    e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp,
    e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
    e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, Expr.v2, Expr.v3])

private theorem recMin_keok {X : KETy ℓ} (k q Δ : ℕ)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) (hF : Fits w (q + Δ + k + 2 ^ 33))
    (hX : CompRegimeKindCore.noTbl (lT (.prod .bool X)) = true)
    (msgE : Expr dOO (recMinCtx ℓ X) cPlainT) (isCh : Bool)
    (hmsg0 : ExprOps (fun _ => False) msgE)
    (hmsgOk : ∀ ρ, (aExpr w (compPureGateHooks w 0 0 3839 0 (sessPureHooks ℓ Pt)) (recMinEps k ρ)
      (liftPureAtomicExpr (Pt := Pt) msgE (ExprOps.mono (fun _ hf => hf.elim) _ hmsg0))).2) :
    KE (fun ρ : Env (lΓ (recMinCtx ℓ X)) =>
        Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd (envTl ρ)) ∧
          Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ)))).1)
      (LE (recMinE (MP := MP) q Δ msgE isCh)) TR 0 := by
  have hmp : ExprOps IsInlE2EOp msgE := ExprOps.mono (fun _ hf => hf.elim) _ hmsg0
  have hmcw : ExprOps (fun o => compPureCw ℓ Pt 0 0 3839 0 o ≤ 0 * (atomicPureOps ℓ Pt).cost o)
      (liftPureAtomicExpr (Pt := Pt) msgE hmp) :=
    ExprOps.mono (fun _ hf => False.elim hf) _ (by
      rw [← pureifyExpr_liftE2EExpr (Pt := Pt) msgE hmp (isPure_liftE2E (Pt := Pt) msgE hmp)]
      exact exprOps_noOps_pureifyExpr _ _ (exprOps_false_lift msgE hmsg0))
  refine keok_liftPure_zero_post (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
    (recMinEps k) _ (by rec_unfold; simp only [ExprOps, hmp, and_self])
    (fun (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) ⟨h1, h3⟩ _ =>
      ⟨sat_shpOf aE _ _ rfl, h1, sat_shpOf aE _ _ rfl, ⟨h3, sat_shpOf aE _ _ hX⟩, trivial⟩)
    (fun ρ _ _ => by
      have hmo := hmsgOk ρ
      rec_unfold; dsimp only [liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
        recMinEps, gsShpK, kindUniformShp, liftCtx, liftVar, liftTy] at hmo ⊢
      and_intros
      all_goals first
        | exact True.intro | exact hmo
        | (simp only [Fits] at hF ⊢; omega) | (simp only [Shp.max, Fits] at hF ⊢; omega))
    (by rec_unfold; simp only [ExprOps, liftPureAtomicExpr, hmcw, and_self]) (fun _ _ => trivial)

private theorem sendStage_outer_kcok {X : KETy ℓ} (k L : ℕ)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (εR : Env (lΓ (sendInCtx ℓ X [])) → Shp (lT (.prod .bool X)))
    (εT : Env (lΓ ([] : KECtx ℓ)) → AEnv (lΓ ([] : KECtx ℓ)))
    {Rs : Env (lΓ (sendInCtx ℓ X [])) → Prop} (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    (optR : Expr dOO (sendInCtx ℓ X []) (.opt cBV512)) (hopt : isStruct (LE optR) = true)
    (epE : Expr dOO (e2eCoinsBadT ℓ :: sendInCtx ℓ X []) (.opt (e2eGsTy ℓ)))
    {QEp : Env (lΓ (e2eCoinsBadT ℓ :: sendInCtx ℓ X [])) → Option (lT (e2eGsTy ℓ)).denote → Prop}
    {Bep Bbody : ℕ}
    (hEp : KE (fun (ρ : Env (lΓ (e2eCoinsBadT ℓ :: sendInCtx ℓ X []))) =>
        Rs (envTl ρ) ∧ Sat aE BV512 (2, 512) (envHd ρ).1) (LE epE) QEp Bep)
    (body : Comp dOO (stepAIface ℓ (emptyTargetE2EIface ℓ))
      (e2eGsTy ℓ :: e2eCoinsBadT ℓ :: sendInCtx ℓ X []) (e2eSendStageOutTy ℓ))
    {Qs : Env (lΓ (sendInCtx ℓ X [])) → (lT (e2eSendStageOutTy ℓ)).denote → Prop}
    (hNone : ∀ ρ, Rs ρ → Qs ρ none)
    (hBody : KC (fun (ρ : Env (lΓ (e2eGsTy ℓ :: e2eCoinsBadT ℓ :: sendInCtx ℓ X []))) =>
        ((Rs (envTl (envTl ρ)) ∧ True) ∧ Sat aE BV512 (2, 512) (envHd (envTl ρ)).1) ∧
          QEp (envTl ρ) (some (envHd ρ)))
      (lCC body) (fun ρ y => Qs (envTl (envTl ρ)) y) Bbody) :
    KC Rs (lCC
      (.ite (orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0))) (.ret .none)
        (.bind (e2eSamIfNec512C (e2eStepACoinSamplers ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (emptyTargetE2EIface ℓ)) optR)
          (.caseOpt epE (.ret .none) body)))) Qs (6 + Bep + Bbody) := by
  dsimp only [liftE2ECoinComp]
  exact KCOK.mono (KCOK.ite (Qb := TR) (Q := Qs) (sendGuard_keok k L hPt hF33 εR εT hG)
    (KCOK.mono (KCOK.ret (kSt fun ρ h => hNone ρ h.1)) (Nat.zero_le _))
    (KCOK.bind (Qa := fun _ (y : CoinsBadD ℓ Pt) => Sat aE BV512 (2, 512) y.1)
      (samIfNec512_kcok (Qe := TR) (Be := 0) optR (KEOK.struct _ hopt fun _ _ => trivial))
      (KCOK.caseOpt (Qe := QEp) (Q := fun ρ y => Qs (envTl ρ) y)
        (KEOK.conseq hEp (fun _ h _ => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h) le_rfl)
        (KCOK.mono (KCOK.ret (kSt fun _ h => hNone _ h.1.1.1)) (Nat.zero_le Bbody))
        hBody))) (by omega)

theorem trStage_kcok_of_rec (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) (hF33 : Fits w (k + 2 ^ 33))
    (hF : Fits w (q + Δ + k + 2 ^ 33))
    (εR : Env (lΓ (trC0 ℓ)) → Shp (lT (.prod .bool (.prod cPlainT (.opt cBV512)))))
    (εT : Env (lΓ ([] : KECtx ℓ)) → AEnv (lΓ ([] : KECtx ℓ)))
    {Rs : Env (lΓ (trC0 ℓ)) → Prop} (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    {QEp : Env (lΓ (trC1 ℓ)) → Option (lT (e2eGsTy ℓ)).denote → Prop} {Bep : ℕ}
    (hEp : KE (TrP1 Rs) (LE (trEpE ℓ MP Δ qep)) QEp Bep)
    (hQEp : ∀ ρ s1, QEp ρ (some s1) → Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) s1)
    {QC : Env (lΓ (trC3 ℓ)) → (lT (trSendOutT ℓ)).denote → Prop} {Bc : ℕ}
    (hCall : KC (TrP3 (MP := MP) Rs QEp) (lCC
        (wk1Comp (Γ := trC2 ℓ) (drSendStageCallC (ℓ := ℓ) (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      QC Bc)
    {Qs : Env (lΓ (trC0 ℓ)) → (lT (e2eSendStageOutTy ℓ)).denote → Prop}
    (hNone : ∀ ρ, Rs ρ → Qs ρ none)
    (hSome : ∀ ρ g, TrP4 (MP := MP) Rs QEp QC ρ →
      Qs (envTl (envTl (envTl (envTl ρ)))) (some ((envHd (envTl (envTl (envTl ρ)))).1, ((envHd ρ).2, g)))) :
    KC Rs (lCC (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep)) Qs (6 + Bep + Bc + 0) := by
  refine KCOK.mono (sendStage_outer_kcok (X := .prod cPlainT (.opt cBV512)) (Bbody := Bc) k L hPt hF33
    εR εT hG (.snd (.snd (.snd .v0))) rfl (trEpE ℓ MP Δ qep) hEp _ hNone ?_) (by omega)
  dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 + (Bc + (0 + (0 + 0))))
    (KCOK.bind (Qa := fun ρ x => x = (LE (trArgE ℓ MP)).eval ρ) (KCOK.ret (kSt fun _ _ => rfl))
      (KCOK.bind (Qa := QC)
        (KCOK.conseq hCall (fun _ h _ => ⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩) (fun _ _ _ _ h => h) le_rfl)
        (KCOK.ret (B := 0 + (0 + 0)) ?_))) (by omega)
  dsimp only [liftE2EExpr]
  refine KEOK.conseq (KEOK.some (KEOK.pair
    (Qa := fun (ρ : Env (lΓ (trC4 ℓ))) c => (envHd (envTl (envTl (envTl ρ)))).1 = c)
    (Qb := fun (ρ : Env (lΓ (trC4 ℓ))) (y : (lT (.prod (cB (ℓ := ℓ) 32) (e2eGsTy ℓ))).denote) =>
      (envHd ρ).2 = y.1 ∧ True)
    (kSt fun (.cons _ (.cons _ (.cons _ (.cons _ _)))) _ => rfl)
    (KEOK.pair (Qa := fun (ρ : Env (lΓ (trC4 ℓ))) t => (envHd ρ).2 = t) (Qb := TR)
      (kSt fun (.cons _ _) _ => rfl)
      (keok_drop1 (P' := _) (recMinE (MP := MP) (X := .prod cPlainT (.opt cBV512)) q Δ (.fst (.snd (.snd .v3))) false)
        rfl (recMin_keok k q Δ hPt hF rfl (.fst (.snd (.snd .v3))) false trivial (fun _ => trivial))
        (fun _ _ _ h => ⟨hQEp _ _ h.1.1.2, (hG _ h.1.1.1.1.1).1⟩) (fun _ _ _ _ h => h)))))
    (fun _ h _ => h) (fun ρ _ h _ ⟨⟨_, _, g⟩, heq, h1, h2, _⟩ => by
      dsimp only at h1 h2 ⊢; subst h1 h2 heq
      exact hSome ρ g ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩) le_rfl

abbrev chC0 (ℓ : ℕ) : KECtx ℓ := [e2eChInTy ℓ]
abbrev chC1 (ℓ : ℕ) : KECtx ℓ := e2eCoinsBadT ℓ :: chC0 ℓ
private abbrev chGuardCtx (ℓ : ℕ) : KECtx ℓ := [e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ]

@[expose] def chEpE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (Δ qep : ℕ) :
    Expr (drOO ℓ MP) (chC1 ℓ) (.opt (e2eGsTy ℓ)) :=
  e2eEpMgmtE Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)

private def chArgE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    Expr (drOO ℓ MP) (chGuardCtx ℓ) (e2eSendCallInTy ℓ) :=
  .pair .v0 (.pair (.fst (.snd .v2))
    (.pair (.ite (e2eGsB (.fst .v2)) (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1)))

@[expose] def ChP1 (Rs : Env (lΓ (chC0 ℓ)) → Prop) (ρ : Env (lΓ (chC1 ℓ))) : Prop :=
  Rs (envTl ρ) ∧ Sat aE BV512 (2, 512) (envHd ρ).1

private def chGuardEps (k : ℕ) (ρ : Env (lΓ (chGuardCtx ℓ))) : AEnv (lΓ (chGuardCtx ℓ)) :=
  .cons (gsShpK ℓ Pt (k + 1)) (.cons (shpOf aE _ (envHd (envTl ρ)))
    (.cons (gsShpK ℓ Pt k, shpOf aE _ (envHd (envTl (envTl ρ))).2) .nil))

private theorem chSafeGuard_keok (k Δ : ℕ) (hPt : ∀ p : Pt, (bEnc p).length ≤ 768)
    (hF : Fits w (Δ + k + 2 ^ 33)) {P : Env (lΓ (chGuardCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ → Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) (envHd ρ) ∧
      Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl ρ))).1) :
    KE P (LE (Expr.not (O := drOO ℓ MP) (Γ := chGuardCtx ℓ) (e2eSafeChE Δ .v0 (.fst (.snd .v2))))) TR 0 :=
  keok_liftPure_zero_post (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt) (chGuardEps k) _
    (by simp only [ExprOps, healedByE, leN, pGet, e2eSafeChE, e2eGsTL, e2eGsEpoch, Expr.v0, Expr.v1, Expr.v2, and_self])
    (fun ρ hp _ => match ρ, hP ρ hp with
      | .cons _ (.cons _ (.cons _ .nil)), ⟨h0, h2⟩ => ⟨h0, sat_shpOf aE _ _ rfl, ⟨h2, sat_shpOf aE _ _ rfl⟩, trivial⟩)
    (fun _ _ _ => by
      dsimp only [healedByE, leN, pGet, e2eSafeChE, e2eGsTL, e2eGsEpoch, Expr.v0, Expr.v1, Expr.v2,
        liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, chGuardEps, gsShpK,
        kindUniformShp, liftCtx, liftVar, liftTy]
      and_intros; all_goals first | exact True.intro | (simp only [Fits] at hF ⊢; omega))
    (by simp only [ExprOps, liftPureAtomicExpr, healedByE, leN, pGet, e2eSafeChE, e2eGsTL,
      e2eGsEpoch, Expr.v0, Expr.v1, Expr.v2, and_self]) (fun _ _ => trivial)

theorem chStage_kcok_of_drSend {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEpB : epMax + 1 ≤ 2 ^ 144) (k L q Δ qep : ℕ)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) (hF : Fits w (q + Δ + k + 2 ^ 33))
    (εR : Env (lΓ (chC0 ℓ)) → Shp (lT (.prod .bool (.prod cPlainT (.prod cPlainT (.opt cBV512))))))
    (εT : Env (lΓ ([] : KECtx ℓ)) → AEnv (lΓ ([] : KECtx ℓ)))
    {Rs : Env (lΓ (chC0 ℓ)) → Prop} (hG : ∀ ρ, Rs ρ → SendGuardPre k εR εT ρ)
    {QEp : Env (lΓ (chC1 ℓ)) → Option (lT (e2eGsTy ℓ)).denote → Prop} {Bep : ℕ}
    (hEp : KE (ChP1 Rs) (LE (chEpE ℓ MP Δ qep)) QEp Bep)
    (hQEp : ∀ ρ s, ChP1 Rs ρ → QEp ρ (some s) → Sat aE _ (gsShpK ℓ Pt (k + 1)) s)
    (hW : ∀ ρ s, ChP1 Rs ρ → QEp ρ (some s) →
      GhostSnapWFW epMax (if (envHd (envTl ρ)).2.1 then s.1.2 else s.1.1)) :
    KC Rs (lCC (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (fun _ y => ∀ v, y = some v → (aE (.bytes 32) v.2.1).length ≤ Wct ℓ) (6 + Bep + Bds ℓ) := by
  have hF33 : Fits w (k + 2 ^ 33) := by bound_solve [Fits]
  have hFΔ : Fits w (Δ + k + 2 ^ 33) := by bound_solve [Fits]
  refine sendStage_outer_kcok (X := .prod cPlainT (.prod cPlainT (.opt cBV512))) (Bbody := Bds ℓ)
    k L hPt hF33 εR εT hG (.snd (.snd (.snd (.snd .v0)))) rfl (chEpE ℓ MP Δ qep) hEp _
    (fun _ _ _ hv => by cases hv) ?_
  dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 + (0 + (Bds ℓ + (0 + (0 + 0))))) (KCOK.ite (Qb := TR)
      (chSafeGuard_keok k Δ hPt hFΔ fun _ h => ⟨hQEp _ _ ⟨h.1.1.1, h.1.2⟩ h.2, (hG _ h.1.1.1).1⟩)
      (KCOK.mono (KCOK.ret (kSt fun _ _ _ hv => by cases hv)) (Nat.zero_le _))
      (KCOK.bind (Qa := fun ρ x => x = (LE (chArgE ℓ MP)).eval ρ) (KCOK.ret (kSt fun _ _ => rfl))
        (KCOK.bind (Qa := fun _ (y : (lT (trSendOutT ℓ)).denote) =>
            GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ)
          (KCOK.conseq (wk1_drSendStageCallC_kcok_of hSend hFep hEpB (Γ := chGuardCtx ℓ)
            (P := fun ρ => (ChP1 Rs (envTl (envTl ρ)) ∧ QEp (envTl (envTl ρ)) (some (envHd (envTl ρ)))) ∧
              envHd ρ = (LE (chArgE ℓ MP)).eval (envTl ρ))
            fun (.cons a3 (.cons _ (.cons _ (.cons _ _)))) ⟨⟨h1, hq⟩, he⟩ _ => by
              simp only [envHd, envTl, chArgE, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr,
                liftVar, Expr.eval, Env.get] at he
              change GhostSnapWFW epMax (if a3.2.1 = true then a3.1.1.2 else a3.1.1.1)
              rw [he]; exact hW _ _ h1 hq)
            (fun _ h _ => ⟨⟨⟨h.1.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.2⟩) (fun _ _ _ _ h => h) le_rfl)
          (KCOK.ret (B := 0 + (0 + 0)) ?_)))) (by omega)
  dsimp only [liftE2EExpr]
  let Xc : KETy ℓ := .prod cPlainT (.prod cPlainT (.opt cBV512))
  let msgC : Expr dOO (recMinCtx ℓ Xc) cPlainT :=
    .ite (e2eGsB (.fst .v3)) (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3)))
  exact KEOK.conseq (KEOK.some (KEOK.pair (Qa := TR)
    (Qb := fun _ (y : (lT (.prod (cB (ℓ := ℓ) 32) (e2eGsTy ℓ))).denote) =>
      (aE (.bytes 32) y.1).length ≤ Wct ℓ ∧ True) kT
    (KEOK.pair (Qa := fun _ (t : (lT (cB (ℓ := ℓ) 32)).denote) =>
        (aE (.bytes 32) t).length ≤ Wct ℓ) (Qb := TR)
      (kSt fun (.cons _ _) h => h.2.2)
      (keok_drop1 (P' := _) (recMinE (MP := MP) (X := Xc) q Δ msgC true) rfl
        (recMin_keok k q Δ hPt hF rfl msgC true (by simp only [msgC, e2eGsB, ExprOps, Expr.v3, and_self])
          (fun _ => by
            dsimp only [msgC, e2eGsB, Expr.v3, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero,
              AEnv.get_succ, recMinEps, gsShpK, kindUniformShp, liftCtx, liftVar, liftTy]
            exact ⟨trivial, trivial, trivial⟩))
        (fun _ _ _ h => ⟨hQEp _ _ ⟨h.1.1.1.1.1.1, h.1.1.1.1.2⟩ h.1.1.1.2, (hG _ h.1.1.1.1.1.1).1⟩)
        (fun _ _ _ _ h => h)))))
    (fun _ h _ => h) (fun _ _ _ _ ⟨_, heq, _, hct, _⟩ v hv => by rw [heq] at hv; cases hv; exact hct) le_rfl

theorem chArmKCOK3_of_drSend {Bds Wct : ℕ → ℕ} {BFin : ℕ → ℕ → ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    (hFin : FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BFin)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) :
    ChArmKCOK3 S ℓ Pt MP w hWin cap qc Q_dom (fun ℓ q _ => (6 + 0 + Bds ℓ) + BFin ℓ q (Wct ℓ)) := by
  intro K u k_sh q qep hcap huK hk_sh hu144 hk_sh144 hFq Γ P gsE shE argE Bin hin
  have hFq' : Fits w (q + k_sh + 2 ^ 33) := by bound_solve [Fits]
  have hF1 : Fits w (q + (2 + 1) + K + 2 ^ 33) := by bound_solve [Fits]
  have hF2 : Fits w (qep + (2 + 1) + K + 2 ^ 33) := by bound_solve [Fits]
  have hFep : Fits w (u + 1) := by bound_solve [Fits]
  let Rs : Env [lT (e2eChInTy ℓ)] → Prop :=
    fun ρ => Sat aE _ (gsShpK ℓ Pt K) (envHd ρ).1 ∧ GsWFW u (envHd ρ).1
  have hSt : KC Rs (liftE2ECoinComp (Pt := Pt) (kTgt S ℓ Pt) rfl
        (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep))
      (fun _ y => ∀ v, y = some v → (aE (.bytes 32) v.2.1).length ≤ Wct ℓ) (6 + 0 + Bds ℓ) :=
    chStage_kcok_of_drSend hSend hFep hu144 K 0 q (2 + 1) qep hPt hF1
      (fun ρ => shpOf aE _ (envHd ρ).2) (fun _ => .nil) (Rs := Rs)
      (fun ρ h => ⟨h.1, sat_shpOf aE _ _ rfl, by generalize envTl ρ = e; cases e; trivial⟩)
      (epMgmt_keok (MP := MP) _ rfl K (2 + 1) qep hPt hF2 fun ρ h => h.1.1)
      (fun _ _ _ h => (h _ rfl).1.1)
      (fun _ _ h hq => by
        obtain ⟨_, hs1⟩ := hq _ rfl; rw [hs1]; obtain ⟨hA, hB⟩ := h.1.2; split <;> assumption)
  exact KCOK.mono (chArmKCOK_of_stage q (2 + 1) qep
    (sendArmKCOK_of_finishSend (k := k_sh) (Ba := 0) (B2 := 0)
      (Γ := Γ) (t0 := .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (chArgAtomicTy ℓ Pt)))
      (R0 := fun ρ => ArmShpIn3 ℓ K u k_sh (envHd ρ).1 (envHd ρ).2.1)
      (Qa := fun ρ x => x.1 = (envHd ρ).1) (Rs := Rs)
      (R2 := fun ρ => ArmShpIn3 ℓ K u k_sh (envHd (envTl ρ)).1 (envHd (envTl ρ)).2.1 ∧
        ∀ v, envHd ρ = some v → (aE (.bytes 32) v.2.1).length ≤ Wct ℓ)
      (Q2 := fun ρ y => y.1 = envHd ρ ∧ y.2.1 = (envHd (envTl ρ)).1 ∧ y.2.2.1 = (envHd (envTl ρ)).2.1)
      hin (fun _ _ _ hx => hx) (kSt fun (.cons _ _) _ => rfl)
      (fun (.cons _ _) x hR hx => by show Sat _ _ _ x.1 ∧ GsWFW u x.1; rw [hx]; exact ⟨hR.1.1, hR.1.2⟩)
      hSt (fun _ _ _ hR _ hy => ⟨hR, hy⟩) (kSt fun (.cons _ (.cons _ _)) _ => ⟨rfl, rfl, rfl⟩)
      (fun (.cons _ (.cons _ _)) _ hR ⟨h1, _, h3⟩ =>
        ⟨by rw [h3]; exact hR.1.2, fun v hv => hR.2 v (h1 ▸ hv)⟩)
      hFin hcap hk_sh144 hFq')) (by beta_reduce; omega)

theorem chArmKCOK_of_drSend {Bds Wct : ℕ → ℕ} {BFin : ℕ → ℕ → ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    (hFin : FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BFin)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) :
    ChArmKCOK S ℓ Pt MP w hWin cap qc Q_dom (fun ℓ q _ => (6 + 0 + Bds ℓ) + BFin ℓ q (Wct ℓ)) :=
  fun k q qep hcap hk hFq Γ P gsE shE argE Bin hin =>
    chArmKCOK3_of_drSend hSend hFin hPt k k k q qep hcap le_rfl le_rfl hk hk hFq Γ P gsE shE argE Bin hin
end StageAux

/-! ## §4. TR-Arm `AutoAbsIntV2` Byte-Op Engine (`trOpHooks`) -/

section ByteEngine
private def trOpVal (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) →
      AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
  | .bytesLit m bs, _ => ((bs.length + m.val - 1) / m.val, 9 * bs.length + 1)
  | .bytesLen _, a => ⟨a.2 / 9, false⟩
  | .bytesTakeK _ k, _ => ((k.val + k.val - 1) / k.val, 9 * k.val + 1)
  | .bytesDrop _, a => a.2
  | .bytesCat _ _, a => ((a.1.2 + a.2.2) / 9 + 1, a.1.2 + a.2.2)
  | .bytesEq _ _, _ | .bv256Eq, _ => BoolAbs.top
  | .bv512ToBytes64, _ => (1, 9 * 64 + 1)
  | .bytesToBv256, _ => (1, 256)
  | .u64ToNat, _ => ⟨0 * ℓ + (2 ^ 64 - 1), false⟩
  | o, _ => AbsVal.bot (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).cod o)

private theorem pnat_add_val (a b : ℕ+) : (a + b).val = a.val + b.val := rfl

private theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits; have := Nat.log_le_self 2 n; omega

private def trOpIo (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .bytesLit _ bs, _ => (bs.length + 31) / 32 + 2
  | .bytesLen _, a => a.2 / 288 + (a.2 / 9 + 1) / 256 + 3
  | .bytesTakeK _ k, a => a.2 / 288 + (k.val + 31) / 32 + 3
  | .bytesDrop _, a => (a.1.cap + 1) / 256 + a.2.2 / 144 + 8
  | .bytesCat _ _, a => a.1.2 / 144 + a.2.2 / 144 + 10
  | .bytesEq _ _, a => a.1.2 / 288 + a.2.2 / 288 + 6
  | .bv256Eq, _ => 4
  | .bv512ToBytes64, _ => 5
  | .bytesToBv256, a => a.2 / 288 + 3
  | .u64ToNat, _ => 2
  | _, _ => 0

private def trOpCost : AtomicPureOp → ℕ
  | .bytesLit m bs => m.val + bs.length
  | .bytesLen m => (m.val + 31) / 32 + m.val + 2
  | .bytesTakeK m k => m.val + k.val
  | .bytesDrop m => m.val + 1
  | .bytesCat m n | .bytesEq m n => m.val + n.val
  | .bv256Eq => 2
  | .bv512ToBytes64 => 64
  | .bytesToBv256 => 32
  | .u64ToNat => 64
  | _ => 0

private def trOpWork (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .bytesEq _ _, a => 0 * ℓ + (35 + 13 * (min a.1.2 a.2.2 / 64))
  | o, a => 0 * ℓ + (1600 * trOpCost o + 1600 * trOpIo ℓ Pt o a)

private theorem fits_opFitsK_of_le24 {w X : ℕ} (hWin : RAMWordWindow w) (hX : X ≤ 2 ^ 24) :
    Fits w (opFitsK * w * (X + 1)) := fits_opFitsK_of_le40 hWin (hX.trans (by norm_num))

private theorem fits_of_lt28 {w n : ℕ} (hWin : RAMWordWindow w) (hn : n < 2 ^ 28) : Fits w n :=
  fits_of_lt64 hWin (hn.trans (by norm_num))

private def trOpCond {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → Prop
  | .bytesLit _ _, _ | .bytesLen _, _ | .bytesTakeK _ _, _ | .bytesDrop _, _
  | .bytesCat _ _, _ | .bytesEq _ _, _ | .bv256Eq, _ | .bv512ToBytes64, _
  | .bytesToBv256, _ | .u64ToNat, _ => True
  | _, _ => False

private def trOpHooks (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    OpAbsHooks (atomicPureOps ℓ Pt) (kindBaseAbs ℓ Pt) where
  opVal := trOpVal ℓ Pt; opIo := trOpIo ℓ Pt; opWork := trOpWork ℓ Pt; opCond := trOpCond

private theorem bytes_sat_of_len {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+)
    {bs : List (BitVec 8)} {L : ℕ} (h : bs.length ≤ L) :
    AbsVal.Sat (kindBaseAbs ℓ Pt) w (B m) ((L + m.val - 1) / m.val, 9 * L + 1) bs := by
  refine ⟨Nat.div_le_div_right (by omega), ?_⟩
  change (aEnc ℓ Pt (.bytes m) bs).length ≤ 9 * L + 1; rw [aEnc_bytes_length]; bound_solve

private theorem bytes_len_of_sat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {m : ℕ+} {c L : ℕ}
    {bs : List (BitVec 8)} (h : AbsVal.Sat (kindBaseAbs ℓ Pt) w (B m) (c, 9 * L + 1) bs) :
    bs.length ≤ L := by
  have hm : (aEnc ℓ Pt (.bytes m) bs).length ≤ 9 * L + 1 := h.2
  rw [aEnc_bytes_length] at hm; omega

private theorem trWork_le_of_io {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : AtomicPureOp) (a : AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o))
    (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (hio : (atomicPureOps ℓ Pt).ioW o x ≤ trOpIo ℓ Pt o a := by exact le_rfl)
    (hc : (atomicPureOps ℓ Pt).cost o ≤ trOpCost o := by exact le_rfl)
    (hsz : compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x := by rfl)
    (hw : rkPureOpW ℓ Pt w o x = 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o x := by rfl)
    (hwo : (trOpHooks ℓ Pt).opWork o a = 0 * ℓ + (1600 * trOpCost o + 1600 * trOpIo ℓ Pt o a) := by rfl) :
    rkPureOpW ℓ Pt w o x ≤ (trOpHooks ℓ Pt).opWork o a := by
  rw [hw, hsz, hwo]; bound_solve

private theorem trOpHooks_sound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hWin : RAMWordWindow w) :
    (trOpHooks ℓ Pt).Sound w (rkPureOpW ℓ Pt w) := by
  intro o a x _ hsat hcond
  have bl : ∀ {m : ℕ+} {bs : List (BitVec 8)} {N : ℕ},
      (aEnc ℓ Pt (.bytes m) bs).length ≤ N → 9 * bs.length + 1 ≤ N := fun h => by
    rw [aEnc_bytes_length] at h; exact h
  cases o with
  | bytesLit m bs =>
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit m bs) x ≤ trOpIo ℓ Pt (.bytesLit m bs) a := by
      change 1 + ((bs.length + 31) / 32 + 1) ≤ (bs.length + 31) / 32 + 2; omega
    exact ⟨bytes_sat_of_len m le_rfl, hio, trWork_le_of_io _ a x hio⟩
  | bytesLen m =>
    have hm := bl hsat.2; have hlen : x.length ≤ a.2 / 9 := by omega
    have hb := (_root_.ReductionDsl.bits_mono hlen).trans (bits_le_succ _)
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesLen m) x ≤ trOpIo ℓ Pt (.bytesLen m) a := by
      change (x.length + 31) / 32 + 1 + (bits x.length / 256 + 1) ≤ a.2 / 288 + (a.2 / 9 + 1) / 256 + 3; bound_solve
    have hcost : (atomicPureOps ℓ Pt).cost (.bytesLen m) ≤ trOpCost (.bytesLen m) := by
      have := bits_le_succ m.val; change (m.val + 31) / 32 + bits m.val + 1 ≤ (m.val + 31) / 32 + m.val + 2; bound_solve
    exact ⟨hlen, hio, trWork_le_of_io _ a x hio hcost⟩
  | bytesTakeK m k =>
    have hm := bl hsat.2; have ht := List.length_take_le k.val x
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesTakeK m k) x ≤ trOpIo ℓ Pt (.bytesTakeK m k) a := by
      change (x.length + 31) / 32 + 1 + (((x.take k.val).length + 31) / 32 + 1) ≤ a.2 / 288 + (k.val + 31) / 32 + 3; bound_solve
    exact ⟨bytes_sat_of_len k ht, hio, trWork_le_of_io _ a x hio⟩
  | bytesDrop m =>
    rcases x with ⟨n, bs⟩
    have hn := (_root_.ReductionDsl.bits_mono hsat.1).trans (bits_le_succ _)
    have hd : (bs.drop n).length ≤ bs.length := by list_solve
    have h22 := bl hsat.2.2
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesDrop m) (n, bs) ≤ trOpIo ℓ Pt (.bytesDrop m) a := by
      change (1 + (bits n / 256 + 1) + ((bs.length + 31) / 32 + 1)) + (((bs.drop n).length + 31) / 32 + 1) ≤
        (a.1.cap + 1) / 256 + a.2.2 / 144 + 8; bound_solve
    exact ⟨⟨(Nat.div_le_div_right (by change (bs.drop n).length + m.val - 1 ≤ bs.length + m.val - 1; omega)).trans
        hsat.2.1, by change (aEnc ℓ Pt (.bytes m) (bs.drop n)).length ≤ a.2.2; rw [aEnc_bytes_length]; bound_solve⟩,
      hio, trWork_le_of_io _ a (n, bs) hio⟩
  | bytesCat m n =>
    rcases x with ⟨b1, b2⟩
    have h12 := bl hsat.1.2; have h22 := bl hsat.2.2
    have happ : (b1 ++ b2).length = b1.length + b2.length := List.length_append
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesCat m n) (b1, b2) ≤ trOpIo ℓ Pt (.bytesCat m n) a := by
      change (1 + ((b1.length + 31) / 32 + 1) + ((b2.length + 31) / 32 + 1)) + (((b1 ++ b2).length + 31) / 32 + 1) ≤
        a.1.2 / 144 + a.2.2 / 144 + 10; rw [happ]; bound_solve
    refine ⟨⟨?_, by change (aEnc ℓ Pt (.bytes (m + n)) (b1 ++ b2)).length ≤ a.1.2 + a.2.2; rw [aEnc_bytes_length, happ]; bound_solve⟩,
      hio, trWork_le_of_io _ a (b1, b2) hio⟩
    change ((b1 ++ b2).length + (m + n).val - 1) / (m + n).val ≤ (a.1.2 + a.2.2) / 9 + 1; rw [happ]
    have hpos := (m + n).pos
    have hdiv : (b1.length + b2.length + (m + n).val - 1) / (m + n).val ≤ (b1.length + b2.length) / (m + n).val + 1 :=
      (Nat.div_le_div_right (Nat.sub_le _ 1)).trans (by rw [Nat.add_div_right _ hpos])
    have := Nat.div_le_self (b1.length + b2.length) (m + n).val; bound_solve
  | bytesEq m n =>
    rcases x with ⟨b1, b2⟩
    have h12 := bl hsat.1.2; have h22 := bl hsat.2.2
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq m n) (b1, b2) ≤ trOpIo ℓ Pt (.bytesEq m n) a := by
      change 1 + ((b1.length + 31) / 32 + 1) + ((b2.length + 31) / 32 + 1) + 1 ≤ a.1.2 / 288 + a.2.2 / 288 + 6; bound_solve
    have hdiv : min (bEnc b1).length (bEnc b2).length / w ≤ min a.1.2 a.2.2 / 64 :=
      (Nat.div_le_div_right (min_le_min hsat.1.2 hsat.2.2)).trans (Nat.div_le_div_left hWin.1 (by decide))
    have hb := Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_le_min w (bEnc b1).length (bEnc b2).length
    exact ⟨trivial, hio, by dsimp only [rkPureOpW, trOpHooks, trOpWork]; bound_solve⟩
  | bv256Eq => exact ⟨trivial, le_rfl, trWork_le_of_io _ a x⟩
  | bv512ToBytes64 =>
    have hy := CryptoVerification.LibsignalSpqrV1.coinBytes_length x
    have hio : (atomicPureOps ℓ Pt).ioW .bv512ToBytes64 x ≤ 5 := by
      change 2 + ((CryptoVerification.LibsignalSpqrV1.coinBytes x).length + 31) / 32 + 1 ≤ 5; rw [hy]
    exact ⟨bytes_sat_of_len 64 hy.le, hio, trWork_le_of_io _ a x hio⟩
  | bytesToBv256 =>
    have hm := bl hsat.2
    have hio : (atomicPureOps ℓ Pt).ioW .bytesToBv256 x ≤ a.2 / 288 + 3 := by
      change ((x.length + 31) / 32 + 1) + 1 ≤ a.2 / 288 + 3; bound_solve
    exact ⟨sat_bv256_any _, hio, trWork_le_of_io _ a x hio⟩
  | u64ToNat =>
    have hb : bits x.toNat ≤ 65 := bits_le_of_le_pow (Nat.le_of_lt x.isLt)
    have hio : (atomicPureOps ℓ Pt).ioW .u64ToNat x ≤ 2 := by change 1 + (bits x.toNat / 256 + 1) ≤ 2; bound_solve
    exact ⟨by change x.toNat ≤ 0 * ℓ + (2 ^ 64 - 1); have := x.isLt; bound_solve, hio, trWork_le_of_io _ a x hio⟩
  | _ => exact hcond.elim
end ByteEngine

/-! ## §5. `Kem768` Query Budgets & Wire-Length Bounds -/

@[expose] def bqKem768FromSeed17 : ℕ := 32000000
@[expose] def bqKem768Encaps1_17 : ℕ := 76000000
@[expose] def bqKem768ValidPk17 : ℕ := 85000000
@[expose] def bqKem768Encaps2_17 : ℕ := 97000000
@[expose] def bqKem768Decaps17 : ℕ := 85000000

section Kem768Qry
variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)

private theorem mk_kem768_qry [Inhabited Pt] (op : AtomicSpqrKemOp) (N Bq Kl Cap Raw : ℕ)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
        (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (spqrKTag S ℓ Pt MP w hWin op))
        (adm_noTbl _ (e2eOpCod_adm MP _ (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op)))) ≤ Kl)
    (hB : 321 * N + 2 * Raw + (Kl + 1) * (Cap + 1) + 7426 ≤ Bq)
    (hdynF : isDynAnsE2EOp (spqrAOp ℓ MP op) = false := by rfl)
    (hpowF : isPow8E2EOp (spqrAOp ℓ MP op) = false := by rfl)
    (hcap : e2eOpGuardCap ℓ (spqrAOp ℓ MP op) = Cap := by dsimp only [e2eOpGuardCap, spqrAOp]; try norm_num)
    (hraw : e2eOpRawExt ℓ (spqrAOp ℓ MP op) 0 = Raw := by dsimp only [e2eOpRawExt, spqrAOp]; try norm_num) :
    SpqrQryOK S ℓ w Pt MP hWin (kQC17 S ℓ w Pt MP hWin) TR op N Bq :=
  fun x hx => ⟨mk_static_xq17_le S ℓ w Pt MP hWin (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op)
    hdynF hpowF x Kl Cap Raw N Bq hk hcap hraw hx hB, trivial⟩

local macro "kem_layK" : tactic => `(tactic|
  exact (layK_sLay_le ℓ Pt _ _).trans (by
    dsimp only [spqrKTag, spqrAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, AtomicSpqrKemOp.cod, B, BV256, layKB]; omega))

private theorem kem768QryOK_xq17 [Inhabited Pt] :
    SpqrQryOK S ℓ w Pt MP hWin (kQC17 S ℓ w Pt MP hWin) TR .kem768FromSeed 1024 bqKem768FromSeed17 ∧
    SpqrQryOK S ℓ w Pt MP hWin (kQC17 S ℓ w Pt MP hWin) TR .kem768Encaps1 (2 ^ 17) bqKem768Encaps1_17 ∧
    SpqrQryOK S ℓ w Pt MP hWin (kQC17 S ℓ w Pt MP hWin) TR .kem768ValidPk (2 ^ 18) bqKem768ValidPk17 ∧
    SpqrQryOK S ℓ w Pt MP hWin (kQC17 S ℓ w Pt MP hWin) TR .kem768Encaps2 (2 ^ 18) bqKem768Encaps2_17 ∧
    SpqrQryOK S ℓ w Pt MP hWin (kQC17 S ℓ w Pt MP hWin) TR .kem768Decaps (2 ^ 18) bqKem768Decaps17 :=
  ⟨mk_kem768_qry S ℓ w Pt MP hWin .kem768FromSeed 1024 bqKem768FromSeed17 465 65536 131072 (by kem_layK) (by unfold bqKem768FromSeed17; norm_num),
   mk_kem768_qry S ℓ w Pt MP hWin .kem768Encaps1 (2 ^ 17) bqKem768Encaps1_17 500 65536 131072 (by kem_layK) (by unfold bqKem768Encaps1_17; norm_num),
   mk_kem768_qry S ℓ w Pt MP hWin .kem768ValidPk (2 ^ 18) bqKem768ValidPk17 25 1024 131072 (by kem_layK) (by unfold bqKem768ValidPk17; norm_num),
   mk_kem768_qry S ℓ w Pt MP hWin .kem768Encaps2 (2 ^ 18) bqKem768Encaps2_17 182 65536 131072 (by kem_layK) (by unfold bqKem768Encaps2_17; norm_num),
   mk_kem768_qry S ℓ w Pt MP hWin .kem768Decaps (2 ^ 18) bqKem768Decaps17 182 1024 131072 (by kem_layK) (by unfold bqKem768Decaps17; norm_num)⟩
end Kem768Qry

/-! ## §6. `Fix1275` Continuation & `AutoAbsIntV2` Certificate -/

section Fix1275
abbrev ST (ℓ : ℕ) (Pt : Type) : KATy ℓ Pt := .prod (B 512) (.opt .bool)
abbrev P2 (ℓ : ℕ) (Pt : Type) : KATy ℓ Pt := .prod (B 2048) (B 2048)
abbrev P64 (ℓ : ℕ) (Pt : Type) : KATy ℓ Pt := .prod (B 64) (B 64)

section Cont
variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
  {K : CryptoVerification.LibsignalSpqrV1.MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

@[expose] def errInitE (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {Γ : KACtx ℓ Pt} : Expr (atomicE2EOps ℓ P C K decT encT) (B 2080 :: Γ) (ST ℓ Pt) :=
  .pair (emb.pureE (.bytesTakeK 2080 512) (emb.pureE (.bytesDrop 2080) (.pair (.nat 1536) .v0))) .none

@[expose] def needsFlipE {Γ : KACtx ℓ Pt} :
    Expr (atomicE2EOps ℓ P C K decT encT) (ST ℓ Pt :: B 2080 :: Γ) .bool :=
  .caseOpt (.snd .v0) (.bool false) .v0

@[expose] def initSwapE (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {Γ : KACtx ℓ Pt} : Expr (atomicE2EOps ℓ P C K decT encT) (ST ℓ Pt :: B 2080 :: Γ) (P2 ℓ Pt) :=
  .pair (emb.pureE (.bytesTakeK 2080 2048) .v1) (emb.pureE (.bytesLit 2048 []) .unit)

@[expose] def finalE (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {Γ : KACtx ℓ Pt} :
    Expr (atomicE2EOps ℓ P C K decT encT) (P2 ℓ Pt :: ST ℓ Pt :: B 2080 :: Γ) (B 2080) :=
  emb.pureE (.bytesTakeK (2048 + 32) 2080) (emb.pureE (.bytesCat 2048 32) (.pair (.snd .v0)
    (emb.pureE (.bytesTakeK 2080 32) (emb.pureE (.bytesDrop 2080) (.pair (.nat 2048) .v2)))))

@[expose] def fixK (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) T}
    {Γ : KACtx ℓ Pt} : Comp (atomicE2EOps ℓ P C K decT encT) I (B 2080 :: Γ) (B 2080) :=
  .bind (.iter 256 (errInitE emb) (.ret (issue1275ScanStepE emb))) (.ite needsFlipE
    (.bind (.iter 32 (initSwapE emb) (swapChunk64StepC emb)) (.ret (finalE emb))) (.ret .v1))

@[expose] def ren1 {S₀ : _root_.ReductionDsl.Sig} {Γ : List (Ty S₀)} {a : Ty S₀} :
    ∀ {u}, Var [a] u → Var (a :: Γ) u
  | _, .zero => .zero

private theorem issue1275FixEsC_eq {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) T} {Γ : KACtx ℓ Pt}
    (esE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (B 2080)) :
    issue1275FixEsC (e2eEmbed ℓ P C K decT encT) (I := I) esE =
      .bind (.ret esE) (renComp ren1 (fixK (e2eEmbed ℓ P C K decT encT) (I := I) (Γ := []))) := by
  unfold issue1275FixEsC fixK errInitE needsFlipE initSwapE finalE; simp only [renComp, renExpr]; rfl
end Cont

@[expose] def bFixK (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) : ℕ :=
  (27200 * (errInitE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := [])).cost +
      256 * (27200 * 1096)) +
    (0 + (27200 * (initSwapE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := [])).cost +
      32 * (27200 * 26320) +
      27200 * (finalE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := [])).cost))

section FixProofs
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom
local notation "kBA" => kindBaseAbs ℓ Pt
local notation "aE" => aEnc ℓ Pt
local notation "AOK" => AutoExprOKRel (O := atomicPureOps ℓ Pt) w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)

local macro "tr_auto" : tactic => `(tactic|
  auto_expr_v2 (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin)
    base:= (dsimp only [kindBaseAbs, shpBaseAbs, trOpHooks, trOpVal, trOpIo, trOpCost, trOpWork,
      trOpCond, pnat_add_val, PNat.val_ofNat, List.length_cons, List.length_nil])
    leaf:= (
      (try dsimp only [trOpVal, trOpIo, trOpCost, trOpWork, trOpCond, pnat_add_val, PNat.val_ofNat,
        List.length_cons, List.length_nil])
      first
        | (apply fits_opFitsK_of_le24 hWin; omega)
        | (apply fits_of_lt28 hWin; omega)
        | omega
        | (simp only [Nat.add_eq, Nat.mul_eq]; omega)))

private abbrev aB (m : ℕ+) (L : ℕ) : AbsVal kBA (B m) := ((L + m.val - 1) / m.val, 9 * L + 1)

private theorem sat_p2 {m : ℕ+} {L : ℕ} {x : (Ty.prod (B m) (B m)).denote}
    (h : x.1.length ≤ L ∧ x.2.length ≤ L) :
    AbsVal.Sat kBA w (.prod (B m) (B m)) (aB m L, aB m L) x :=
  ⟨bytes_sat_of_len m h.1, bytes_sat_of_len m h.2⟩

private theorem len_p2 {m : ℕ+} {L : ℕ} {x : (Ty.prod (B m) (B m)).denote}
    (h : AbsVal.Sat kBA w (.prod (B m) (B m)) (aB m L, aB m L) x) :
    x.1.length ≤ L ∧ x.2.length ≤ L := ⟨bytes_len_of_sat h.1, bytes_len_of_sat h.2⟩

private theorem sat_optBool_any (o : Option Bool) :
    AbsVal.Sat kBA w (.opt .bool) (.any, BoolAbs.top) o := by cases o <;> trivial

private theorem trNat (hWin : RAMWordWindow w) {Γ : KACtx ℓ Pt}
    {ε : AbsEnv kBA Γ} (n : ℕ) (hn : n < 2 ^ 28 := by norm_num) :
    AOK ε RelTrue (.nat n) (NatAbs.mk n true) PostTrue 0 :=
  autoExprRel_nat n (fits_of_lt28 hWin hn)

private theorem trAutoKE {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {ε : AbsEnv kBA Γ}
    {u : AbsVal kBA t} {B : ℕ} (e : AExpr ℓ MP Γ t) (hp : ExprOps IsPureE2EOp e)
    (hA : AOK ε RelTrue (pureifyExpr e hp) u PostTrue B)
    (hIn : ∀ ρ, P ρ → AbsEnv.Sat kBA w ε ρ ∧ RelTrue ρ)
    (hOut : ∀ ρ y, P ρ → AbsVal.Sat kBA w t u y → PostTrue ρ y → Q ρ y) : KE P e Q B :=
  keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom) e hp hA hIn hOut

private theorem keok_ren1 {a t : KATy ℓ Pt} {Δ : KACtx ℓ Pt}
    {P0 : Env [a] → Prop} {P : Env (a :: Δ) → Prop} {e : AExpr ℓ MP [a] t}
    {Q : Env (a :: Δ) → t.denote → Prop} {Q0 : Env [a] → t.denote → Prop} {B : ℕ}
    (he : KE P0 e Q0 B) (hP : ∀ ρ, P ρ → P0 (.cons (envHd ρ) .nil))
    (hQ : ∀ ρ y, P ρ → Q0 (.cons (envHd ρ) .nil) y → Q ρ y) : KE P (renExpr ren1 e) Q B :=
  KEOK.renExpr ren1 he fun (.cons x _) hp' hF =>
    ⟨.cons x .nil, hP _ hp', ⟨hF.1, trivial⟩,
      (fun _ v => by cases v with | zero => rfl | succ v => nomatch v), fun y hy => hQ _ y hp' hy⟩

private theorem scanStep_keok {Δ : KACtx ℓ Pt} :
    KE (fun (ρ : Env (ST ℓ Pt :: Δ)) => (envHd ρ).1.length ≤ 512)
      (issue1275ScanStepE EMB (Γ := Δ)) (fun _ y => y.1.length ≤ 512) (27200 * 1096) := by
  rw [show issue1275ScanStepE EMB (Γ := Δ) = renExpr ren1 (issue1275ScanStepE EMB (Γ := [])) by
    unfold issue1275ScanStepE boolOrE bytes2EqLitE; simp only [renExpr]; rfl]
  let aSt : AbsVal kBA (ST ℓ Pt) := (aB 512 512, (.any, BoolAbs.top))
  have hp : ExprOps IsPureE2EOp (issue1275ScanStepE EMB (Γ := [])) := by
    simp [issue1275ScanStepE, boolOrE, bytes2EqLitE, Expr.v0, Expr.v1, ExprOps, IsPureE2EOp]
  have hAuto : AOK (.cons aSt .nil) RelTrue (pureifyExpr _ hp) aSt PostTrue (27200 * 1096) := by
    dsimp only [issue1275ScanStepE, boolOrE, bytes2EqLitE, pureifyExpr, exprUnInl, aSt, aB]
    have hw64 := hWin.1; have hw192 := hWin.2; tr_auto
  refine keok_ren1 (a := ST ℓ Pt) (t := ST ℓ Pt)
    (P0 := fun (ρ : Env [ST ℓ Pt]) => (envHd ρ).1.length ≤ 512)
    (Q0 := fun _ (y : (ST ℓ Pt).denote) => y.1.length ≤ 512)
    (trAutoKE _ hp hAuto (fun (.cons ⟨_, fl⟩ .nil) hρ =>
        ⟨⟨⟨bytes_sat_of_len 512 hρ, sat_optBool_any fl⟩, trivial⟩, trivial⟩)
      (fun _ _ _ hsy _ => bytes_len_of_sat hsy.1)) (fun _ h => h) (fun _ _ _ h => h)

private theorem trOp_step (hWin : RAMWordWindow w) (o : AtomicPureOp) {Γ : KACtx ℓ Pt}
    {ε : AbsEnv kBA Γ} {e : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom o)}
    {a : AbsVal kBA ((atomicPureOps ℓ Pt).dom o)}
    {Pe : Env Γ → ((atomicPureOps ℓ Pt).dom o).denote → Prop} {we wOut : ℕ}
    (he : AOK ε RelTrue e a Pe we) (hc : trOpCond o a)
    (hcap : AbsVal.Caps kBA w ((atomicPureOps ℓ Pt).cod o) (trOpVal ℓ Pt o a))
    (hfit : Fits w (opFitsK * w * (trOpIo ℓ Pt o a + 1))) (hw : we + trOpWork ℓ Pt o a ≤ wOut) :
    AOK ε RelTrue (.op (O := atomicPureOps ℓ Pt) o e) (trOpVal ℓ Pt o a) PostTrue wOut :=
  autoExprRel_op_hook (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin) o he _ _ _ hc rfl rfl rfl hcap hfit hw

local macro "tr_step_tac" hWin:ident : tactic => `(tactic|
  (first
    | exact trivial
    | (dsimp +zetaDelta only [AbsEnv.get, trOpCond, trOpVal, kindBaseAbs, shpBaseAbs, aB, PNat.val_ofNat]; omega)
    | (apply fits_of_lt28 $hWin; dsimp +zetaDelta only [AbsEnv.get, trOpVal, kindBaseAbs, shpBaseAbs, aB, PNat.val_ofNat]; omega)
    | (apply fits_opFitsK_of_le24 $hWin; dsimp +zetaDelta only [AbsEnv.get, trOpVal, trOpIo, aB, PNat.val_ofNat]; omega)
    | (dsimp +zetaDelta only [AbsEnv.get, trOpVal, trOpWork, trOpCost, trOpIo, pnat_add_val, aB, PNat.val_ofNat]; omega)))

local macro "tr_op!" hWin:ident "," o:term "," e:term "," w:term : term =>
  `(by refine trOp_step (hWin := $hWin) $o $e (wOut := $w) ?_ ?_ ?_ ?_ <;> tr_step_tac $hWin)

private theorem pairStep_keok {Δ : KACtx ℓ Pt} :
    KE (fun (ρ : Env (P64 ℓ Pt :: Δ)) => (envHd ρ).1.length ≤ 64 ∧ (envHd ρ).2.length ≤ 64)
      (swapPairsStep64E EMB (Γ := Δ)) (fun _ y => y.1.length ≤ 64 ∧ y.2.length ≤ 64) 3000000 := by
  rw [show swapPairsStep64E EMB (Γ := Δ) = renExpr ren1 (swapPairsStep64E EMB (Γ := [])) by
    unfold swapPairsStep64E; simp only [renExpr]; rfl]
  let aP64 : AbsVal kBA (P64 ℓ Pt) := (aB 64 64, aB 64 64)
  have hp : ExprOps IsPureE2EOp (swapPairsStep64E EMB (Γ := [])) := by
    simp [swapPairsStep64E, Expr.v0, ExprOps, IsPureE2EOp]
  have hAuto : AOK (.cons aP64 .nil) RelTrue (pureifyExpr _ hp) aP64 PostTrue 3000000 := by
    dsimp only [swapPairsStep64E, pureifyExpr, exprUnInl, Expr.v0]
    let ε0 : AbsEnv kBA [P64 ℓ Pt] := .cons aP64 .nil
    have hV0 : AOK ε0 RelTrue (.var .zero) aP64 PostTrue 0 := autoExprRel_var .zero
    have hRem := autoExprRel_fst hV0; have hAcc := autoExprRel_snd hV0
    have hLen := tr_op! hWin, .bytesLen 64, hRem, 200000
    have hCond := autoExprRel_lt (trNat hWin (ε := ε0) 1) hLen (wOut := 200000) (by omega)
    have hB0 := tr_op! hWin, .bytesTakeK 64 1, hRem, 200000
    have hDrop1 := tr_op! hWin, .bytesDrop 64, (autoExprRel_pair (trNat hWin (ε := ε0) 1) hRem (wOut := 0) le_rfl), 200000
    have hB1 := tr_op! hWin, .bytesTakeK 64 1, hDrop1, 400000
    have hSw2 := tr_op! hWin, .bytesCat 1 1, (autoExprRel_pair hB1 hB0 (wOut := 600000) (by omega)), 700000
    have hRest := tr_op! hWin, .bytesDrop 64, (autoExprRel_pair (trNat hWin (ε := ε0) 2) hRem (wOut := 0) le_rfl), 200000
    have hCat2 := tr_op! hWin, .bytesCat 64 (1 + 1), (autoExprRel_pair hAcc hSw2 (wOut := 700000) (by omega)), 1000000
    have hAcc' := tr_op! hWin, .bytesTakeK (64 + (1 + 1)) 64, hCat2, 1400000
    exact autoExprRel_ite_simple hCond (autoExprRel_pair hRest hAcc' (wOut := 1600000) (by omega)) hV0 (by omega) (by omega)
  refine keok_ren1 (a := P64 ℓ Pt) (t := P64 ℓ Pt)
    (P0 := fun (ρ : Env [P64 ℓ Pt]) => (envHd ρ).1.length ≤ 64 ∧ (envHd ρ).2.length ≤ 64)
    (Q0 := fun _ (y : (P64 ℓ Pt).denote) => y.1.length ≤ 64 ∧ y.2.length ≤ 64)
    (trAutoKE _ hp hAuto (fun (.cons _ .nil) hρ => ⟨⟨sat_p2 hρ, trivial⟩, trivial⟩)
      (fun _ _ _ hsy _ => len_p2 hsy)) (fun _ h => h) (fun _ _ _ h => h)

private theorem chunkStep_kcok {Δ : KACtx ℓ Pt} :
    KC (fun (ρ : Env (P2 ℓ Pt :: Δ)) => (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048)
      (swapChunk64StepC EMB (I := kTgt S ℓ Pt) (Γ := Δ))
      (fun _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048) (27200 * 26320) := by
  rw [show swapChunk64StepC EMB (I := kTgt S ℓ Pt) (Γ := Δ) =
      renComp ren1 (swapChunk64StepC EMB (I := kTgt S ℓ Pt) (Γ := [])) by
    unfold swapChunk64StepC swapPairsStep64E; simp only [renComp, renExpr]; rfl]
  refine KCOK.renComp ren1
    (P := fun (ρ : Env [P2 ℓ Pt]) => (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048)
    (Q := fun _ (y : (P2 ℓ Pt).denote) => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048) ?_
    (fun (.cons x _) h hF => ⟨.cons x .nil, h, ⟨hF.1, trivial⟩,
      (fun _ v => by cases v with | zero => rfl | succ v => nomatch v), fun _ hy => hy⟩)
  unfold swapChunk64StepC
  have hw64 := hWin.1; have hw192 := hWin.2
  have hpCond : ExprOps IsPureE2EOp (.lt (.nat 63) ((EMB).pureE (.bytesLen 2048) (.fst .v0)) : AExpr ℓ MP [P2 ℓ Pt] .bool) := by
    simp [Expr.v0, ExprOps, IsPureE2EOp]
  have hCond : AOK (.cons (aB 2048 2048, aB 2048 2048) .nil) RelTrue (pureifyExpr _ hpCond) BoolAbs.top PostTrue 10000000 := by
    dsimp only [pureifyExpr, exprUnInl, aB]; tr_auto
  have hpInit : ExprOps IsPureE2EOp (.pair ((EMB).pureE (.bytesTakeK 2048 64) (.fst .v0)) ((EMB).pureE (.bytesLit 64 []) .unit) :
      AExpr ℓ MP [P2 ℓ Pt] (P64 ℓ Pt)) := by simp [Expr.v0, ExprOps, IsPureE2EOp]
  have hInit : AOK (.cons (aB 2048 2048, aB 2048 2048) .nil) RelTrue (pureifyExpr _ hpInit) (aB 64 64, aB 64 64) PostTrue 15000000 := by
    dsimp only [pureifyExpr, exprUnInl, aB]; tr_auto
  have hpTail : ExprOps IsPureE2EOp (.pair ((EMB).pureE (.bytesDrop 2048) (.pair (.nat 64) (.fst .v1)))
      ((EMB).pureE (.bytesTakeK (2048 + 64) 2048) ((EMB).pureE (.bytesCat 2048 64) (.pair (.snd .v1) (.snd .v0)))) :
      AExpr ℓ MP [P64 ℓ Pt, P2 ℓ Pt] (P2 ℓ Pt)) := by simp [Expr.v0, Expr.v1, ExprOps, IsPureE2EOp]
  have hTail : AOK (.cons (aB 64 64, aB 64 64) (.cons (aB 2048 2048, aB 2048 2048) .nil)) RelTrue
      (pureifyExpr _ hpTail) (aB 2048 2048, aB 2048 2048) PostTrue 40000000 := by
    dsimp only [pureifyExpr, exprUnInl, Expr.v0, Expr.v1]
    let εT : AbsEnv kBA [P64 ℓ Pt, P2 ℓ Pt] := .cons (aB 64 64, aB 64 64) (.cons (aB 2048 2048, aB 2048 2048) .nil)
    have hV0 : AOK εT RelTrue (.var .zero) (aB 64 64, aB 64 64) PostTrue 0 := autoExprRel_var .zero
    have hV1 : AOK εT RelTrue (.var (.succ .zero)) (aB 2048 2048, aB 2048 2048) PostTrue 0 := autoExprRel_var (.succ .zero)
    have hDrop := tr_op! hWin, .bytesDrop 2048, (autoExprRel_pair (trNat hWin (ε := εT) 64) (autoExprRel_fst hV1) (wOut := 0) le_rfl), 5000000
    have hCat := tr_op! hWin, .bytesCat 2048 64, (autoExprRel_pair (autoExprRel_snd hV1) (autoExprRel_snd hV0) (wOut := 0) le_rfl), 5000000
    have hTk := tr_op! hWin, .bytesTakeK (2048 + 64) 2048, hCat, 15000000
    exact autoExprRel_pair hDrop hTk (wOut := 40000000) (by omega)
  exact KCOK.mono (KCOK.ite (Qb := TR)
    (trAutoKE _ hpCond hCond (fun (.cons _ .nil) h => ⟨⟨sat_p2 h, trivial⟩, trivial⟩) (fun _ _ _ _ _ => trivial))
    (KCOK.bind (a := P64 ℓ Pt)
      (KCOK.iter_pure 32 hpInit (fun _ _ y => y.1.length ≤ 64 ∧ y.2.length ≤ 64) (fits_of_lt64 hWin (by decide))
        (trAutoKE _ hpInit hInit (fun (.cons _ .nil) h => ⟨⟨sat_p2 h.1, trivial⟩, trivial⟩) (fun _ _ _ hsy _ => len_p2 hsy))
        (fun _ _ => KCOK.ret (KEOK.conseq (pairStep_keok (Δ := [P2 ℓ Pt])) (fun _ h _ => h.2) (fun _ _ _ _ h => h) le_rfl)))
      (KCOK.ret (trAutoKE _ hpTail hTail
        (fun (.cons _ (.cons _ .nil)) h => ⟨⟨sat_p2 h.2, sat_p2 h.1.1, trivial⟩, trivial⟩) (fun _ _ _ hsy _ => len_p2 hsy))))
    (KCOK.mono (B := 0) (B' := (15000000 + 32 * 3000000) + 40000000)
      (KCOK.ret (kSt fun (.cons _ _) h => h.1)) (by omega))) (by omega)

local macro "tr_cost" : tactic => `(tactic| (
  dsimp only [Expr.cost, atomicE2EOps, _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
    Sum.elim, atomicPureOps, AtomicPureOp.cost, PNat.add_coe, PNat.val_ofNat, List.length_nil,
    Expr.v0, Expr.v1, Expr.v2]; try decide))

private theorem fixK_kcok : KC (fun (ρ : Env [B 2080]) => (envHd ρ).length ≤ 7281)
      (fixK EMB (I := kTgt S ℓ Pt) (Γ := []))
      (fun _ y => (aE (.bytes 2080) y).length ≤ 2 ^ 16) (bFixK ℓ Pt MP) := by
  let aSt : AbsVal kBA (ST ℓ Pt) := (aB 512 512, (.any, BoolAbs.top))
  have hw64 := hWin.1; have hw192 := hWin.2
  have hpErr : ExprOps IsPureE2EOp (errInitE EMB (Γ := [])) := by simp [errInitE, Expr.v0, ExprOps, IsPureE2EOp]
  have hErrA : AOK (.cons (aB 2080 7281) .nil) RelTrue (pureifyExpr _ hpErr) aSt PostTrue (27200 * (errInitE EMB (Γ := [])).cost) := by
    rw [show (errInitE EMB (Γ := [])).cost = 4688 by unfold errInitE; tr_cost]
    dsimp only [errInitE, pureifyExpr, exprUnInl, aSt, aB]; tr_auto
  have hpSwap : ExprOps IsPureE2EOp (initSwapE EMB (Γ := [])) := by simp [initSwapE, Expr.v1, ExprOps, IsPureE2EOp]
  have hSwapA : AOK (.cons aSt (.cons (aB 2080 7281) .nil)) RelTrue (pureifyExpr _ hpSwap)
      (aB 2048 2048, aB 2048 2048) PostTrue (27200 * (initSwapE EMB (Γ := [])).cost) := by
    rw [show (initSwapE EMB (Γ := [])).cost = 6179 by unfold initSwapE; tr_cost]
    dsimp only [initSwapE, pureifyExpr, exprUnInl, aSt, aB]; tr_auto
  have hpFin : ExprOps IsPureE2EOp (finalE EMB (Γ := [])) := by simp [finalE, Expr.v0, Expr.v2, ExprOps, IsPureE2EOp]
  have hFinA : AOK (.cons (aB 2048 2048, aB 2048 2048) (.cons aSt (.cons (aB 2080 7281) .nil))) RelTrue
      (pureifyExpr _ hpFin) (aB 2080 2080) PostTrue (27200 * (finalE EMB (Γ := [])).cost) := by
    rw [show (finalE EMB (Γ := [])).cost = 10450 by unfold finalE; tr_cost]
    dsimp only [finalE, pureifyExpr, exprUnInl, Expr.v0, Expr.v2]
    let εF : AbsEnv kBA [P2 ℓ Pt, ST ℓ Pt, B 2080] := .cons (aB 2048 2048, aB 2048 2048) (.cons aSt (.cons (aB 2080 7281) .nil))
    have hV0 : AOK εF RelTrue (.var .zero) (aB 2048 2048, aB 2048 2048) PostTrue 0 := autoExprRel_var .zero
    have hV2 : AOK εF RelTrue (.var (.succ (.succ .zero))) (aB 2080 7281) PostTrue 0 := autoExprRel_var (.succ (.succ .zero))
    have hDrop := tr_op! hWin, .bytesDrop 2080, (autoExprRel_pair (trNat hWin (ε := εF) 2048) hV2 (wOut := 0) le_rfl), 5000000
    have hTk32 := tr_op! hWin, .bytesTakeK 2080 32, hDrop, 10000000
    have hCat := tr_op! hWin, .bytesCat 2048 32, (autoExprRel_pair (autoExprRel_snd hV0) hTk32 (wOut := 10000000) (by omega)), 15000000
    exact tr_op! hWin, .bytesTakeK (2048 + 32) 2080, hCat, 27200 * 10450
  unfold fixK bFixK
  exact KCOK.bind (a := ST ℓ Pt) (Qa := fun _ y => y.1.length ≤ 512)
    (KCOK.iter_pure 256 hpErr (fun _ _ y => y.1.length ≤ 512) (fits_of_lt64 hWin (by decide))
      (trAutoKE _ hpErr hErrA (fun (.cons _ .nil) h => ⟨⟨bytes_sat_of_len 2080 h, trivial⟩, trivial⟩) (fun _ _ _ hsy _ => bytes_len_of_sat hsy.1))
      (fun _ _ => KCOK.ret (KEOK.conseq (scanStep_keok (Δ := [B 2080])) (fun _ h _ => h.2) (fun _ _ _ _ h => h) le_rfl)))
    (KCOK.ite (Qb := TR) kT
      (KCOK.bind (a := P2 ℓ Pt) (Qa := fun _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048)
        (KCOK.iter_pure 32 hpSwap (fun _ _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048) (fits_of_lt64 hWin (by decide))
          (trAutoKE _ hpSwap hSwapA (fun (.cons ⟨_, fl⟩ (.cons _ .nil)) h =>
              ⟨⟨⟨bytes_sat_of_len 512 h.1.2, sat_optBool_any fl⟩, bytes_sat_of_len 2080 h.1.1, trivial⟩, trivial⟩)
            (fun _ _ _ hsy _ => len_p2 hsy))
          (fun _ _ => KCOK.conseq (chunkStep_kcok (Δ := [ST ℓ Pt, B 2080])) (fun _ h _ => h.2) (fun _ _ _ _ h => h) le_rfl))
        (KCOK.ret (trAutoKE _ hpFin hFinA (fun (.cons _ (.cons ⟨_, fl⟩ (.cons _ .nil))) h =>
            ⟨⟨sat_p2 h.2, ⟨bytes_sat_of_len 512 h.1.1.2, sat_optBool_any fl⟩, bytes_sat_of_len 2080 h.1.1.1, trivial⟩, trivial⟩)
          (fun _ _ _ hsy _ => hsy.2.trans (by norm_num)))))
      (KCOK.mono (KCOK.ret (kSt fun (.cons _ (.cons x _)) h => by
        have hx : x.length ≤ 7281 := h.1.1
        simp only [Expr.v1, Expr.eval, Env.get, aEnc_bytes_length]; bound_solve)) (Nat.zero_le _)))

theorem fix1275KCOK_of_hPt (_ : ∀ p : Pt, (bEnc p).length ≤ 768) :
    Fix1275KCOK S ℓ Pt MP w hWin cap qc Q_dom (bFixK ℓ Pt MP) := by
  intro _ _ _ Γ P esE Be he
  rw [issue1275FixEsC_eq]
  exact KCOK.bind (Qa := fun _ y => (aE (.bytes 2080) y).length ≤ 2 ^ 16) (KCOK.ret he)
    (KCOK.renComp ren1 fixK_kcok fun (.cons x _) ⟨_, hx⟩ hf =>
      ⟨.cons x .nil, by simp only [envHd] at hx ⊢; rw [aEnc_bytes_length] at hx; bound_solve, ⟨hf.1, trivial⟩,
        (fun _ v => by cases v with | zero => rfl | succ v' => nomatch v'), fun _ hy => hy⟩)
end FixProofs
end Fix1275

/-! ## §7. `HonestExch` & `NextCand` Certificates -/

section HonestNext
variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : KindQC S ℓ w Pt MP hWin)
  (Q_dom : KindQDom S ℓ w Pt MP hWin)

local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom
local notation "aE" => aEnc ℓ Pt
local notation "kBA" => kindBaseAbs ℓ Pt

@[expose] def HonestExchKCOK (BHon : ℕ) : Prop :=
  ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → Fits w (2 ^ 33) →
  ∀ (Γ : KACtx ℓ Pt) (P : Env Γ → Prop) (seedE : AExpr ℓ MP Γ BV512) (randE : AExpr ℓ MP Γ BV256) (Bs Br : ℕ),
    KE P seedE TR Bs → KE P randE TR Br →
    KC P (honestExchangeFailsC EMB (I := kTgt S ℓ Pt) seedE randE) TR (Bs + Br + BHon)

@[expose] def hxEqW : ℕ := 2 ^ 20
@[expose] def encRandC : ℕ := 1600 * 2 ^ 10
@[expose] def nextCandCondC (ℓ : ℕ) : ℕ := 1600 * (2 * ℓ + 2 ^ 18)
@[expose] def nextCandB (BHon ℓ q : ℕ) : ℕ := nextCandCondC ℓ + (encRandC + BHon + encRandC) + 0 * q

private theorem kem_tabled [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (op : AtomicSpqrKemOp) {N Bq Ba : ℕ} (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    {Γ : KACtx ℓ Pt} {P : Env Γ → Prop} (a : AExpr ℓ MP Γ ((KAOp ℓ MP).dom (spqrAOp ℓ MP op)))
    {Qa : Env Γ → ((KAOp ℓ MP).dom (spqrAOp ℓ MP op)).denote → Prop}
    {Q : Env Γ → ((KAOp ℓ MP).cod (spqrAOp ℓ MP op)).denote → Prop} (ha : KE P a Qa Ba)
    (hdom : ∀ ρ x, P ρ → Qa ρ x →
      (((sessDomTy ℓ Pt (.spqr op)).bitCodec (sessDom_noTbl (.spqr op))).encode x).length + 22 ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (kIface S ℓ w Pt MP hWin).cod (spqrKTag S ℓ Pt MP w hWin op)
      Sat aE codT (ofCapAndNat (e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) 0 codT) y → Q ρ y)
    (hflat : tyFlat (sessDomTy ℓ Pt (.spqr op)) = true := by rfl)
    (hbits : ∀ x, (e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w (spqrAOp ℓ MP op)
        (spqrAOp_tabled S ℓ Pt MP op) (by cases op <;> rfl)).2.bits x =
      (prefixedFlatSer (w := w) regQ_ge13 ([false, true] ++ sessOpTagBits (.spqr op))
        (sessDomTy ℓ Pt (.spqr op)) hflat).bits x := by intro _; rfl) :
    KE P (.op (spqrAOp ℓ MP op) a) Q (Ba + Bq) :=
  KEOK.spqrTabledD hWin hℓ hcap op hQry a ha
    (fun ρ x hP hx => (sessOp_toQ_len_le S ℓ w Pt MP hWin (.spqr op) (spqrAOp ℓ MP op)
      (spqrAOp_tabled S ℓ Pt MP op) (by cases op <;> rfl) (by cases op <;> rfl) rfl x
      ((congrArg List.length ((hbits x).trans (prefixedFlatSer_bits (w := w) regQ_ge13
        ([false, true] ++ sessOpTagBits (.spqr op)) (sessDomTy ℓ Pt (.spqr op)) hflat x))).trans
        List.length_append)).trans (by have := hdom ρ x hP hx; dsimp only [spqrKTag]; omega)) hQ

theorem honestExch_kcok_xq17 [Inhabited Pt] [Zero Pt] {BFix : ℕ}
    (hFix : Fix1275KCOK S ℓ Pt MP w hWin cap (kQC17 S ℓ w Pt MP hWin) TR BFix) :
    HonestExchKCOK S ℓ Pt MP w hWin cap (kQC17 S ℓ w Pt MP hWin) TR
      (bqKem768FromSeed17 + bqKem768Encaps1_17 + bqKem768ValidPk17 + BFix +
        (bqKem768Encaps2_17 + bqKem768Decaps17 + hxEqW)) := by
  obtain ⟨hFS, hE1, hV, hE2, hD⟩ := kem768QryOK_xq17 S ℓ w Pt MP hWin
  intro hℓ hcap hW Γ P seedE randE Bs Br hs hr
  have hcap30 : cap ≤ 2 ^ 30 := by bound_solve
  refine KCOK.mono (KCOK.bind (Bk := (0 + bqKem768Encaps1_17) +
      ((0 + bqKem768ValidPk17) + (0 + BFix + ((0 + bqKem768Encaps2_17) + ((0 + bqKem768Decaps17) + hxEqW)))))
    (KCOK.ret (KEOK.pair (kem_tabled S ℓ Pt MP w hWin cap _ _ hℓ hcap30 .kem768FromSeed hFS seedE hs
      (fun _ (x : BitVec 512) _ _ => by change (bEnc x).length + 22 ≤ 1024; rw [encode_bv_length]; omega)
      (Q := fun _ y => (aE (.bytes 64) y.1).length ≤ 2 ^ 16 ∧
        (aE (.bytes 1152) y.2.1).length ≤ 2 ^ 16 ∧ (aE (.bytes 2400) y.2.2).length ≤ 2 ^ 16)
      (fun _ _ _ _ _ hsy => ⟨hsy.1.2, hsy.2.1.2, hsy.2.2.2⟩)) hr)) ?_) (by omega)
  refine KCOK.caseOpt (kem_tabled S ℓ Pt MP w hWin cap _ _ hℓ hcap30 .kem768Encaps1 hE1 _ (Ba := 0)
      (Qa := fun _ x => (aE (.bytes 64) x.1).length ≤ 2 ^ 16) (kSt fun (.cons _ _) h => h.2.1.1)
      (fun _ x _ hx => by
        change (aE (.bytes 64) x.1 ++ bEnc x.2).length + 22 ≤ 2 ^ 17
        have := encode_bv_length x.2; simp only [List.length_append]; bound_solve)
      (Q := fun _ o => ∀ v, o = some v → (aE (.bytes 960) v.1).length ≤ 2 ^ 16 ∧ (aE (.bytes 2080) v.2.1).length ≤ 2 ^ 16)
      (fun _ _ _ _ _ hsy v hv => by subst hv; exact ⟨hsy.1.2, hsy.2.1.2⟩)) kcT ?_
  refine KCOK.ite (Qb := TR) (KEOK.not (Q := TR) (kem_tabled S ℓ Pt MP w hWin cap _ _ hℓ hcap30 .kem768ValidPk hV _ (Ba := 0)
      (Qa := fun _ x => (aE (.bytes 64) x.1).length ≤ 2 ^ 16 ∧ (aE (.bytes 1152) x.2).length ≤ 2 ^ 16)
      (kSt fun (.cons _ (.cons _ _)) h => ⟨h.1.2.1.1, h.1.2.1.2.1⟩)
      (fun _ x _ hx => by change (aE (.bytes 64) x.1 ++ aE (.bytes 1152) x.2).length + 22 ≤ 2 ^ 18; list_solve)
      (Q := TR) (fun _ _ _ _ _ _ => trivial)) (fun _ _ _ _ => trivial)) kcT ?_
  refine KCOK.bind (hFix hℓ hcap hW _ _ _ 0 (kSt fun (.cons _ (.cons _ _)) h => (h.1.2 _ rfl).2)) ?_
  refine KCOK.ret (KEOK.caseOpt (Qe := fun _ y => ∀ c, y = some c → (aE (.bytes 128) c).length ≤ 2 ^ 16)
    (kem_tabled S ℓ Pt MP w hWin cap _ _ hℓ hcap30 .kem768Encaps2 hE2 _ (Ba := 0)
      (Qa := fun _ x => (aE (.bytes 2080) x.1).length ≤ 2 ^ 16 ∧ (aE (.bytes 1152) x.2).length ≤ 2 ^ 16)
      (kSt fun (.cons _ (.cons _ (.cons _ _))) h => ⟨h.2, h.1.1.1.2.1.2.1⟩)
      (fun _ x _ hx => by change (aE (.bytes 2080) x.1 ++ aE (.bytes 1152) x.2).length + 22 ≤ 2 ^ 18; list_solve)
      (fun _ _ _ _ _ hy c hc => by subst hc; exact hy.2)) kTm ?_)
  refine KEOK.caseOpt (Qe := TR) (kem_tabled S ℓ Pt MP w hWin cap _ _ hℓ hcap30 .kem768Decaps hD _ (Ba := 0)
      (Qa := fun _ x => (aE (.bytes 2400) x.1).length ≤ 2 ^ 16 ∧
        (aE (.bytes 960) x.2.1).length ≤ 2 ^ 16 ∧ (aE (.bytes 128) x.2.2).length ≤ 2 ^ 16)
      (kSt fun (.cons _ (.cons _ (.cons _ (.cons _ _)))) h => ⟨h.1.1.1.1.2.1.2.2, (h.1.1.1.2 _ rfl).1, h.2 _ rfl⟩)
      (fun _ x _ hx => by
        change (aE (.bytes 2400) x.1 ++ (aE (.bytes 960) x.2.1 ++ aE (.bytes 128) x.2.2)).length + 22 ≤ 2 ^ 18
        list_solve)
      (fun _ _ _ _ _ _ => trivial)) kTm ?_
  exact KEOK.not (Qa := TR) (KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]; exact ⟨trivial, trivial⟩)
    (fun _ _ _ => by
      rw [exprFitsW_pureifyExpr]; simp only [exprFitsW, Expr.eval]
      exact ⟨⟨trivial, trivial⟩, trivial, fits_opFitsK_of_le40 hWin (by show 4 ≤ 2 ^ 40; norm_num)⟩)
    (fun _ _ _ => trivial) (fun _ _ _ => by
      dsimp only [pureifyExpr, exprUnInl, exprWork, Expr.v0, Expr.v3]; unfold hxEqW
      simp [rkPureOpW, compSz, AtomicPureOp.cost, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io]))
    (fun _ _ _ _ => trivial)

local macro "hx_auto" : tactic => `(tactic| (
  have hw64 := hWin.1; have hw192 := hWin.2
  auto_expr_v2 (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin)
    join:= (dsimp only [AbsVal.join, BoolAbs.join, kindBaseAbs, shpBaseAbs])
    base:= (dsimp only [kindBaseAbs, shpBaseAbs, trOpHooks, trOpVal, trOpIo, trOpCost, trOpWork,
      trOpCond, PNat.val_ofNat, List.length_cons, List.length_nil])
    leaf:= (
      (try dsimp only [trOpVal, trOpIo, trOpCost, trOpWork, trOpCond, PNat.val_ofNat,
        List.length_cons, List.length_nil])
      first
        | (apply fits_opFitsK_of_le24 hWin; omega)
        | (apply fits_of_lt64 hWin; omega)
        | omega
        | (simp only [Nat.add_eq, Nat.mul_eq]; omega))))

private theorem encRand_keok {Γ : KACtx ℓ Pt} (v : Var Γ (trInT ℓ Pt)) (P : Env Γ → Prop) :
    KE P (encRandBvE EMB (.snd (.snd (.var v))) : AExpr ℓ MP Γ BV256) TR encRandC := by
  let e0 : AExpr ℓ MP [BV512] BV256 := encRandBvE EMB (.var .zero)
  have hp : ExprOps IsPureE2EOp e0 := by simp [e0, encRandBvE, ExprOps, IsPureE2EOp]
  have hAuto : AutoExprOKRel w aE kBA (rkPureOpW ℓ Pt w) (.cons (2, 512) .nil) RelTrue (pureifyExpr e0 hp) (1, 256) PostTrue encRandC := by
    dsimp only [e0, encRandBvE, pureifyExpr, exprUnInl, encRandC]; hx_auto
  have hCall := fun (ρ : Env Γ) => hAuto (.cons (ρ.get v).2.2 .nil)
    ⟨fits_of_lt28 hWin (by change (bEnc _).length < 2 ^ 28; rw [encode_bv_length]; omega), trivial⟩
    ⟨sat_bv512_any _, trivial⟩ trivial
  exact KEOK.pure _ (by simp [encRandBvE, ExprOps, IsPureE2EOp])
    (fun ρ _ _ => by have h1 := (hCall ρ).1; dsimp only [e0, encRandBvE, pureifyExpr, exprUnInl, Expr.eval, Env.get, exprFitsW] at h1 ⊢; exact h1)
    (fun _ _ _ => trivial)
    (fun ρ _ _ => by have h1 := (hCall ρ).2.2.2; dsimp only [e0, encRandBvE, pureifyExpr, exprUnInl, Expr.eval, Env.get, exprWork] at h1 ⊢; exact h1)

private theorem iteCand_keok {Γ : KACtx ℓ Pt} (b : Var Γ .bool) (u : Var Γ BV512)
    (v : Var Γ (trInT ℓ Pt)) (P : Env Γ → Prop) :
    KE P (.ite (.var b) (.some (.pair (.var u) (encRandBvE EMB (.snd (.snd (.var v)))))) .none :
        AExpr ℓ MP Γ (.opt (.prod BV512 BV256))) TR encRandC :=
  KEOK.mono (KEOK.ite (Qb := TR) kT (KEOK.some (KEOK.pair kT (encRand_keok S ℓ Pt MP w hWin cap qc Q_dom v _)))
    (KEOK.mono kT (Nat.zero_le _)) (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)) (by omega)

private theorem cond_keok (k : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : KACtx ℓ Pt}
    (P : Env (trInT ℓ Pt :: Γ) → Prop) (hP : ∀ ρ, P ρ → Sat aE _ (trShpK ℓ Pt k) (envHd ρ).1) :
    KE P (Expr.and (boolEqE (ekSideIsAE EMB (trE_e (.fst .v0))) (.fst (.snd .v0)))
        (isHeaderReceivedV1E EMB (kPGet (trE_st (.fst .v0)) (.fst (.snd .v0)))) :
        AExpr ℓ MP (trInT ℓ Pt :: Γ) .bool) TR (nextCandCondC ℓ) := by
  let bsE : AExpr ℓ MP (trInT ℓ Pt :: Γ) (B 32) := kPGet (trE_st (.fst .v0)) (.fst (.snd .v0))
  have hst : ∀ ρ, P ρ → (bsE.eval ρ).length ≤ 2 * ℓ + 233016 := by
    intro (.cons ⟨tr, _, _⟩ _) hρ
    have htr := hP _ hρ; simp only [trShpK, kindUniformShp, Sat, envHd] at htr
    have hs1 : (aE (.bytes 32) tr.2.2.1.1).length ≤ 18 * ℓ + 2 ^ 21 := htr.2.2.1.1.2
    have hs2 : (aE (.bytes 32) tr.2.2.1.2).length ≤ 18 * ℓ + 2 ^ 21 := htr.2.2.1.2.2
    rw [aEnc_bytes_length] at hs1 hs2
    simp only [bsE, kPGet, trE_st, Expr.v0, Expr.eval, Env.get]; split_ifs <;> bound_solve
  have hTake : PureBnd ℓ w Pt MP (P := P) (.op (O := KAOp ℓ MP) (.inl (.inl (.bytesTakeK 32 1))) bsE) (0 + 1600 * (ℓ + 10000)) :=
    PureBnd.atomicOp hWin (.bytesTakeK 32 1) bsE (PureBnd.zw hWin _ rfl)
      (fun ρ _ => fits_of_lt64 hWin (by
        rw [aEnc_bytes_length]; have := List.length_take_le 1 (bsE.eval ρ)
        change 9 * (bsE.eval ρ |>.take 1).length + 1 < 2 ^ 64; bound_solve))
      (fun ρ hρ => by
        have hl := hst ρ hρ; have := List.length_take_le 1 (bsE.eval ρ)
        change ((bsE.eval ρ).length + 31) / 32 + 1 + (((bsE.eval ρ |>.take 1).length + 31) / 32 + 1) ≤ 2 ^ 40; bound_solve)
      (fun ρ hρ => by
        have hl := hst ρ hρ; have := List.length_take_le 1 (bsE.eval ρ)
        change 1600 * (32 + 1) + 1600 * (((bsE.eval ρ).length + 31) / 32 + 1 +
          (((bsE.eval ρ |>.take 1).length + 31) / 32 + 1)) ≤ _; bound_solve)
  have hHdr : PureBnd ℓ w Pt MP (P := P) (isHeaderReceivedV1E EMB bsE) ((0 + 1600 * (ℓ + 10000) + 11200) + 11200) := by
    unfold isHeaderReceivedV1E e2eEmbed; dsimp only [Expr.v0]
    exact PureBnd.atomicOp hWin (.bytesEq 1 1) _ (hTake.pair (PureBnd.ofStatic hWin _ rfl)) (fun _ _ => trivial)
      (fun ρ _ => by
        have := List.length_take_le 1 (bsE.eval ρ)
        change 1 + (((bsE.eval ρ |>.take 1).length + 31) / 32 + 1) + (([0x3a#8].length + 31) / 32 + 1) + 1 ≤ 2 ^ 40
        simp only [List.length_cons, List.length_nil]; bound_solve)
      (fun ρ _ => by
        have hbl := Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_le_min w
          (bEnc ((bsE.eval ρ).take 1)).length (bEnc ([0x3a#8] : List (BitVec 8))).length
        have he1 : (bEnc ([0x3a#8] : List (BitVec 8))).length = 10 := by
          change (aE (.bytes 1) [0x3a#8]).length = 10; rw [aEnc_bytes_length]; rfl
        have hdiv : min (bEnc ((bsE.eval ρ).take 1)).length (bEnc ([0x3a#8] : List (BitVec 8))).length / w ≤ 10 :=
          (Nat.div_le_self _ _).trans (by rw [he1]; exact min_le_right _ _)
        change Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
          (bEnc ((bsE.eval ρ).take 1)).length (bEnc ([0x3a#8] : List (BitVec 8))).length ≤ 11200; bound_solve)
  exact (((PureBnd.ofStatic hWin _ rfl).mono (by decide : _ ≤ 107200)).and hHdr).mono
    (by unfold nextCandCondC; omega) |>.toKEOK_post (fun _ _ => trivial)

theorem nextCandKCOK_of [Inhabited Pt] [Zero Pt] (BHon : ℕ)
    (hHX : HonestExchKCOK S ℓ Pt MP w hWin cap qc Q_dom BHon) :
    NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom (nextCandB BHon) := by
  intro k q hℓ hcap _hk hFq Γ P hP
  have hF33 : Fits w (2 ^ 33) := by unfold Fits at hFq ⊢; omega
  unfold nextKemCandC; dsimp only
  refine KCOK.conseq (Q := TR)
    (B := 0 + (0 + (nextCandCondC ℓ + (0 + (0 + ((0 + encRandC + BHon) + (0 + encRandC)))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold nextCandB; omega)
  refine KCOK.bind (Bc := 0) (Qa := fun _ (y : (trInT ℓ Pt).denote) => Sat aE _ (trShpK ℓ Pt k) y.1)
    (KCOK.ret (kSt fun ρ hp => by
      match ρ, hp with
      | .cons _ _, hp => have h := hP _ hp; simp only [Expr.eval, Expr.v0] at h ⊢; exact h)) ?_
  refine KCOK.caseOpt (Qe := TR) (Be := 0) kT ?_ kcT
  refine KCOK.ite (Qb := TR) (cond_keok S ℓ Pt MP w hWin cap qc Q_dom k hℓ _ (fun ρ h => h.1.2)) ?_ kcT
  refine KCOK.caseSum_pure (Qe := TR) (Be := 0) (by simp [trE_c, ExprOps, Expr.v0]) kT kcT ?_
  refine KCOK.caseSum_pure (Qe := TR) (Be := 0) (by simp [ExprOps, Expr.v0]) kT ?_ kcT
  refine KCOK.bind (Qa := TR) (hHX hℓ hcap hF33 _ _ _ _ 0 encRandC kT (encRand_keok S ℓ Pt MP w hWin cap qc Q_dom _ _)) ?_
  exact KCOK.ret (iteCand_keok S ℓ Pt MP w hWin cap qc Q_dom .zero (.succ .zero) (.succ (.succ (.succ .zero))) _)
end HonestNext
end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Arms
